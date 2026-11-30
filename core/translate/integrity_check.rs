use crate::alloc::Arc;
use crate::ast::{self, TableInternalId};
use crate::namespace::NamespaceRef;
use crate::ops::{
    integrity::{
        CheckBtrees, DeclareIntegrityReport, Holds, IntegrityReport, Problem, ReportOkIfClean,
        ReportProblem, ReportUnless,
    },
    OpenCursor, Scope, Val, Vals,
};
use crate::schema::Column;
use crate::translate::expr::{emit_stored_column, emit_table_column};
use crate::vdbe::builder::SelfTableContext;
use crate::{
    schema::{BTreeTable, Index, Schema, Table},
    translate::{
        emitter::Resolver,
        expr::{
            bind_and_rewrite_expr, translate_condition_expr, translate_expr_no_constant_opt,
            BindingBehavior, ConditionMetadata, NoConstantOptReason,
        },
        plan::{ColumnUsedMask, IterationDirection, JoinedTable, Operation, Scan, TableReferences},
    },
    vdbe::{
        builder::{CursorKey, CursorType, ProgramBuilder},
        insn::Insn,
    },
    HashSet,
};
use crate::{types::StrictType, Result};

/// Maximum number of errors to report with integrity check. If we exceed this number we will
/// short circuit the procedure and return early to not waste time. SQLite uses 100 as default.
pub const MAX_INTEGRITY_CHECK_ERRORS: usize = 100;

enum BoundIndexColumn {
    Column(usize),
    Expr(Box<ast::Expr>),
}

struct BoundIntegrityIndex {
    index: crate::sync::Arc<Index>,
    cursor_id: usize,
    expected_count_reg: usize,
    where_expr: Option<ast::Expr>,
    columns: Vec<BoundIndexColumn>,
    unique_nullable: Vec<bool>,
}

/// Translate PRAGMA integrity_check.
pub fn translate_integrity_check(
    program: &mut ProgramBuilder,
    resolver: &Resolver,
    database_id: usize,
    max_errors: usize,
    connection: &crate::Connection,
) -> crate::Result<()> {
    translate_integrity_check_impl(
        program,
        resolver,
        database_id,
        max_errors,
        false,
        connection,
    )
}

/// Translate PRAGMA quick_check.
pub fn translate_quick_check(
    program: &mut ProgramBuilder,
    resolver: &Resolver,
    database_id: usize,
    max_errors: usize,
    connection: &crate::Connection,
) -> crate::Result<()> {
    translate_integrity_check_impl(program, resolver, database_id, max_errors, true, connection)
}

fn translate_integrity_check_impl(
    program: &mut ProgramBuilder,
    resolver: &Resolver,
    database_id: usize,
    max_errors: usize,
    quick: bool,
    connection: &crate::Connection,
) -> crate::Result<()> {
    match connection.mv_store_for_db(database_id) {
        Some(mv_store) => {
            // Integrity checks read the target's physical file. Its root pages match the
            // shared MVCC schema, not a connection's potentially older transaction snapshot.
            // Row checks read through the transaction, so they only cover the objects that
            // this transaction can still see.
            let file_schema = connection.clone_shared_schema(database_id);
            resolver.with_schema(database_id, |connection_schema| {
                translate_integrity_check_for_schema(
                    &file_schema,
                    connection_schema,
                    program,
                    resolver,
                    database_id,
                    max_errors,
                    quick,
                    Some(mv_store.as_ref()),
                )
            })
        }
        None => resolver.with_schema(database_id, |schema| {
            translate_integrity_check_for_schema(
                schema,
                schema,
                program,
                resolver,
                database_id,
                max_errors,
                quick,
                None,
            )
        }),
    }
}

fn bind_expr_for_table(
    expr: &ast::Expr,
    table_references: &mut TableReferences,
    resolver: &Resolver,
) -> crate::Result<ast::Expr> {
    let mut out = expr.clone();
    bind_and_rewrite_expr(
        &mut out,
        Some(table_references),
        None,
        resolver,
        BindingBehavior::ResultColumnsNotAllowed,
    )?;
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn translate_integrity_check_for_schema(
    schema: &Schema,
    connection_schema: &Schema,
    program: &mut ProgramBuilder,
    resolver: &Resolver,
    database_id: usize,
    max_errors: usize,
    quick: bool,
    mv_store: Option<&crate::MvStore>,
) -> crate::Result<()> {
    // 1) Run low-level btree/freelist/overflow verification first. This mirrors
    // SQLite's OP_IntegrityCk front-pass and can already emit corruption errors
    // before any row-by-row semantic checks run.
    let mut root_pages = resolved_root_pages(schema, mv_store);
    let live_root_pages: HashSet<i64> = root_pages.iter().copied().collect();
    let connection_root_pages: HashSet<i64> = resolved_root_pages(connection_schema, mv_store)
        .into_iter()
        .collect();

    let passive = mv_store.is_some_and(|mv_store| mv_store.uses_passive_checkpoint());
    let mut dropped_roots = Vec::new();
    for &dropped_root in &schema.dropped_root_pages {
        if live_root_pages.contains(&dropped_root) {
            continue;
        }
        if passive {
            dropped_roots.push(dropped_root);
        } else {
            root_pages.push(dropped_root);
        }
    }

    let registers = Scope::new(program).run(DeclareIntegrityReport { max_errors });
    let database_name = resolver
        .namespace_name(database_id)
        .expect("resolved integrity-check database must still exist");
    Scope::new(program).run(CheckBtrees {
        report: registers,
        db: database_id,
        max_errors,
        roots: root_pages,
        dropped_roots,
        database_name: database_name.to_string(),
    });

    // 2) For each ordinary btree table, scan every row and validate:
    //    - NOT NULL constraints
    //    - CHECK constraints
    //    - index membership/uniqueness (integrity_check only)
    //    - index cardinality cross-checks
    for (namespace, table) in schema.namespace_ids().flat_map(|namespace| {
        schema
            .tables(namespace)
            .map(move |table| (namespace, table))
    }) {
        let Table::BTree(btree_table) = table.as_ref() else {
            continue;
        };

        if btree_table.root_page <= 0 || !connection_root_pages.contains(&btree_table.root_page) {
            continue;
        }

        let table_ref_id = program.table_reference_counter.next();
        let table_cursor_id = program.alloc_cursor_id_keyed(
            CursorKey::table(table_ref_id),
            CursorType::BTreeTable(btree_table.clone()),
        );
        program.emit_insn(Insn::OpenRead {
            cursor_id: table_cursor_id,
            root_page: btree_table.root_page,
            db: database_id,
        });

        let mut table_references = TableReferences::new(
            vec![JoinedTable {
                op: Operation::Scan(Scan::BTreeTable {
                    iter_dir: IterationDirection::Forwards,
                    index: None,
                }),
                unmatched_right_rows_plan: None,
                table: Table::BTree(btree_table.clone()),
                identifier: btree_table.name.clone(),
                has_alias: false,
                internal_id: table_ref_id,
                join_info: None,
                col_used_mask: ColumnUsedMask::default(),
                column_use_counts: Vec::new(),
                expression_index_usages: Vec::new(),
                namespace: NamespaceRef {
                    database_id,
                    id: namespace,
                },
                indexed: None,
                plan_estimate: None,
                row_filter: None,
            }],
            vec![],
        );

        let mut bound_indexes = Vec::new();
        for index in schema.get_indices(namespace, btree_table.name.as_str()) {
            if index.root_page <= 0 || !connection_root_pages.contains(&index.root_page) {
                continue;
            }

            let cursor_id = program.alloc_cursor_index(None, index)?;
            program.emit_insn(Insn::OpenRead {
                cursor_id,
                root_page: index.root_page,
                db: database_id,
            });

            let expected_count_reg = program.alloc_register();
            program.emit_int(0, expected_count_reg);

            let mut where_expr = None;
            if let Some(pred) = index.where_clause.as_deref() {
                where_expr = Some(bind_expr_for_table(pred, &mut table_references, resolver)?);
            }

            let mut columns = Vec::with_capacity(index.columns.len());
            let mut unique_nullable = Vec::with_capacity(index.columns.len());
            for col in &index.columns {
                if let Some(expr) = col.expression() {
                    columns.push(BoundIndexColumn::Expr(Box::new(bind_expr_for_table(
                        expr,
                        &mut table_references,
                        resolver,
                    )?)));
                    unique_nullable.push(true);
                } else {
                    columns.push(BoundIndexColumn::Column(col.pos_in_table));
                    unique_nullable.push(!btree_table.columns()[col.pos_in_table].notnull());
                }
            }

            bound_indexes.push(BoundIntegrityIndex {
                index: index.clone(),
                cursor_id,
                expected_count_reg,
                where_expr,
                columns,
                unique_nullable,
            });
        }

        let mut bound_checks = Vec::with_capacity(btree_table.check_constraints.len());
        for check in &btree_table.check_constraints {
            bound_checks.push(bind_expr_for_table(
                &check.expr,
                &mut table_references,
                resolver,
            )?);
        }

        let row_number_reg = program.alloc_register();
        program.emit_int(0, row_number_reg);

        let table_empty_label = program.allocate_label();
        let loop_start_label = program.allocate_label();

        program.emit_insn(Insn::Rewind {
            cursor_id: table_cursor_id,
            pc_if_empty: table_empty_label,
        });
        program.preassign_label_to_next_insn(loop_start_label);

        program.emit_insn(Insn::AddImm {
            register: row_number_reg,
            value: 1,
        });

        let type_check_table = BTreeTable::type_check_table_ref(btree_table, schema);
        // check for NOT NULL columns, plus all non-IPK columns in strict tables
        let checked_columns = btree_table
            .columns()
            .iter()
            .enumerate()
            .filter(|(_, c)| !c.is_rowid_alias()) // nothing to check on IPK cols
            .filter(|(_, c)| c.notnull() || btree_table.is_strict)
            .map(|(idx, col)| (idx, col, &type_check_table.columns()[idx]))
            .collect::<Vec<_>>();

        for (idx, col, type_check_col) in &checked_columns {
            let col_reg = emit_checked_column(
                program,
                resolver,
                table_cursor_id,
                table_ref_id,
                &table_references,
                col,
                *idx,
            )?;

            let col_name = col.name.as_deref().unwrap_or("");
            if btree_table.is_strict {
                emit_strict_type_check(
                    program,
                    registers,
                    btree_table,
                    type_check_col,
                    col_name,
                    col_reg,
                )?;
            }
            if col.notnull() {
                emit_notnull_check(program, registers, btree_table, col_name, col_reg);
            }
        }

        for check_expr in &bound_checks {
            // Evaluate the CHECK expression into a register, then branch.
            // A CHECK constraint passes when the result is TRUE *or* NULL
            // (only explicit FALSE/0 is a violation), so we use
            // jump_if_null: true to treat NULL as passing.
            let check_reg = program.alloc_register();
            translate_expr_no_constant_opt(
                program,
                Some(&table_references),
                check_expr,
                check_reg,
                resolver,
                NoConstantOptReason::RegisterReuse,
            )?;
            Scope::new(program).run(ReportUnless {
                report: registers,
                holds: Holds::TrueOrNull(Val::seam_from_register(check_reg)),
                problem: Problem::Text(format!("CHECK constraint failed in {}", btree_table.name)),
            });
        }

        for bound_index in &bound_indexes {
            let skip_current_index = program.allocate_label();

            if let Some(where_expr) = bound_index.where_expr.as_ref() {
                let where_failed = skip_current_index;
                let where_true_fallthrough = program.allocate_label();
                translate_condition_expr(
                    program,
                    &table_references,
                    where_expr,
                    ConditionMetadata {
                        // For partial indexes, rows that evaluate predicate to FALSE/NULL
                        // are not part of the index and must be skipped.
                        jump_if_condition_is_true: false,
                        jump_target_when_true: where_true_fallthrough,
                        jump_target_when_false: where_failed,
                        jump_target_when_null: where_failed,
                    },
                    resolver,
                )?;
                program.preassign_label_to_next_insn(where_true_fallthrough);
            }

            // Count rows that are expected to appear in this index. For partial
            // indexes this is only rows where the predicate is true.
            program.emit_insn(Insn::AddImm {
                register: bound_index.expected_count_reg,
                value: 1,
            });

            let key_start_reg = program.alloc_registers(bound_index.columns.len() + 1);
            for (i, col) in bound_index.columns.iter().enumerate() {
                let target = key_start_reg + i;
                match col {
                    BoundIndexColumn::Column(pos) => {
                        emit_table_column(
                            program,
                            table_cursor_id,
                            table_ref_id,
                            &table_references,
                            &btree_table.columns()[*pos],
                            *pos,
                            target,
                            resolver,
                        )?;
                    }
                    BoundIndexColumn::Expr(expr) => {
                        let self_table_context =
                            table_references.joined_tables().first().map(|jt| {
                                SelfTableContext::ForSelect {
                                    table_ref_id: jt.internal_id,
                                    referenced_tables: table_references.clone(),
                                }
                            });

                        resolver.with_self_table_context(
                            program,
                            self_table_context.as_ref(),
                            |program, _| {
                                translate_expr_no_constant_opt(
                                    program,
                                    Some(&table_references),
                                    expr,
                                    target,
                                    resolver,
                                    NoConstantOptReason::RegisterReuse,
                                )?;
                                Ok(())
                            },
                        )?;
                    }
                }
            }

            let rowid_reg = key_start_reg + bound_index.columns.len();
            program.emit_insn(Insn::RowId {
                cursor_id: table_cursor_id,
                dest: rowid_reg,
            });

            if !quick {
                // Verify the table row has a matching index entry (key columns + rowid).
                Scope::new(program).run(ReportUnless {
                    report: registers,
                    holds: Holds::InIndex {
                        cursor: OpenCursor::seam_from_cursor_id(bound_index.cursor_id),
                        key: Vals::seam_from_registers(
                            key_start_reg,
                            bound_index.columns.len() + 1,
                        ),
                    },
                    problem: Problem::RowMissingFromIndex {
                        row_number: Val::seam_from_register(row_number_reg),
                        index: &bound_index.index.name,
                    },
                });

                if bound_index.index.unique {
                    // This intentionally runs even after a "missing from index"
                    // report above. SQLite does the same: a single corrupt row
                    // can violate multiple invariants and each should be
                    // independently reportable.
                    //
                    // Uniqueness rule matches SQLite:
                    //   unique key is valid if any key column is NULL, OR
                    //   the next index entry is strictly greater on key columns.
                    let unique_ok = program.allocate_label();
                    for (i, is_nullable) in bound_index.unique_nullable.iter().enumerate() {
                        if *is_nullable {
                            program.emit_insn(Insn::IsNull {
                                reg: key_start_reg + i,
                                target_pc: unique_ok,
                            });
                        }
                    }

                    let next_exists = program.allocate_label();
                    program.emit_insn(Insn::Next {
                        cursor_id: bound_index.cursor_id,
                        pc_if_next: next_exists,
                        fullscan: false,
                        is_index: false,
                    });
                    program.emit_insn(Insn::Goto {
                        target_pc: unique_ok,
                    });
                    program.preassign_label_to_next_insn(next_exists);

                    program.emit_insn(Insn::IdxGT {
                        cursor_id: bound_index.cursor_id,
                        start_reg: key_start_reg,
                        num_regs: bound_index.columns.len(),
                        target_pc: unique_ok,
                    });
                    Scope::new(program).run(ReportProblem {
                        report: registers,
                        problem: Problem::Text(format!(
                            "non-unique entry in index {}",
                            bound_index.index.name
                        )),
                    });
                    program.preassign_label_to_next_insn(unique_ok);
                }
            }
            program.preassign_label_to_next_insn(skip_current_index);
        }

        program.emit_insn(Insn::Next {
            cursor_id: table_cursor_id,
            pc_if_next: loop_start_label,
            fullscan: false,
            is_index: false,
        });
        program.preassign_label_to_next_insn(table_empty_label);

        for bound_index in &bound_indexes {
            if bound_index.where_expr.is_none() {
                let actual_count_reg = program.alloc_register();
                program.emit_insn(Insn::Count {
                    cursor_id: bound_index.cursor_id,
                    target_reg: actual_count_reg,
                    exact: true,
                });

                Scope::new(program).run(ReportUnless {
                    report: registers,
                    holds: Holds::Equal(
                        Val::seam_from_register(actual_count_reg),
                        Val::seam_from_register(bound_index.expected_count_reg),
                    ),
                    problem: Problem::Text(format!(
                        "wrong # of entries in index {}",
                        bound_index.index.name
                    )),
                });
            }

            program.emit_insn(Insn::Close {
                cursor_id: bound_index.cursor_id,
            });
        }

        program.emit_insn(Insn::Close {
            cursor_id: table_cursor_id,
        });
    }

    Scope::new(program).run(ReportOkIfClean(registers));

    let column_name = if quick {
        "quick_check"
    } else {
        "integrity_check"
    };
    program.add_pragma_result_column(column_name.into());

    Ok(())
}

fn resolved_root_pages(schema: &Schema, mv_store: Option<&crate::MvStore>) -> Vec<i64> {
    let mut root_pages = Vec::new();

    // integrity_check verifies the physical file, so a placeholder (negative) root for an
    // object a passive checkpoint has since materialized must be resolved to its real page.
    let resolve_root = |root_page: i64| -> i64 {
        match mv_store {
            Some(mv) => mv.resolve_root_page(root_page),
            None => root_page,
        }
    };

    for (namespace, table) in schema.namespace_ids().flat_map(|namespace| {
        schema
            .tables(namespace)
            .map(move |table| (namespace, table))
    }) {
        if let Table::BTree(btree_table) = table.as_ref() {
            let table_root = resolve_root(btree_table.root_page);
            if table_root < 0 {
                continue;
            }
            root_pages.push(table_root);
            for index in schema.indices_including_backing(namespace, btree_table.name.as_str()) {
                let index_root = resolve_root(index.root_page);
                if index_root > 0 {
                    root_pages.push(index_root);
                }
            }
        }
    }

    // A materialized view created by an incompatible (older) storage version
    // has no `Table::BTree` entry above: it is deliberately kept out of
    // `schema.tables` so reads and writes still fail with the "DROP and
    // recreate" error instead of touching storage this build cannot
    // interpret. Its btree still owns a real page, though, so it must be
    // counted here or the structural pass below reports it as orphaned.
    for root_page in schema
        .namespace_ids()
        .flat_map(|namespace| schema.incompatible_materialized_view_roots(namespace))
    {
        let view_root = resolve_root(root_page);
        if view_root > 0 {
            root_pages.push(view_root);
        }
    }

    root_pages
}

fn emit_strict_type_check(
    program: &mut ProgramBuilder,
    registers: IntegrityReport,
    btree_table: &Arc<BTreeTable>,
    type_check_col: &Column,
    col_name: &str,
    col_reg: usize,
) -> Result<()> {
    let value_type = match type_check_col.strict_type(&btree_table.name)? {
        StrictType::Stores(storage_class) => storage_class.value_type(),
        StrictType::Any => return Ok(()),
    };

    Scope::new(program).run(ReportUnless {
        report: registers,
        holds: Holds::IsType {
            value: Val::seam_from_register(col_reg),
            value_type,
        },
        problem: Problem::Text(format!(
            "non-{} value in {}.{}",
            type_check_col.ty_str.to_ascii_uppercase(),
            btree_table.name,
            col_name
        )),
    });
    Ok(())
}

fn emit_notnull_check(
    program: &mut ProgramBuilder,
    registers: IntegrityReport,
    btree_table: &Arc<BTreeTable>,
    col_name: &str,
    col_reg: usize,
) {
    Scope::new(program).run(ReportUnless {
        report: registers,
        holds: Holds::NotNull(Val::seam_from_register(col_reg)),
        problem: Problem::Text(format!("NULL value in {}.{}", btree_table.name, col_name)),
    });
}

/// Reads a column as it is stored. A virtual column is computed and encoded,
/// so it gets the same checks as a stored column.
fn emit_checked_column(
    program: &mut ProgramBuilder,
    resolver: &Resolver,
    table_cursor_id: usize,
    table_ref_id: TableInternalId,
    table_references: &TableReferences,
    column: &Column,
    column_index: usize,
) -> crate::Result<usize> {
    let col_value_reg = program.alloc_register();
    if column.is_virtual_generated() {
        emit_table_column(
            program,
            table_cursor_id,
            table_ref_id,
            table_references,
            column,
            column_index,
            col_value_reg,
            resolver,
        )?;
    } else {
        emit_stored_column(
            program,
            table_cursor_id,
            column_index,
            col_value_reg,
            resolver,
        )?;
    }
    Ok(col_value_reg)
}
