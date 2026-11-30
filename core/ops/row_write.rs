//! The parts of a statement that writes rows of a user table: INSERT,
//! UPDATE, DELETE and the DO UPDATE of an UPSERT.
//!
//! These statements are not operations yet. They keep the row image, the
//! index keys and their labels in registers and labels that hand-written
//! code owns. The operations of this file are the parts that the statements
//! have in common. A register comes in through a seam of `val.rs`
//! ([`Val::seam_from_register`], [`Vals::seam_from_registers`]), a row
//! image through [`RowImage::seam_from_registers`], and a label through
//! [`Target::seam_from_label`].
//!
//! The statements do not agree on the order of their steps, and SQLite
//! decides that order. So each operation here is one step, and the site
//! keeps the order. Where two sites did one step in two ways, the operation
//! has an option with a name, and the doc comment of the option says which
//! sites use it.
//!
//! The operations are:
//! - [`ConstraintHalt`], which stops the statement with a constraint error;
//! - [`InIndex`], [`SkipUnlessMember`] and [`EndGuard`], for a part of the
//!   program that runs only for a row that a partial index holds;
//! - [`IndexKey`], [`ConvertKey`] and [`IndexRecord`], which build the key
//!   and the record of a row in an index;
//! - [`InsertIndexEntry`] and [`DeleteIndexEntry`];
//! - [`ProbeUniqueIndex`] and [`ProbeRowid`], which look for another row with
//!   a key and start the part of the program that resolves the conflict.
//!   The site emits that part, with [`ConstraintHalt`], [`Jump`] or its own
//!   delete of the other row, and ends it with [`EndConflict`];
//! - [`SeekRow`], which puts the table cursor on a row again;
//! - [`ParentLookup`] and [`ChildrenWithKey`], the two lookups of a foreign
//!   key check, with [`FkStep`] for what a lookup does with its result.

use super::{
    val::{OpenCursor, Val, Vals},
    Operation,
};
use crate::ast::ResolveType;
use crate::ast::TableInternalId;
use crate::{
    error::{
        SQLITE_CONSTRAINT_FOREIGNKEY, SQLITE_CONSTRAINT_NOTNULL, SQLITE_CONSTRAINT_PRIMARYKEY,
    },
    schema::{BTreeTable, Column, ForeignKey, Index, ResolvedFkRef, EXPR_INDEX_SENTINEL},
    translate::{
        collate::CollationSeq,
        emitter::{
            emit_columns_and_dependencies, emit_index_column_value_old_image,
            emit_partial_index_where_old_image, Resolver,
        },
        expr::{emit_constraint_values_decode, emit_dml_expr_index_value, emit_stored_column},
        fkeys::{build_index_affinity_string, open_read_index, open_read_table},
        insert::format_unique_violation_desc,
        plan::TableReferences,
    },
    turso_assert_eq,
    vdbe::{
        affinity::Affinity,
        builder::ProgramBuilder,
        insn::{to_u32, CmpInsFlags, ConstraintInfo, IdxInsertFlags, Insn},
        BranchOffset,
    },
    LimboError, Result, SQLITE_ERROR,
};
use std::{num::NonZeroUsize, sync::Arc};

/// Stops the statement with the error of a constraint that failed.
///
/// The lowering emits the decode of the reported values, if the constraint
/// has one, and then one `Halt` or `HaltIfNull`.
pub struct ConstraintHalt<'a> {
    pub failed: Failed<'a>,
    pub on_error: OnError,
}

/// What the statement does with its earlier changes when it stops.
#[derive(Debug, Clone, Copy)]
pub enum OnError {
    /// What the conflict mode of the constraint asks for. The mode of the
    /// statement wins over it, and a trigger can override it. Sites: INSERT
    /// and UPDATE.
    OfMode(ResolveType),
    /// The site gives the mode that the instruction names. Sites: the DO
    /// UPDATE of an UPSERT, which always aborts. It has one rule for the
    /// mode (`do_update_constraint_on_error` in `core/translate/upsert.rs`)
    /// and gives the result to its CHECK constraints too.
    Given(Option<ResolveType>),
    /// The instruction names no mode. Sites: [`Failed::RowUpdatedTwice`].
    Unnamed,
}

/// The constraint that failed, with the values that the error reports.
pub enum Failed<'a> {
    /// Another row has the new rowid. The error text is `table.column`.
    Rowid {
        table: &'a str,
        /// The name of the rowid in the error: the rowid alias column, or
        /// `rowid`.
        column: &'a str,
        report: RowidReport,
    },
    /// Another row of a table without a rowid has the primary key `key`.
    /// Sites: INSERT.
    PrimaryKey {
        table: &'a BTreeTable,
        key: Vals,
        resolver: &'a Resolver<'a>,
    },
    /// Another row has the key `key` in the unique index `index`. `key` has
    /// one value for each column of the index.
    UniqueIndex {
        table: &'a BTreeTable,
        index: &'a Index,
        key: Vals,
        resolver: &'a Resolver<'a>,
    },
    /// `value` is NULL in a NOT NULL column. The statement stops only if it
    /// is. The error text is `table.column`.
    NotNull {
        table: &'a str,
        column: &'a str,
        value: Val,
        report: NotNullReport<'a>,
    },
    /// The DO UPDATE of an UPSERT found a row that the statement wrote
    /// already. This is a plain error, not a constraint error.
    RowUpdatedTwice,
}

/// What the error of [`Failed::Rowid`] carries apart from its text.
pub enum RowidReport {
    /// The primary key constraint with its name, and the rowid `value`.
    /// Sites: INSERT, UPDATE.
    Constraint {
        constraint_name: Option<String>,
        value: Val,
    },
    /// Nothing. Sites: the DO UPDATE of an UPSERT.
    TextOnly,
}

/// What the error of [`Failed::NotNull`] carries apart from its text.
pub enum NotNullReport<'a> {
    /// Nothing. Sites: the DO UPDATE of an UPSERT.
    TextOnly,
    /// The table and the column. Sites: UPDATE.
    Column,
    /// The table, the column and the whole new row. Sites: INSERT.
    Row {
        /// The values of the row, one for each name of `names`.
        values: Vec<Val>,
        names: Vec<String>,
        /// `Some` when the row holds encoded values of custom types and the
        /// error shows values: the lowering then decodes the row, on the
        /// path of a NULL only.
        decode: Option<(&'a Resolver<'a>, &'a BTreeTable)>,
    },
}

/// What the error of a foreign key carries apart from its text. See
/// [`FkStep`].
pub enum ForeignKeyReport<'a> {
    /// Nothing. Sites: `core/translate/fkeys.rs`.
    TextOnly,
    /// The foreign key and the key values of the child row that has no
    /// parent. Sites: INSERT.
    ChildKey {
        resolver: &'a Resolver<'a>,
        child_table: &'a BTreeTable,
        fk: &'a ForeignKey,
        key: Vec<Val>,
    },
}

impl Operation for ConstraintHalt<'_> {
    type Output = Result<()>;

    fn lower(self, program: &mut ProgramBuilder) -> Result<()> {
        let on_error = lower_on_error(program, self.on_error);
        match self.failed {
            Failed::Rowid {
                table,
                column,
                report,
            } => {
                let constraint_info = match report {
                    RowidReport::Constraint {
                        constraint_name,
                        value,
                    } => Some(Box::new(ConstraintInfo::primary_key(
                        table,
                        constraint_name,
                        vec![column.to_string()],
                        vec![value.reg],
                    ))),
                    RowidReport::TextOnly => None,
                };
                program.emit_insn(Insn::Halt {
                    constraint_info,
                    err_code: SQLITE_CONSTRAINT_PRIMARYKEY,
                    description: format!("{table}.{column}"),
                    on_error,
                    description_reg: None,
                });
            }
            Failed::PrimaryKey {
                table,
                key,
                resolver,
            } => {
                let description = table
                    .primary_key_columns
                    .iter()
                    .map(|(name, _)| format!("{}.{}", table.name, name))
                    .collect::<Vec<_>>()
                    .join(", ");
                let mut constraint_info = ConstraintInfo::primary_key(
                    table.name.as_str(),
                    table.primary_key_constraint_name.clone(),
                    table
                        .primary_key_columns
                        .iter()
                        .map(|(name, _)| name.clone())
                        .collect(),
                    (key.start..key.start + key.count).collect(),
                );
                emit_constraint_values_decode(program, resolver, table, &mut constraint_info)?;
                program.emit_insn(Insn::Halt {
                    constraint_info: Some(Box::new(constraint_info)),
                    err_code: SQLITE_CONSTRAINT_PRIMARYKEY,
                    description,
                    on_error,
                    description_reg: None,
                });
            }
            Failed::UniqueIndex {
                table,
                index,
                key,
                resolver,
            } => {
                let mut constraint_info = ConstraintInfo::unique_index(
                    table,
                    index,
                    (key.start..key.start + key.count).collect(),
                );
                emit_constraint_values_decode(program, resolver, table, &mut constraint_info)?;
                let err_code = constraint_info.kind.sqlite_extended_result_code();
                program.emit_insn(Insn::Halt {
                    constraint_info: Some(Box::new(constraint_info)),
                    err_code,
                    description: format_unique_violation_desc(table, index),
                    on_error,
                    description_reg: None,
                });
            }
            Failed::NotNull {
                table,
                column,
                value,
                report,
            } => lower_not_null_halt(program, table, column, value, report, on_error)?,
            Failed::RowUpdatedTwice => {
                program.emit_insn(Insn::Halt {
                    constraint_info: None,
                    err_code: SQLITE_ERROR,
                    description: "ON CONFLICT DO UPDATE command cannot affect row a second time"
                        .to_string(),
                    on_error,
                    description_reg: None,
                });
            }
        }
        Ok(())
    }
}

/// The values of one row in registers: one register for each column of the
/// table, in the order of the columns, and the register of the rowid.
///
/// The register of a rowid alias column can hold another value than the
/// rowid register. [`RowidAliasValue`] says which of the two a reader takes.
#[derive(Debug, Clone)]
pub struct RowImage {
    columns: Vec<usize>,
    rowid: usize,
}

impl RowImage {
    /// A seam of the migration: the handle of the registers of a row image
    /// that hand-written code allocated and fills. `columns` has the
    /// register of each column of the table.
    ///
    /// Count the uses with `rg 'RowImage::seam_from_registers'`. The count
    /// can only go down.
    pub fn seam_from_registers(columns: Vec<usize>, rowid: usize) -> Self {
        Self { columns, rowid }
    }

    /// The register of each column, with the rowid register for a rowid
    /// alias column. An expression on the row reads these.
    fn registers_with_rowid(&self, columns: &[Column]) -> Vec<usize> {
        turso_assert_eq!(
            columns.len(),
            self.columns.len(),
            "a row image has one register for each column"
        );
        columns
            .iter()
            .zip(&self.columns)
            .map(|(column, reg)| {
                if column.is_rowid_alias() {
                    self.rowid
                } else {
                    *reg
                }
            })
            .collect()
    }
}

/// The row that a table cursor is on, for an operation that reads it.
pub struct CursorRow<'a> {
    pub cursor: OpenCursor,
    /// The id of the table in `tables`.
    pub table_id: TableInternalId,
    pub tables: &'a mut TableReferences,
}

/// The row that an operation reads.
pub enum RowSource<'a> {
    /// The row that the table cursor is on: the row as it is stored now.
    Cursor(CursorRow<'a>),
    /// A row in registers.
    Image {
        row: &'a RowImage,
        table: &'a Arc<BTreeTable>,
    },
}

/// Whether a partial index holds a row. An index with no WHERE holds each
/// row.
#[derive(Debug, Clone, Copy)]
pub struct Membership {
    flag: Option<usize>,
}

/// Evaluates the WHERE of the partial index `index` on a row. Emits nothing
/// for an index with no WHERE.
///
/// INSERT evaluates the WHERE of the new row two times, before the probe and
/// before the write. UPDATE and the DO UPDATE of an UPSERT evaluate it one
/// time and keep the [`Membership`].
pub struct InIndex<'a> {
    pub index: &'a Index,
    pub row: RowSource<'a>,
    pub resolver: &'a Resolver<'a>,
}

impl Operation for InIndex<'_> {
    type Output = Result<Membership>;

    fn lower(self, program: &mut ProgramBuilder) -> Result<Membership> {
        let flag = match self.row {
            RowSource::Cursor(row) => emit_partial_index_where_old_image(
                program,
                self.resolver,
                row.tables,
                row.cursor.cursor,
                row.table_id,
                self.index,
            )?,
            RowSource::Image { row, table } => match &self.index.where_clause {
                None => None,
                Some(where_clause) => {
                    let registers = row.registers_with_rowid(table.columns());
                    let flag = program.alloc_register();
                    emit_dml_expr_index_value(
                        program,
                        self.resolver,
                        where_clause.as_ref().clone(),
                        table.columns(),
                        &registers,
                        table,
                        flag,
                    )?;
                    Some(flag)
                }
            },
        };
        Ok(Membership { flag })
    }
}

/// The start of a part of the program that runs only for a row that the
/// index holds. [`EndGuard`] ends the part.
pub struct SkipUnlessMember(pub Membership);

/// A part of the program that [`SkipUnlessMember`] started.
#[must_use = "EndGuard must end the guarded part"]
pub struct Guard {
    skip: Option<BranchOffset>,
}

impl Operation for SkipUnlessMember {
    type Output = Guard;

    fn lower(self, program: &mut ProgramBuilder) -> Guard {
        let skip = self.0.flag.map(|flag| {
            let skip = program.allocate_label();
            program.emit_insn(Insn::IfNot {
                reg: flag,
                target_pc: skip,
                jump_if_null: true,
            });
            skip
        });
        Guard { skip }
    }
}

/// The end of the part of the program that `SkipUnlessMember` started.
pub struct EndGuard(pub Guard);

impl Operation for EndGuard {
    type Output = ();

    fn lower(self, program: &mut ProgramBuilder) {
        if let Some(skip) = self.0.skip {
            program.preassign_label_to_next_insn(skip);
        }
    }
}

/// The key of a row in an index: the values of the index columns, and then
/// the rowid, in registers that follow each other.
#[derive(Debug, Clone, Copy)]
pub struct Key {
    start: usize,
    /// The number of index columns. The rowid is not counted.
    columns: usize,
}

impl Key {
    /// The values of the index columns, without the rowid.
    pub fn columns(&self) -> Vals {
        Vals {
            start: self.start,
            count: self.columns,
        }
    }
}

/// Where the lowering of [`IndexKey`] takes the rowid of a cursor row.
pub enum RowidOf {
    /// From the table cursor. Sites: DELETE, and the delete of the old
    /// entries in UPDATE.
    Cursor,
    /// From a value that the site has. Sites: the delete of the row that
    /// REPLACE removes, in INSERT and UPDATE.
    Known(Val),
}

/// Where the lowering of [`IndexKey`] takes the value of an index column
/// that is the rowid alias column of the table.
pub enum RowidAliasValue {
    /// From the rowid register. The column register can hold NULL. Sites:
    /// INSERT, UPDATE.
    InRowid,
    /// From the column register. Sites: the DO UPDATE of an UPSERT, which
    /// sets the column register to NULL only after it built the keys.
    InColumn,
}

/// The row that [`IndexKey`] builds the key of.
pub enum KeyOf<'a> {
    Cursor {
        row: CursorRow<'a>,
        rowid: RowidOf,
    },
    Image {
        row: &'a RowImage,
        table: &'a Arc<BTreeTable>,
        rowid_alias: RowidAliasValue,
    },
}

/// Builds the key that a row has in `index`, in new registers.
///
/// The lowering applies no affinity. See [`ConvertKey`].
pub struct IndexKey<'a> {
    pub index: &'a Index,
    pub of: KeyOf<'a>,
    pub resolver: &'a Resolver<'a>,
}

impl Operation for IndexKey<'_> {
    type Output = Result<Key>;

    fn lower(self, program: &mut ProgramBuilder) -> Result<Key> {
        let columns = self.index.columns.len();
        let start = program.alloc_registers(columns + 1);
        match self.of {
            KeyOf::Cursor { row, rowid } => {
                for (offset, index_column) in self.index.columns.iter().enumerate() {
                    emit_index_column_value_old_image(
                        program,
                        self.resolver,
                        row.tables,
                        row.cursor.cursor,
                        row.table_id,
                        index_column,
                        start + offset,
                    )?;
                }
                program.emit_insn(match rowid {
                    RowidOf::Cursor => Insn::RowId {
                        cursor_id: row.cursor.cursor,
                        dest: start + columns,
                    },
                    RowidOf::Known(rowid) => Insn::Copy {
                        src_reg: rowid.reg,
                        dst_reg: start + columns,
                        extra_amount: 0,
                    },
                });
            }
            KeyOf::Image {
                row,
                table,
                rowid_alias,
            } => {
                let registers_with_rowid = row.registers_with_rowid(table.columns());
                for (offset, index_column) in self.index.columns.iter().enumerate() {
                    if let Some(expr) = index_column.expression() {
                        emit_dml_expr_index_value(
                            program,
                            self.resolver,
                            expr.clone(),
                            table.columns(),
                            &registers_with_rowid,
                            table,
                            start + offset,
                        )?;
                    } else {
                        let position = index_column.pos_in_table;
                        let src_reg = match rowid_alias {
                            RowidAliasValue::InRowid => registers_with_rowid[position],
                            RowidAliasValue::InColumn => row.columns[position],
                        };
                        program.emit_insn(Insn::Copy {
                            src_reg,
                            dst_reg: start + offset,
                            extra_amount: 0,
                        });
                    }
                }
                program.emit_insn(Insn::Copy {
                    src_reg: row.rowid,
                    dst_reg: start + columns,
                    extra_amount: 0,
                });
            }
        }
        Ok(Key { start, columns })
    }
}

/// How the lowering of [`ConvertKey`] finds the affinity of an index
/// column. The two ways give the same text for an index whose columns agree
/// with the table.
pub enum Affinities {
    /// An expression column is one with no position in the table. Each
    /// other column has the affinity of the table column at its position.
    /// Sites: INSERT, UPDATE.
    ByPosition,
    /// An expression column is one that has an expression. Each other
    /// column has the affinity of the table column with its name, or BLOB
    /// when the table has no such column. Sites: the DO UPDATE of an UPSERT.
    ByName,
}

/// Applies the affinities of the table columns to the index columns of
/// `key`, in place. An expression column gets BLOB, which changes nothing.
///
/// The statements do not agree on when this runs. UPDATE runs it before it
/// makes the record of the key, for each index. The DO UPDATE of an UPSERT
/// runs it after it made the record, and only for a unique index, so its
/// record has the values of before. INSERT runs it only on the key that it
/// probes with, and builds the key again, without it, for the record.
pub struct ConvertKey<'a> {
    pub key: Key,
    pub index: &'a Index,
    pub table: &'a BTreeTable,
    pub affinities: Affinities,
}

impl Operation for ConvertKey<'_> {
    type Output = ();

    fn lower(self, program: &mut ProgramBuilder) {
        let affinities: String = self
            .index
            .columns
            .iter()
            .map(|index_column| match self.affinities {
                Affinities::ByPosition => {
                    if index_column.pos_in_table == EXPR_INDEX_SENTINEL {
                        Affinity::Blob.aff_mask()
                    } else {
                        self.table.columns()[index_column.pos_in_table]
                            .affinity()
                            .aff_mask()
                    }
                }
                Affinities::ByName => index_column.expr.as_ref().map_or_else(
                    || {
                        self.table
                            .get_column(&index_column.name)
                            .map(|(_, column)| column.affinity().aff_mask())
                            .unwrap_or('B')
                    },
                    |_| Affinity::Blob.aff_mask(),
                ),
            })
            .collect();
        program.emit_insn(Insn::Affinity {
            start_reg: self.key.start,
            count: NonZeroUsize::new(self.key.columns).expect("an index has a column"),
            affinities,
        });
    }
}

/// Where the record of [`IndexRecord`] goes.
pub enum RecordPlace {
    /// A new register. Sites: INSERT, the DO UPDATE of an UPSERT.
    New,
    /// A register that the statement allocated before. Sites: UPDATE, which
    /// allocates the record registers of all its indexes when it opens the
    /// index cursors.
    Declared(Val),
}

/// Makes the index record of `key`: the index columns and the rowid.
pub struct IndexRecord<'a> {
    pub key: Key,
    pub index: &'a Index,
    pub place: RecordPlace,
}

impl Operation for IndexRecord<'_> {
    type Output = Val;

    fn lower(self, program: &mut ProgramBuilder) -> Val {
        let reg = match self.place {
            RecordPlace::New => program.alloc_register(),
            RecordPlace::Declared(record) => record.reg,
        };
        program.emit_insn(Insn::MakeRecord {
            start_reg: to_u32(self.key.start),
            count: to_u32(self.key.columns + 1),
            dest_reg: to_u32(reg),
            index_name: Some(self.index.name.clone()),
            affinity_str: None,
        });
        Val { reg }
    }
}

/// Writes the entry `record` of `key` into the index of `cursor`. The write
/// counts as a change.
pub struct InsertIndexEntry {
    pub cursor: OpenCursor,
    pub key: Key,
    pub record: Val,
}

impl Operation for InsertIndexEntry {
    type Output = ();

    fn lower(self, program: &mut ProgramBuilder) {
        program.emit_insn(Insn::IdxInsert {
            cursor_id: self.cursor.cursor,
            record_reg: self.record.reg,
            unpacked_start: Some(self.key.start),
            unpacked_count: Some((self.key.columns + 1) as u32),
            flags: IdxInsertFlags::new().nchange(true),
        });
    }
}

/// Deletes the entry with the key `key` from the index of `cursor`. The
/// program fails when the index has no such entry.
pub struct DeleteIndexEntry {
    pub cursor: OpenCursor,
    pub key: Key,
}

impl Operation for DeleteIndexEntry {
    type Output = ();

    fn lower(self, program: &mut ProgramBuilder) {
        program.emit_insn(Insn::IdxDelete {
            start_reg: self.key.start,
            num_regs: self.key.columns + 1,
            cursor_id: self.cursor.cursor,
            raise_error_if_no_matching_entry: true,
        });
    }
}

/// A place of the statement that an operation can jump to.
#[derive(Debug, Clone, Copy)]
pub struct Target {
    pub(super) label: BranchOffset,
}

impl Target {
    /// A seam of the migration: the handle of a label that hand-written code
    /// allocated and places. The statements that write rows own the labels
    /// "this row is done" and "skip this row", and the labels of the UPSERT
    /// handlers.
    ///
    /// Count the uses with `rg 'seam_from_label'`. The count can only go
    /// down.
    pub fn seam_from_label(label: BranchOffset) -> Self {
        Self { label }
    }
}

/// Jumps to a place of the statement. Sites: the arms of a conflict that
/// leave the row: IGNORE, DO NOTHING, and the jump to an UPSERT handler.
pub struct Jump(pub Target);

impl Operation for Jump {
    type Output = ();

    fn lower(self, program: &mut ProgramBuilder) {
        program.emit_insn(Insn::Goto {
            target_pc: self.0.label,
        });
    }
}

/// A conflict that a uniqueness probe found. The code that the site emits
/// from the probe to [`EndConflict`] runs only when another row has the key.
/// It resolves the conflict: it halts, leaves the row, or deletes the other
/// row.
#[must_use = "EndConflict must end the part that resolves the conflict"]
pub struct Conflict {
    no_conflict: BranchOffset,
}

/// Where a probe of a unique index puts the rowid of the row that has the
/// key.
pub enum FoundRowid {
    /// It does not read the rowid. Sites: INSERT when the conflict halts,
    /// skips the row or does nothing.
    NotRead,
    /// In a register that the statement has. Sites: INSERT for DO UPDATE and
    /// REPLACE, with its conflict rowid register; UPDATE in its first pass,
    /// because its REPLACE delete is hand-written code that reads the
    /// register.
    Into(Val),
    /// In a new register. Sites: the second pass of UPDATE after a REPLACE,
    /// and the DO UPDATE of an UPSERT.
    New,
}

/// Looks in a unique index for a row with the key `key`. Starts the part of
/// the program that resolves the conflict.
///
/// The probe changes no index. The lowering reads the rowid of the other row
/// from the index cursor, which the probe left on its entry.
pub struct ProbeUniqueIndex {
    /// The cursor of the index. For a table without a rowid, the cursor of
    /// the table, with the primary key as `key`.
    pub cursor: OpenCursor,
    /// The values of the index columns, with the affinities applied.
    pub key: Vals,
    /// `Some` skips the probe for a row that the partial index does not
    /// hold. Sites: UPDATE, which builds the key of each row. INSERT and
    /// the DO UPDATE of an UPSERT put the key and the probe in one guard
    /// ([`SkipUnlessMember`]) and give `None`.
    pub only_if: Option<Membership>,
    pub found: FoundRowid,
    /// The rowid of the row that the statement changes. A hit on that row is
    /// not a conflict. Needs a `found` that reads the rowid. INSERT has no
    /// such row.
    pub own: Option<Val>,
}

impl Operation for ProbeUniqueIndex {
    type Output = Conflict;

    fn lower(self, program: &mut ProgramBuilder) -> Conflict {
        let no_conflict = program.allocate_label();
        if let Some(flag) = self.only_if.and_then(|member| member.flag) {
            program.emit_insn(Insn::IfNot {
                reg: flag,
                target_pc: no_conflict,
                jump_if_null: true,
            });
        }
        program.emit_insn(Insn::NoConflict {
            cursor_id: self.cursor.cursor,
            target_pc: no_conflict,
            record_reg: self.key.start,
            num_regs: self.key.count,
        });
        let rowid = match self.found {
            FoundRowid::NotRead => None,
            FoundRowid::Into(rowid) => Some(rowid),
            FoundRowid::New => Some(Val {
                reg: program.alloc_register(),
            }),
        };
        if let Some(rowid) = rowid {
            program.emit_insn(Insn::IdxRowId {
                cursor_id: self.cursor.cursor,
                dest: rowid.reg,
            });
        }
        if let Some(own) = self.own {
            let found = rowid.expect("a probe that knows its own row reads the rowid");
            program.emit_insn(Insn::Eq {
                lhs: own.reg,
                rhs: found.reg,
                target_pc: no_conflict,
                flags: CmpInsFlags::default(),
                collation: CollationSeq::for_internal_values(),
            });
        }
        Conflict { no_conflict }
    }
}

/// Looks in the table of `cursor` for a row with the rowid `rowid`. Starts
/// the part of the program that resolves the conflict.
///
/// The probe moves the table cursor. A site that reads the row under the
/// cursor after it must seek again.
pub struct ProbeRowid {
    pub cursor: OpenCursor,
    pub rowid: Val,
    /// The rowid of the row that the statement changes. A new rowid that is
    /// equal to it is not a conflict. INSERT has no such row.
    pub own: Option<Val>,
}

impl Operation for ProbeRowid {
    type Output = Conflict;

    fn lower(self, program: &mut ProgramBuilder) -> Conflict {
        let no_conflict = program.allocate_label();
        if let Some(own) = self.own {
            program.emit_insn(Insn::Eq {
                lhs: self.rowid.reg,
                rhs: own.reg,
                target_pc: no_conflict,
                flags: CmpInsFlags::default(),
                collation: CollationSeq::for_internal_values(),
            });
        }
        program.emit_insn(Insn::NotExists {
            cursor: self.cursor.cursor,
            rowid_reg: self.rowid.reg,
            target_pc: no_conflict,
        });
        Conflict { no_conflict }
    }
}

/// Jumps to the end of the part that resolves `0`. The jump goes to the
/// next instruction, and SQLite has it too. Sites: the REPLACE arms of
/// INSERT, after the delete of the other row.
pub struct ContinueAfterConflict<'a>(pub &'a Conflict);

impl Operation for ContinueAfterConflict<'_> {
    type Output = ();

    fn lower(self, program: &mut ProgramBuilder) {
        program.emit_insn(Insn::Goto {
            target_pc: self.0.no_conflict,
        });
    }
}

/// The end of the part of the program that resolves a conflict. A row with
/// no conflict continues here.
pub struct EndConflict(pub Conflict);

impl Operation for EndConflict {
    type Output = ();

    fn lower(self, program: &mut ProgramBuilder) {
        program.preassign_label_to_next_insn(self.0.no_conflict);
    }
}

/// The instruction that [`SeekRow`] emits. The two do the same work for a
/// rowid that is an integer.
pub enum SeekForm {
    /// `NotExists`. Sites: UPDATE and DELETE, the DO UPDATE of an UPSERT
    /// after its BEFORE triggers, and the row loop of DROP TABLE.
    NotExists,
    /// `SeekRowid`. Sites: the REPLACE deletes of INSERT and UPDATE, and the
    /// DO UPDATE of an UPSERT at its start and before its write.
    SeekRowid,
}

/// Puts the table cursor `cursor` on the row with the rowid `rowid`, and
/// jumps to `if_missing` when the table has no such row.
///
/// A statement runs this first to find the row that it changes, and again
/// each time something moved the cursor or changed the table under it: a
/// uniqueness probe on the rowid, a trigger, a REPLACE delete. The site
/// knows which earlier step did that. The lowering does not track the
/// position of the cursor.
pub struct SeekRow {
    pub cursor: OpenCursor,
    pub rowid: Val,
    pub form: SeekForm,
    pub if_missing: Target,
}

impl Operation for SeekRow {
    type Output = ();

    fn lower(self, program: &mut ProgramBuilder) {
        program.emit_insn(match self.form {
            SeekForm::NotExists => Insn::NotExists {
                cursor: self.cursor.cursor,
                rowid_reg: self.rowid.reg,
                target_pc: self.if_missing.label,
            },
            SeekForm::SeekRowid => Insn::SeekRowid {
                cursor_id: self.cursor.cursor,
                src_reg: self.rowid.reg,
                target_pc: self.if_missing.label,
            },
        });
    }
}

/// What a foreign key check does when it finds a violation, or a row that
/// repairs one. It is an operation too, for a site that knows the result
/// without a lookup.
pub enum FkStep<'a> {
    /// Nothing.
    Nothing,
    /// Counts one more violation. The statement, or the transaction for a
    /// deferred key, fails at its end when the count is not zero.
    Count {
        deferred: bool,
        report: ForeignKeyReport<'a>,
    },
    /// Stops the statement now.
    Halt { report: ForeignKeyReport<'a> },
    /// Counts one violation less, if the count is not zero. The counter
    /// does not know which key added to it, so this must stand only where a
    /// violation of before is repaired.
    Repair { deferred: bool },
}

impl Operation for FkStep<'_> {
    type Output = Result<()>;

    fn lower(self, program: &mut ProgramBuilder) -> Result<()> {
        match self {
            FkStep::Nothing => {}
            FkStep::Count { deferred, report } => {
                let constraint_info = lower_foreign_key_report(program, report)?;
                program.emit_insn(Insn::FkCounter {
                    constraint_info,
                    increment_value: 1,
                    deferred,
                });
            }
            FkStep::Halt { report } => {
                let constraint_info = lower_foreign_key_report(program, report)?;
                program.emit_insn(Insn::Halt {
                    constraint_info,
                    err_code: SQLITE_CONSTRAINT_FOREIGNKEY,
                    description: "FOREIGN KEY constraint failed".to_string(),
                    on_error: None,
                    description_reg: None,
                });
            }
            FkStep::Repair { deferred } => {
                let zero = program.allocate_label();
                program.emit_insn(Insn::FkIfZero {
                    deferred,
                    target_pc: zero,
                });
                program.emit_insn(Insn::FkCounter {
                    constraint_info: None,
                    increment_value: -1,
                    deferred,
                });
                program.preassign_label_to_next_insn(zero);
            }
        }
        Ok(())
    }
}

/// Whether the lowering of a foreign key lookup tests the key for NULL. A
/// key with a NULL names no row, so the lookup is skipped.
pub enum NullKey {
    /// The lowering tests each value of the key and skips the lookup.
    SkipLookup,
    /// The site did the test, or the key cannot be NULL. Sites: the old
    /// child key of UPDATE, which the site loads and tests in one helper,
    /// and the scan of DROP TABLE.
    NotTested,
}

/// How [`ParentLookup`] finds the parent row.
pub enum Via<'a> {
    /// The parent key is the rowid of the parent table. The lookup takes
    /// the first value of the child key and makes it an integer. A value
    /// that is not an integer has no parent row.
    Rowid,
    /// The parent key is the key of a unique index of the parent table.
    Index {
        index: &'a Arc<Index>,
        form: IndexLookupForm,
    },
    /// The parent table does not exist, so no key has a parent row. Sites:
    /// DELETE of a child row.
    NoParentTable,
}

/// The form of the bytecode of a lookup in the parent index. The forms do
/// the same work.
pub enum IndexLookupForm {
    /// The two paths join, and one instruction closes the cursor. With
    /// `then_goto_end`, a jump to the next instruction follows. Sites:
    /// INSERT and the new child key of UPDATE with the jump, the old child
    /// key of UPDATE without it.
    CloseOnce { then_goto_end: bool },
    /// Each path closes the cursor. Sites: DELETE of a child row.
    CloseTwice,
}

/// The test of [`ParentLookup`] for a row that is its own parent. Such a row
/// is not in the table yet when the lookup runs, so the lookup would not
/// find it.
pub struct SameRow<'a> {
    /// The new rowid of the row. A lookup by rowid compares the child key
    /// with it, after the child key is an integer.
    pub rowid: Val,
    /// The values of the parent key columns in the new row. A lookup in an
    /// index compares the child key with them, before it applies an
    /// affinity.
    pub parent_key: Vec<Val>,
    pub collation: SameRowCollation<'a>,
}

/// The collation of the comparison of [`SameRow`] for a lookup in an index.
pub enum SameRowCollation<'a> {
    /// BINARY. Sites: INSERT.
    Binary,
    /// The collations of the parent key columns of this foreign key. Sites:
    /// UPDATE.
    OfParentKey(&'a ResolvedFkRef),
}

/// Looks for the parent row of the child key `key` of a foreign key, and
/// runs `on_missing` when there is none.
///
/// The lowering opens a read cursor on the parent table or its index, and
/// closes it on each path.
pub struct ParentLookup<'a> {
    /// The parent table. Not read for [`Via::NoParentTable`].
    pub parent: Option<&'a Arc<BTreeTable>>,
    pub db: usize,
    /// The values of the child key, in the order of the child columns of
    /// the foreign key.
    pub key: Vec<Val>,
    pub null_key: NullKey,
    pub via: Via<'a>,
    pub same_row: Option<SameRow<'a>>,
    pub on_missing: FkStep<'a>,
}

impl Operation for ParentLookup<'_> {
    type Output = Result<()>;

    fn lower(self, program: &mut ProgramBuilder) -> Result<()> {
        let end = program.allocate_label();
        if matches!(self.null_key, NullKey::SkipLookup) {
            for value in &self.key {
                program.emit_insn(Insn::IsNull {
                    reg: value.reg,
                    target_pc: end,
                });
            }
        }
        match self.via {
            Via::NoParentTable => self.on_missing.lower(program)?,
            Via::Rowid => {
                let parent = self.parent.expect("a lookup by rowid has a parent table");
                let cursor = open_read_table(program, parent, self.db);
                let rowid = program.alloc_register();
                program.emit_insn(Insn::Copy {
                    src_reg: self.key[0].reg,
                    dst_reg: rowid,
                    extra_amount: 0,
                });
                let missing = program.allocate_label();
                program.emit_insn(Insn::MustBeInt {
                    reg: rowid,
                    target_pc: Some(missing),
                });
                if let Some(same_row) = &self.same_row {
                    program.emit_insn(Insn::Eq {
                        lhs: rowid,
                        rhs: same_row.rowid.reg,
                        target_pc: end,
                        flags: CmpInsFlags::default(),
                        collation: CollationSeq::for_internal_values(),
                    });
                }
                program.emit_insn(Insn::NotExists {
                    cursor,
                    rowid_reg: rowid,
                    target_pc: missing,
                });
                program.emit_insn(Insn::Close { cursor_id: cursor });
                program.emit_insn(Insn::Goto { target_pc: end });

                program.preassign_label_to_next_insn(missing);
                program.emit_insn(Insn::Close { cursor_id: cursor });
                self.on_missing.lower(program)?;
            }
            Via::Index { index, form } => {
                let parent = self
                    .parent
                    .expect("a lookup in an index has a parent table");
                if let Some(same_row) = &self.same_row {
                    let mismatch = program.allocate_label();
                    for (position, (child, parent_value)) in
                        self.key.iter().zip(&same_row.parent_key).enumerate()
                    {
                        program.emit_insn(Insn::Ne {
                            lhs: child.reg,
                            rhs: parent_value.reg,
                            target_pc: mismatch,
                            flags: CmpInsFlags::default().jump_if_null(),
                            collation: match same_row.collation {
                                SameRowCollation::Binary => CollationSeq::for_internal_values(),
                                SameRowCollation::OfParentKey(fk) => fk.parent_collations[position],
                            },
                        });
                    }
                    program.emit_insn(Insn::Goto { target_pc: end });
                    program.preassign_label_to_next_insn(mismatch);
                }
                let cursor = open_read_index(program, index, self.db);
                let probe = lower_probe_key(program, &self.key, index, parent);
                let columns = self.key.len();
                match form {
                    IndexLookupForm::CloseOnce { then_goto_end } => {
                        let found = program.allocate_label();
                        let join = program.allocate_label();
                        program.emit_insn(Insn::Found {
                            cursor_id: cursor,
                            target_pc: found,
                            record_reg: probe,
                            num_regs: columns,
                        });
                        self.on_missing.lower(program)?;
                        program.emit_insn(Insn::Goto { target_pc: join });
                        program.preassign_label_to_next_insn(found);
                        program.preassign_label_to_next_insn(join);
                        program.emit_insn(Insn::Close { cursor_id: cursor });
                        if then_goto_end {
                            program.emit_insn(Insn::Goto { target_pc: end });
                        }
                    }
                    IndexLookupForm::CloseTwice => {
                        let found = program.allocate_label();
                        program.emit_insn(Insn::Found {
                            cursor_id: cursor,
                            target_pc: found,
                            record_reg: probe,
                            num_regs: columns,
                        });
                        program.emit_insn(Insn::Close { cursor_id: cursor });
                        self.on_missing.lower(program)?;
                        program.preassign_label_to_next_insn(found);
                        program.emit_insn(Insn::Close { cursor_id: cursor });
                    }
                }
            }
        }
        program.preassign_label_to_next_insn(end);
        Ok(())
    }
}

/// A child row that [`ChildrenWithKey`] leaves out. Only a key that names
/// its own table needs this.
#[derive(Clone, Copy)]
pub enum SkipChild {
    /// The row with this rowid. The row can match the parent key only
    /// because the statement did not write it yet.
    Equal(Val),
    /// Each row whose rowid is less than or equal to this rowid. DROP TABLE
    /// deletes rows in rowid order, so these rows are gone before the parent
    /// row with that rowid is deleted. Only for a scan of the table.
    AtMost(Val),
}

/// Runs `on_match` for each child row of the foreign key `fk` whose child
/// key is equal to the parent key `key`.
///
/// With `index`, the lowering seeks in that index of the child table.
/// Without it, the lowering scans the child table. The lowering opens a
/// read cursor and closes it.
pub struct ChildrenWithKey<'a> {
    pub fk: &'a ResolvedFkRef,
    /// The values of the parent key, in the order of the parent columns of
    /// the foreign key.
    pub key: Vals,
    pub null_key: NullKey,
    pub index: Option<&'a Arc<Index>>,
    pub skip: Option<SkipChild>,
    pub db: usize,
    pub resolver: &'a Resolver<'a>,
    pub on_match: FkStep<'a>,
}

impl Operation for ChildrenWithKey<'_> {
    type Output = Result<()>;

    fn lower(self, program: &mut ProgramBuilder) -> Result<()> {
        let end = program.allocate_label();
        if matches!(self.null_key, NullKey::SkipLookup) {
            for offset in 0..self.key.count {
                program.emit_insn(Insn::IsNull {
                    reg: self.key.start + offset,
                    target_pc: end,
                });
            }
        }
        match self.index {
            Some(index) => {
                let cursor = open_read_index(program, index, self.db);
                let key: Vec<Val> = (0..self.key.count)
                    .map(|offset| Val {
                        reg: self.key.start + offset,
                    })
                    .collect();
                let probe = lower_probe_key(program, &key, index, &self.fk.child_table);
                lower_children_by_index(
                    program,
                    cursor,
                    probe,
                    self.key.count,
                    self.skip,
                    self.on_match,
                )?;
            }
            None => lower_children_by_scan(
                program,
                self.fk,
                self.key,
                self.skip,
                self.db,
                self.resolver,
                self.on_match,
            )?,
        }
        program.preassign_label_to_next_insn(end);
        Ok(())
    }
}

fn lower_on_error(program: &ProgramBuilder, on_error: OnError) -> Option<ResolveType> {
    match on_error {
        OnError::OfMode(mode) => program.constraint_halt_on_error(mode),
        OnError::Given(mode) => mode,
        OnError::Unnamed => None,
    }
}

fn lower_not_null_halt(
    program: &mut ProgramBuilder,
    table: &str,
    column: &str,
    value: Val,
    report: NotNullReport<'_>,
    on_error: Option<ResolveType>,
) -> Result<()> {
    // The test runs for each row. So the decode of the reported row is on
    // the path of a NULL only.
    let value_not_null = program.allocate_label();
    let constraint_info = match report {
        NotNullReport::TextOnly => None,
        NotNullReport::Column => Some(ConstraintInfo::not_null(table, column.to_string())),
        NotNullReport::Row {
            values,
            names,
            decode,
        } => {
            let mut constraint_info = ConstraintInfo {
                kind: crate::ConstraintKind::NotNull,
                constraint_name: None,
                index_name: None,
                table_name: table.to_string(),
                column_names: vec![column.to_string()],
                violation_regs: values.iter().map(|value| value.reg).collect(),
                row_col_names: names,
                parent_table: None,
            };
            if let Some((resolver, decoded_table)) = decode {
                program.emit_insn(Insn::NotNull {
                    reg: value.reg,
                    target_pc: value_not_null,
                });
                emit_constraint_values_decode(
                    program,
                    resolver,
                    decoded_table,
                    &mut constraint_info,
                )?;
            }
            Some(constraint_info)
        }
    };
    program.emit_insn(Insn::HaltIfNull {
        constraint_info: constraint_info.map(Box::new),
        target_reg: value.reg,
        err_code: SQLITE_CONSTRAINT_NOTNULL,
        description: format!("{table}.{column}"),
        on_error,
    });
    program.preassign_label_to_next_insn(value_not_null);
    Ok(())
}

/// Builds the error info for a child row with no parent row, and emits the
/// decode of the key values that it reports.
fn lower_child_key_report(
    program: &mut ProgramBuilder,
    resolver: &Resolver,
    child_table: &BTreeTable,
    fk: &ForeignKey,
    key: Vec<Val>,
) -> Result<ConstraintInfo> {
    let mut info = ConstraintInfo::fk(
        &child_table.name,
        fk.constraint_name.clone(),
        fk.child_columns.to_vec(),
        key.iter().map(|value| value.reg).collect(),
        fk.parent_table.clone(),
    );
    emit_constraint_values_decode(program, resolver, child_table, &mut info)?;
    Ok(info)
}

/// Copies the key `key` to new registers that follow each other and applies
/// the affinities of the columns of `index`, which is an index of `table`.
/// Gives the first register.
fn lower_probe_key(
    program: &mut ProgramBuilder,
    key: &[Val],
    index: &Index,
    table: &BTreeTable,
) -> usize {
    let probe = program.alloc_registers(key.len());
    for (offset, value) in key.iter().enumerate() {
        program.emit_insn(Insn::Copy {
            src_reg: value.reg,
            dst_reg: probe + offset,
            extra_amount: 0,
        });
    }
    if let Some(count) = NonZeroUsize::new(key.len()) {
        program.emit_insn(Insn::Affinity {
            start_reg: probe,
            count,
            affinities: build_index_affinity_string(index, table),
        });
    }
    probe
}

/// Visits the entries of the child index whose first columns are equal to
/// the key in `probe`.
fn lower_children_by_index(
    program: &mut ProgramBuilder,
    cursor: usize,
    probe: usize,
    columns: usize,
    skip: Option<SkipChild>,
    on_match: FkStep<'_>,
) -> Result<()> {
    let done = program.allocate_label();
    program.emit_insn(Insn::SeekGE {
        is_index: true,
        cursor_id: cursor,
        start_reg: probe,
        num_regs: columns,
        target_pc: done,
        eq_only: true,
        null_matching_mask: Default::default(),
    });

    let loop_top = program.allocate_label();
    program.preassign_label_to_next_insn(loop_top);
    program.emit_insn(Insn::IdxGT {
        cursor_id: cursor,
        start_reg: probe,
        num_regs: columns,
        target_pc: done,
    });

    let next_row = program.allocate_label();
    match skip {
        None => {}
        Some(SkipChild::Equal(rowid)) => {
            let child_rowid = program.alloc_register();
            program.emit_insn(Insn::IdxRowId {
                cursor_id: cursor,
                dest: child_rowid,
            });
            program.emit_insn(Insn::Eq {
                lhs: child_rowid,
                rhs: rowid.reg,
                target_pc: next_row,
                flags: CmpInsFlags::default(),
                collation: CollationSeq::for_internal_values(),
            });
        }
        Some(SkipChild::AtMost(_)) => {
            unreachable!("only a scan of the child table skips a range of rowids")
        }
    }

    on_match.lower(program)?;

    program.preassign_label_to_next_insn(next_row);
    program.emit_insn(Insn::Next {
        cursor_id: cursor,
        pc_if_next: loop_top,
        fullscan: false,
        is_index: false,
    });

    program.preassign_label_to_next_insn(done);
    program.emit_insn(Insn::Close { cursor_id: cursor });
    Ok(())
}

/// Scans the child table and visits each row whose child key is equal to
/// the key `key`. A row with a NULL in its child key has no parent and is
/// not visited.
fn lower_children_by_scan(
    program: &mut ProgramBuilder,
    fk: &ResolvedFkRef,
    key: Vals,
    skip: Option<SkipChild>,
    db: usize,
    resolver: &Resolver,
    on_match: FkStep<'_>,
) -> Result<()> {
    let child_table = &fk.child_table;
    let child_positions = fk
        .fk
        .child_columns
        .iter()
        .map(|name| {
            child_table
                .get_column(name)
                .map(|(position, _)| position)
                .ok_or_else(|| LimboError::InternalError(format!("child col {name} missing")))
        })
        .collect::<Result<Vec<_>>>()?;
    let some_fk_cols_are_virtual = child_positions
        .iter()
        .any(|&position| child_table.columns()[position].is_virtual_generated());

    let cursor = open_read_table(program, child_table, db);
    let done = program.allocate_label();
    program.emit_insn(Insn::Rewind {
        cursor_id: cursor,
        pc_if_empty: done,
    });

    let loop_top = program.allocate_label();
    program.preassign_label_to_next_insn(loop_top);
    let next_row = program.allocate_label();

    let dml_ctx = some_fk_cols_are_virtual
        .then(|| {
            let child_rowid = program.alloc_register();
            program.emit_insn(Insn::RowId {
                cursor_id: cursor,
                dest: child_rowid,
            });
            emit_columns_and_dependencies(
                program,
                child_table,
                cursor,
                child_rowid,
                child_positions.iter().copied(),
                resolver,
            )
        })
        .transpose()?;

    // Compare each column of the child key with its part of the parent key.
    for (offset, &position) in child_positions.iter().enumerate() {
        let value = program.alloc_register();
        if let Some(ref ctx) = dml_ctx {
            program.emit_insn(Insn::Copy {
                src_reg: ctx.to_column_reg(position),
                dst_reg: value,
                extra_amount: 0,
            });
        } else {
            emit_stored_column(program, cursor, position, value, resolver)?;
        }
        program.emit_insn(Insn::IsNull {
            reg: value,
            target_pc: next_row,
        });

        let equal = program.allocate_label();
        program.emit_insn(Insn::Eq {
            lhs: value,
            rhs: key.start + offset,
            target_pc: equal,
            flags: CmpInsFlags::default().with_affinity(fk.key_affinities[offset]),
            collation: fk.parent_collations[offset],
        });
        program.emit_insn(Insn::Goto {
            target_pc: next_row,
        });
        program.preassign_label_to_next_insn(equal);
    }

    if let Some(skip) = skip {
        let child_rowid = program.alloc_register();
        let skipped = program.allocate_label();
        program.emit_insn(Insn::RowId {
            cursor_id: cursor,
            dest: child_rowid,
        });
        let flags = CmpInsFlags::default();
        let collation = CollationSeq::for_internal_values();
        match skip {
            SkipChild::Equal(rowid) => program.emit_insn(Insn::Eq {
                lhs: child_rowid,
                rhs: rowid.reg,
                target_pc: skipped,
                flags,
                collation,
            }),
            SkipChild::AtMost(rowid) => program.emit_insn(Insn::Le {
                lhs: child_rowid,
                rhs: rowid.reg,
                target_pc: skipped,
                flags,
                collation,
            }),
        }
        on_match.lower(program)?;
        program.preassign_label_to_next_insn(skipped);
    } else {
        on_match.lower(program)?;
    }

    program.preassign_label_to_next_insn(next_row);
    program.emit_insn(Insn::Next {
        cursor_id: cursor,
        pc_if_next: loop_top,
        fullscan: false,
        is_index: false,
    });

    program.preassign_label_to_next_insn(done);
    program.emit_insn(Insn::Close { cursor_id: cursor });
    Ok(())
}

fn lower_foreign_key_report(
    program: &mut ProgramBuilder,
    report: ForeignKeyReport<'_>,
) -> Result<Option<Box<ConstraintInfo>>> {
    Ok(match report {
        ForeignKeyReport::TextOnly => None,
        ForeignKeyReport::ChildKey {
            resolver,
            child_table,
            fk,
            key,
        } => Some(Box::new(lower_child_key_report(
            program,
            resolver,
            child_table,
            fk,
            key,
        )?)),
    })
}
