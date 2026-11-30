//! Rows of an internal table: `sqlite_schema` and the stored catalog tables.
//!
//! Bytecode that writes such a table through a cursor does not maintain the
//! indexes of the table as an INSERT, UPDATE or DELETE statement does. The
//! operations of this file do: an [`OpenTable`] knows every index of its
//! table, and each write through it changes them all.
//!
//! The operations are:
//! - [`OpenTableForWrite`], which gives the [`OpenTable`] that the others
//!   take;
//! - [`InsertRow`], a new row under a new rowid;
//! - [`DeleteRow`], the delete of the row with a known rowid;
//! - [`ChangeRows`], a scan that deletes or updates the rows that match;
//! - [`ApplyToCatalog`], which makes the change of a write in the in-memory
//!   catalog too. It names its values as [`Val`] handles that the writes
//!   return.
//!
//! The sites that are moved onto these operations emit the same bytecode as
//! before. Where two sites did the same thing in two ways, the operation has
//! an option with a name, and the doc comment of the option says which sites
//! use it. The options have only the variants that a moved site uses. The
//! doc comments name the variants that the other sites will need.

use std::sync::Arc;

pub use super::row::Value;
use super::Operation;
use crate::{
    dialect::CatalogApply,
    namespace::NamespaceId,
    schema::{BTreeTable, Index, Schema},
    turso_assert, turso_assert_eq,
    vdbe::{
        builder::{CursorType, ProgramBuilder},
        insn::{to_u32, CmpInsFlags, IdxInsertFlags, InsertFlags, Insn, RegisterOrLiteral},
    },
    CollationSeq, LimboError, Result, SQLITE_CONSTRAINT_UNIQUE, SQLITE_ERROR,
};

/// A value that an earlier operation made, for a later operation to name.
#[derive(Debug, Clone, Copy)]
pub struct Val {
    reg: usize,
}

/// A table that is open for writing, with all its indexes.
pub struct OpenTable {
    table: Arc<BTreeTable>,
    db: usize,
    cursor: usize,
    indexes: Vec<OpenIndex>,
    /// The position of the column that is the rowid, if the table has one.
    rowid_alias: Option<usize>,
}

struct OpenIndex {
    index: Arc<Index>,
    cursor: usize,
}

impl OpenTable {
    /// Whether the table has an index with the name `name`. A site that
    /// needs an index to be there can fail when it is not.
    pub fn has_index(&self, name: &str) -> bool {
        self.indexes
            .iter()
            .any(|open_index| open_index.index.name == name)
    }

    fn column_count(&self) -> usize {
        self.table.columns().len()
    }
}

/// Opens the table `table` of `namespace` in database `db`, and each of its
/// indexes, for writing. `schema` is the schema of that database.
///
/// Gives `None`, and emits nothing, when the schema has no such table. The
/// site decides what that means: `postgres/frontend/roles.rs` and
/// `auth_members.rs` fail, `descriptions.rs` does nothing.
///
/// Fails when the table has an index that is not on columns only. The
/// lowering cannot build the keys of such an index, and a write that does
/// not maintain it would corrupt it.
pub struct OpenTableForWrite<'a> {
    pub schema: &'a Schema,
    pub db: usize,
    pub namespace: NamespaceId,
    pub table: &'a str,
}

impl Operation for OpenTableForWrite<'_> {
    type Output = Result<Option<OpenTable>>;

    fn lower(self, program: &mut ProgramBuilder) -> Self::Output {
        let Some(table) = self.schema.get_btree_table(self.namespace, self.table) else {
            return Ok(None);
        };
        let indexes: Vec<Arc<Index>> = self
            .schema
            .get_indices(self.namespace, self.table)
            .cloned()
            .collect();
        for index in &indexes {
            refuse_index_without_plain_keys(index)?;
        }

        let cursor = program.alloc_cursor_id(CursorType::BTreeTable(Arc::clone(&table)));
        program.emit_insn(Insn::OpenWrite {
            cursor_id: cursor,
            root_page: RegisterOrLiteral::Literal(table.root_page),
            db: self.db,
        });
        let mut open_indexes = Vec::with_capacity(indexes.len());
        for index in indexes {
            let cursor = program.alloc_cursor_index(None, &index)?;
            program.emit_insn(Insn::OpenWrite {
                cursor_id: cursor,
                root_page: RegisterOrLiteral::Literal(index.root_page),
                db: self.db,
            });
            open_indexes.push(OpenIndex { index, cursor });
        }
        let rowid_alias = table.get_rowid_alias_column().map(|(position, _)| position);
        Ok(Some(OpenTable {
            table,
            db: self.db,
            cursor,
            indexes: open_indexes,
            rowid_alias,
        }))
    }
}

fn refuse_index_without_plain_keys(index: &Index) -> Result<()> {
    let plain = index.index_method.is_none()
        && index.where_clause.is_none()
        && index.has_rowid
        && index.columns.iter().all(|column| column.expr.is_none());
    if plain {
        return Ok(());
    }
    Err(LimboError::Corrupt(format!(
        "the index {} of the internal table {} is not an index on columns only",
        index.name, index.table_name
    )))
}

/// The order of the two parts of an insert.
pub enum InsertOrder {
    /// The row first, then the check and the entry of each index. Sites:
    /// CREATE ROLE (`postgres/frontend/roles.rs`) and GRANT of a role
    /// (`auth_members.rs`).
    ///
    /// SQLite and `postgres/frontend/classes.rs` write the index entries
    /// first. That order gets a variant when one of its sites moves here.
    RowThenIndexEntries,
}

/// Whether a write is in the change counts of the statement.
pub enum ChangeCounts {
    /// `changes()` counts the row. Sites: the inserts of
    /// `postgres/frontend/roles.rs` and `auth_members.rs`.
    Counted,
    /// `changes()` does not count the row. Sites: the update of
    /// `postgres/frontend/descriptions.rs`.
    NotCounted,
}

/// What a write does when a unique index already has an entry with the
/// indexed columns of the row.
pub enum OnDuplicate {
    /// The statement halts with this description and the code of a unique
    /// constraint. Sites: the inserts of `postgres/frontend/roles.rs` and
    /// `auth_members.rs`.
    Halt(String),
    /// No check: the entry is added. For a statement that leaves no
    /// duplicate when it ends, but has one between two of its writes. Sites:
    /// the update of `postgres/frontend/descriptions.rs`.
    Unchecked,
}

/// Inserts a row under a new rowid, and its entry in each index.
///
/// The key of each index entry gets the value of each indexed column again,
/// as a constant. It is not copied from the registers of the row.
///
/// `last_insert_rowid()` does not see the row.
pub struct InsertRow<'t> {
    pub table: &'t OpenTable,
    /// One value for each column, in table order. The column that is the
    /// rowid has no value here: it gets the new rowid.
    pub values: Vec<Value>,
    pub order: InsertOrder,
    pub on_duplicate: OnDuplicate,
    pub change_counts: ChangeCounts,
}

/// The row that an [`InsertRow`] wrote.
#[derive(Debug, Clone, Copy)]
pub struct InsertedRow {
    rowid: Val,
    first_column_reg: usize,
    column_count: usize,
    rowid_alias: Option<usize>,
}

impl InsertedRow {
    /// The new rowid.
    pub fn rowid(&self) -> Val {
        self.rowid
    }

    /// The value that the column at position `column` of the table got. For
    /// the column that is the rowid, use [`Self::rowid`].
    pub fn column(&self, column: usize) -> Val {
        turso_assert!(column < self.column_count, "the table has the column");
        turso_assert!(
            self.rowid_alias != Some(column),
            "the column that is the rowid has no value of its own"
        );
        Val {
            reg: self.first_column_reg + column,
        }
    }
}

impl Operation for InsertRow<'_> {
    type Output = InsertedRow;

    fn lower(self, program: &mut ProgramBuilder) -> InsertedRow {
        let table = self.table;
        let column_count = table.column_count();
        let rowid_reg = program.alloc_register();
        program.emit_insn(Insn::NewRowid {
            cursor: table.cursor,
            rowid_reg,
            prev_largest_reg: 0,
        });

        // The value of each column, at its position in the table. The
        // index keys need the values a second time.
        let mut values = self.values.into_iter();
        let columns: Vec<Option<Value>> = (0..column_count)
            .map(|column| {
                if table.rowid_alias == Some(column) {
                    return None;
                }
                let value = values.next();
                turso_assert!(value.is_some(), "an insert has a value for each column");
                value
            })
            .collect();
        turso_assert!(
            values.next().is_none(),
            "an insert has no more values than columns"
        );

        let first_column_reg = program.alloc_registers(column_count);
        for (column, value) in columns.iter().enumerate() {
            let dest = first_column_reg + column;
            match value {
                Some(value) => lower_value(program, value.clone(), dest),
                // The record stores NULL for the column that is the rowid.
                None => program.emit_insn(Insn::Null {
                    dest,
                    dest_end: None,
                }),
            }
        }

        match self.order {
            InsertOrder::RowThenIndexEntries => {
                let mut flags = InsertFlags::new().skip_last_rowid();
                if matches!(self.change_counts, ChangeCounts::NotCounted) {
                    flags = flags.skip_all_change_counts();
                }
                lower_write_row(program, table, first_column_reg, rowid_reg, flags);
                for open_index in &table.indexes {
                    let key_reg = program.alloc_registers(open_index.key_len());
                    for (offset, index_column) in open_index.index.columns.iter().enumerate() {
                        let value = columns[index_column.pos_in_table].clone();
                        turso_assert!(
                            value.is_some(),
                            "an index of an internal table is not on the rowid"
                        );
                        if let Some(value) = value {
                            lower_value(program, value, key_reg + offset);
                        }
                    }
                    program.emit_insn(Insn::Copy {
                        src_reg: rowid_reg,
                        dst_reg: key_reg + open_index.index.columns.len(),
                        extra_amount: 0,
                    });
                    lower_index_insert(program, open_index, key_reg, &self.on_duplicate);
                }
            }
        }

        InsertedRow {
            rowid: Val { reg: rowid_reg },
            first_column_reg,
            column_count,
            rowid_alias: table.rowid_alias,
        }
    }
}

/// What a delete does when the table has no row with the rowid.
pub enum IfMissing {
    /// The statement halts with this description. Sites: DROP ROLE
    /// (`postgres/frontend/roles.rs`), and REVOKE of a role and DROP ROLE
    /// (`auth_members.rs`). The in-memory catalog was loaded from the table,
    /// so the row must be there.
    ///
    /// `postgres/frontend/classes.rs` does nothing when the row is missing.
    /// That gets a variant when it moves here.
    Halt(String),
}

/// Where the lowering takes the values of the indexed columns of a stored
/// row, to delete or to change its index entries.
pub enum IndexKeys {
    /// The site gives them: the position of each indexed column in the
    /// table, and the value that the row has there. The lowering does not
    /// read the row. Sites: [`DeleteRow`] in `postgres/frontend/roles.rs`
    /// and `auth_members.rs`.
    Known(Vec<(usize, Value)>),
    /// The lowering reads them from the row, once, into the registers of
    /// the key. The filter of the scan compares them there, and an update
    /// changes them there. Sites: [`ChangeRows`] in
    /// `postgres/frontend/descriptions.rs`.
    FromRow,
}

/// Deletes the row with the rowid `rowid`, and its entry in each index.
/// Gives the rowid.
///
/// `changes()` does not count the row.
pub struct DeleteRow<'t> {
    pub table: &'t OpenTable,
    pub rowid: Value,
    pub if_missing: IfMissing,
    /// Only [`IndexKeys::Known`] has a lowering here.
    pub index_keys: IndexKeys,
}

impl Operation for DeleteRow<'_> {
    type Output = Val;

    fn lower(self, program: &mut ProgramBuilder) -> Val {
        let table = self.table;
        let IndexKeys::Known(known) = self.index_keys else {
            panic!("no site deletes a row by rowid and reads its index keys from the row");
        };
        let rowid_reg = program.alloc_register();
        lower_value(program, self.rowid, rowid_reg);

        let found = program.allocate_label();
        let missing = program.allocate_label();
        program.emit_insn(Insn::NotExists {
            cursor: table.cursor,
            rowid_reg,
            target_pc: missing,
        });
        program.emit_insn(Insn::Goto { target_pc: found });
        program.preassign_label_to_next_insn(missing);
        match self.if_missing {
            IfMissing::Halt(description) => program.emit_insn(Insn::Halt {
                constraint_info: None,
                err_code: SQLITE_ERROR,
                description,
                on_error: None,
                description_reg: None,
            }),
        }
        program.preassign_label_to_next_insn(found);

        for open_index in &table.indexes {
            let key_reg = program.alloc_registers(open_index.key_len());
            for (offset, index_column) in open_index.index.columns.iter().enumerate() {
                let value = known
                    .iter()
                    .find(|(column, _)| *column == index_column.pos_in_table)
                    .map(|(_, value)| value.clone());
                turso_assert!(
                    value.is_some(),
                    "the site gives the value of each indexed column"
                );
                if let Some(value) = value {
                    lower_value(program, value, key_reg + offset);
                }
            }
            program.emit_insn(Insn::Copy {
                src_reg: rowid_reg,
                dst_reg: key_reg + open_index.index.columns.len(),
                extra_amount: 0,
            });
            lower_index_delete(program, open_index, key_reg);
        }
        lower_delete_row(program, table);
        Val { reg: rowid_reg }
    }
}

/// Visits each row of the table in rowid order, and deletes or updates the
/// rows that match.
///
/// The lowering keeps the row as the key of the index of the table, so the
/// table must have exactly one index. Each column that `filter` or `each`
/// names must be a column of that index. A constant of `filter` is set once,
/// before the loop. A constant of `each` is set again for each row.
pub struct ChangeRows<'t> {
    pub table: &'t OpenTable,
    /// The position of a column and the value that it must be equal to. A
    /// row matches when all hold. NULL is equal to nothing. The comparison
    /// is the one for internal values.
    pub filter: Vec<(usize, Value)>,
    /// Only [`IndexKeys::FromRow`] has a lowering here.
    pub index_keys: IndexKeys,
    pub each: Each,
}

/// What a [`ChangeRows`] does with a row that passes its filter.
pub enum Each {
    /// The same for every row.
    All(Action),
    /// Compares the column at position `column` with `with`. A row with a
    /// smaller value, or with NULL, stays as it is.
    Compare {
        column: usize,
        with: Value,
        equal: Action,
        greater: Action,
    },
}

pub enum Action {
    /// Deletes the row and its entry in the index. `changes()` does not
    /// count the row.
    Delete,
    Update(Update),
}

/// New values for columns of a row. The other columns and the rowid keep
/// their values. The index loses the old key of the row and gets the new
/// one.
pub struct Update {
    pub set: Vec<Set>,
    pub on_duplicate: OnDuplicate,
    pub overwrite: Overwrite,
    pub change_counts: ChangeCounts,
}

pub enum Set {
    /// The column at position `column` gets its value plus `amount`.
    Add { column: usize, amount: i64 },
}

/// How an update stores the new row over the old one.
pub enum Overwrite {
    /// An `Insert` under the same rowid, with no `Delete` before it, also
    /// in MVCC mode. Sites: `postgres/frontend/descriptions.rs`.
    ///
    /// `postgres/frontend/classes.rs` emits a `Delete` first in MVCC mode
    /// and asks for a seek. That gets a variant when it moves here.
    InsertOnly,
}

impl Operation for ChangeRows<'_> {
    type Output = ();

    fn lower(self, program: &mut ProgramBuilder) {
        let table = self.table;
        turso_assert!(
            matches!(self.index_keys, IndexKeys::FromRow),
            "no site scans a table with index keys that it knows"
        );
        turso_assert_eq!(
            table.indexes.len(),
            1,
            "a scan keeps the row as the key of the one index of the table"
        );
        let open_index = &table.indexes[0];
        let indexed_columns = open_index.index.columns.len();

        let (filter_columns, filter_values): (Vec<usize>, Vec<Value>) =
            self.filter.into_iter().unzip();
        let filter_regs: Vec<usize> = filter_values
            .into_iter()
            .map(|value| {
                let reg = program.alloc_register();
                lower_value(program, value, reg);
                reg
            })
            .collect();

        let loop_end = program.allocate_label();
        program.emit_insn(Insn::Rewind {
            cursor_id: table.cursor,
            pc_if_empty: loop_end,
        });
        let loop_start = program.allocate_label();
        program.preassign_label_to_next_insn(loop_start);
        let next = program.allocate_label();

        let row = KeyImage {
            table,
            open_index,
            key_reg: program.alloc_registers(open_index.key_len()),
        };
        let mut is_read = vec![false; indexed_columns];
        for (column, expected_reg) in filter_columns.into_iter().zip(filter_regs) {
            let offset = row.offset_of(column);
            program.emit_column_or_rowid(table.cursor, column, row.key_reg + offset);
            is_read[offset] = true;
            program.emit_insn(Insn::Ne {
                lhs: row.key_reg + offset,
                rhs: expected_reg,
                target_pc: next,
                flags: CmpInsFlags::default().jump_if_null(),
                collation: CollationSeq::for_internal_values(),
            });
        }
        for (offset, index_column) in open_index.index.columns.iter().enumerate() {
            if !is_read[offset] {
                program.emit_column_or_rowid(
                    table.cursor,
                    index_column.pos_in_table,
                    row.key_reg + offset,
                );
            }
        }
        program.emit_insn(Insn::RowId {
            cursor_id: table.cursor,
            dest: row.rowid_reg(),
        });

        match self.each {
            Each::All(action) => row.lower_action(program, action),
            Each::Compare {
                column,
                with,
                equal,
                greater,
            } => {
                let column_reg = row.key_reg + row.offset_of(column);
                let with_reg = program.alloc_register();
                lower_value(program, with, with_reg);
                program.emit_insn(Insn::Lt {
                    lhs: column_reg,
                    rhs: with_reg,
                    target_pc: next,
                    flags: CmpInsFlags::default().jump_if_null(),
                    collation: CollationSeq::for_internal_values(),
                });
                let is_greater = program.allocate_label();
                program.emit_insn(Insn::Gt {
                    lhs: column_reg,
                    rhs: with_reg,
                    target_pc: is_greater,
                    flags: CmpInsFlags::default(),
                    collation: CollationSeq::for_internal_values(),
                });
                row.lower_action(program, equal);
                program.emit_insn(Insn::Goto { target_pc: next });
                program.preassign_label_to_next_insn(is_greater);
                row.lower_action(program, greater);
            }
        }

        program.preassign_label_to_next_insn(next);
        program.emit_insn(Insn::Next {
            cursor_id: table.cursor,
            pc_if_next: loop_start,
            fullscan: false,
            is_index: false,
        });
        program.preassign_label_to_next_insn(loop_end);
    }
}

/// The row that a scan is on, as the key of the index: the registers from
/// `key_reg` hold the indexed columns and then the rowid.
struct KeyImage<'t> {
    table: &'t OpenTable,
    open_index: &'t OpenIndex,
    key_reg: usize,
}

impl KeyImage<'_> {
    fn rowid_reg(&self) -> usize {
        self.key_reg + self.open_index.index.columns.len()
    }

    /// The place in the key of the table column at position `column`.
    fn offset_of(&self, column: usize) -> usize {
        let offset = self
            .open_index
            .index
            .columns
            .iter()
            .position(|index_column| index_column.pos_in_table == column);
        offset.expect("a scan names only columns of the index of the table")
    }

    fn lower_action(&self, program: &mut ProgramBuilder, action: Action) {
        match action {
            Action::Delete => {
                lower_index_delete(program, self.open_index, self.key_reg);
                lower_delete_row(program, self.table);
            }
            Action::Update(update) => self.lower_update(program, update),
        }
    }

    fn lower_update(&self, program: &mut ProgramBuilder, update: Update) {
        let table = self.table;
        turso_assert!(
            table.rowid_alias.is_none(),
            "no site updates a table that has a rowid column"
        );
        lower_index_delete(program, self.open_index, self.key_reg);
        // The key registers get the new values in place: nothing reads the
        // old values after this.
        for set in update.set {
            match set {
                Set::Add { column, amount } => program.emit_insn(Insn::AddImm {
                    register: self.key_reg + self.offset_of(column),
                    value: amount,
                }),
            }
        }
        lower_index_insert(program, self.open_index, self.key_reg, &update.on_duplicate);

        let column_count = table.column_count();
        let first_column_reg = program.alloc_registers(column_count);
        let offsets: Vec<Option<usize>> = (0..column_count)
            .map(|column| {
                self.open_index
                    .index
                    .columns
                    .iter()
                    .position(|index_column| index_column.pos_in_table == column)
            })
            .collect();
        // The columns that the key has come first, then the columns that
        // only the stored row has.
        for (column, offset) in offsets.iter().enumerate() {
            if let Some(offset) = offset {
                program.emit_insn(Insn::Copy {
                    src_reg: self.key_reg + offset,
                    dst_reg: first_column_reg + column,
                    extra_amount: 0,
                });
            }
        }
        for (column, offset) in offsets.iter().enumerate() {
            if offset.is_none() {
                program.emit_column_or_rowid(table.cursor, column, first_column_reg + column);
            }
        }
        match update.overwrite {
            Overwrite::InsertOnly => {
                let mut flags = InsertFlags::new().skip_last_rowid();
                if matches!(update.change_counts, ChangeCounts::NotCounted) {
                    flags = flags.skip_all_change_counts();
                }
                lower_write_row(program, table, first_column_reg, self.rowid_reg(), flags);
            }
        }
    }
}

/// Makes the change `change` in the in-memory catalog of database `db`,
/// with `values`. It follows the write of the stored rows that it repeats.
pub struct ApplyToCatalog {
    pub db: usize,
    pub change: Arc<dyn CatalogApply>,
    pub values: Vec<Val>,
}

impl ApplyToCatalog {
    /// A change for the database of `table`.
    pub fn of(
        table: &OpenTable,
        change: impl CatalogApply + 'static,
        values: impl IntoIterator<Item = Val>,
    ) -> Self {
        Self {
            db: table.db,
            change: Arc::new(change),
            values: values.into_iter().collect(),
        }
    }
}

impl Operation for ApplyToCatalog {
    type Output = ();

    fn lower(self, program: &mut ProgramBuilder) {
        program.emit_insn(Insn::CatalogApply {
            db: self.db,
            apply: self.change,
            value_regs: self.values.into_iter().map(|value| value.reg).collect(),
        });
    }
}

impl OpenIndex {
    /// The number of registers of a key: the columns of the index and the
    /// rowid.
    fn key_len(&self) -> usize {
        self.index.columns.len() + 1
    }
}

fn lower_value(program: &mut ProgramBuilder, value: Value, dest: usize) {
    turso_assert_eq!(value.columns(), 1, "a column takes a value of one column");
    value.lower(program, dest);
}

/// Stores the columns in the registers from `first_column_reg` as the row
/// with the rowid in `rowid_reg`.
fn lower_write_row(
    program: &mut ProgramBuilder,
    table: &OpenTable,
    first_column_reg: usize,
    rowid_reg: usize,
    flag: InsertFlags,
) {
    let record_reg = program.alloc_register();
    program.emit_insn(Insn::MakeRecord {
        start_reg: to_u32(first_column_reg),
        count: to_u32(table.column_count()),
        dest_reg: to_u32(record_reg),
        index_name: None,
        affinity_str: None,
    });
    program.emit_insn(Insn::Insert {
        cursor: table.cursor,
        key_reg: rowid_reg,
        record_reg,
        flag,
        table_name: table.table.name.clone(),
    });
}

fn lower_delete_row(program: &mut ProgramBuilder, table: &OpenTable) {
    program.emit_insn(Insn::Delete {
        cursor_id: table.cursor,
        table_name: table.table.name.clone(),
        // Marked as part of an update so that changes() does not count it.
        is_part_of_update: true,
    });
}

/// Adds the key in the registers from `key_reg` to the index.
fn lower_index_insert(
    program: &mut ProgramBuilder,
    open_index: &OpenIndex,
    key_reg: usize,
    on_duplicate: &OnDuplicate,
) {
    match on_duplicate {
        OnDuplicate::Halt(description) if open_index.index.unique => {
            let no_conflict = program.allocate_label();
            program.emit_insn(Insn::NoConflict {
                cursor_id: open_index.cursor,
                target_pc: no_conflict,
                record_reg: key_reg,
                num_regs: open_index.index.columns.len(),
            });
            program.emit_insn(Insn::Halt {
                constraint_info: None,
                err_code: SQLITE_CONSTRAINT_UNIQUE,
                description: description.clone(),
                on_error: None,
                description_reg: None,
            });
            program.preassign_label_to_next_insn(no_conflict);
        }
        OnDuplicate::Halt(_) | OnDuplicate::Unchecked => {}
    }
    let record_reg = program.alloc_register();
    program.emit_insn(Insn::MakeRecord {
        start_reg: to_u32(key_reg),
        count: to_u32(open_index.key_len()),
        dest_reg: to_u32(record_reg),
        index_name: Some(open_index.index.name.clone()),
        affinity_str: None,
    });
    program.emit_insn(Insn::IdxInsert {
        cursor_id: open_index.cursor,
        record_reg,
        unpacked_start: Some(key_reg),
        unpacked_count: Some(to_u32(open_index.key_len())),
        flags: IdxInsertFlags::new(),
    });
}

/// Deletes the key in the registers from `key_reg` from the index. The key
/// is of a stored row, so the index must have it.
fn lower_index_delete(program: &mut ProgramBuilder, open_index: &OpenIndex, key_reg: usize) {
    program.emit_insn(Insn::IdxDelete {
        start_reg: key_reg,
        num_regs: open_index.key_len(),
        cursor_id: open_index.cursor,
        raise_error_if_no_matching_entry: true,
    });
}
