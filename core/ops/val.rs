//! A value in a register of its own, for later operations to name.

use super::{row::Value, Operation};
use crate::{turso_assert, turso_assert_eq, vdbe::builder::ProgramBuilder};

/// A value that an earlier operation made, for a later operation to name.
#[derive(Debug, Clone, Copy)]
pub struct Val {
    pub(super) reg: usize,
}

/// Puts the value in a new register and gives its handle. For a value that more
/// than one later operation names: a write stores it, and a change of the
/// in-memory catalog reads it back.
pub struct NewVal(pub Value);

impl Operation for NewVal {
    type Output = Val;

    fn lower(self, program: &mut ProgramBuilder) -> Val {
        turso_assert_eq!(self.0.columns(), 1, "a handle names a value of one column");
        let reg = program.alloc_register();
        self.0.lower(program, reg);
        Val { reg }
    }
}

impl Val {
    /// A seam of the migration: the handle of a register that hand-written
    /// code allocated. An operation can then read the register, or write it
    /// with [`Store`].
    ///
    /// A use of this function is a place where a raw register still crosses
    /// into the operations, for example a root page register that crosses
    /// the `Catalog` trait. Count the uses with `rg 'seam_from_register'`.
    /// The count can only go down.
    pub fn seam_from_register(reg: usize) -> Self {
        Self { reg }
    }
}

/// Writes the value to the register of `into`. The value that was there is
/// lost.
///
/// Only for a handle of [`Val::seam_from_register`]: hand-written code
/// shares the register with a later instruction, so the value cannot get a
/// register of its own. Sites: the first scratch register of DROP TABLE
/// (`core/translate/schema/sqlite_schema_rows.rs`).
pub struct Store {
    pub into: Val,
    pub value: Value,
}

impl Operation for Store {
    type Output = ();

    fn lower(self, program: &mut ProgramBuilder) {
        turso_assert_eq!(
            self.value.columns(),
            1,
            "a handle names a value of one column"
        );
        self.value.lower(program, self.into.reg);
    }
}

/// Puts the value in a new register and gives its handle, as [`NewVal`]
/// does, and marks the instruction as a constant. The program then sets the
/// value once, after all other instructions, also when the operation runs
/// inside a loop.
///
/// The constants of a program are set in the order in which they were made.
pub struct NewConstant(pub Value);

impl Operation for NewConstant {
    type Output = Val;

    fn lower(self, program: &mut ProgramBuilder) -> Val {
        turso_assert!(
            matches!(self.0, Value::Text(_) | Value::Int(_) | Value::Null),
            "a constant is a value that one instruction with no input gives"
        );
        let reg = program.alloc_register();
        self.0.lower(program, reg);
        program.mark_last_insn_constant();
        Val { reg }
    }
}

/// A cursor that is open.
#[derive(Debug, Clone, Copy)]
pub struct OpenCursor {
    pub(super) cursor: usize,
}

impl OpenCursor {
    /// A seam of the migration: the handle of a cursor that hand-written
    /// code allocated and opened.
    ///
    /// A use of this function is a place where a raw cursor number still
    /// crosses into the operations, for example the `sqlite_schema` cursor
    /// of `CmdContext`. Count the uses with `rg 'seam_from_cursor_id'`. The
    /// count can only go down.
    pub fn seam_from_cursor_id(cursor: usize) -> Self {
        Self { cursor }
    }
}

/// Values in registers that follow each other, for example the key of an
/// index or the columns of a row image.
#[derive(Debug, Clone, Copy)]
pub struct Vals {
    pub(super) start: usize,
    pub(super) count: usize,
}

impl Vals {
    /// A seam of the migration: the handle of `count` registers from `start`
    /// that hand-written code allocated. The statements that write rows keep
    /// the row image and the index keys in such registers.
    ///
    /// Count the uses with `rg 'seam_from_registers'`. The count can only go
    /// down.
    pub fn seam_from_registers(start: usize, count: usize) -> Self {
        Self { start, count }
    }
}

/// Gives a new register that has no value yet, and its handle. A later
/// operation writes it, for example a scan that reads a rowid into it with
/// `RowidRead::Into`.
///
/// For a register that more than one operation of a statement writes.
/// Sites: the register that each delete of a view row of one statement
/// reads the rowid into (`CmdContext` in `core/dialect/catalog.rs`).
pub struct DeclareVal;

impl Operation for DeclareVal {
    type Output = Val;

    fn lower(self, program: &mut ProgramBuilder) -> Val {
        Val {
            reg: program.alloc_register(),
        }
    }
}
