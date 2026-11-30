//! A value in a register of its own, for later operations to name.

use super::{row::Value, Operation};
use crate::{turso_assert_eq, vdbe::builder::ProgramBuilder};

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
