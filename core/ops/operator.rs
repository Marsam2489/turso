//! The operators of an expression on values that are already computed.
//!
//! The paths in the comments are relative to `core/translate/`.

use super::{val::Val, Operation};
use crate::{
    ast,
    vdbe::{builder::ProgramBuilder, insn::Insn},
};

/// An operator on two values that is one instruction.
#[derive(Clone, Copy)]
pub enum TwoValueOperator {
    Add,
    Subtract,
    Multiply,
    Divide,
    Remainder,
    And,
    Or,
    BitAnd,
    BitOr,
    ShiftRight,
    ShiftLeft,
}

impl TwoValueOperator {
    /// The operator of the instruction set for `op`. None for an operator
    /// that is not one instruction of two values for each type of operand,
    /// for example a comparison or `||`.
    pub fn of(op: &ast::Operator) -> Option<Self> {
        Some(match op {
            ast::Operator::Add => Self::Add,
            ast::Operator::Subtract => Self::Subtract,
            ast::Operator::Multiply => Self::Multiply,
            ast::Operator::Divide => Self::Divide,
            ast::Operator::Modulus => Self::Remainder,
            ast::Operator::And => Self::And,
            ast::Operator::Or => Self::Or,
            ast::Operator::BitwiseAnd => Self::BitAnd,
            ast::Operator::BitwiseOr => Self::BitOr,
            ast::Operator::RightShift => Self::ShiftRight,
            ast::Operator::LeftShift => Self::ShiftLeft,
            _ => return None,
        })
    }
}

/// Puts `lhs operator rhs` in `into`. Sites: the value of a binary
/// expression and a binary expression as a condition (`expr/binary.rs`).
pub struct ApplyOperator {
    pub operator: TwoValueOperator,
    pub lhs: Val,
    pub rhs: Val,
    pub into: Val,
}

impl Operation for ApplyOperator {
    type Output = ();

    fn lower(self, program: &mut ProgramBuilder) {
        let (lhs, rhs, dest) = (self.lhs.reg, self.rhs.reg, self.into.reg);
        program.emit_insn(match self.operator {
            TwoValueOperator::Add => Insn::Add { lhs, rhs, dest },
            TwoValueOperator::Subtract => Insn::Subtract { lhs, rhs, dest },
            TwoValueOperator::Multiply => Insn::Multiply { lhs, rhs, dest },
            TwoValueOperator::Divide => Insn::Divide { lhs, rhs, dest },
            TwoValueOperator::Remainder => Insn::Remainder { lhs, rhs, dest },
            TwoValueOperator::And => Insn::And { lhs, rhs, dest },
            TwoValueOperator::Or => Insn::Or { lhs, rhs, dest },
            TwoValueOperator::BitAnd => Insn::BitAnd { lhs, rhs, dest },
            TwoValueOperator::BitOr => Insn::BitOr { lhs, rhs, dest },
            TwoValueOperator::ShiftRight => Insn::ShiftRight { lhs, rhs, dest },
            TwoValueOperator::ShiftLeft => Insn::ShiftLeft { lhs, rhs, dest },
        });
    }
}
