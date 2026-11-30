//! The value of an expression, and a test that a value must pass.
//!
//! `ast::Expr` stays the expression tree and `core/translate/expr/` stays
//! its lowering. [`Eval`] is the entry to it for code that works with
//! handles. The paths in the comments are relative to `core/translate/`.

use super::{val::Val, Operation};
use crate::{
    ast,
    security::permission::PermissionDenied,
    translate::{
        emitter::Resolver,
        expr::{translate_expr, translate_expr_no_constant_opt, NoConstantOptReason},
        plan::TableReferences,
    },
    vdbe::{builder::ProgramBuilder, insn::Insn},
    Result,
};

/// Whether the program may compute a constant expression once, after all
/// other instructions.
pub enum Hoist {
    /// Yes. Sites: the path of VACUUM INTO (`vacuum.rs`).
    Allowed,
    /// No, for this reason. Sites: the conditions of row-level security
    /// (`row_security.rs`), whose columns are in registers that each row
    /// writes again.
    InPlace(NoConstantOptReason),
}

/// Computes `expr` into a new register and gives its handle.
///
/// `tables` are the tables that the columns of the expression name. The
/// expression must be bound.
pub struct Eval<'a, 'r, 's> {
    pub expr: &'a ast::Expr,
    pub tables: Option<&'a TableReferences>,
    pub resolver: &'r Resolver<'s>,
    pub hoist: Hoist,
}

impl Operation for Eval<'_, '_, '_> {
    type Output = Result<Val>;

    fn lower(self, program: &mut ProgramBuilder) -> Result<Val> {
        let reg = program.alloc_register();
        match self.hoist {
            Hoist::Allowed => translate_expr(program, self.tables, self.expr, reg, self.resolver)?,
            Hoist::InPlace(reason) => translate_expr_no_constant_opt(
                program,
                self.tables,
                self.expr,
                reg,
                self.resolver,
                reason,
            )?,
        };
        Ok(Val { reg })
    }
}

/// What a statement does when a value does not pass its test.
pub enum Failure {
    /// The statement fails with this denial of row-level security. Sites:
    /// the checks of a row that a statement writes (`row_security.rs`).
    RowSecurity(Box<PermissionDenied>),
}

/// The statement fails with `or` unless `value` is true. A value that is
/// NULL is not true.
pub struct RequireTrue {
    pub value: Val,
    pub or: Failure,
}

impl Operation for RequireTrue {
    type Output = ();

    fn lower(self, program: &mut ProgramBuilder) {
        let passed = program.allocate_label();
        program.emit_insn(Insn::If {
            reg: self.value.reg,
            target_pc: passed,
            jump_if_null: false,
        });
        match self.or {
            Failure::RowSecurity(denial) => {
                program.emit_insn(Insn::RowSecurityViolation { denial });
            }
        }
        program.preassign_label_to_next_insn(passed);
    }
}
