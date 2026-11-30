//! The steps that only an INSERT takes for the row that it adds: the rowid
//! of the new row, and the default that replaces a NULL in a NOT NULL
//! column.
//!
//! The paths in the comments are relative to `core/translate/`.

use super::{
    target::Target,
    val::{OpenCursor, Val},
    Operation,
};
use crate::{
    ast,
    error::SQLITE_FULL,
    schema::Column,
    translate::{
        collate::CollationSeq,
        emitter::Resolver,
        expr::{
            emit_user_facing_column_value, translate_expr_no_constant_opt, NoConstantOptReason,
        },
    },
    vdbe::{affinity::Affinity, builder::ProgramBuilder, insn::Insn},
    Result,
};
use std::num::NonZeroUsize;

/// Checks the rowid that the statement gives for the new row. When `rowid`
/// is NULL, jumps to `when_null`, where the statement makes a new rowid.
/// Else makes `rowid` an integer, or fails when it cannot, and jumps to
/// `then`.
///
/// Sites: an INSERT that gives the rowid, or the value of an INTEGER
/// PRIMARY KEY (`insert.rs`).
pub struct CheckGivenRowid {
    pub rowid: Val,
    pub when_null: Target,
    pub then: Target,
}

impl Operation for CheckGivenRowid {
    type Output = ();

    fn lower(self, program: &mut ProgramBuilder) {
        let given = program.allocate_label();
        program.emit_insn(Insn::NotNull {
            reg: self.rowid.reg,
            target_pc: given,
        });
        program.emit_insn(Insn::Goto {
            target_pc: self.when_null.label,
        });
        program.preassign_label_to_next_insn(given);
        program.emit_insn(Insn::MustBeInt {
            reg: self.rowid.reg,
            target_pc: None,
        });
        program.emit_insn(Insn::Goto {
            target_pc: self.then.label,
        });
    }
}

/// Puts in `rowid` a rowid that the table of `cursor` does not have.
///
/// Sites: an INSERT into a table without AUTOINCREMENT that does not give
/// the rowid (`insert.rs`).
pub struct GenerateRowid {
    pub cursor: OpenCursor,
    pub rowid: Val,
}

impl Operation for GenerateRowid {
    type Output = ();

    fn lower(self, program: &mut ProgramBuilder) {
        program.emit_insn(Insn::NewRowid {
            cursor: self.cursor.cursor,
            rowid_reg: self.rowid.reg,
            prev_largest_reg: 0,
        });
    }
}

/// Puts in `rowid` the rowid of AUTOINCREMENT: one more than the largest of
/// `sequence`, `largest` and each rowid of the table of `cursor`. Then
/// `largest` gets the new rowid. The statement fails with "database or
/// disk is full" when the largest is the largest integer.
///
/// `sequence` holds the value of the `sqlite_sequence` row of the table,
/// and `largest` the largest rowid that the statement used.
///
/// Sites: an INSERT into an AUTOINCREMENT table that does not give the
/// rowid, on a database without MVCC (`insert.rs`).
pub struct GenerateAutoincrementRowid {
    pub cursor: OpenCursor,
    pub rowid: Val,
    pub sequence: Val,
    pub largest: Val,
}

impl Operation for GenerateAutoincrementRowid {
    type Output = ();

    fn lower(self, program: &mut ProgramBuilder) {
        let rowid = self.rowid.reg;
        let largest_in_table = program.alloc_register();
        // NewRowid writes the largest rowid of the table to its third
        // register. The rowid that it gives is not used.
        let unused = program.alloc_register();
        program.emit_insn(Insn::NewRowid {
            cursor: self.cursor.cursor,
            rowid_reg: unused,
            prev_largest_reg: largest_in_table,
        });
        program.emit_insn(Insn::Copy {
            src_reg: self.sequence.reg,
            dst_reg: rowid,
            extra_amount: 0,
        });
        program.emit_insn(Insn::MemMax {
            dest_reg: rowid,
            src_reg: self.largest.reg,
        });
        program.emit_insn(Insn::MemMax {
            dest_reg: rowid,
            src_reg: largest_in_table,
        });

        let no_overflow = program.allocate_label();
        let max_i64 = program.alloc_register();
        program.emit_insn(Insn::Integer {
            dest: max_i64,
            value: i64::MAX,
        });
        program.emit_insn(Insn::Ne {
            lhs: rowid,
            rhs: max_i64,
            target_pc: no_overflow,
            flags: Default::default(),
            collation: CollationSeq::for_internal_values(),
        });
        program.emit_insn(Insn::Halt {
            constraint_info: None,
            err_code: SQLITE_FULL,
            description: "database or disk is full".to_string(),
            on_error: None,
            description_reg: None,
        });
        program.preassign_label_to_next_insn(no_overflow);

        program.emit_insn(Insn::AddImm {
            register: rowid,
            value: 1,
        });
        program.emit_insn(Insn::Copy {
            src_reg: rowid,
            dst_reg: self.largest.reg,
            extra_amount: 0,
        });
    }
}

/// Puts the value that the user sees for the stored value `stored` of
/// `column` in a new register, and gives its handle: the DECODE of a custom
/// type, or a copy.
///
/// Sites: the NOT NULL check of a column with a DECODE, which tests the
/// decoded value (`insert.rs`).
pub struct UserFacingValue<'a, 'r, 's> {
    pub stored: Val,
    pub column: &'a Column,
    pub is_strict: bool,
    pub resolver: &'r Resolver<'s>,
}

impl Operation for UserFacingValue<'_, '_, '_> {
    type Output = Result<Val>;

    fn lower(self, program: &mut ProgramBuilder) -> Result<Val> {
        let reg = program.alloc_register();
        emit_user_facing_column_value(
            program,
            self.stored.reg,
            reg,
            self.column,
            self.is_strict,
            self.resolver,
        )?;
        Ok(Val { reg })
    }
}

/// Replaces a NULL in `value` with `default`, the DEFAULT of its column, as
/// the REPLACE algorithm of a NOT NULL constraint does. A value that is not
/// NULL stays.
///
/// The conversion of the row to the column types ran before on the NULL.
/// So with `affinity`, the default gets the affinity of the column here.
///
/// Sites: the NOT NULL checks of INSERT (`insert.rs`).
pub struct ReplaceNullWithDefault<'a, 'r, 's> {
    pub value: Val,
    pub default: &'a ast::Expr,
    pub affinity: Option<Affinity>,
    pub resolver: &'r Resolver<'s>,
}

impl Operation for ReplaceNullWithDefault<'_, '_, '_> {
    type Output = Result<()>;

    fn lower(self, program: &mut ProgramBuilder) -> Result<()> {
        let skip = program.allocate_label();
        program.emit_insn(Insn::NotNull {
            reg: self.value.reg,
            target_pc: skip,
        });
        translate_expr_no_constant_opt(
            program,
            None,
            self.default,
            self.value.reg,
            self.resolver,
            NoConstantOptReason::RegisterReuse,
        )?;
        if let Some(affinity) = self.affinity {
            program.emit_insn(Insn::Affinity {
                start_reg: self.value.reg,
                count: NonZeroUsize::MIN,
                affinities: affinity.aff_mask().to_string(),
            });
        }
        program.preassign_label_to_next_insn(skip);
        Ok(())
    }
}
