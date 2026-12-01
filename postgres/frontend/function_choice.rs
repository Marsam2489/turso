//! Which function runs a call, from the types of its arguments. The engine
//! asks `choose_function` for each call before it compiles it.
//!
//! FIXME(pg-catalog): The rules here hand-code which functions of pg_proc take a numeric or a float, and what PostgreSQL does with such an argument. A lookup of the argument types in pg_proc, with the implicit casts of pg_cast, replaces them.

use crate::error::sqlstate_error;
use turso_core::ast;
use turso_core::dialect::{ChosenFunction, FunctionChoice, OperandType};
use turso_core::Result;
use turso_pg_parser::sqlstate::SQLSTATE_UNDEFINED_FUNCTION;

pub(crate) fn choose_function(
    name: &str,
    args: &dyn Fn() -> Vec<OperandType>,
) -> Result<FunctionChoice> {
    let name = name.to_ascii_lowercase();
    match name.as_str() {
        // `any` arguments are written with the output function of their type.
        "concat" | "concat_ws" | "format" => Ok(cast_to_text(args(), &name)),
        "current_setting" => refuse_numbers(&name, args()),
        _ => Ok(FunctionChoice::LeftToTheEngine),
    }
}

/// The name PostgreSQL gives the type of an argument that is a number the
/// engine cannot write as text by itself, or `None`.
pub(crate) fn registered_number(arg: &OperandType) -> Option<&'static str> {
    let OperandType::Registered(ty) = arg else {
        return None;
    };
    if ty.array_dimensions > 0 {
        return None;
    }
    match ty.name.to_ascii_lowercase().as_str() {
        "numeric" => Some("numeric"),
        "float4" => Some("real"),
        "float8" => Some("double precision"),
        _ => None,
    }
}

/// Casts each numeric and float argument to text, as PostgreSQL writes an
/// argument of type `any` with the output function of its type. The first
/// argument of `format` and of `concat_ws` is text already.
fn cast_to_text(args: Vec<OperandType>, name: &str) -> FunctionChoice {
    let skipped = usize::from(matches!(name, "format" | "concat_ws"));
    let text = ast::Type {
        name: "text".to_string(),
        size: None,
        array_dimensions: 0,
    };
    let cast_args: Vec<Option<ast::Type>> = args
        .iter()
        .enumerate()
        .map(|(index, arg)| {
            (index >= skipped && registered_number(arg).is_some()).then(|| text.clone())
        })
        .collect();
    if cast_args.iter().all(Option::is_none) {
        return FunctionChoice::LeftToTheEngine;
    }
    FunctionChoice::Chosen(ChosenFunction {
        function: None,
        cast_args,
        cast_result: None,
    })
}

/// Fails as PostgreSQL does when the first argument is a number and the
/// function takes text.
fn refuse_numbers(name: &str, args: Vec<OperandType>) -> Result<FunctionChoice> {
    let Some(first) = args.first().and_then(registered_number) else {
        return Ok(FunctionChoice::LeftToTheEngine);
    };
    let mut types = vec![first];
    types.extend(args[1..].iter().map(|_| "boolean"));
    Err(sqlstate_error(
        SQLSTATE_UNDEFINED_FUNCTION,
        format!("function {name}({}) does not exist", types.join(", ")),
        None,
    ))
}
