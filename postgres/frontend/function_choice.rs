//! Which function runs a call, from the types of its arguments. The engine
//! asks `choose_function` for each call before it compiles it.
//!
//! FIXME(pg-catalog): The rules here hand-code which functions of pg_proc take a numeric or a float, and what PostgreSQL does with such an argument. A lookup of the argument types in pg_proc, with the implicit casts of pg_cast, replaces them.

use crate::error::sqlstate_error;
use crate::pg_type::{numeric_function_name, NUMERIC_AVG, NUMERIC_SUM};
use turso_core::ast;
use turso_core::dialect::{ChosenFunction, EngineType, FunctionChoice, OperandType};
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
        "sum" | "avg" => Ok(choose_numeric_aggregate(&name, args())),
        _ if numeric_function_name(&name).is_some() => Ok(choose_numeric_function(&name, args())),
        _ if FLOAT_MATH.contains(&name.as_str()) => Ok(cast_numeric_to_float8(args())),
        _ => Ok(FunctionChoice::LeftToTheEngine),
    }
}

/// FIXME(pg-catalog): PostgreSQL has a function for numeric in each of these, which returns a numeric, and runs it on the numeric. Here the function of the engine runs on a float8, so the result is a float8 and may lose digits. A numeric function for each row of pg_proc replaces this.
/// The functions of numbers that run on a float8 when an argument is a numeric.
const FLOAT_MATH: [&str; 17] = [
    "sqrt",
    "cbrt",
    "power",
    "pow",
    "exp",
    "ln",
    "log",
    "log10",
    "div",
    "sin",
    "cos",
    "tan",
    "asin",
    "acos",
    "atan",
    "to_char",
    "pg_timestamp_plus_interval",
];

fn type_named(name: &str) -> ast::Type {
    ast::Type {
        name: name.to_string(),
        size: None,
        array_dimensions: 0,
    }
}

/// Casts each numeric argument to float8, as the engine's function takes it.
fn cast_numeric_to_float8(args: Vec<OperandType>) -> FunctionChoice {
    let cast_args: Vec<Option<ast::Type>> = args
        .iter()
        .map(|arg| matches!(registered_number(arg), Some("numeric")).then(|| type_named("float8")))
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

/// `abs`, `sign`, `ceil`, `floor`, `trunc`, `round` and `mod` of a numeric
/// give a numeric, computed on its digits.
fn choose_numeric_function(name: &str, args: Vec<OperandType>) -> FunctionChoice {
    if !args
        .first()
        .is_some_and(|arg| matches!(registered_number(arg), Some("numeric")))
    {
        return FunctionChoice::LeftToTheEngine;
    }
    let Some(function) = numeric_function_name(name) else {
        return FunctionChoice::LeftToTheEngine;
    };
    FunctionChoice::Chosen(ChosenFunction {
        function: Some(function),
        cast_args: vec![],
        cast_result: Some(type_named("numeric")),
    })
}

/// `sum` of a numeric and `avg` of a numeric or an integer give a numeric.
fn choose_numeric_aggregate(name: &str, args: Vec<OperandType>) -> FunctionChoice {
    let [arg] = &args[..] else {
        return FunctionChoice::LeftToTheEngine;
    };
    let is_numeric = matches!(registered_number(arg), Some("numeric"));
    let is_integer = match arg {
        OperandType::Engine {
            ty: EngineType::Integer,
            array_dimensions: 0,
        } => true,
        OperandType::Registered(ty) => {
            ty.array_dimensions == 0
                && matches!(
                    ty.name.to_ascii_lowercase().as_str(),
                    "smallint" | "int4" | "bigint"
                )
        }
        _ => false,
    };
    if !(is_numeric || (name == "avg" && is_integer)) {
        return FunctionChoice::LeftToTheEngine;
    }
    FunctionChoice::Chosen(ChosenFunction {
        function: Some(
            if name == "sum" {
                NUMERIC_SUM
            } else {
                NUMERIC_AVG
            }
            .to_string(),
        ),
        cast_args: vec![],
        cast_result: Some(type_named("numeric")),
    })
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
    let text = type_named("text");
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
