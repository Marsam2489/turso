//! `PREPARE`, `EXECUTE` and `DEALLOCATE` of SQL.
//!
//! A prepared statement is its query with the types of its parameters.
//! `EXECUTE` binds each constant argument, cast to the type that `PREPARE`
//! gave, to the parameter of the query. A client that sends `PREPARE` as a
//! statement of its own, such as pg_dump, is the reason for this: a driver
//! uses the extended query protocol instead.

use pg_query::protobuf::a_const::Val;
use pg_query::protobuf::{AConst, Node, ParamRef, TypeCast};
use pg_query::{NodeEnum, NodeRef};

use crate::policy_condition::deparse_expr;
use crate::sqlstate::{
    SQLSTATE_DUPLICATE_PREPARED_STATEMENT, SQLSTATE_INVALID_SQL_STATEMENT_NAME,
    SQLSTATE_SYNTAX_ERROR,
};
use crate::{ParseError, ParseResult};

/// A prepared statement: its query, as pg_query prints it, and the type of
/// each parameter, as written after `::` and without its modifiers.
#[derive(Debug, Clone)]
pub struct PgPrepareStmt {
    pub name: String,
    pub arg_types: Vec<String>,
    pub query: String,
}

#[derive(Debug, Clone)]
pub struct PgExecuteStmt {
    pub name: String,
    pub args: Vec<PgExecuteArg>,
}

/// What kind of constant an argument of `EXECUTE` is, which decides the types
/// it can be coerced to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PgConstantKind {
    Null,
    Boolean,
    Number,
    Other,
}

/// An argument of `EXECUTE`: a constant, or a signed number.
#[derive(Debug, Clone)]
pub struct PgExecuteArg {
    pub kind: PgConstantKind,
    /// The constant as SQL writes it.
    pub literal: String,
}

#[derive(Debug, Clone)]
pub struct PgDeallocateStmt {
    /// The name of the statement, or `None` for `DEALLOCATE ALL`.
    pub name: Option<String>,
}

pub fn already_prepared(name: &str) -> ParseError {
    ParseError::sqlstate(
        SQLSTATE_DUPLICATE_PREPARED_STATEMENT,
        format!("prepared statement \"{name}\" already exists"),
    )
}

pub fn not_prepared(name: &str) -> ParseError {
    ParseError::sqlstate(
        SQLSTATE_INVALID_SQL_STATEMENT_NAME,
        format!("prepared statement \"{name}\" does not exist"),
    )
}

pub fn wrong_argument_count(name: &str) -> ParseError {
    ParseError::sqlstate(
        SQLSTATE_SYNTAX_ERROR,
        format!("wrong number of parameters for prepared statement \"{name}\""),
    )
}

/// `PREPARE name [(type, ...)] AS query`. The types of the parameters must
/// be written: PostgreSQL infers a type that is left out, and this does not.
pub fn try_extract_prepare(
    parse_result: &ParseResult,
) -> Result<Option<PgPrepareStmt>, ParseError> {
    let Some((NodeRef::PrepareStmt(stmt), ..)) = parse_result.protobuf.nodes().into_iter().next()
    else {
        return Ok(None);
    };
    let arg_types = stmt
        .argtypes
        .iter()
        .map(|node| match node.node.as_ref() {
            Some(NodeEnum::TypeName(type_name)) => type_text(type_name.clone()),
            _ => Err(ParseError::internal_error(
                "a PREPARE parameter is not a type",
            )),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let query = stmt
        .query
        .as_ref()
        .and_then(|node| node.node.as_ref())
        .ok_or_else(|| ParseError::internal_error("PREPARE has no query"))?;
    let query = query
        .deparse(pg_query::DeparseOptions::default())
        .map_err(|error| {
            ParseError::not_supported(format!("this statement in PREPARE: {error}"))
        })?;
    if parameter_numbers(&query)?
        .into_iter()
        .any(|number| number as usize > arg_types.len())
    {
        return Err(ParseError::not_supported(
            "PREPARE with a parameter whose type is not written",
        ));
    }
    Ok(Some(PgPrepareStmt {
        name: stmt.name.clone(),
        arg_types,
        query,
    }))
}

/// `EXECUTE name [(constant, ...)]`.
pub fn try_extract_execute(
    parse_result: &ParseResult,
) -> Result<Option<PgExecuteStmt>, ParseError> {
    let Some((NodeRef::ExecuteStmt(stmt), ..)) = parse_result.protobuf.nodes().into_iter().next()
    else {
        return Ok(None);
    };
    let args = stmt
        .params
        .iter()
        .map(|param| {
            let kind = constant_kind(param).ok_or_else(|| {
                ParseError::not_supported("EXECUTE with a parameter that is not a constant")
            })?;
            Ok(PgExecuteArg {
                kind,
                literal: deparse_expr(param)?,
            })
        })
        .collect::<Result<Vec<_>, ParseError>>()?;
    Ok(Some(PgExecuteStmt {
        name: stmt.name.clone(),
        args,
    }))
}

/// `DEALLOCATE [PREPARE] name` and `DEALLOCATE [PREPARE] ALL`.
pub fn try_extract_deallocate(parse_result: &ParseResult) -> Option<PgDeallocateStmt> {
    let (NodeRef::DeallocateStmt(stmt), ..) = parse_result.protobuf.nodes().into_iter().next()?
    else {
        return None;
    };
    Some(PgDeallocateStmt {
        name: (!stmt.isall).then(|| stmt.name.clone()),
    })
}

/// The number of each parameter in `query`. The scanner finds every one, also
/// in a part of the statement that the nodes of the parse tree do not list,
/// such as the rows of a VALUES list.
fn parameter_numbers(query: &str) -> Result<Vec<i32>, ParseError> {
    use pg_query::protobuf::Token;

    let scan = pg_query::scan(query).map_err(|error| ParseError::PgQuery(error.into()))?;
    scan.tokens
        .iter()
        .filter(|token| token.token == Token::Param as i32)
        .map(|token| {
            let (start, end) = (token.start as usize, token.end as usize);
            query
                .get(start + 1..end)
                .and_then(|digits| digits.parse::<i32>().ok())
                .ok_or_else(|| ParseError::internal_error("a parameter is not $ and a number"))
        })
        .collect()
}

/// The text of a type name, as it follows `::`. PostgreSQL ignores the
/// modifiers of the type of a parameter, so they are left out.
fn type_text(mut type_name: pg_query::protobuf::TypeName) -> Result<String, ParseError> {
    type_name.typmods.clear();
    let cast = Node {
        node: Some(NodeEnum::TypeCast(Box::new(TypeCast {
            arg: Some(Box::new(Node {
                node: Some(NodeEnum::ParamRef(ParamRef {
                    number: 1,
                    ..Default::default()
                })),
            })),
            type_name: Some(type_name),
            location: -1,
        }))),
    };
    let text = deparse_expr(&cast)?;
    text.split_once("::")
        .map(|(_, type_text)| type_text.to_string())
        .ok_or_else(|| ParseError::internal_error(format!("unexpected deparse of a type: {text}")))
}

/// The kind of `node` if it is a constant or a signed number.
fn constant_kind(node: &Node) -> Option<PgConstantKind> {
    match node.node.as_ref()? {
        NodeEnum::AConst(constant) => Some(const_kind(constant)),
        NodeEnum::AExpr(expr) if expr.lexpr.is_none() => {
            match expr.rexpr.as_deref()?.node.as_ref()? {
                NodeEnum::AConst(constant) if const_kind(constant) == PgConstantKind::Number => {
                    Some(PgConstantKind::Number)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn const_kind(constant: &AConst) -> PgConstantKind {
    match (constant.isnull, constant.val.as_ref()) {
        (true, _) | (_, None) => PgConstantKind::Null,
        (_, Some(Val::Boolval(_))) => PgConstantKind::Boolean,
        (_, Some(Val::Ival(_) | Val::Fval(_))) => PgConstantKind::Number,
        (_, Some(Val::Sval(_) | Val::Bsval(_))) => PgConstantKind::Other,
    }
}
