//! `PREPARE`, `EXECUTE` and `DEALLOCATE` of SQL.
//!
//! A prepared statement is its query with the types of its parameters.
//! `EXECUTE` writes each constant argument in place of its parameter, cast
//! to the type that `PREPARE` gave, and the frontend runs the text that
//! results. A client that sends `PREPARE` as a statement of its own, such as
//! pg_dump, is the reason for this: a driver uses the extended query
//! protocol instead.

use pg_query::protobuf::{Node, ParamRef, TypeCast};
use pg_query::{NodeEnum, NodeRef};

use crate::policy_condition::deparse_expr;
use crate::sqlstate::{
    SQLSTATE_DUPLICATE_PREPARED_STATEMENT, SQLSTATE_INVALID_SQL_STATEMENT_NAME,
    SQLSTATE_SYNTAX_ERROR,
};
use crate::{ParseError, ParseResult};

/// A prepared statement: its query, as pg_query prints it, and the type of
/// each parameter, as written after `::`.
#[derive(Debug, Clone)]
pub struct PgPrepareStmt {
    pub name: String,
    pub arg_types: Vec<String>,
    pub query: String,
}

#[derive(Debug, Clone)]
pub struct PgExecuteStmt {
    pub name: String,
    /// The text of each argument, which is a constant.
    pub args: Vec<String>,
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
    let parameters = parameters_of(&query)?;
    if let Some((_, _, number)) = parameters.iter().max_by_key(|(_, _, number)| *number) {
        if *number as usize > arg_types.len() {
            return Err(ParseError::not_supported(
                "PREPARE with a parameter whose type is not written",
            ));
        }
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
            if !is_constant(param) {
                return Err(ParseError::not_supported(
                    "EXECUTE with a parameter that is not a constant",
                ));
            }
            deparse_expr(param)
        })
        .collect::<Result<Vec<_>, _>>()?;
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

/// The query of `prepared` with each parameter replaced by its argument cast
/// to the type of the parameter.
pub fn bind_prepared(prepared: &PgPrepareStmt, args: &[String]) -> Result<String, ParseError> {
    if args.len() != prepared.arg_types.len() {
        return Err(ParseError::sqlstate(
            SQLSTATE_SYNTAX_ERROR,
            format!(
                "wrong number of parameters for prepared statement \"{}\"",
                prepared.name
            ),
        ));
    }
    let mut text = prepared.query.clone();
    let mut parameters = parameters_of(&prepared.query)?;
    parameters.sort_by_key(|(start, ..)| std::cmp::Reverse(*start));
    for (start, end, number) in parameters {
        let index = number as usize - 1;
        text.replace_range(
            start..end,
            &format!("({})::{}", args[index], prepared.arg_types[index]),
        );
    }
    Ok(text)
}

/// The byte span and the number of each parameter in `query`. The scanner
/// finds every one, also in a part of the statement that the nodes of the
/// parse tree do not list, such as the rows of a VALUES list.
fn parameters_of(query: &str) -> Result<Vec<(usize, usize, i32)>, ParseError> {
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
                .map(|number| (start, end, number))
                .ok_or_else(|| ParseError::internal_error("a parameter is not $ and a number"))
        })
        .collect()
}

/// The text of a type name, as it follows `::`.
fn type_text(type_name: pg_query::protobuf::TypeName) -> Result<String, ParseError> {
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

/// Whether `node` is a constant, a cast of one, or a signed number.
fn is_constant(node: &Node) -> bool {
    match node.node.as_ref() {
        Some(NodeEnum::AConst(_)) => true,
        Some(NodeEnum::TypeCast(cast)) => cast.arg.as_deref().is_some_and(is_constant),
        Some(NodeEnum::AExpr(expr)) => {
            expr.lexpr.is_none() && expr.rexpr.as_deref().is_some_and(is_constant)
        }
        _ => false,
    }
}
