//! The syntax tree of Tenon, as `reader` reads it from the tokens: calls,
//! pipelines, tuples, literals, names, operators and assignments, each with the tokens it
//! spans. What a node means (a number, a list, a tuple, a function value) is decided by
//! `elab` from the names it holds.

use super::defs::DefKind;
use super::types::Ty;

/// A node and the token `at` it is read from.
#[derive(Clone, Debug)]
pub(crate) struct Syn<'t> {
    pub(crate) node: Node<'t>,
    pub(crate) at: usize,
}

#[derive(Clone, Debug)]
pub(crate) enum Node<'t> {
    Num(u64),
    Str(&'t str),
    Name(&'t str),
    Not(Box<Syn<'t>>),
    /// `a op b` for `+ - * /` and the comparisons.
    Op(&'static str, Box<Syn<'t>>, Box<Syn<'t>>),
    And(Vec<Syn<'t>>),
    Or(Vec<Syn<'t>>),
    /// `( ... )` holding a pipeline.
    Paren(Pipeline<'t>),
    /// `(a, b, ...)`: the positions of a tuple.
    Tuple(Vec<Pipeline<'t>>),
    Assign(Lhs<'t>, Box<Syn<'t>>),
    /// `NAME:TYPE` in a pattern of a `case` (`(some f:num->num)`), the type as written.
    Typed(&'t str, String),
}

/// The left side of an assignment.
#[derive(Clone, Debug)]
pub(crate) enum Lhs<'t> {
    Name(&'t str),
    /// `NAME:TYPE`, the type as written.
    Typed(&'t str, String),
    /// `(a, b, ...)`, each name with the type written for it (`(h:term->num, k)`).
    Names(Vec<(&'t str, Option<String>)>),
}

/// The items of a step written side by side (`fix 3 p` in `(repeat 3 p)`), and the token that
/// ends them: a `|`, `)`, `,` or the end.
#[derive(Clone, Debug)]
pub(crate) struct Stage<'t> {
    pub(crate) items: Vec<Syn<'t>>,
    pub(crate) end: usize,
}

/// The steps of `a | b | ...`.
#[derive(Clone, Debug)]
pub(crate) struct Pipeline<'t> {
    pub(crate) stages: Vec<Stage<'t>>,
}

/// The head of a definition item: how it defines its name, the name, the parameters and the
/// types written for them.
#[derive(Clone, Debug)]
pub(crate) struct Head {
    pub(crate) kind: DefKind,
    /// `@junction` or `@convert`, which make it `@inline` too.
    pub(crate) role: Option<super::defs::Role>,
    pub(crate) name: String,
    pub(crate) params: Vec<String>,
    pub(crate) types: Vec<Option<Ty>>,
}

/// A definition item `(def ... (NAME ...) body)`.
#[derive(Clone, Debug)]
pub(crate) struct DefItem<'t> {
    pub(crate) head: Head,
    /// `None` for `(def (NAME PARAMS))`, a function without a result.
    pub(crate) body: Option<Pipeline<'t>>,
}

impl<'t> Pipeline<'t> {
    /// The names its assignments bind, at any depth.
    pub(crate) fn assigned(&self, out: &mut Vec<String>) {
        self.stages.iter().flat_map(|s| &s.items).for_each(|x| x.assigned(out));
    }
}

impl<'t> Syn<'t> {
    /// The names the assignments in it bind, at any depth.
    pub(crate) fn assigned(&self, out: &mut Vec<String>) {
        match &self.node {
            Node::Assign(lhs, rhs) => {
                match lhs {
                    Lhs::Name(n) | Lhs::Typed(n, _) => out.push(n.to_string()),
                    Lhs::Names(ns) => out.extend(ns.iter().map(|(n, _)| n.to_string())),
                }
                rhs.assigned(out);
            }
            Node::Not(x) => x.assigned(out),
            Node::Op(_, a, b) => {
                a.assigned(out);
                b.assigned(out);
            }
            Node::And(xs) | Node::Or(xs) => xs.iter().for_each(|x| x.assigned(out)),
            Node::Paren(pl) => pl.assigned(out),
            Node::Tuple(ps) => ps.iter().for_each(|pl| pl.assigned(out)),
            Node::Num(_) | Node::Str(_) | Node::Name(_) | Node::Typed(..) => {}
        }
    }

    pub(crate) fn name(&self) -> Option<&'t str> {
        match self.node {
            Node::Name(n) => Some(n),
            _ => None,
        }
    }

    /// The pipeline inside parentheses that hold no tuple.
    pub(crate) fn paren(&self) -> Option<&Pipeline<'t>> {
        match &self.node {
            Node::Paren(p) => Some(p),
            _ => None,
        }
    }

    /// The positions of a tuple written out.
    pub(crate) fn tuple(&self) -> Option<&[Pipeline<'t>]> {
        match &self.node {
            Node::Tuple(ps) => Some(ps),
            _ => None,
        }
    }

    /// The one stage of the pipeline inside parentheses that hold no `|`: a call, or one item.
    pub(crate) fn head_stage(&self) -> Option<&Stage<'t>> {
        self.paren().filter(|p| p.stages.len() == 1).map(|p| &p.stages[0])
    }

    /// The name the parentheses start with, `(NAME ...)`, where they hold no `|`.
    pub(crate) fn head_name(&self) -> Option<&'t str> {
        self.head_stage().and_then(|s| s.items[0].name())
    }
}

impl<'t> Pipeline<'t> {
    /// The one item of a pipeline of one step.
    pub(crate) fn single(&self) -> Option<&Syn<'t>> {
        match &self.stages[..] {
            [s] if s.items.len() == 1 => Some(&s.items[0]),
            _ => None,
        }
    }
}
