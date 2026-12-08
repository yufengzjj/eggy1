//! The syntax tree of Tenon, as `reader` reads it from the tokens: calls,
//! pipelines, tuples, literals, names, operators and assignments, each with the tokens it
//! spans. What a node means (a number, a list, a tuple, a function value) is decided by
//! `elab` from the names it holds.

use crate::sema::defs::DefKind;
use crate::sym::Sym;
use crate::types::Ty;

/// A node, the token `at` it is read from and the bytes `start..end` of the text it is written as.
#[derive(Clone, Debug)]
pub(crate) struct Syn<'t> {
    pub(crate) node: Node<'t>,
    pub(crate) at: usize,
    pub(crate) start: u32,
    pub(crate) end: u32,
}

impl Drop for Syn<'_> {
    fn drop(&mut self) {
        if !matches!(self.node, Node::Num(_) | Node::Str(_) | Node::Name(_)) {
            crate::interp::eval::drop_deep(&mut self.node, || Node::Name(Sym::EMPTY));
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) enum Node<'t> {
    Num(super::lexer::Number<'t>),
    /// A string literal as written, its quotes included.
    Str(&'t str),
    Name(Sym),
    /// Operands and operators written in a row (`a + b * -c`), as read: no precedence yet,
    /// which `elab` gives by the declarations visible where the item stands.
    Ops(Vec<OpPart<'t>>),
    /// The call of the function the operator `SYM` names, the one written before its operand
    /// where `prefix`, with its operands, as `elab` arranges `Ops`.
    Applied { sym: Sym, prefix: bool, operands: Vec<std::rc::Rc<Syn<'t>>> },
    /// `( ... )` holding a pipeline.
    Paren(Pipeline<'t>),
    /// `(a, b, ...)`: the positions of a tuple.
    Tuple(Vec<Pipeline<'t>>),
    Assign(Lhs<'t>, Box<Syn<'t>>),
    /// `NAME:TYPE` in a pattern of a `case` (`(some f:num->num)`).
    Typed(Sym, TypeToks<'t>),
}

/// An operand or an operator of `Node::Ops`, each operator with its token.
#[derive(Clone, Debug)]
pub(crate) enum OpPart<'t> {
    Operand(std::rc::Rc<Syn<'t>>),
    /// A symbol before its operand; `loose` where it stands after an operand of the same step
    /// with white space before it (`a -b`): the token that operand starts at.
    Prefix { sym: Sym, at: usize, loose: Option<usize> },
    Infix { sym: Sym, at: usize },
}

/// The left side of an assignment.
#[derive(Clone, Debug)]
pub(crate) enum Lhs<'t> {
    Name(Sym),
    /// `NAME:TYPE`.
    Typed(Sym, TypeToks<'t>),
    /// `(a, b, ...)`, each name with the type written for it (`(h:term->num, k)`).
    Names(Vec<(Sym, Option<TypeToks<'t>>)>),
}

/// A type as written: its tokens, from the one it starts in to the one it ends in (the first
/// may start with the `:` of `:<`, the last end with the `=` of `?=`), the text they are lexed
/// from and the bytes `start..end` of it the type takes, its text, which messages write.
#[derive(Clone, Debug)]
pub(crate) struct TypeToks<'t> {
    pub(crate) toks: &'t [super::lexer::Token<'t>],
    pub(crate) src: &'t str,
    pub(crate) start: usize,
    pub(crate) end: usize,
}

impl<'t> TypeToks<'t> {
    /// The type `toks` lexed from all of `src`.
    pub(crate) fn whole(toks: &'t [super::lexer::Token<'t>], src: &'t str) -> TypeToks<'t> {
        TypeToks { toks, src, start: 0, end: src.len() }
    }

    pub(crate) fn text(&self) -> &'t str {
        &self.src[self.start..self.end]
    }
}

/// The items of a step written side by side (`fix 3 p` in `(repeat 3 p)`), and the token that
/// ends them: a `|>`, `)`, `,` or the end.
#[derive(Clone, Debug)]
pub(crate) struct Stage<'t> {
    pub(crate) items: Vec<Syn<'t>>,
    pub(crate) end: usize,
}

/// The steps of `a |> b |> ...`.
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
    pub(crate) role: Option<crate::sema::defs::Role>,
    pub(crate) name: Sym,
    pub(crate) params: Vec<Sym>,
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
    pub(crate) fn assigned(&self, out: &mut Vec<Sym>) {
        self.stages.iter().flat_map(|s| &s.items).for_each(|x| x.assigned(out));
    }
}

impl<'t> Syn<'t> {
    /// The names the assignments in it bind, at any depth.
    pub(crate) fn assigned(&self, out: &mut Vec<Sym>) {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.assigned(out));
        }
        match &self.node {
            Node::Assign(lhs, rhs) => {
                match lhs {
                    Lhs::Name(n) | Lhs::Typed(n, _) => out.push(*n),
                    Lhs::Names(ns) => out.extend(ns.iter().map(|(n, _)| *n)),
                }
                rhs.assigned(out);
            }
            Node::Ops(parts) => parts.iter().for_each(|p| {
                if let OpPart::Operand(x) = p {
                    x.assigned(out)
                }
            }),
            Node::Applied { operands, .. } => operands.iter().for_each(|x| x.assigned(out)),
            Node::Paren(pl) => pl.assigned(out),
            Node::Tuple(ps) => ps.iter().for_each(|pl| pl.assigned(out)),
            Node::Num(_) | Node::Str(_) | Node::Name(_) | Node::Typed(..) => {}
        }
    }

    /// The item as an error writes it: a name or a literal as written, an operator's call with
    /// its operands, `(...)` for anything in parentheses.
    pub(crate) fn text(&self) -> String {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.text());
        }
        match &self.node {
            Node::Name(n) => n.to_string(),
            Node::Num(n) => n.written.to_string(),
            Node::Str(t) => t.to_string(),
            Node::Applied { sym, operands, .. } => match &operands[..] {
                [a] => format!("{sym}{}", a.text()),
                xs => xs.iter().map(|x| x.text()).collect::<Vec<_>>().join(&format!(" {sym} ")),
            },
            Node::Ops(parts) => parts
                .iter()
                .map(|p| match p {
                    OpPart::Operand(x) => x.text(),
                    OpPart::Prefix { sym, .. } => sym.to_string(),
                    OpPart::Infix { sym, .. } => format!(" {sym} "),
                })
                .collect(),
            _ => "(...)".into(),
        }
    }

    pub(crate) fn name(&self) -> Option<Sym> {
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

    /// The one stage of the pipeline inside parentheses that hold no `|>`: a call, or one item.
    pub(crate) fn head_stage(&self) -> Option<&Stage<'t>> {
        self.paren().filter(|p| p.stages.len() == 1).map(|p| &p.stages[0])
    }

    /// The name the parentheses start with, `(NAME ...)`, where they hold no `|>`.
    pub(crate) fn head_name(&self) -> Option<Sym> {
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
