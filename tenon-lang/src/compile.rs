//! Checked terms made into code: a step's code takes the value it is given and gives its value,
//! an expression's reads a value and gives one, a word expression's gives a word. The object
//! that holds a term holds its code (`CodeSlot`), compiled where it first runs; the nodes not
//! compiled yet run by the evaluator.

use super::ast::{Args, Fast, Fun, Holds, Lit, Pipe, Slot};
use super::error::Error;
use super::eval::{Env, Value, failed, flows_not, no_word, scoped};
use super::live::{Counted, Kind};
use super::std::Operator;
use std::sync::{Arc, OnceLock};

/// The code of a step: what it gives on the value it is given, in the run `Env`.
pub(crate) type Code = Arc<dyn Fn(&Env, Value) -> Result<Value, Error> + Send + Sync>;
/// The code of an expression: what it gives reading a value in place.
pub(crate) type Expr = Arc<dyn Fn(&Env, &Value) -> Result<Value, Error> + Send + Sync>;
/// The code of an expression of a type carried as a word.
pub(crate) type Word = Arc<dyn Fn(&Env, &Value) -> Result<u64, Error> + Send + Sync>;

/// The code of the step `p`.
pub(crate) fn step(p: &Pipe) -> Code {
    #[cfg(feature = "testing")]
    if old() {
        return interpreted(p.clone());
    }
    node(p)
}

/// The code of the body `p` of an `@inline` call, whose steps run in the caller's sequence.
pub(crate) fn inline_body(p: Arc<Pipe>) -> Code {
    let count = Counted::new(Kind::Code);
    Arc::new(move |env, v| {
        let _ = &count;
        match &*p {
            Pipe::Seq(ps) => ps.iter().try_fold(v, |v, q| super::eval::step(q, v, env)),
            q => super::eval::step(q, v, env),
        }
    })
}

/// Code that gives an error first where a nested run recorded one (`eval::fail`), as every step
/// does.
macro_rules! code {
    (|$env:ident, $v:ident| $body:expr) => {{
        let count = Counted::new(Kind::Code);
        Arc::new(move |$env: &Env, $v: Value| {
            let _ = &count;
            if let Some(e) = failed() {
                return Err(e);
            }
            $body
        }) as Code
    }};
}

fn node(p: &Pipe) -> Code {
    if flows_not(p) {
        return interpreted(p.clone());
    }
    match p {
        Pipe::Lit(l) => {
            let l = l.clone();
            code!(|_env, _v| Ok(l.value()))
        }
        Pipe::Var(Slot::Global(i)) => {
            let i = *i;
            code!(|_env, _v| Ok(super::vars::value(i)))
        }
        Pipe::App(Fun::Builtin(b), args) if let Some(f) = super::eval::fast(b, args) => {
            let w = fast_word(f, args);
            code!(|env, v| Ok(Value::Word(w(env, &v)?)))
        }
        Pipe::Seq(ps) => {
            let codes: Vec<Code> = ps.iter().map(node).collect();
            match ps.iter().any(may_bind) {
                true => code!(|env, v| scoped(|| codes.iter().try_fold(v, |v, c| c(env, v)))),
                false => code!(|env, v| codes.iter().try_fold(v, |v, c| c(env, v))),
            }
        }
        Pipe::Choice(c) => match c.pick().map(|k| c.reading(k)) {
            Some(Ok(q)) => node(q),
            _ => code!(|_env, _v| Err(Error::new("internal error: a reading the check did not pick"))),
        },
        p => interpreted(p.clone()),
    }
}

/// The code of the expression `e`, as `Env::value_of` evaluates it.
fn expr(e: &Pipe) -> Expr {
    let count = Counted::new(Kind::Code);
    if flows_not(e) {
        return evaluated(e.clone());
    }
    match e {
        Pipe::Lit(l) => {
            let l = l.clone();
            Arc::new(move |_, _| {
                let _ = &count;
                Ok(l.value())
            })
        }
        Pipe::Var(Slot::Global(i)) => {
            let i = *i;
            Arc::new(move |_, _| {
                let _ = &count;
                Ok(super::vars::value(i))
            })
        }
        Pipe::App(Fun::Builtin(b), args) if let Some(f) = super::eval::fast(b, args) => {
            let w = fast_word(f, args);
            Arc::new(move |env, set| Ok(Value::Word(w(env, set)?)))
        }
        Pipe::Seq(ps) => {
            let codes: Vec<Code> = ps.iter().map(node).collect();
            let scope = ps.iter().any(may_bind);
            Arc::new(move |env, set| {
                let _ = &count;
                let run = || codes.iter().try_fold(set.clone(), |v, c| c(env, v));
                if scope { scoped(run) } else { run() }
            })
        }
        e => evaluated(e.clone()),
    }
}

/// The code of the expression `e` of a type carried as a word, as `Env::word` evaluates it.
fn word(e: &Pipe) -> Word {
    let count = Counted::new(Kind::Code);
    match e {
        Pipe::Lit(Lit::Word(n)) => {
            let n = *n;
            Arc::new(move |_, _| {
                let _ = &count;
                Ok(n)
            })
        }
        Pipe::App(Fun::Builtin(b), args) if let Some(f) = super::eval::fast(b, args) => fast_word(f, args),
        Pipe::Var(Slot::Global(i)) => {
            let (i, e) = (*i, e.clone());
            Arc::new(move |_, _| {
                let _ = &count;
                match super::vars::value(i) {
                    Value::Word(n) => Ok(n),
                    v => Err(no_word(&e, &v)),
                }
            })
        }
        e => {
            let (x, e) = (expr(e), e.clone());
            Arc::new(move |env, set| {
                let _ = &count;
                match x(env, set)? {
                    Value::Word(n) => Ok(n),
                    v => Err(no_word(&e, &v)),
                }
            })
        }
    }
}

/// The word code of the call `args` that runs in place as `f` says.
fn fast_word(f: Fast, args: &Args) -> Word {
    match f {
        Fast::Op(o) => operator(o, args.iter().map(word).collect()),
        _ => {
            let (x, y) = (expr(&args[0]), expr(&args[1]));
            Arc::new(move |env, set| Ok(x(env, set)?.same(&y(env, set)?) as u64))
        }
    }
}

/// The word code of the operator `o` on its operands `ws`: `&&` and `||` evaluate each only
/// while the result is open.
fn operator(o: Operator, ws: Vec<Word>) -> Word {
    match (o, &ws[..]) {
        (Operator::Not, [x]) => {
            let x = x.clone();
            Arc::new(move |env, set| Ok((x(env, set)? == 0) as u64))
        }
        (Operator::And, _) => Arc::new(move |env, set| {
            for w in &ws {
                if w(env, set)? == 0 {
                    return Ok(0);
                }
            }
            Ok(1)
        }),
        (Operator::Or, _) => Arc::new(move |env, set| {
            for w in &ws {
                if w(env, set)? != 0 {
                    return Ok(1);
                }
            }
            Ok(0)
        }),
        (o, [x, y]) => {
            let (x, y) = (x.clone(), y.clone());
            Arc::new(move |env, set| Ok(o.words(x(env, set)?, y(env, set)?)))
        }
        _ => unreachable!("{o:?} applied to {} operands", ws.len()),
    }
}

/// Whether running `p` as a step of a sequence may bind a global variable in that sequence's
/// scope: an assignment there, in the body of an `@inline` call, or in a function, junction or
/// conversion written elsewhere that it runs.
fn may_bind(p: &Pipe) -> bool {
    super::defs::any(p, true, &mut |q| match q {
        Pipe::Bind(Slot::Global(_), ..) | Pipe::Apply(_) | Pipe::FnValue(_) | Pipe::Step(_) => true,
        Pipe::Var(Slot::Param(..) | Slot::Given(_) | Slot::Local(_, Holds::Fn(..))) => true,
        Pipe::App(_, args) => args.cell.joint().is_some_and(|j| !j.plain),
        _ => false,
    })
}

/// The code that has the evaluator run the step `p`.
fn interpreted(p: Pipe) -> Code {
    let count = Counted::new(Kind::Code);
    Arc::new(move |env, v| {
        let _ = &count;
        super::eval::step(&p, v, env)
    })
}

/// The code that has the evaluator evaluate the expression `e`.
fn evaluated(e: Pipe) -> Expr {
    let count = Counted::new(Kind::Code);
    Arc::new(move |env, set| {
        let _ = &count;
        env.value_of(&e, set)
    })
}

/// The code of the term an object holds, made the first time it runs; copies and comparisons
/// of the object do not look at it.
#[derive(Default)]
pub(crate) struct CodeSlot(OnceLock<Code>);

impl CodeSlot {
    #[inline]
    pub(crate) fn get(&self, make: impl FnOnce() -> Code) -> &Code {
        self.0.get_or_init(make)
    }
}

impl Clone for CodeSlot {
    fn clone(&self) -> CodeSlot {
        CodeSlot::default()
    }
}

impl PartialEq for CodeSlot {
    fn eq(&self, _: &CodeSlot) -> bool {
        true
    }
}

impl std::fmt::Debug for CodeSlot {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str("CodeSlot")
    }
}

#[cfg(feature = "testing")]
static OLD: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Whether the code made runs every term by the evaluator: the other way the language files
/// run, to be compared (`testing::lang_files`).
#[cfg(feature = "testing")]
fn old() -> bool {
    OLD.load(std::sync::atomic::Ordering::Relaxed)
}

#[cfg(feature = "testing")]
pub(crate) fn set_old(on: bool) {
    OLD.store(on, std::sync::atomic::Ordering::Relaxed);
}
