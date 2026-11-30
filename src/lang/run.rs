//! Running a program: its source text read into `Compiled` (`source::Program`), checked, and
//! its top-level steps run once, in order, as one sequence that starts with no input.

use super::ast::{Holds, Pipe, Slot};
use super::eval::{Env, Lex, StepKind, Value, apply_arg, clear_failed, failed, scoped, step, step_kind};
use super::host::{self, NUM_TYPE, TRACE};
use super::program::Compiled;
use super::elab::parse_assign;
use super::source::Program;
use super::vars::{INF, get, parsing};

/// What a top-level step gives: nothing (an assignment), the list the next step takes,
/// or a value that leaves them as they are.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Gives {
    Nothing,
    List,
    Num,
    Text,
    Fn,
    Tuple,
}

/// A step of a program's top level.
#[derive(Clone, Debug, PartialEq)]
pub struct Top {
    pub pipe: Pipe,
    pub gives: Gives,
    /// A whole top-level item `NAME = VALUE`, which a later one of the name replaces.
    pub defines: bool,
    /// False for a definition that replaced an earlier one: it runs in that one's place and
    /// stays here only as written.
    pub run: bool,
}

impl Top {
    /// A step of a pipeline: an assignment gives nothing, an expression a number or
    /// a text, any other step a list.
    pub(crate) fn step(pipe: Pipe) -> Top {
        let gives = match &pipe {
            Pipe::Bind(..) | Pipe::Unpack(..) => Gives::Nothing,
            p if super::ast::gives_text(p) => Gives::Text,
            p if super::ast::gives_tuple(p) => Gives::Tuple,
            p @ Pipe::Index(..) => match super::ast::value_ty(p) {
                Some(super::types::Ty::Num) => Gives::Num,
                Some(super::types::Ty::Text) => Gives::Text,
                _ => Gives::List,
            },
            p if step_kind(p) == StepKind::Value => Gives::Num,
            _ => Gives::List,
        };
        Top { pipe, gives, defines: false, run: true }
    }

    /// The name a whole top-level item `NAME = VALUE` defines, and what it holds.
    pub(crate) fn defined(&self) -> Option<(&str, String)> {
        match self.defined_slot()? {
            Slot::Global(i) => Some((super::vars::var(*i).name, super::vars::type_of(*i).map_or_else(String::new, |t| t.to_string()))),
            Slot::Local(n, h) => Some((n, h.what())),
            _ => None,
        }
    }

    /// The variable a whole top-level item `NAME = VALUE` defines.
    pub(crate) fn defined_slot(&self) -> Option<&Slot> {
        match &self.pipe {
            Pipe::Bind(x @ (Slot::Global(_) | Slot::Local(..)), _) if self.defines => Some(x),
            _ => None,
        }
    }
}

/// What a program gave: the value of its last top-level statement (none when that is a
/// definition or an assignment), the steps skipped past a time limit, and the warnings of
/// reading it.
pub struct Outcome {
    pub value: Option<Value>,
    pub skipped: u64,
    pub warnings: Vec<String>,
}

/// What running a program gave: the value of its last top-level statement, and the steps
/// skipped past a time limit.
pub struct Ran {
    pub value: Option<Value>,
    pub skipped: u64,
}

/// Reads, checks and runs the program `source`; `globals` are `NAME = VALUE` assignments
/// made before its first step.
pub fn run(source: &str, globals: &[(&str, &str)]) -> Result<Outcome, String> {
    let mut prog = Program::new();
    prog.read(source)?;
    let (passes, warnings) = prog.finish()?;
    let Ran { value, skipped } = execute(&passes, globals)?;
    Ok(Outcome { value, skipped, warnings })
}

/// Runs the program `p` read before (`run`).
pub fn execute(p: &Compiled, globals: &[(&str, &str)]) -> Result<Ran, String> {
    execute_then(p, globals, || ()).map(|(v, ())| v)
}

/// `execute`, then `f` in the program's outermost scope, where its global variables still
/// have the values it gave them.
pub fn execute_then<R>(p: &Compiled, globals: &[(&str, &str)], f: impl FnOnce() -> R) -> Result<(Ran, R), String> {
    parsing(&mut p.globals.clone(), || run_program(p, globals, f))
}

/// `execute_then` with the names of `p` the ones the parse under way defines, as the program
/// writes them.
fn run_program<R>(p: &Compiled, globals: &[(&str, &str)], f: impl FnOnce() -> R) -> Result<(Ran, R), String> {
    host::start();
    clear_failed();
    scoped(|| {
        let lex = Lex::new(None);
        let mut set = Value::List(Vec::new());
        for (name, val) in globals {
            let assign = parse_assign(name, val)?;
            set = apply_arg(&assign, set, &top_env(p, &lex)).map_err(|e| e.to_string())?;
        }
        let (mut env, mut at) = (top_env(p, &lex), settings());
        // The value the last step gave or passed on: none until a step gives one.
        let (mut last, mut value) = (Gives::Nothing, None);
        for t in p.program.iter().filter(|t| t.run) {
            if settings() != at {
                env = top_env(p, &lex);
                at = settings();
            }
            match t.gives {
                Gives::Fn => {
                    let Pipe::Var(Slot::Local(n, Holds::Fn(_))) = &t.pipe else { unreachable!("a function value is a function variable") };
                    value = lex.regs.borrow().get(n).cloned();
                }
                _ => {
                    let had = value.is_some();
                    let v = step(&t.pipe, value.take().unwrap_or(Value::List(Vec::new())), &env).map_err(|e| e.to_string())?;
                    value = (had || step_kind(&t.pipe) != StepKind::Nothing).then_some(v);
                }
            }
            if let Some(e) = failed() {
                return Err(e.to_string());
            }
            last = t.gives;
        }
        let value = if last == Gives::Nothing { None } else { value };
        Ok((Ran { value, skipped: super::eval::skips() }, f()))
    })
}

/// `f` after the program `p`, in its outermost scope (`execute_then`).
#[cfg(test)]
pub(crate) fn within<R>(p: &Compiled, f: impl FnOnce() -> R) -> R {
    execute_then(p, &[], f).unwrap_or_else(|e| panic!("{e}")).1
}

/// The value the program `source` gives.
#[cfg(test)]
pub(crate) fn value(source: &str) -> Result<Option<Value>, String> {
    run(source, &[]).map(|o| o.value)
}

/// The variables the run of a top-level step is made from.
fn settings() -> (u64, u64) {
    (get(NUM_TYPE), get(TRACE))
}

/// The run of the top-level steps: the numeric type and `trace` as the variables have them,
/// the program's list variables.
fn top_env<'a>(p: &'a Compiled, lex: &std::rc::Rc<Lex>) -> Env<'a> {
    let ty = host::num_type();
    let signed = host::NumType::from_name(ty).map(|t| t.signed);
    let trace = !matches!(get(TRACE), 0 | INF);
    let env = Env::with(p, host::width_of(ty), signed, trace);
    env.lex.replace(lex.clone());
    env
}
