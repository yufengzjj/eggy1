//! Running a program: its source text read into `Compiled` (`source::Program`), checked, and
//! its top-level steps run once, in order, as one sequence that starts with no previous output.

use super::ast::{Holds, Pipe, Slot};
use super::eval::{Env, Lex, StepKind, Value, apply_arg, clear_failed, failed, scoped, step, step_kind};
use super::host;
use super::program::Compiled;
use super::elab::parse_assign;
use super::source::Program;
use super::vars::parsing;

/// What a top-level step gives: nothing (an assignment), a value the next step takes, or the
/// function value a function variable holds.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Gives {
    Nothing,
    Value,
    Fn,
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
    /// A step of a pipeline: an assignment gives nothing, any other step a value.
    pub(crate) fn step(pipe: Pipe) -> Top {
        let gives = match &pipe {
            Pipe::Bind(..) | Pipe::Unpack(..) => Gives::Nothing,
            _ => Gives::Value,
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
            Pipe::Bind(x @ (Slot::Global(_) | Slot::Local(..)), _, _) if self.defines => Some(x),
            _ => None,
        }
    }
}

/// What a program gave: the value of its last top-level statement (none when that is a
/// definition or an assignment) and the warnings of reading it.
pub struct Outcome {
    pub value: Option<Value>,
    pub warnings: Vec<String>,
}

/// What running a program gave: the value of its last top-level statement, as its dictionary
/// of `show` writes it too.
pub struct Ran {
    pub value: Option<Value>,
    pub written: Option<String>,
}

/// The deepest nesting of calls a run allows unless its `Options` say otherwise. Programs nest
/// calls about as deep as the terms they rebuild (128 at most over the deep, Tigress and LLVM
/// data).
pub const DEFAULT_MAX_DEPTH: u32 = 2000;

/// How a program runs: `globals`, `NAME = VALUE` assignments made before its first step, and
/// `max_depth`, the deepest nesting of calls (of `def`s, function values and the functions a
/// pass runs) it may reach, past which the run ends with an error.
#[derive(Clone, Copy, Debug)]
pub struct Options<'a> {
    pub globals: &'a [(&'a str, &'a str)],
    pub max_depth: u32,
}

impl Default for Options<'_> {
    fn default() -> Self {
        Options { globals: &[], max_depth: DEFAULT_MAX_DEPTH }
    }
}

/// Reads, checks and runs the program `source`.
pub fn run(source: &str, options: &Options) -> Result<Outcome, String> {
    let mut prog = Program::new();
    prog.read(source)?;
    let (passes, warnings) = prog.finish()?;
    let Ran { value, .. } = execute(&passes, options)?;
    Ok(Outcome { value, warnings })
}

/// Runs the program `p` read before (`run`).
pub fn execute(p: &Compiled, options: &Options) -> Result<Ran, String> {
    execute_then(p, options, || ()).map(|(v, ())| v)
}

/// `execute`, then `f` in the program's outermost scope, where its global variables still
/// have the values it gave them.
pub fn execute_then<R>(p: &Compiled, options: &Options, f: impl FnOnce() -> R) -> Result<(Ran, R), String> {
    parsing(&mut p.globals.clone(), || super::eval::with_max_depth(options.max_depth, || run_program(p, options.globals, f)))
}

/// `execute_then` with the names of `p` the ones the parse under way defines, as the program
/// writes them.
fn run_program<R>(p: &Compiled, globals: &[(&str, &str)], f: impl FnOnce() -> R) -> Result<(Ran, R), String> {
    host::start();
    clear_failed();
    super::eval::keeping(p, || scoped(|| {
        let lex = Lex::new(None);
        let mut set = Value::Nothing;
        for (name, val) in globals {
            let assign = parse_assign(name, val)?;
            set = apply_arg(&assign, set, &top_env(p, &lex)).map_err(|e| e.to_string())?;
        }
        let env = top_env(p, &lex);
        // The value the last step gave or passed on: none until a step gives one.
        let mut value = None;
        for t in p.program.iter().filter(|t| t.run) {
            match t.gives {
                Gives::Fn => {
                    let Pipe::Var(Slot::Local(n, Holds::Fn(..))) = &t.pipe else { unreachable!("a function value is a function variable") };
                    value = lex.regs.borrow().get(n).cloned();
                }
                _ => {
                    let had = value.is_some();
                    let v = step(&t.pipe, value.take().unwrap_or(Value::Nothing), &env).map_err(|e| e.to_string())?;
                    value = (had || step_kind(&t.pipe) != StepKind::Nothing).then_some(v);
                }
            }
            if let Some(e) = failed() {
                return Err(e.to_string());
            }
        }
        let written = match (&value, env.call_dicts(&super::ast::Args::with_cell(Vec::new(), p.shows))) {
            (Some(v), Some(ds)) => Some(ds[0].show(&env, v).map_err(|e| e.to_string())?),
            (Some(v), None) => Some(super::builtins::shown(v)),
            (None, _) => None,
        };
        Ok((Ran { value, written }, f()))
    }))
}

/// `f` after the program `p`, in its outermost scope (`execute_then`).
#[cfg(test)]
pub(crate) fn within<R>(p: &Compiled, f: impl FnOnce() -> R) -> R {
    execute_then(p, &Options::default(), f).unwrap_or_else(|e| panic!("{e}")).1
}

/// The value the program `source` gives.
#[cfg(test)]
pub(crate) fn value(source: &str) -> Result<Option<Value>, String> {
    run(source, &Options::default()).map(|o| o.value)
}

/// The run of the top-level steps, with the program's value variables.
fn top_env<'a>(p: &'a Compiled, lex: &std::rc::Rc<Lex>) -> Env<'a> {
    let env = Env::new(p);
    env.lex.replace(lex.clone());
    env
}
