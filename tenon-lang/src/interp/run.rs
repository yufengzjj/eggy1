//! Running a program: its source text read into `Compiled` (`source::Program`), checked, and
//! its top-level steps run once, in order, as one sequence that starts with no previous output.

use crate::sema::ast::{Pipe, Slot};
use super::eval::{Run, Value};
use crate::sema::program::Compiled;
use crate::error::Error;
use crate::parse::source::Program;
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
    pub pipe: std::sync::Arc<Pipe>,
    pub gives: Gives,
    /// A whole top-level item `NAME = VALUE`, which a later one of the name replaces.
    pub defines: bool,
    /// False for a definition that replaced an earlier one: it runs in that one's place and
    /// stays here only as written.
    pub run: bool,
    /// The sequence it is a step of: 0 the program's own, else that of the statements of the
    /// module `Compiled::seqs[seq - 1]`.
    pub seq: usize,
    /// A step past the first of a statement, which `Compiled::items` writes with the steps before.
    pub joins: bool,
    /// The types the check of the top-level steps records on its nodes.
    pub(crate) recorded: crate::sema::infer::Recorded,
}

impl Top {
    /// A step of a pipeline: an assignment gives nothing, any other step a value.
    pub(crate) fn step(pipe: Pipe) -> Top {
        let gives = match &pipe {
            Pipe::Bind(..) | Pipe::Unpack(..) => Gives::Nothing,
            _ => Gives::Value,
        };
        Top { pipe: std::sync::Arc::new(pipe), gives, defines: false, run: true, seq: 0, joins: false, recorded: Default::default() }
    }

    /// The name a whole top-level item `NAME = VALUE` defines, and what it holds.
    pub(crate) fn defined(&self) -> Option<(&str, String)> {
        match self.defined_slot()? {
            Slot::Global(i) => Some((super::vars::var(*i).name.as_str(), super::vars::type_of(*i).map_or_else(String::new, |t| t.to_string()))),
            Slot::Local(n, h) => Some((n.base.as_str(), h.what())),
            _ => None,
        }
    }

    /// The variable a whole top-level item `NAME = VALUE` defines.
    pub(crate) fn defined_slot(&self) -> Option<&Slot> {
        match &*self.pipe {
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

/// How a program runs: `max_depth`, the deepest nesting of calls (of `def`s, function values and the functions a
/// pass runs) it may reach, past which the run ends with an error; `output`, the run's output
/// channel, which gets each text written to it (`Cx::output`), `None` the channel of the run that
/// started this one, or stderr.
#[derive(Clone)]
pub struct Options {
    pub max_depth: u32,
    pub output: Option<std::rc::Rc<dyn Fn(&str)>>,
}

impl Default for Options {
    fn default() -> Self {
        Options { max_depth: DEFAULT_MAX_DEPTH, output: None }
    }
}

/// Reads, checks and runs the program `source`.
pub fn run(source: impl Into<crate::parse::source::Text>, options: &Options) -> Result<Outcome, Error> {
    let mut prog = Program::new();
    prog.read(source)?;
    let (passes, warnings) = prog.finish()?;
    let Ran { value, .. } = execute(&passes, options)?;
    Ok(Outcome { value, warnings })
}

/// Runs the program `p` read before (`run`).
pub fn execute(p: &Compiled, options: &Options) -> Result<Ran, Error> {
    execute_then(p, options, || ()).map(|(v, ())| v)
}

/// `execute`, then `f` in the program's outermost scope, where its global variables still
/// have the values it gave them.
pub fn execute_then<R>(
    p: &Compiled,
    options: &Options,
    f: impl FnOnce() -> R,
) -> Result<(Ran, R), Error> {
    parsing(&mut p.globals.clone(), || super::eval::with_output(options.output.clone(), || super::exec::run_program(p, options.max_depth, f)))
}

/// `value` as the dictionary of `show` the check wrote into `shows` writes it.
pub(crate) fn written(env: &Run, value: Option<&Value>, shows: crate::sema::ast::Cell) -> Result<Option<String>, Error> {
    Ok(match (value, env.call_dicts(&crate::sema::ast::Args::with_cell(Vec::new(), shows))) {
        (Some(v), Some(ds)) => Some(ds[0].show(env, v)?),
        (Some(v), None) => Some(crate::host::builtins::shown(v)),
        (None, _) => None,
    })
}

/// The value the program `source` gives.
#[cfg(test)]
pub(crate) fn value(source: &str) -> Result<Option<Value>, Error> {
    run(source.to_string(), &Options::default()).map(|o| o.value)
}
