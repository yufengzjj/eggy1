//! Running a program: its source text read into `Compiled` (`source::Program`), checked, and
//! its top-level steps run once, in order, as one sequence that starts with no previous output.

use super::ast::{Holds, Pipe, Slot};
use super::eval::{Run, Lex, StepKind, Value, clear_failed, failed, scoped, step_kind};
use super::program::Compiled;
use super::error::Error;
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
    /// The sequence it is a step of: 0 the program's own, else that of the statements of the
    /// module `Compiled::seqs[seq - 1]`.
    pub seq: usize,
    /// A step past the first of a statement, which `Compiled::items` writes with the steps before.
    pub joins: bool,
    /// The types the check of the top-level steps records on its nodes.
    pub(crate) recorded: super::infer::Recorded,
    pub(crate) code: super::compile::CodeSlot,
}

impl Top {
    /// A step of a pipeline: an assignment gives nothing, any other step a value.
    pub(crate) fn step(pipe: Pipe) -> Top {
        let gives = match &pipe {
            Pipe::Bind(..) | Pipe::Unpack(..) => Gives::Nothing,
            _ => Gives::Value,
        };
        Top { pipe, gives, defines: false, run: true, seq: 0, joins: false, recorded: Default::default(), code: Default::default() }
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

/// How a program runs: `max_depth`, the deepest nesting of calls (of `def`s, function values and the functions a
/// pass runs) it may reach, past which the run ends with an error; `print`, which gets each text
/// `print` writes (a line with its newline), `None` the sink of the run that started this one, or
/// stderr.
#[derive(Clone)]
pub struct Options {
    pub max_depth: u32,
    pub print: Option<std::rc::Rc<dyn Fn(&str)>>,
}

impl Default for Options {
    fn default() -> Self {
        Options { max_depth: DEFAULT_MAX_DEPTH, print: None }
    }
}

/// Reads, checks and runs the program `source`.
pub fn run(source: &str, options: &Options) -> Result<Outcome, Error> {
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
    parsing(&mut p.globals.clone(), || super::eval::with_print(options.print.clone(), || match super::exec::chosen(p) {
        true => super::exec::run_program(p, options.max_depth, f),
        false => run_program(p, options.max_depth, f),
    }))
}

/// `execute_then` with the names of `p` the ones the parse under way defines, as the program
/// writes them.
fn run_program<R>(
    p: &Compiled,
    max_depth: u32,
    f: impl FnOnce() -> R,
) -> Result<(Ran, R), Error> {
    super::registry::start();
    clear_failed();
    scoped(|| {
        let lexes: Vec<std::rc::Rc<Lex>> = (0..=p.seqs.len()).map(|_| Lex::new(None)).collect();
        let env = top_env(p, &lexes[0], max_depth);
        // The value the last step of each sequence gave or passed on: none until a step gives one.
        let mut values: Vec<Option<Value>> = lexes.iter().map(|_| None).collect();
        run_tops(p.program.iter().filter(|t| t.run), &env, &lexes, &mut values)?;
        env.lex.replace(Some(lexes[0].clone()));
        let value = values.swap_remove(0);
        let written = written(&env, value.as_ref(), p.shows.clone())?;
        Ok((Ran { value, written }, f()))
    })
}

/// Runs the top-level steps `tops` in order, each in its sequence's run (`lexes`) on the value
/// that sequence's steps before gave or passed on (`values`).
pub(crate) fn run_tops<'t>(tops: impl Iterator<Item = &'t Top>, env: &Run, lexes: &[std::rc::Rc<Lex>], values: &mut [Option<Value>]) -> Result<(), Error> {
    for t in tops {
        let lex = &lexes[t.seq];
        env.lex.replace(Some(lex.clone()));
        let value = &mut values[t.seq];
        match t.gives {
            Gives::Fn => {
                let Pipe::Var(Slot::Local(n, Holds::Fn(..))) = &t.pipe else { unreachable!("a function value is a function variable") };
                *value = env.passes.frames.at(t.seq).find(n).and_then(|s| lex.regs().borrow().get(s).cloned());
            }
            _ => {
                let had = value.is_some();
                let v = t.code.get(|| super::compile::node(&t.pipe, env.passes.frames.at(t.seq)))(env, value.take().unwrap_or(Value::Nothing))?;
                *value = (had || step_kind(&t.pipe) != StepKind::Nothing).then_some(v);
            }
        }
        if let Some(e) = failed() {
            return Err(e);
        }
    }
    Ok(())
}

/// `value` as the dictionary of `show` the check wrote into `shows` writes it.
pub(crate) fn written(env: &Run, value: Option<&Value>, shows: super::ast::Cell) -> Result<Option<String>, Error> {
    Ok(match (value, env.call_dicts(&super::ast::Args::with_cell(Vec::new(), shows))) {
        (Some(v), Some(ds)) => Some(ds[0].show(env, v)?),
        (Some(v), None) => Some(super::builtins::shown(v)),
        (None, _) => None,
    })
}

/// The value the program `source` gives.
#[cfg(test)]
pub(crate) fn value(source: &str) -> Result<Option<Value>, Error> {
    run(source, &Options::default()).map(|o| o.value)
}

/// The run of the top-level steps, with the program's value variables.
pub(crate) fn top_env<'a>(p: &'a Compiled, lex: &std::rc::Rc<Lex>, max_depth: u32) -> Run<'a> {
    let env = Run::new(p, max_depth);
    env.lex.replace(Some(lex.clone()));
    env
}
