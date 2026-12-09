//! Tenon (`tenon-lang/docs/`): its tree, types, syntax tree and reader,
//! elaboration, definitions, checks, warnings, global variables and compiled code, and the
//! language's own library `std`. It knows no host: hosts register their libraries (`install`)
//! and use only the names below.

#![forbid(unsafe_code)]

pub(crate) mod error;
pub(crate) mod hash;
pub(crate) mod host;
pub(crate) mod interp;
pub mod ir;
pub(crate) mod parse;
pub mod rt;
pub(crate) mod sema;
pub mod shell;
pub mod std;
pub(crate) mod sym;
#[cfg(test)]
mod tests;
#[cfg(feature = "testing")]
pub mod testing;
pub(crate) mod types;

pub use host::builtins::{Builtin, NativeFn, Typed};
pub use error::Error;
pub use interp::eval::{Cx, Inner, Value};
pub use host::fun::{Fun, NativeCall};
pub use parse::lexer::quoted;
pub use sema::program::Compiled;
pub use host::registry::{Crate, Global, Library, Named, Registry, Start, check, install, installed};
pub use host::rep::{Apply, Arg, Carrier, Data, DictArgs, EachArg, HostArg, HostRet, Native, Rep, RepRef, Ret, RunApply, RunDict, Shape};
pub use host::step::{Cond, RunCond, RunStep, Step, Tail, TailParam};
pub use interp::run::{Options, Outcome, Ran, execute, execute_then, run};
pub use interp::session::{Reply, Session};
pub use parse::source::{LibraryFile, Program, Text, library_files};
pub use sym::{Full, Sym};
pub use types::{Param, Sig, Ty};
pub use host::value::{Foreign, Obj};
pub use sema::view::{Expr, Module};
