//! Tenon (`tenon-lang/docs/`): its tree, types, syntax tree and reader,
//! elaboration, definitions, checks, warnings, global variables and compiled code, and the
//! language's own library `std`. It knows no host: hosts register their libraries (`install`)
//! and use only the names below.

pub(crate) mod ast;
pub(crate) mod builtins;
pub(crate) mod call;
pub(crate) mod fun;
pub(crate) mod check;
pub(crate) mod compile;
pub(crate) mod defs;
pub(crate) mod elab;
pub(crate) mod error;
pub(crate) mod eval;
pub(crate) mod hash;
pub(crate) mod flow;
pub(crate) mod infer;
#[cfg(feature = "ir")]
pub mod ir;
pub(crate) mod lexer;
pub(crate) mod live;
pub(crate) mod names;
pub(crate) mod overlap;
pub(crate) mod program;
pub(crate) mod registry;
pub(crate) mod reader;
pub(crate) mod rep;
pub mod rt;
pub(crate) mod run;
pub(crate) mod select;
pub(crate) mod session;
pub mod shell;
pub(crate) mod source;
pub(crate) mod std;
pub(crate) mod step;
pub(crate) mod sums;
pub(crate) mod syntax;
#[cfg(test)]
mod tests;
#[cfg(feature = "testing")]
pub mod testing;
pub(crate) mod traits;
pub(crate) mod tuples;
pub(crate) mod types;
pub(crate) mod value;
pub(crate) mod vars;
pub(crate) mod view;
pub(crate) mod warn;

pub use builtins::{Builtin, NativeFn, Typed};
pub use call::Call;
pub use error::Error;
pub use eval::{Cx, Last, Value};
pub use fun::{Fun, NativeCall};
pub use lexer::{code_part, depth_of, quoted};
pub use names::is_name;
pub use program::Compiled;
pub use registry::{Global, Library, Named, Registry, Start, check, clock_ns, install, installed};
pub use rep::{Arg, Carrier, Data, HostArg, HostRet, Native, Rep, RepRef, Ret, Shape};
pub use step::{ArgCond, ArgStep, Cond, Step, Tail, TailParam};
pub use run::{Options, Outcome, Ran, execute, execute_then, run};
pub use session::{Reply, Session};
pub use source::{Program, top_assignment};
pub use types::{Param, Sig, Ty};
pub use value::{Foreign, Obj};
pub use vars::INF;
pub use view::{Expr, Item, Module};
