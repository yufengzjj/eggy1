//! The pipeline language (`docs/lang/`): its tree, types, syntax tree and reader,
//! elaboration, definitions, checks, warnings, global variables and evaluator, and the built-in functions that
//! do not depend on the simplification. It reads nothing of the rest of the crate: hosts
//! register their libraries (`registry::install`).

pub mod ast;
pub mod builtins;
pub(crate) mod call;
pub(crate) mod fun;
pub mod check;
pub mod defs;
pub(crate) mod elab;
pub mod error;
pub mod eval;
pub mod hash;
pub(crate) mod flow;
pub(crate) mod infer;
pub mod junctions;
pub mod lexer;
pub mod names;
pub mod program;
pub mod registry;
pub(crate) mod reader;
pub mod rep;
pub mod run;
pub mod source;
#[path = "core/std.rs"]
pub mod std;
pub mod sums;
pub(crate) mod syntax;
pub mod traits;
pub(crate) mod tuples;
pub mod types;
pub mod value;
pub mod vars;
pub mod view;
pub mod warn;

pub use error::Error;
pub use eval::Value;
pub use run::{Options, Outcome, Ran, execute, run};
pub use program::{Compiled, Import};
pub use registry::{Global, Library, Registry, Start, check, clock_ns, install, installed};
pub use source::Program;
pub use view::{Expr, Item, Module};

