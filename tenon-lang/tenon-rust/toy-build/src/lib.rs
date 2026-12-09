//! Programs on the toy host compiled to Rust by `build.rs` (`tenon_rust::build`), each a module
//! with `run`, linked with the toy's code (`toy`), which the generated code calls as `crate::toy`.

#![forbid(unsafe_code)]

#[path = "../../../tests/toy/mod.rs"]
pub mod toy;

include!(concat!(env!("OUT_DIR"), "/programs.rs"));
