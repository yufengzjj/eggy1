//! The Python module `eggy1`: Tenon's binding (`tenon_py`) with mba installed, and `simplify`.

use pyo3::prelude::*;

/// Simplifies MBA expressions (mixed arithmetic and bitwise operations) by equality saturation.
///
/// simplify(expr, num_type) gives the smallest form found of an infix expression, as the command
/// eggy1 prints it; simplify_cut also tells whether the time limit cut the run short. The module
/// also runs Tenon programs, which simplify with (import mba): run, check, Program, Session.
/// Errors are eggy1.Error.
#[pymodule]
#[pyo3(name = "eggy1")]
mod eggy1_module {
    use pyo3::prelude::*;

    #[pymodule_export]
    use tenon_py::{Error, Foreign, Function, Program, Session, Tagged, check, run};

    #[pymodule_init]
    fn init(_m: &Bound<'_, PyModule>) -> PyResult<()> {
        tenon_py::init(|| vec![tenon_std::library(), eggy1::builtin_passes::library()]);
        Ok(())
    }

    /// `simplify`, and whether the run was cut short: a step skipped past `time_limit`.
    ///
    /// Gives (form, cut). The arguments are those of `simplify`.
    #[pyfunction]
    #[pyo3(signature = (expr, num_type = "i64", iter_limit = 10, restarts = 2, time_limit = None, program = None))]
    fn simplify_cut(
        py: Python<'_>,
        expr: String,
        num_type: &str,
        iter_limit: usize,
        restarts: usize,
        time_limit: Option<i64>,
        program: Option<String>,
    ) -> PyResult<(String, bool)> {
        let cli = super::cli(num_type, iter_limit, restarts, time_limit, program);
        py.detach(move || eggy1::simplify_cut(&expr, &cli)).map_err(tenon_py::Error::new_err)
    }

    /// The smallest form found of the infix expression `expr`, as the command `eggy1` prints it
    /// (constants of 10 and more in hexadecimal).
    ///
    /// expr: variables, integer constants, + - * / % & | ^ ~ << >> and parentheses; or an egglog
    /// term such as `(Add (Var "x") (Num 1))`.
    /// num_type: the integer type the expression computes in, with wrapping arithmetic: one of
    /// i64 u64 i32 u32 i16 u16 i8 u8 (`-n`).
    /// iter_limit: the iterations of each equality saturation round (`-i`).
    /// restarts: the rounds that start again from the smallest form found so far (`-m`).
    /// time_limit: milliseconds after which no step starts and the smallest form found by then is
    /// given; None for no limit (`--time-limit`).
    /// program: the text of a Tenon program file read before the simplification, such as
    /// "mba.use_relate = 0" (`--program`, docs/cli.md section 2).
    /// Raises Error where `expr` cannot be read, `num_type` is not known, `program` fails to read
    /// or check, or the simplification fails. Releases the GIL while it runs.
    #[pyfunction]
    #[pyo3(signature = (expr, num_type = "i64", iter_limit = 10, restarts = 2, time_limit = None, program = None))]
    fn simplify(
        py: Python<'_>,
        expr: String,
        num_type: &str,
        iter_limit: usize,
        restarts: usize,
        time_limit: Option<i64>,
        program: Option<String>,
    ) -> PyResult<String> {
        simplify_cut(py, expr, num_type, iter_limit, restarts, time_limit, program).map(|(t, _)| t)
    }
}

fn cli(num_type: &str, iter_limit: usize, restarts: usize, time_limit: Option<i64>, program: Option<String>) -> eggy1::Cli {
    eggy1::Cli { num_type: num_type.into(), iter_limit, max_restarts: restarts, time_limit, program, ..eggy1::Cli::default() }
}
