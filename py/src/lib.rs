//! The Python module `eggy1`: Tenon's binding (`tenon_py`) with mba installed, and `simplify`.

use pyo3::prelude::*;

fn cli(num_type: &str, iter_limit: usize, restarts: usize, time_limit: Option<u64>, passes: &str) -> eggy1::Cli {
    let passes = match time_limit {
        Some(ms) => format!("time_limit={ms} {passes}"),
        None => passes.to_string(),
    };
    eggy1::Cli { num_type: num_type.into(), iter_limit, max_restarts: restarts, passes, ..eggy1::Cli::default() }
}

/// The smallest form found of the infix expression `expr`, and whether a step was skipped past
/// `time_limit` (milliseconds).
#[pyfunction]
#[pyo3(signature = (expr, num_type = "i64", iter_limit = 10, restarts = 2, time_limit = None, passes = ""))]
fn simplify_cut(
    py: Python<'_>,
    expr: &str,
    num_type: &str,
    iter_limit: usize,
    restarts: usize,
    time_limit: Option<u64>,
    passes: &str,
) -> PyResult<(String, bool)> {
    let cli = cli(num_type, iter_limit, restarts, time_limit, passes);
    let expr = expr.to_string();
    py.detach(move || eggy1::simplify_cut(&expr, &cli)).map_err(tenon_py::Error::new_err)
}

/// The smallest form found of the infix expression `expr`, as the command `eggy1` prints it.
#[pyfunction]
#[pyo3(signature = (expr, num_type = "i64", iter_limit = 10, restarts = 2, time_limit = None, passes = ""))]
fn simplify(
    py: Python<'_>,
    expr: &str,
    num_type: &str,
    iter_limit: usize,
    restarts: usize,
    time_limit: Option<u64>,
    passes: &str,
) -> PyResult<String> {
    simplify_cut(py, expr, num_type, iter_limit, restarts, time_limit, passes).map(|(t, _)| t)
}

#[pymodule]
#[pyo3(name = "eggy1")]
fn eggy1_module(m: &Bound<'_, PyModule>) -> PyResult<()> {
    tenon_py::module(m, || vec![eggy1::builtin_passes::library()])?;
    m.add_function(wrap_pyfunction!(simplify, m)?)?;
    m.add_function(wrap_pyfunction!(simplify_cut, m)?)?;
    Ok(())
}
