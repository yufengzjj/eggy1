//! Python bindings of Tenon (`tenon-lang/docs/python.md`): the module `tenon` with std alone, and
//! `module`, which fills a host's own Python module with its libraries installed.

#![forbid(unsafe_code)]

use pyo3::exceptions::{PyException, PyImportError};
use pyo3::prelude::*;
use pyo3::types::{PyFloat, PyList, PyString, PyTuple};
use std::cell::RefCell;
use std::rc::Rc;
use std::sync::OnceLock;
use tenon_lang::{Compiled, Library, Obj, Options, Ty, Value};

pyo3::create_exception!(tenon, Error, PyException, "An error of reading, checking or running a program.");

static LIBS: OnceLock<fn() -> Vec<Library>> = OnceLock::new();

fn libs() -> Vec<Library> {
    LIBS.get().map_or_else(Vec::new, |f| f())
}

fn error(e: tenon_lang::Error) -> PyErr {
    Error::new_err(e.to_string())
}

/// Adds the classes and functions of the binding to `m`, with the libraries `libs` gives installed
/// (`tenon_lang::install`), std among them where programs use it; a process holds one set of
/// libraries.
pub fn module(m: &Bound<'_, PyModule>, libs: fn() -> Vec<Library>) -> PyResult<()> {
    let libs = *LIBS.get_or_init(|| libs);
    tenon_lang::install(libs()).map_err(|e| PyImportError::new_err(e.to_string()))?;
    m.add("Error", m.py().get_type::<Error>())?;
    m.add_class::<Program>()?;
    m.add_class::<Session>()?;
    m.add_class::<Foreign>()?;
    m.add_class::<Function>()?;
    m.add_class::<Tagged>()?;
    m.add_function(wrap_pyfunction!(run, m)?)?;
    m.add_function(wrap_pyfunction!(check, m)?)?;
    Ok(())
}

#[cfg(feature = "module")]
#[pymodule]
#[pyo3(name = "tenon")]
fn tenon_module(m: &Bound<'_, PyModule>) -> PyResult<()> {
    module(m, || vec![tenon_lang::std::library()])
}

/// `v`, a value of the type `t` where it is known, as a Python value.
fn to_py(py: Python<'_>, v: &Value, t: Option<&Ty>) -> PyResult<Py<PyAny>> {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| to_py(py, v, t));
    }
    Ok(match v {
        Value::Word(n) if signed(t) => (*n as i64).into_pyobject(py)?.into_any().unbind(),
        Value::Word(n) => n.into_pyobject(py)?.into_any().unbind(),
        Value::Float(x) => PyFloat::new(py, *x).into_any().unbind(),
        Value::Str(s) => PyString::new(py, s).into_any().unbind(),
        Value::Seq(vs) => PyList::new(py, vs.iter().map(|x| to_py(py, x, t.and_then(Ty::elem))).collect::<PyResult<Vec<_>>>()?)?.into_any().unbind(),
        Value::Tuple(vs) => {
            let ts = t.and_then(Ty::positions);
            PyTuple::new(py, vs.iter().enumerate().map(|(i, x)| to_py(py, x, ts.and_then(|ts| ts.get(i)))).collect::<PyResult<Vec<_>>>()?)?.into_any().unbind()
        }
        Value::Sum(tag, carried) => {
            let tag = *tag;
            match carried {
                None if Some(tag) == Value::none().tag_name() => py.None(),
                Some(x) if Some(tag) == Value::some(Value::Nothing).tag_name() => to_py(py, x, t.and_then(Ty::opt_of))?,
                _ => {
                    let ty = match t {
                        Some(Ty::Sum(s)) => s.tag(tag).flatten(),
                        _ => None,
                    };
                    let value = carried.as_deref().map(|x| to_py(py, x, ty)).transpose()?;
                    Py::new(py, Tagged { tag: tag.to_string(), value })?.into_any()
                }
            }
        }
        Value::Obj(o) => Py::new(py, Foreign { obj: o.clone() })?.into_any(),
        Value::Fn(_) => Py::new(py, Function {})?.into_any(),
        Value::Nothing => py.None(),
    })
}

/// Whether `t` is a foreign type whose Rust type is an integer with a sign, whose word holds the
/// value sign-extended.
fn signed(t: Option<&Ty>) -> bool {
    use std::any::TypeId;
    let Some(Ty::Foreign(e, _)) = t else { return false };
    let ids = [TypeId::of::<i8>(), TypeId::of::<i16>(), TypeId::of::<i32>(), TypeId::of::<i64>(), TypeId::of::<isize>()];
    tenon_lang::installed().rust_type(e.name()).is_some_and(|r| ids.contains(&r.id))
}

fn compile(module: &str, source: String) -> Result<(Compiled, Vec<String>), tenon_lang::Error> {
    let mut p = tenon_lang::Program::named(module);
    p.read(source)?;
    p.finish()
}

/// The output channel: the callable `output` or `sys.stderr` as it is at each write. The first error
/// the writing raises is kept in `failed`, since the run cannot stop for it.
fn channel(output: Option<Py<PyAny>>, failed: &Rc<RefCell<Option<PyErr>>>) -> Rc<dyn Fn(&str)> {
    let failed = failed.clone();
    Rc::new(move |text: &str| {
        Python::attach(|py| {
            let r = match &output {
                Some(f) => f.call1(py, (text,)).map(drop),
                None => py.import("sys").and_then(|s| s.getattr("stderr")).and_then(|e| e.call_method1("write", (text,))).map(drop),
            };
            if let Err(e) = r {
                failed.borrow_mut().get_or_insert(e);
            }
        })
    })
}

/// `r`, or the error writing to the output channel raised.
fn after<T>(r: PyResult<T>, failed: &Rc<RefCell<Option<PyErr>>>) -> PyResult<T> {
    match failed.borrow_mut().take() {
        Some(e) => Err(e),
        None => r,
    }
}

/// A program read and checked once, run as often as wanted.
#[pyclass(unsendable, module = "tenon")]
struct Program {
    compiled: Compiled,
    #[pyo3(get)]
    warnings: Vec<String>,
}

#[pymethods]
impl Program {
    #[new]
    #[pyo3(signature = (source, module = "program"))]
    fn new(source: String, module: &str) -> PyResult<Program> {
        let (compiled, warnings) = compile(module, source).map_err(error)?;
        Ok(Program { compiled, warnings })
    }

    /// Runs the program, its output (each line `print` writes, with its newline) going to the
    /// callable `output`, else to `sys.stderr`; gives its value, `None` where it gives none.
    #[pyo3(signature = (max_depth = None, output = None))]
    fn run(&self, py: Python<'_>, max_depth: Option<u32>, output: Option<Py<PyAny>>) -> PyResult<Py<PyAny>> {
        let failed = Rc::default();
        let d = Options::default();
        let options = Options { max_depth: max_depth.unwrap_or(d.max_depth), output: Some(channel(output, &failed)) };
        let ran = after(tenon_lang::execute(&self.compiled, &options).map_err(error), &failed)?;
        let ty = self.compiled.value_type();
        ran.value.map_or_else(|| Ok(py.None()), |v| to_py(py, &v, ty.as_ref()))
    }

    /// The type of the program's value, as the language writes it.
    #[getter]
    fn value_type(&self) -> Option<String> {
        self.compiled.value_type().map(|t| t.to_string())
    }
}

/// Reads, checks and runs `source`; gives its value.
#[pyfunction]
#[pyo3(signature = (source, max_depth = None, output = None))]
fn run(py: Python<'_>, source: String, max_depth: Option<u32>, output: Option<Py<PyAny>>) -> PyResult<Py<PyAny>> {
    Program::new(source, "program")?.run(py, max_depth, output)
}

/// Reads and checks `source`; gives its warnings.
#[pyfunction]
#[pyo3(signature = (source, module = "program"))]
fn check(source: String, module: &str) -> PyResult<Vec<String>> {
    compile(module, source).map(|(_, w)| w).map_err(error)
}

/// An interactive session: a program that grows an item at a time (`tenon repl`).
#[pyclass(unsendable, module = "tenon")]
struct Session {
    session: tenon_lang::Session,
    #[pyo3(get)]
    warnings: Vec<String>,
    #[pyo3(get)]
    shown: Option<String>,
}

impl Session {
    fn reply(&mut self, py: Python<'_>, r: Result<tenon_lang::Reply, tenon_lang::Error>) -> PyResult<Py<PyAny>> {
        self.warnings.clear();
        self.shown = None;
        let r = r.map_err(error)?;
        self.warnings = r.warnings;
        self.shown = r.shown;
        r.value.map_or_else(|| Ok(py.None()), |v| to_py(py, &v, r.ty.as_ref()))
    }
}

#[pymethods]
impl Session {
    #[new]
    fn new() -> PyResult<Session> {
        let session = tenon_lang::Session::new(libs()).map_err(error)?;
        Ok(Session { session, warnings: Vec::new(), shown: None })
    }

    /// Reads, checks and runs the items of `text`; gives the value its statements gave.
    #[pyo3(signature = (text, output = None))]
    fn feed(&mut self, py: Python<'_>, text: String, output: Option<Py<PyAny>>) -> PyResult<Py<PyAny>> {
        let failed = Rc::default();
        self.session.set_output(Some(channel(output, &failed)));
        let r = self.session.feed(text);
        after(self.reply(py, r), &failed)
    }

    /// Reads the file `path` as `(import "PATH")`, again where it was read before.
    #[pyo3(signature = (path, output = None))]
    fn load(&mut self, py: Python<'_>, path: &str, output: Option<Py<PyAny>>) -> PyResult<Py<PyAny>> {
        let failed = Rc::default();
        self.session.set_output(Some(channel(output, &failed)));
        let r = self.session.load(path);
        after(self.reply(py, r), &failed)
    }

    fn type_of(&self, expr: &str) -> PyResult<String> {
        self.session.type_of(expr).map_err(error)
    }

    fn info(&self, name: &str) -> PyResult<String> {
        self.session.info(name).map_err(error)
    }

    #[pyo3(signature = (module = None))]
    fn browse(&self, module: Option<&str>) -> PyResult<String> {
        self.session.browse(module).map_err(error)
    }

    fn show(&self) -> String {
        self.session.show()
    }

    #[getter]
    fn history(&self) -> String {
        self.session.history().into()
    }

    fn complete(&self, prefix: &str) -> Vec<String> {
        self.session.complete(prefix)
    }
}

/// A value of a foreign type a library registers, printed by its `show`, compared by its `eq`.
#[pyclass(unsendable, module = "tenon")]
struct Foreign {
    obj: Obj,
}

#[pymethods]
impl Foreign {
    #[getter]
    fn type_name(&self) -> &'static str {
        self.obj.type_name()
    }

    fn __str__(&self) -> String {
        self.obj.show()
    }

    fn __repr__(&self) -> String {
        format!("<{} {}>", self.obj.type_name(), self.obj.show())
    }

    fn __eq__(&self, other: &Bound<'_, PyAny>) -> bool {
        other.cast::<Foreign>().is_ok_and(|o| self.obj.same(&o.borrow().obj))
    }
}

/// A function value, which Python cannot call.
#[pyclass(module = "tenon", frozen)]
struct Function {}

#[pymethods]
impl Function {
    fn __repr__(&self) -> &'static str {
        "<tenon function>"
    }
}

/// A value of a sum other than `X?`: its tag and the value it carries.
#[pyclass(module = "tenon", frozen)]
struct Tagged {
    #[pyo3(get)]
    tag: String,
    #[pyo3(get)]
    value: Option<Py<PyAny>>,
}

#[pymethods]
impl Tagged {
    #[new]
    #[pyo3(signature = (tag, value = None))]
    fn new(tag: String, value: Option<Py<PyAny>>) -> Tagged {
        Tagged { tag, value }
    }

    fn __repr__(&self, py: Python<'_>) -> PyResult<String> {
        Ok(match &self.value {
            None => format!("Tagged({:?})", self.tag),
            Some(v) => format!("Tagged({:?}, {})", self.tag, v.bind(py).repr()?),
        })
    }

    fn __eq__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<bool> {
        let Ok(o) = other.cast::<Tagged>() else { return Ok(false) };
        let o = o.get();
        Ok(self.tag == o.tag
            && match (&self.value, &o.value) {
                (None, None) => true,
                (Some(a), Some(b)) => a.bind(py).eq(b.bind(py))?,
                _ => false,
            })
    }
}
