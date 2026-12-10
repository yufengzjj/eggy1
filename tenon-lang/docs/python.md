# Python 绑定

crate `tenon-py`（目录 `tenon-lang/tenon-py/`，`tenon-lang` 的工作区成员；`tenon-lang` 本身不依赖 pyo3）用 pyo3 把语言做成 Python 模块：从 Python 读、查、跑程序，逐项喂入交互式会话（《[交互式会话](repl.md)》）。它编出只装 std 的模块 `tenon`，并给出 Rust 函数 `tenon_py::module(m, libs)`：宿主在自己的 `#[pymodule]` 里调它，做出装了自己的库的模块（eggy1 的 `eggy1`，第 5 节）。Rust 一侧的接口见《[宿主怎样登记](host.md)》。

<a id="build"></a>
## 1. 编译和安装

- pyo3 用 `abi3-py38`：一个编好的模块用于 Python 3.8 及以后的各版本。pyo3 的 feature `extension-module` 只在编扩展模块时打开（crate 的 feature `extension-module`，`pyproject.toml` 的 `[tool.maturin] features` 写它），所以 `cargo build --workspace`、`cargo test --workspace` 照常编、照常链接。
- 每个模块一个 `pyproject.toml`（`tenon-lang/tenon-py/pyproject.toml` 的模块 `tenon`），用 maturin 编：`maturin develop --release -m tenon-lang/tenon-py/Cargo.toml` 装进当前的 virtualenv，`maturin build --release` 做 wheel。
- 两个扩展模块各自静态链接语言，各有自己的进程级登记表（《[宿主怎样登记](host.md)》 第 5 节）：`tenon` 只有 std，`eggy1` 有 std 和 mba；同一个 Python 进程可以同时导入两者，但一个模块的值不能交给另一个模块的程序（第 3 节），运行时也不能把两个合成一个。
- Python 的测试：`python -I scripts/py-tests.py`（eggy1 仓库的根目录）在 `target/py-venv` 建一个 virtualenv（`--system-site-packages`，没有 pytest、maturin 时装进它里面），用 maturin 把两个模块装进去，然后用 pytest 跑 `tenon-lang/tenon-py/tests/` 和 `py/tests/`；多写的参数交给 pytest。`cargo test` 不跑它们。

<a id="api"></a>
## 2. 模块 `tenon`

| 名字 | 作用 |
|---|---|
| `run(source, max_depth=None, output=None)` | 读、查、跑 `source`（模块 `program`），给出程序的值（第 3 节）；没有值时 `None`。同 `Program(source).run(max_depth, output)` |
| `check(source, module="program")` | 读、查 `source`，不跑；给出警告的列表（`list[str]`） |
| `Program(source, module="program")` | 读、查一次，可以跑多次。`warnings`：警告的列表；`value_type`：程序的值的类型，照语言的写法（`"(num, num?, [num])"`），没有值时 `None`；`run(max_depth=None, output=None)`：跑一次，给出程序的值 |
| `Session()` | 交互式会话（第 4 节） |
| `Error` | 读、查、跑的错误（`tenon_lang::Error`），消息同命令行 `tenon` 写在 `error: ` 后面的 |
| `Foreign`、`Function`、`Tagged` | 值的类（第 3 节） |

- 没有给全局变量设值的参数：要设一个变量，在源里写 `NAME = VALUE`（别的模块的写全名，`mba.time_limit = 0`），它照《[变量与作用域](variables.md#top-level-definitions)》 第 7 节在原来的定义的位置替换它，类型要相同（《[程序](program.md#run-api)》 第 3 节）。要用不同的值跑，就读不同的源。
- `max_depth` 是嵌套调用的最多层数，默认 2000（《[程序](program.md#run-api)》 第 3 节）。
- **警告**不写到 stderr：`check` 给出，`Program.warnings`、`Session.warnings` 留着；`run` 丢掉它们。
- **输出口**：`output=` 是一个可调用对象时，它是这次运行的输出口（`Options::output`）：每次写到输出口调用它一次，给出写的文本（std 的 `print` 每次给出写的一行连同换行（`"a 1
"`））；不给时写到写的那一刻的 `sys.stderr`（`sys.stderr.write`），所以 `contextlib.redirect_stderr`、pytest 的 `capsys` 截得住。可调用对象或 `sys.stderr.write` 抛出的第一个异常在这次运行结束后抛出（运行不因它停下）。写的时候重新取得 GIL，所以释放了 GIL 的运行也能写（eggy1 的 `simplify` 的程序不 `print`）。
- 运行时失败（`assert`、递归层数、库函数的失败）也是 `Error`。

<a id="values"></a>
## 3. 值到 Python

程序的值、会话的值照 `Value` 的变体转成 Python 的值：

| Tenon | Python |
|---|---|
| `num`（载体 `word` 的值） | `int`，0 到 2^64 - 1（`0 - 1` 是 `18446744073709551615`） |
| `u8 u16 u32 i8 i16 i32 i64` | `int`，它的值：有符号的带符号（`-1i8` 是 `-1`，`255u8` 是 `255`）；核心存的是符号扩展的字，绑定按外部类型的 Rust 类型（`Registry::rust_type` 的 `TypeId` 是 `i8 i16 i32 i64 isize` 之一）把它读成有符号的数，不按名字 |
| `f64`、`f32`（载体 `float` 的值） | `float`，同一个值：`inf`、`-inf`、`nan`、`-0.0` 也照原样（`inf` 是 `math.inf`，`math.isnan(tenon.run("nan"))`） |
| `text` | `str` |
| `[X]` | `list` |
| 元组 | `tuple` |
| `X?` | none 是 `None`，`some v` 是 `v` 转成的值 |
| 别的和类型的值 | `Tagged(tag, value)`：`tag` 是标签名，`value` 是带的值转成的值，没有值的标签是 `None`；`==` 比较标签和值，Python 里也能做出（`Tagged("red")`）来比较 |
| 外部值（宿主的外部类型，载体 `obj`） | `Foreign`：不透明；`str(x)` 是它的 `show`，`repr(x)` 是 `<TYPE SHOW>`，`x == y` 是它的 `eq`（`Foreign::same`），`type_name` 是类型名；不能哈希。`tenonc python` 登记的库的类型（`rt::Held`）照源里的 `impl (show T)`、`impl (eq T)`，没写 `show` 时 `str(x)` 是类型名，没写 `eq` 时只有同一个值相等（《[宿主怎样登记](host.md#tenonc-tenon)》 第 10.1 节） |
| 函数值 | `Function`：不透明，不能调用 |

- 转换只看值，不看类型：`X?` 照标签认出，所以同名的标签 `none`、`some`（同结构的和类型就是 `X?`，《[和类型、case 和类型别名](sums.md)》）一样转；`X??` 的 `some none` 也是 `None`，和 none 分不出来。
- 文件里程序的值不能是函数值（检查错误，《[检查与警告](errors.md)》）；会话里可以，`feed` 给出 `Function`，它的类型在 `Session.shown`（`"num->num"`）。
- 值里有 `Rc`，不跨线程：`Program`、`Session`、`Foreign` 是 pyo3 的 `unsendable` 类，只能在做出它们的 Python 线程里用（别的线程用时 pyo3 报错）。每个线程的程序有自己的全局变量的值（《[宿主怎样登记](host.md)》 第 7 节）。

<a id="session"></a>
## 4. `Session`

`tenon_lang::Session`（《[交互式会话](repl.md)》 第 1 节）的 Python 接口，装着模块的库：

| 方法 | 给出 |
|---|---|
| `feed(text, output=None)` | 把 `text` 的项作为下一项读入、检查、执行，给出它的语句给出的值（第 3 节）；定义、导入、赋值给出 `None`。出错时 `Error`，会话回到这一项之前；`output` 同 `run` 的（第 2 节），只管这一次 |
| `load(path, output=None)` | 同 `:load`：`feed` 一个 `(import "PATH")`，读过的文件再读一遍 |
| `warnings`、`shown` | 上一次 `feed`、`load` 的警告（不含交互时没有意义的两种）和值照类型的 `show` 写出的文本（文本加引号，函数值是它的类型；没有值时 `None`） |
| `type_of(expr)` | 同 `:t`，类型的文本 |
| `info(name)` | 同 `:i` |
| `browse(module=None)` | 同 `:browse` |
| `show()` | 同 `:show` |
| `history` | 读入成功的项，同 `:save` 写出的 |
| `complete(prefix)` | 以 `prefix` 开头、程序看得见的名字，排好序 |

<a id="host-module"></a>
## 5. 宿主的模块

宿主编自己的扩展模块：一个 `crate-type = ["cdylib"]` 的 crate，依赖 `tenon-py`（`default-features = false`）、`tenon-lang` 和宿主的库，`#[pymodule]` 里先调 `tenon_py::module(m, libs)`，再加宿主自己的函数；`libs` 给出要装的全部库，按次序（`install`，《[宿主怎样登记](host.md#install)》 第 5 节），程序用 std 时 `tenon_lang::std::library()` 放在第一个，模块 `tenon` 给的就是只有它的一个：

```rust
#[pymodule]
#[pyo3(name = "eggy1")]
fn eggy1_module(m: &Bound<'_, PyModule>) -> PyResult<()> {
    tenon_py::module(m, || vec![tenon_lang::std::library(), eggy1::builtin_passes::library()])?;
    m.add_function(wrap_pyfunction!(simplify, m)?)?;
    Ok(())
}
```

- `module(m, libs)` 装上 `libs()` 给出的库（`tenon_lang::install`，失败时 `ImportError`），把第 2 节的名字加进 `m`；`Session()` 用 `libs()` 再给的库开始会话。类和 `Error` 的 `__module__` 都是 `tenon`。
- 宿主自己的函数报错用 `tenon_py::Error::new_err(msg)`，Python 里是模块的 `Error`。
- 宿主的 crate 依赖 `tenon-py` 时写 `default-features = false`：默认的 feature `module` 是模块 `tenon` 自己的 `#[pymodule]`，开着时它的 `PyInit_tenon` 也从宿主的扩展模块导出（Windows 的导出表里看得见），宿主的模块也叫 `tenon` 时两个符号冲突。
- 只用 Rust 库、宿主不写 Rust 时，`tenonc python` 生成整个 crate（《[用 Rust 库：tenonc](tenonc.md#tenonc-python)》 第 6.3 节）。
- 第一版不能用 Python 函数实现 `extern`。
