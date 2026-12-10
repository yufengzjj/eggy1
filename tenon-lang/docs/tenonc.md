# 用 Rust 库：tenonc

只写 Tenon 源码就能调用一个不认识 Tenon 的 Rust 库：一个**库的源**（`.tn` 文件）声明库的包、类型和函数，程序 `import` 它；`tenonc build` 把程序编译成 Rust，生成一个 crate（`Cargo.toml`、`main.rs`）并构建它，生成的代码按声明的路径直接调用库的函数；`tenonc tenon` 构建一个装了这些库的 `tenon`，在进程里运行同样的程序。库的代码一行不改，衔接的 Rust（依赖、参数和结果的转换、错误、登记）全由 `tenonc` 生成。

本文是使用者一侧：怎样声明一个库、Tenon 的类型接得上哪些 Rust 类型、两个命令。声明的写法见《[语言的模块](std.md#declarations)》 第 1 节，生成的代码和宿主的 `build.rs` 见《[宿主怎样登记](host.md#rust)》 第 10 节。完整的例子是测试 `tenon-lang/tenon-rust/tests/`：`plain-lib/`（不依赖 Tenon 的包）、`plain/plain.tn`（它的声明）、`plain/prog.tn`（调用它的程序）、`build.rs`（两个命令的测试）；`plain/unfit.tn` 是接不上的声明（第 3.3 节）。

<a id="example"></a>
## 1. 例子

```
# regex.tn：一个库的源，模块 regex
(crate "regex" "1")
(rust regex)

# 编译好的正则表达式，不比较、不打印。
(foreign @rust regex::Regex regex obj)
# 编译 p；写错时是运行时错误。
(extern @rust regex::Regex::new (compile p:text) regex)
# 1 where r matches somewhere in s, else 0.
(extern @rust regex::Regex::is_match (matches r:regex s:text) num)
# The number of groups of r, the whole match counted.
(extern @rust regex::Regex::captures_len (groups r:regex) num)
```

```
# prog.tn
(import "regex.tn")

r = (compile "a+b")
(print (matches r "xaab") (matches r "xb") (groups r))
(print (groups (compile "a(")))
```

`tenonc build prog.tn` 写出 crate `prog`（依赖 `regex = "1"` 和 `tenon-lang`），构建它，把可执行文件的路径写到 stdout；运行它写出 `1 0 1`，然后以 `error: regex.compile: regex parse error: ...`（`regex::Error` 的 `Display`，几行）结束，退出码 1。`tenonc tenon regex.tn` 构建 `tenon`，`tenon prog.tn` 在进程里写出同样的东西。

<a id="sources"></a>
## 2. 库的源

- 带 `(crate ...)` 或 `(rust ...)` 项的文件是库的源，模块名是文件名去掉 `.tn`；只有它能写 `extern`、`foreign`、`(rust ...)`、`(crate ...)`（《[名字和模块](modules.md#import)》 第 3 节）。程序和别的源照常 `(import "regex.tn")`（按导入它的文件所在的目录找），导入链上的库的源都算进来。
- `(crate "NAME" "VERSION")`、`(crate "NAME" @path "DIR" ["VERSION"])`：库的 Rust 包，写进生成的 crate 的 `Cargo.toml`（《[语言的模块](std.md#crates)》 第 1 节）。
- `(rust MODULE)` 给出 `extern` 和 `foreign` 默认的 Rust 路径 `MODULE::NAME`；`@rust PATH` 给一项另写路径（《[语言的模块](std.md#rust-paths)》 第 1 节）。方法和关联函数照 Rust 的完整路径写，`self` 是第一个参数：`@rust regex::Regex::is_match`（`&self`）、`plain_lib::Point::moved`（`self`，拿走）、`plain_lib::Point::new`。泛型函数在路径上写出类型实参：`@rust plain_lib::shapes::chars_of::<&str>`（`::<...>` 里不能有空白和括号）。
- `(foreign @rust PATH NAME obj)`：库的类型（第 4 节）。库也可以直接用 std 的类型：`num`、`u8`……`i64`、`f64`、`f32`、`text`、`[X]`、`X?`、元组。
- 库的源里可以写 `def`，同普通的模块。

<a id="types"></a>
## 3. 类型和 Rust 的形状

`extern` 照 Tenon 的类型声明参数和结果，rustc 按库函数的签名选出转换（生成的代码经 `rt::Pass`、`rt::Given` 交参数，经 `rt::Back` 收结果，《[宿主怎样登记](host.md#host-calls)》 第 10.6 节）；签名接不上时，构建生成的 crate 失败，`tenonc` 把 rustc 的错误对回 `extern` 项，每项每个原因写一行（第 [3.3](#unfit) 节）。

<a id="params"></a>
### 3.1 参数

| 声明的类型 | 库函数可以收的 Rust 类型 |
|---|---|
| `num` | `u64`、`&u64`；`usize`、`isize`、`u32`、`bool`（按 `as` 截取，`bool` 不是 0 为真，`isize` 的负数是它的位模式） |
| `u8`……`i64`、`f64`、`f32` | 同名的 Rust 类型、它的引用 |
| `text` | `&str`、`String`、`&String`、`Box<str>`、`Cow<str>`、`&Path`、`PathBuf`、`&[u8]`、`Vec<u8>`、`Arc<str>`、`&Arc<str>` |
| `text?` | `Option<&str>`、`Option<String>`、`Option<&Path>`、`Option<PathBuf>`、`Option<Arc<str>>`、`Option<&Arc<str>>` |
| `[text]` | `Vec<&str>`、`Vec<String>`、`Vec<PathBuf>`、`&[&str]`、`&[String]`、`Vec<Arc<str>>`、`&[Arc<str>]` |
| `[num]` | `Vec<u64>`、`&[u64]`，`usize`、`isize`、`u32`、`bool` 的 `Vec` 和切片 |
| `num?` | `Option<u64>`、`Option<&u64>`，`usize`、`isize`、`u32`、`bool` 的 `Option` |
| 别的 `[X]`、`X?` | `Vec<X>`、`&[X]`、`&Vec<X>`；`Option<X>`、`Option<&X>`（`X` 是第 4 节以外的类型的 Rust 类型） |
| 库的类型 `T`（第 4 节） | `&T`、`T`；`[T]`：`Vec<&T>`、`Vec<T>`、`&[T]`；`T?`：`Option<&T>`、`Option<T>` |
| 元组 | 元组，每个位置照上表 |

<a id="results"></a>
### 3.2 结果

| 声明的类型 | 库函数可以给出的 Rust 类型 |
|---|---|
| `num` | `u64`、`usize`、`isize`、`u32`、`bool`，和它们的 `Option`（`num?`）、`Vec`（`[num]`） |
| `u8`……`i64`、`f64`、`f32` | 同名的 Rust 类型 |
| `text` | `String`、`&'static str`、`Box<str>`、`Cow<'static, str>`、`PathBuf`（不是 UTF-8 的部分按 `to_string_lossy` 换）、`Arc<str>` |
| `text?`、`[text]` | `String`、`&'static str`、`PathBuf` 的 `Option`、`Vec`；`Arc<str>` 的 |
| 库的类型 `T` | `T`、`Option<T>`（`T?`）、`Vec<T>`（`[T]`） |
| 元组 | 元组，每个位置照上表 |
| 不声明结果 | `()` |

<a id="errors"></a>
- 库函数给出 `Result<T, E>`（`E: Display`，库自己的错误类型）时，`extern` 照 `T` 声明结果（`Result<(), E>` 不声明结果）；`Err(e)` 是运行时错误，消息是 `extern` 的全名加 `e` 的 `Display`：`plain.parse: invalid digit found in string`（《[语言的模块](std.md#crates)》 第 1 节）。
- 声明不说 Rust 的类型，同一个 Tenon 类型可以接几种：`(extern (vowels s:text) num)` 的库函数可以是 `fn vowels(s: &str) -> usize`，也可以是 `fn vowels(s: String) -> u64`。

<a id="unfit"></a>
### 3.3 接不上的签名

rustc 在生成的调用库函数的代码里报的错误，`tenonc` 写成 `error: M.NAME: the Rust function PATH does not fit the declaration (NAME PARAM:TYPE ...) RESULT: 原因`，同一项同一原因只写一次，rustc 自己的消息不再写出；原因是：

| 原因 | 库函数 |
|---|---|
| `` there is no such Rust function (...) `` | 路径上没有这个函数 |
| `` its parameter for x:num is `&mut u64`; `&mut` parameters are not supported `` | 收 `&mut` |
| `` its parameter for x:text is `&dyn Display`; trait objects are not supported `` | 收或给 trait 对象 |
| `` its parameter for f:num->num is a Rust closure (`impl Fn`); callbacks are not supported `` | 收闭包 |
| `` it gives `impl Iterator<..>`; iterators are not supported `` | 给迭代器 |
| `` it is generic: write its type arguments on the path ...; `impl Trait` parameters are not supported `` | 泛型，路径上没写类型实参；参数位置的 `impl Trait` |
| `` its result borrows a parameter, which is not supported (...) `` | 给出借自参数的值 |
| `` the number of its parameters is not the declaration's N (...) `` | 参数个数不同 |
| `` its parameter for s:num is `&str`, which the value is not passed as `` | 第 3.1 节的表以外的参数 |
| `` it gives `Vec<(String, usize)>`, which is not taken as [(text, num)] `` | 第 3.2 节的表以外的结果 |
| rustc 的消息 | 别的 |

别处的错误（库自己的 crate 编不过等）照 rustc 写出。最后一行是 `cargo build of DIR failed: N errors`，`N` 是写出的错误数。`tenonc tenon`、`tenonc python` 的登记代码也一样。

<a id="library-types"></a>
## 4. 库的类型

- `(foreign @rust PATH NAME obj)` 声明库的一个 Rust 类型，它不必实现 `Clone`，也不必认识 Tenon。编译后的代码把它的值存在 `Rc` 里，进程里存同一个 `Rc`（`rt::Held`）。
- 库函数收 `&T` 时借；收 `T` 时取出值，只在程序**最后一次**用到这个值时取得到：程序之后还读它（全局变量、之后还用的变量、列表里还被持有的元素）时是运行时错误 `M.NAME takes its argument, which the program still holds: a value of a type held in an Rc is taken only at its last use`。`[T]` 交给 `Vec<T>`、`&[T]` 也要取出每个元素（`&[T]` 要连续的 `T`），`Vec<&T>` 只借。元组里的这种值只能借。
  ```
  (def (bumped n) (t = (tally n) |> (count (bump (bump t)))))
  (print (bumped 3))            # 5：局部变量 t 最后一次用到时移进 bump，bump 的结果直接交给下一个 bump
  t = (tally 1)
  (print (count (bump t)))      # 全局变量 t 一直持有它：plain.bump takes its argument, which the program still holds: ...
  ```
  （`plain.tn` 的 `tally`、`count(&Tally)`、`bump(Tally) -> Tally`。）
- 存在全局变量里的这种值，宿主读不到（`Global::value`，《[宿主怎样登记](host.md)》 第 8 节）。
- 比较、写出只经 `eq`、`show` 的实现（第 5 节）；不写就不能比较、打印（检查错误）。
- `@clone`（`(foreign @clone @rust PATH NAME obj)`）是给认识 Tenon 的宿主的：它的类型实现了 `Foreign + Clone`，编译后的代码直接存、按 `Clone` 复制（《[语言的模块](std.md#foreign-declarations)》 第 1.1 节）。不认识 Tenon 的库不写它。

<a id="traits"></a>
## 5. 比较和打印

类型实现了 `PartialEq`、`Display`、`Debug` 的，`impl` 的 `extern` 指向 rt 的泛型函数，库不写代码：

```
(impl (eq point) (extern @rust tenon_lang::rt::eq @pure (== p:point q:point) num))
(impl (show point) (extern @rust tenon_lang::rt::display @pure (show p:point) text))
(impl (show shape) (extern @rust tenon_lang::rt::debug @pure (show s:shape) text))
```

trait 的方法是 `@pure` 的，实现的 `extern` 也要写 `@pure`。有了 `eq`，列表的 `distinct`、`==` 都能用于这个类型（《[trait 和实现](traits.md#builtin-traits)》 第 7 节）。

<a id="commands"></a>
## 6. 命令

<a id="tenonc-build"></a>
### 6.1 `tenonc build`

`tenonc build FILE.tn [-o DIR] [--debug]` 把程序编成一个 crate 并构建它：

- 找出 `FILE` 导入的库的源（经它导入的文件导入的也算），每个装成一个只有声明的库，和 std 一起装上，再读、查程序；程序文件自己不能是库的源。
- 写 `DIR/Cargo.toml`：包名是程序的模块名，`edition = "2024"`；依赖 `tenon-lang`（path 依赖，指向构建这个 `tenonc` 的源码树）和各库的 `(crate ...)`（`@path` 写成绝对路径；同一个包名几个库写得不同时报 `crate "NAME" is declared differently by A and B`）；自带 `[workspace]`；`[profile.release] lto = "thin"`。写 `DIR/src/main.rs`：运行程序，值照它的 `show` 写到 stdout，错误写成 `error: ...` 到 stderr、退出码 1，同 `tenon`。
- 在 `DIR` 里跑 `cargo build --release`（`--debug` 不加 `--release`；cargo 取环境变量 `CARGO`，没有时 `cargo`；它的输出写到 stderr），成功时把可执行文件的路径写到 stdout（`CARGO_TARGET_DIR` 或 `DIR/target` 下的 `release`、`debug`，名字是包名）。`-o` 省略时 `DIR` 是当前目录下的包名。cargo 失败时报 `cargo build of DIR failed`（rustc 报了错误时加 `: N errors`，第 [3.3](#unfit) 节）。
- `tenonc FILE.tn [-o OUT.rs] [--ir] [--main]` 同样装上库，只写出程序的 Rust 模块（`--main`：`main.rs`；`--ir`：IR），不建 crate（《[宿主怎样登记](host.md#rust)》 第 10.1 节）。

<a id="tenonc-tenon"></a>
### 6.2 `tenonc tenon`

`tenonc tenon FILE.tn ... [--name NAME] [-o DIR] [--debug]` 构建一个装了 std 和这些库的 `tenon`，在进程里运行调用它们的程序：

- 库是每个 `FILE` 自己（它是库的源时）和它导入的库的源，同一个文件一次；一个都没有时报 `FILE ... declare and import no library source (a file with (crate ...) or (rust ...))`。
- crate 和可执行文件叫 `NAME`，省略时 `tenon`（只能有 ASCII 字母、数字、`-`、`_`）；`-o` 省略时 `DIR` 是当前目录下的 `NAME`；`Cargo.toml`、构建、输出同 `tenonc build`。
- 它的用法同 `tenon`：`NAME FILE`、`-e SOURCE`、`-`、`repl`（`shell::main`，《[宿主怎样登记](host.md)》 第 6 节）。程序按文件（`(import "regex.tn")`，按规范路径认出）或按模块名（`(import "regex")`）导入这些库，读到的是装上的那份源；改了库的源要重新构建。
- 每个库函数在进程里由生成的包装函数调用：值换成编译后的类型，再照编译后的代码调用，所以结果、库的错误、第 4 节的"仍被持有"和编译后的一样（《[宿主怎样登记](host.md#tenonc-tenon)》 第 10.1 节）。进程里不支持的签名在构建时报 `... does not run in process`（第 7 节）。
- 没有装库的 `tenon`、Python 的模块导入库的源时报 `import "regex.tn": it declares a Rust library ((crate ...) or (rust ...)); only a program compiled by tenonc build, or run by the tenon tenonc tenon builds with it, imports it`。

<a id="tenonc-python"></a>
### 6.3 `tenonc python`

`tenonc python FILE.tn ... [--name NAME] [-o DIR] [--debug]` 构建一个装了 std 和这些库的 Python 模块，用法同模块 `tenon`（《[Python 绑定](python.md#api)》 第 2 节）：

- 库、登记的代码、进程里的调用同 `tenonc tenon`（第 6.2 节）。
- 模块和 crate 叫 `NAME`，省略时 `tenon`。`NAME` 只能有 ASCII 字母、数字、`_`，不以数字开头。同一个 virtualenv 里已经装了模块 `tenon` 时，要写 `--name`。
- `DIR` 里写 `Cargo.toml`、`src/lib.rs`、`build.rs`、`pyproject.toml`：
  - `Cargo.toml` 和 `tenonc build` 的一样，另外是 `cdylib`，并依赖 `tenon-py`（path 依赖，`default-features = false`，开 `extension-module`）和 `pyo3`（`abi3-py38`）。
  - `src/lib.rs` 是登记的代码加上 `#[pymodule]`：`tenon_py::module(m, || vec![std::library(), library_M(), ...])`。
  - `build.rs` 加上 macOS 链接扩展模块要的参数（`pyo3_build_config::add_extension_module_link_args`）。
- 用 `cargo build --release` 构建（`--debug` 时不加 `--release`），不需要 maturin。构建好的库复制成 `DIR/NAME.pyd`（Windows）或 `DIR/NAME.abi3.so`，路径写到 stdout。把 `DIR` 放进 `sys.path` 就能 `import NAME`；要 wheel 时在 `DIR` 里跑 `maturin build --release`（`pyproject.toml` 已经写好）。
- 测试：`tenon-lang/tenon-py/tests/test_tenonc.py`（`python -I scripts/py-tests.py --tenon`）。

<a id="unsupported"></a>
## 7. 不支持的

- 回调（`impl Fn` 参数）、`&mut` 参数、返回迭代器、返回借自参数的值、trait 对象：没有对应的声明，构建时报出是哪一项（第 [3.3](#unfit) 节）。返回借自 `&str` 参数的 `&str`（`fn f(s: &str) -> &str`）可以，结果在调用后马上复制。
- 参数位置的 `impl Trait`（`fn f(s: impl AsRef<str>)`）：写不出类型实参，构建时报 `it is generic: ...`。写成泛型参数的（`fn f<S: AsRef<str>>(s: S)`）在路径上写出实参。
- 更深的嵌套：第 3 节的表以外的形状（`Vec<(String, usize)>`、`Option<Vec<String>>`）。
- 库的类型收 `T` 的参数在值共享时不按 `Clone` 复制，一律报错（第 4 节）。
- 只在 `tenonc tenon` 里：载体不是 `obj` 或带类型参数的库的类型、带约束的函数、函数参数、`@tail`、`...` 参数、`X?` 以外的和类型。
