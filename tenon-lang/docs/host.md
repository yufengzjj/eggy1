# 宿主怎样登记

语言（crate `tenon-lang`，目录 `tenon-lang/`）不依赖任何宿主：它的内置函数、外部类型和每个程序都打开的模块都由**宿主**登记，它自己的（`std`）也由宿主同自己的库一起装上。`tenon-lang` 的测试有两个宿主：语言文件的测试和 `tests/host.rs` 登记玩具宿主 `toy`（`tenon-lang/tests/toy/`：`mod.rs` 和源 `sym.tn`、`toy.tn`），要用内部的单元测试登记 `table`（`tenon-lang/src/tests/table.rs`）。本文的例子取自玩具宿主。宿主把自己的源和 Rust 代码做成一个 `Library`，进程开头 `install` 一次；之后 `Program`、`run`、`execute` 读、查、跑的程序都看得见它们。`extern` 一侧的写法（声明、类型、`@pure`、运算符）见《[语言的模块](std.md#declarations)》 第 1 节，本文是 Rust 一侧。

## 1. 公开的名字

`tenon-lang` 的子模块除了 `shell`、`rt`（编译成 Rust 的代码用的运行时，第 10 节）、`std`（std 的登记 `std::library()` 和它的源声明的 Rust 函数，《[语言的模块](std.md#rt)》 第 1.2 节）、`ir`（检查后的程序的中间形式）和 `testing`（feature `testing`）都是 `pub(crate)`；宿主只用 `tenon-lang/src/lib.rs` 用 `pub use` 公开的名字，写成 `tenon_lang::NAME`（`tenon_lang::Library`、`tenon_lang::Value`），crate 的边界由编译器保证。要用内部的测试放在 `tenon-lang/src/tests/`。std 的 Rust 代码（`tenon-lang/src/std/`）同宿主一样只用公开的名字：扫描测试 `tenon-lang/src/tests/std_surface.rs`（`std_uses_only_the_public_surface`）找 std 用到的不公开的接口（经路径读的 `MODULE::NAME`，类型的项 `TYPE::NAME`；方法按名字找，接收者的类型写在 std 里时只算那个类型的），找到一个就失败；公开的模块 `rt` 里只算它的 `pub` 项（`pub(crate)` 的不算公开），`std` 用到别的就失败。所以 std 拆成单独的 crate 时核心不用再公开什么。

公开的名字按用途分：

| 用途 | 名字 |
|---|---|
| 登记 | `Library`（`Library::declared` 见第 2.3 节）、`Named`（`typed!` 给出）、`install`、`check`、`installed`、`Registry`、`Start`、`Global` |
| 有类型的宿主函数 | `Cx`、`Step`、`Cond`、`RunStep`、`RunCond`、`TailParam`、`Tail`、`HostArg`、`HostRet`、`Native`、`Data`、`Shape`；字典 `RunDict`、`DictArgs`、`Apply`、`RunApply`、`EachArg` |
| 原生代码 | `NativeFn`、`Typed`、`Fun`、`NativeCall`、`Builtin`、`Value`、`Error` |
| 值和 Rust 类型 | `Foreign`、`Obj`、`Carrier`、`Rep`、`RepRef`、`Arg`、`Ret` |
| 运行 | `Program`、`Compiled`、`run`、`execute`、`execute_then`、`Options`、`Outcome`、`Ran`；交互式会话 `Session`、`Reply` |
| 视图 | `Expr`、`Module` |
| 签名 | `Sig`、`Param`、`Ty` |
| 名字 | `Sym`、`Full` |
| 文本 | `quoted`；时钟是 std 的 `tenon_lang::std::time::clock_ns` |
| 命令行和测试 | `shell::main`；`testing::{lang_files, LangFiles, golden, Golden}`（feature `testing`） |

**名字**：语言里的名字都驻留：每个进程一张名字表，每个不同的名字一个号，`Sym`（`Copy`，按号比较、哈希）；登记的源里的名字（`&'static str`）不复制，别的文本每个不同的名字复制一次。`Sym` 当 `&str` 用（`Deref<Target = str>`、`as_str()`、`AsRef<str>`），能和 `&str`、`str` 比较（`b.module == "toy"`），`Display` 写出文本，按文本排序（`Ord`），`Sym::of(s)`、`Sym::of_static(s)` 驻留（加锁），`Sym::find(s)` 只查；`Sym::EMPTY`（`Default`）是空名，名字表建立时先放进一组常用的名字，它们的号是常量，取用不加锁。`Sig::doc`（声明前的注释行）是 `Arc<str>`，复制签名时共享。`Ty` 可以哈希，同 `==` 一样不看提示（和类型只按标签）。`Full` 是全名，模块和名字两个 `Sym`（`module()`、`name()`），`Display` 写成 `M.n`，`Full::of_text`、`Full::find` 从这样的文本得到。公开的声明里的名字都是它们：`Sig` 的 `name`、`module`（`Sig::full_name()` 是 `Full`），`Param` 的 `name`，`Builtin` 的 `name`、`module`，`Ty::foreign_name()`，`Sig::wheres` 里 trait 的 `name`、`module`（`full_name()`）和它的 Rust trait 的路径、方法名，外部类型的 `name`、`module`、`params`，`RustType` 的 `name`。`tenon_lang::ir` 里的名字也是：全局变量、函数、局部变量、trait、方法和内置函数的名字是 `Sym` 或 `Full`，Rust 路径是 `Sym`。

宏 `rust_path!`、`typed!`、`run_dict!` 由 `#[macro_export]` 放在 crate 的根上（宿主写 `tenon_lang::typed!`）。

## 2. `Library`

`Library::new(name)` 是一个名为 `name` 的空库；下面的方法都返回 `&mut Library`，可以连着写。语言自己的模块也是这样一个库，`tenon_lang::std::library()`，宿主要用时同自己的库一起交给 `install`（第 5 节）。玩具宿主的（`tenon-lang/tests/toy/mod.rs`，有删节）：

```rust
pub fn library() -> Library {
    let mut l = Library::new("toy");
    l.source("sym", include_str!("sym.tn"), "the toy host's element type");
    l.source("toy", include_str!("toy.tn"), "the toy host's library");
    l.opens("sym");
    l.foreign::<Sym>(tenon_lang::rust_path!(Sym)).foreign::<Tally>(tenon_lang::rust_path!(Tally));
    l.typed("sym.size", typed!(size));
    l.typed("sym.(show sym).show", typed!(show_sym));
    l.typed("toy.tally", typed!(tally));
    l.typed("toy.scopes", typed!(scopes));
    l.typed("toy.scope", typed!(scope));
    l.typed("toy.memo", typed!(memo));
    l.typed("toy.skip", typed!(skip::<Value>));
    l.typed("toy.alt", typed!(alt::<Value>));
    l.on_start(start);
    l
}
```

### 2.1 源、打开的模块、外部类型

- `source(module, text, about)`：模块 `module` 的源文本 `text`（一般是 `include_str!`），按登记的顺序读；`about` 是几个字的说明，列出模块时（`Module::about`，第 9 节）写在模块名旁边。源里只读 `foreign`、`trait`、`type`、`extern`、`impl`、`(infix ...)`、`(prefix ...)`、`(literal ...)` 项和定义（也包括 `@junction`、`@convert` 的 `def`）（《[语言的模块](std.md#declarations)》 第 1、1.1 节）。库给字面量一个类型时写 `(literal integer SUFFIX MODULE.FN)` 或 `(literal string TYPE MODULE.FN)`（《[词法和语法](syntax.md#literals)》 第 8 节），`FN` 是 `@pure` 的 `extern`，唯一的参数写 `@literal NAME`、不写类型，代码收 `&str`（`Shape::Str`，`install` 核对），给出 `TYPE` 的值或 `Result`：玩具宿主的 `(literal integer s toy.sym_of)`、`(extern @pure (sym_of @literal digits) sym)`、`fn sym_of(digits: &str) -> Result<Sym, Error>`，数字串照写的样子给（`"0x1f"`），范围由它查。
- `source_file(module, path, text)`：同 `source`，`text` 读自文件 `path`（记下它的规范路径；`about` 是空的）：`(import "...")` 导入这个文件时读这个登记的源（《[模块和名字](modules.md#import)》 第 3 节），源里 `(crate ...)` 的 `@path` 相对这个文件的目录。`tenon_rust::file_libraries` 这样登记程序导入的库的源。
- `opens(module)`：每个程序都打开 `module`，它必须是本库的一个源（`toy` 打开 `sym`）。别的源由程序 `(import "NAME")` 读入（`(import "toy")`）；每个程序都打开的不能导入。
- `carried::<T>(name, path, carrier)`：外部类型 `name` 的值由 Rust 类型 `T` 存，载体是 `carrier`（`float`、`str`、`seq`、`obj` 都可以；`word` 的由下面的 `word` 登记，`carried` 给 `word` 是 `install` 的错误，第 5 节）。`word::<T>(name, path)`：载体 `word` 的外部类型 `name` 的值由整数类型 `T`（`T: rt::Word`）存；不带后缀的整数字面量（`(literal integer name)`）的值是它截到 `T` 的位宽的位模式（`as`，有符号的符号扩展：`T` 是 `u32` 时 `0x100000005` 是 5），进程里和编译后一样。`foreign::<T>(path)` 是 `carried::<T>(T::NAME, path, Carrier::Obj)`：外部类型 `T::NAME` 的值由 Rust 类型 `T` 存，载体 `obj`；`path` 是 `T` 的 Rust 路径，明确写出（`rust_path!(Sym)`，在测试 `lang_files` 的模块 `toy` 里得 `lang_files::toy::Sym`），不用 `std::any::type_name`（它的写法不保证稳定）。登记的源里同时要有 `(foreign NAME obj)` 项，它的 Rust 路径（`@rust PATH` 或 `(rust MODULE)` 的 `MODULE::NAME`，《[语言的模块](std.md#rust-paths)》 第 1 节）要和 `path` 相同（玩具宿主写 `(foreign @rust crate::toy::Sym sym obj)`）。std 也经同一条路（`word`、`carried`）登记 `num`（`u64`，`word`）、`f64`（`f64`，`float`）、`u8 u16 u32 i8 i16 i32 i64`（同名的 Rust 类型，`word`）、`f32`（`f32`，`float`）、`text`（`std::sync::Arc<str>`，`str`）、`array`（`std::vec::Vec<a>`，`seq`，参数的字母代表参数的 Rust 类型）。`TypeId` 只对 `obj` 的类型核对（第 5 节），`seq` 的类型登记的是任何一个元素类型的 `Vec`（std 的是 `Vec<Value>`）。`Registry::rust_type(name)` 给出外部类型 `name`（`Sym`）登记的 `TypeId`、路径和载体。`Registry::rust_path(sig)` 给出一个 `extern` 项声明的 Rust 路径。`Registry::crates()` 给出各源的 `(crate ...)` 项（《[语言的模块](std.md#crates)》 第 1 节），按源和项的次序：`Crate { module, name, version, path }`，`path` 是 `@path` 的目录，源读自文件时已接在文件的目录后面。

### 2.2 代码

每个 `extern` 项（`impl` 的 `extern` 方法也是）的代码按**全名**登记：`"sym.size"`、`"toy.memo"`、方法写 `"sym.(show sym).show"`、`"toy.(show tally).show"`（模块、`.`、`(TRAIT 类型)`、`.`、方法名）。短名不认：登记 `"f"` 而源声明的是 `t1.f` 时报 `the code of f is registered, and its sources declare no extern f`。写在操作数前的运算符（`@prefix`，《[函数定义](functions.md#def)》 第 1 节）登记为 `"@prefix num.!"`，同一个模块可以另有同名的中缀运算符 `"num.!"`；运算符的 `extern` 必须写 `@rust PATH`。

- `has_code(full)`、`has_type(name)`：这个库是否已登记了全名 `full` 的项的代码、外部类型 `name` 的 Rust 类型；生成的登记代码只登记宿主还没登记的（第 10.2 节）。
- `typed(full, typed!(f))`：有类型的宿主函数 `f`（第 3 节）；`full` 是 `&'static str`（字面量或 `concat!`），驻留时不复制；`f` 的路径要是它的项声明的 Rust 路径（第 5 节）。这是登记代码的唯一方法，std 也用它，运算符的代码也是（`num` 的 `eq`、`ord`、`arith` 的实现和 `!`）。

时限不归语言管：要限时的宿主在自己的函数里查（玩具宿主的 `upper`、`best`、`memo`……、mba 的 pass 和组合子开头 `if past() { return ...; }`，把最后一个参数的值作成结果类型的值给出：原样、它的 `some` 或只有它的列表）。
- `on_start(f)`：每次程序开始运行、第一步之前调用 `f(&Start)`：进程里运行的（`execute`、`Session` 的每一项，第 6 节），和装了这个库的进程里编译成 Rust 的程序（生成的 `run_with`，第 10 节）；一个库至多一个。玩具宿主在这里找到 `toy.time_limit`、清空它的缓存和计数（第 8 节）。

### 2.3 只有声明的库

`Library::declared(name)` 是一个只登记源和 `opens` 的库，没有代码、没有外部类型的 Rust 类型：装了它的进程能读入、检查、降低（`tenon_lang::ir`）程序，不能运行。用处是构建时的工具（`build.rs`）在没有宿主代码的进程里读宿主的源。它的每个 `extern`（`impl` 的方法也是）的代码是"只有声明"（运行到时报 `NAME is declared without code, which a program read to be lowered does not run`）；给它登记代码或 Rust 类型是错误（`library mba is declared without code, and the code of mba.f is registered`、`... and a Rust type is registered for term`）。下一节表里依赖代码的检查对它不做：每个 `extern` 都有代码、每个 `foreign` 项都有 Rust 类型、代码合声明（`@tail` 和给出 `Tail` 的代码、`Typed` 的参数和结果的形状、Rust 路径）。读入、检查都不跑宿主的代码：字面量的转换函数在程序开始运行时才调用（《[词法和语法](syntax.md#literals)》 第 8 节），所以只有声明的库的程序照样能降低、编译成 Rust。IR 的内置函数调用（`ir::Callee::host`，`ir::callee(builtin)` 给出一个内置函数的）在这里也有 Rust 路径，取自它的项声明的（`@rust PATH` 或 `(rust MODULE)` 的 `MODULE::NAME`），`build.rs` 不用宿主的代码就知道每个 `extern` 调用哪个函数；参数的形状、借用还是拿走、要不要 `cx` 只有代码才知道，这时 `HostFn::sig` 是 `None`。

宏：

- `rust_path!(p)`：写在哪个模块里，就给出那个模块的路径接上 `p`（`concat!(module_path!(), "::", stringify!(p))`）；`p` 以 `crate::` 开头时是这个 crate 的名字接上其余部分（mba 的 `rust_path!(crate::counter::Counter::new)` 得 `eggy1::counter::Counter::new`）。在测试 `lang_files` 的模块 `toy` 里写 `rust_path!(Sym)` 得 `lang_files::toy::Sym`。从别处引入的名字要写成 `crate::` 开头的完整路径，否则得到的是登记处的路径，和项声明的对不上。
- `typed!(f)`：`Named { f, path: rust_path!(f) }`，函数和它的路径，交给 `typed` 或 `NativeFn::of`。泛型的函数写出登记时的类型参数（`typed!(skip::<Value>)`）；比较路径时不看它们。

## 3. `NativeFn`

一个内置函数的 Rust 代码（crate 里面的形状）：`Fn(&Call, Last) -> Result<Value, Error>`，`Send + Sync`。`Call` 是这次调用（第 4 节）；`Last` 是声明的最后一个参数的类型的一个值（`Last::Own(Value)` 或 `Last::Ref(&Value)`，`get()` 借用，`value()` 取走；没有最后一个参数的声明拿到 `Value::Nothing`）；结果是声明的结果类型的值。值怎样交给最后一个参数（经哪个 `@junction`、`@convert` 定义）检查时已经定好（《[求值](evaluation.md#junctions)》 第 3 节），代码只看到声明的类型的值；它不再判断类型，`Value` 的变体不对时是 `unreachable!`。

每个 `extern` 的代码（std 的也是）都由有类型的宿主函数做出，别的做法只在 crate 里面：

| 做法 | 写法 | 有 `Typed` |
|---|---|---|
| `NativeFn::of(typed!(f))` | 有类型的宿主函数（下面），`Library::typed` 登记的就是它 | 有 |
| `NativeFn::new(f)`（crate 里面） | `f: Fn(&Call, Last) -> Result<Value, Error>`：读程序时做的标签的构造函数 | 没有 |
| `NativeFn::with_typed(f, typed)`（crate 里面） | `new`，再带上它运行的 Rust 函数的 `Typed`（`NativeFn::of` 由不给出 `Tail` 的函数做的就是它） | 有 |
| `NativeFn::with_tail(choose, typed)`（crate 里面） | 声明带 `@tail` 参数的：`choose` 给出调哪个参数、交什么值（`NativeFn::of` 给出 `Tail` 的函数做的就是它） | 有 |

宿主的函数写成**有类型的 Rust 函数**，同一份给进程里运行的代码和编译成 Rust 的代码用；`NativeFn::of` 在登记时由它做出进程里运行要的代码。参数依次是：要用时第一个是运行的上下文 `cx: &Cx`（不占声明的参数），然后是签名的每个约束一个字典（下面的"字典"，也不占声明的参数），然后是声明的参数，最后一个是声明的最后一个参数；结果按 `Ret` 转成值（第 7 节），声明带 `@tail` 参数的给出 `Tail`（下面）。声明的参数的种类和 Rust 参数：

| 声明的参数 | Rust 参数 | 派生的代码怎样给 |
|---|---|---|
| 值 `x:num`、`text`、`[X]`、`X?`、元组、外部类型 | `Arg`：`u64`、`&str`、`&Sym`、`Vec<Sym>`、`Option<A>`、`(A, B)`…… | 读 `Call::values` 里求好的值 |
| 函数 `p:[sym]->[sym]` | `&S`，`S: Step<Vec<Sym>, Vec<Sym>>`（泛型的类型参数，每个函数参数一个） | `&RunStep<Vec<Sym>, Vec<Sym>>`：`call(cx, x)` 把 `x` 转成值、经 `cx` 的调用运行这个参数、结果转回 `B` |
| 条件 `c:[sym]->num` | `&C`，`C: Cond<Vec<Sym>>` | `&RunCond<Vec<Sym>>`：`holds(cx, &x)` 经条件的代码求，失败时给出 `Err`（不像 `Call::holds` 给 0 再记下） |
| `p:X->Y...` | `&[S]`，`S: Step<X, Y>` | 从它的位置到写出的最后一个实参，各一个 `RunStep` |
| `@tail p:X->Y` | `TailParam<X>` | 参数的位置；`p.on(x)` 给出 `Tail<X>` |
| 运行的上下文 | `cx: &Cx`，只写在第一个 | 调用所在的运行的 `Cx`（第 4 节） |
| 约束 `where a: TRAIT` | `&E`，`E: TRAIT<A>`（泛型的类型参数），紧接在 `cx` 之后，每个约束一个 | 进程里是 `&RunDict`：调用传的这个约束的字典 |
| 每个实参各有类型的 `x:a...`（`print`） | `&[&dyn Apply<R>]`，作最后一个参数 | 每个实参连同它的类型的字典一个 `RunApply`；没写实参时是收到的值 |

最后一个参数取值的方式同值参数，`Value`、`Vec<Value>` 把最后一个参数的值拿走而不复制（`typed!(skip::<Value>)`、std 的 `id`）。一个函数至多二十个参数（不算 `cx`）。函数参数同字典（下面），是泛型的类型参数：两个函数参数各用一个类型参数（`retry<C, P, Q>`），因为编译成 Rust 的代码给每个实参一个自己的闭包类型；`p...` 的实参是一个类型 `S` 的切片。登记时把它们实例化在核心的 `RunStep<A, B>`、`RunCond<A>` 上：`typed!(retry::<RunCond<Vec<Sym>>, Syms, Syms>)`（`type Syms = RunStep<Vec<Sym>, Vec<Sym>>`）。`RunStep`、`RunCond` 只记参数的位置，不带调用的生命期：它们经宿主函数收到的 `cx` 找到这次调用（下面第 4 节），所以调用函数参数的宿主函数取 `cx`。编译成 Rust 的代码不经 `NativeFn`，按项声明的 Rust 路径直接调用同一个函数，只读声明，不读 `Typed`（第 10.6 节）；它交的函数参数是生成的闭包，rustc 把宿主函数在闭包的类型上单态化，逐个元素的调用是直接调用；`Step::id` 给的号和进程里的不同，哪些有号、哪些相等相同。`Step` 的 `A`、`B` 和 `Cond`、`TailParam`、`Tail` 的 `A` 是 `Data` 的类型：有 `Rep` 的类型、`Value`、`Vec<Value>`。玩具宿主的几个：

```rust
l.typed("sym.size", typed!(size));     // (extern @pure (size s:sym) num)，fn size(s: &Sym) -> usize
l.typed("toy.tally", typed!(tally));   // (extern (tally n:num from:tally) tally)，fn tally(n: u64, from: &Tally) -> Tally
l.typed("toy.scopes", typed!(scopes)); // (extern (scopes) num)，fn scopes(cx: &Cx) -> u64
l.typed("toy.best", typed!(best::<Syms>)); // (extern (best k:num p:[sym]->[sym]... g:[sym]) [sym])
                                       // fn best<S: Step<Vec<Sym>, Vec<Sym>>>(cx: &Cx, k: usize, ps: &[S], g: Vec<Sym>) -> Result<Vec<Sym>, Error>
l.typed("toy.retry", typed!(retry::<RunCond<Vec<Sym>>, Syms, Syms>));
                                       // fn retry<C: Cond<Vec<Sym>>, P: Step<Vec<Sym>, Vec<Sym>>, Q: Step<Vec<Sym>, Vec<Sym>>>
                                       //     (cx: &Cx, c: &C, a: &P, b: &Q, g: Vec<Sym>) -> Result<Vec<Sym>, Error>
l.typed("toy.alt", typed!(alt::<Value>)); // (extern (alt k:num @tail p:a->b @tail q:a->b x:a) b)
                                       // fn alt<A>(k: u64, p: TailParam<A>, q: TailParam<A>, x: A) -> Tail<A>
```

**字快路径**（只在进程里）：参数和结果的形状都是字（载体 `word` 的 `u64`、`usize`、`u32`、`bool`）、不取 `cx` 的有类型宿主函数（std 的 `num` 的运算符的实现），`NativeFn::of` 另外做出它在字上的代码：执行器在调用的每个实参都是值时（方法的调用要字典已知、实现是不收字典的 `extern`），把实参的字代码和宿主函数合成一个闭包，宿主函数内联在里面，不做 `Value`、`Call` 和 `Cx`；字典运行这样的方法时也在字上调用它。执行器不认被调的是哪个函数；编译成 Rust 的代码按声明的路径调用同一个函数，由 rustc 内联（第 10.6 节）。

<a id="dictionaries"></a>
**字典**：`where` 约束了的 `extern`（`(extern @pure (distinct l:[a]) [a] where a: eq)`）的宿主函数把每个约束要的实现作为**泛型的类型参数**收下，不是运行时的句柄：

- **一个 Tenon trait 一个 Rust trait，由声明 trait 的库给出**：`trait` 项写 `@rust PATH`（Rust trait 的路径），方法名不是 Rust 的名字（`==`、`+`）的写 `@rust NAME`（《[trait 和实现](traits.md#trait)》 第 1 节）。Rust trait 有一个类型参数 `A`（trait 的参数的 Rust 类型），方法照核心的约定写：`fn NAME(&self, cx: &Cx, x0: &A0, ...) -> Result<R, Error>`，参数是方法的全部参数（最后一个参数在最后），一律借用，`Ai`、`R` 是方法声明的参数、结果的类型的 Rust 类型（trait 的参数是 `A`）。std 的：

  ```rust
  // (trait @equality @rust tenon_lang::std::num::Eq (eq a) @pure @rust eq (== x:a y:a) num)
  pub trait Eq<A> { fn eq(&self, cx: &Cx, x: &A, y: &A) -> Result<u64, Error>; }
  // (trait @display @rust tenon_lang::std::io::Show (show a) @pure (show x:a) text)
  pub trait Show<A> { fn show(&self, cx: &Cx, x: &A) -> Result<Arc<str>, Error>; }
  ```

  还有 `tenon_lang::std::num::Ord<A>`（`lt le`）、`tenon_lang::std::num::Arith<A>`（`add sub mul div`，和只取一个值的 `neg`，结果是 `A`）。只有约束了某个 `extern` 的 trait 才非要写 `@rust`：`install` 对每个 `extern`（`impl` 的方法也是）的每个约束查它的 trait 有没有（`(extern @pure (t1.f l:[a]) [a] where a: weighed): trait t1.weighed declares no Rust trait: write (trait @rust PATH (weighed a) ...) in its source`）。程序的 trait 不写，程序也写不了 `extern`。
- **宿主函数的形状**：`&Cx`（取它时）之后，签名的每个约束一个 `&E` 参数，按签名写约束的次序（变量按签名里第一次出现的先后，同一变量的按 trait 的全名，《[trait 和实现](traits.md#constraints)》 第 3 节），`E` 由 Rust 的 trait 约束：

  ```rust
  pub fn distinct<A, E: Eq<A>>(cx: &Cx, eq: &E, l: Vec<A>) -> Result<Vec<A>, Error> { ... }   // tenon_lang::std::list
  pub fn eq_list<A, E: Eq<A>>(cx: &Cx, eq: &E, x: &[A], y: &[A]) -> Result<u64, Error> { ... } // (impl (eq [a]) ... where a: eq)
  fn eq_table<K: Eq<Value>, V: Eq<Value>>(cx: &Cx, ks: &K, vs: &V, a: &Table, b: &Table) -> Result<u64, Error> // where k: eq, v: eq
  ```

  方法照 Rust 调用：`eq.eq(cx, a, b)?`。`E` 满不满足那个 trait 由 rustc 查；`install` 只核对字典参数的个数和位置（第 5 节）。
- **进程里**：核心的 `RunDict` 是调用传的一个字典。登记时把泛型的函数实例化在 `Value` 和 `RunDict` 上：`typed!(distinct::<Value, RunDict>)`；派生的代码给第 `i` 个字典参数的是这次调用的第 `i` 个字典。库用宏 `run_dict!` 为自己的每个 Rust trait 实现 `RunDict`（库的 trait、核心的类型，孤儿规则允许）：

  ```rust
  tenon_lang::run_dict! {
      impl<A> Eq<A> { fn eq(x: &A, y: &A) -> u64; }
      impl<A> Show<A> { fn show(x: &A) -> Arc<str>; }
  }
  ```

  每个方法照它在 trait 里的位置调用 `RunDict::call(cx, k, (x, y))`：参数经 `Data` 换成值（`Value` 原样借用），在 `cx` 的运行里跑字典的第 `k` 个方法，结果经 `Data` 换回；`A` 要是 `Data`。字典是结构化的（《[trait 和实现](traits.md#builtin-traits)》 第 7 节）时，`eq` 的方法就是 `Value::same`、`show` 的就是按结构写，不运行方法，所以 `distinct` 在结构化的元素上不经实现。
- **每个实参各有类型的 `x:a...`**（`(extern (print x:a...) where a: show)`）：一个泛型的类型参数只能是一个类型，所以这个参数是核心的 `Apply<R>` 对象的切片 `&[&dyn Apply<R>]`：`apply(cx, k)` 是这个实参的类型的约束的 trait 的第 `k` 个方法（只收这一个值的方法）用在这个实参上，`R` 是那个方法的结果的 Rust 类型。它作宿主函数的最后一个参数（`EachArg`，函数没有声明的最后一个参数），这个约束不另给字典：`print` 是 `fn print(cx: &Cx, xs: &[&dyn Apply<Arc<str>>]) -> Result<(), Error>`。进程里每个实参是一个 `RunApply`（值和它的 `RunDict`），没写实参时是收到的值；每个实参一次动态调用。

**`@tail` 参数**：声明带 `@tail` 参数的内置函数的结果就是调用其中一个参数得到的值（《[语言的模块](std.md#declarations)》 第 1 节）。它的宿主函数不调用那个参数，给出 `Tail<A>`（或 `Result<Tail<A>, Error>`）：调用哪一个（`p.on(x)`）、交给它的值，由调用内置函数的代码去调用，所以调用在尾位置时那一个参数的实参也在尾位置；别的代码用 `NativeFn::call` 运行它时，它自己经 `Call::run` 调用。std 的 `if` 是 `tenon_lang::std::pipe::if_then`：`fn if_then<A, C: Cond<A>>(cx: &Cx, c: &C, p: TailParam<A>, q: TailParam<A>, x: A) -> Result<Tail<A>, Error>`，登记为 `if_then::<Value, RunCond<Value>>`。结果的种类由 `HostRet` 分：`Ret` 的类型转成值，`Tail` 交出调用。

**`Typed`**：`NativeFn::of` 做的代码还留着它的 Rust 函数的描述，`NativeFn::typed()`、`Builtin::typed()` 给出：`path`（`typed!` 写的路径）、`sig`（它作为 `fn` 类型的 `std::any::type_name`）、`params`（参数的形状，不含 `cx`：先是每个字典一个 `Shape::Dict`，然后是声明的参数的，最后一个参数在最后）、`borrowed`（按 `params` 的位：参数 `i` 借用（`&T`、`&[T]`、`&str`、函数参数、字典，及其 `Option`、元组）时第 `i` 位是 1，取得时是 0）、`result`（结果的形状）、`fallible`（给出 `Result`）、`takes_cx`（第一个参数是 `&Cx`）。它给 `install` 核对路径、字典、载体和 Rust 类型（第 5 节），给 IR 的内置函数调用（`ir::HostFn`：它的项声明的路径；`ir::HostSig`：每个参数的形状（字典在前，`HostSig::args()` 是其余的）、借用还是拿走，结果、`fallible`、`takes_cx`）。登记了代码的内置函数都有 `Typed`，所以 IR 的 `HostSig` 都由它来；只有声明的库的 `HostSig` 都是 `None`（第 2.3 节）。

`eq`、`show` 的实现是不是结构化的由源里的 `impl` 项标出（`(impl @structural (eq sym) (extern ...))`，《[trait 和实现](traits.md)》 第 2 节），和怎样登记代码无关；没标的都运行它的代码。玩具宿主的 `(eq sym)`、`(show sym)`、`(show tally)` 的代码就是 `Foreign::same`、`Foreign::show`，所以标了；std 标了 `(eq num)`、`(eq text)`、`(eq [a])`、`(eq a?)`、`(show text)`。

## 4. `Cx`、`Step`、`Fun`、`NativeCall`

核心每次调用内置函数时在栈上做一个 `Call`（调用写出的参数、值参数求好的值、所在的运行），`NativeFn::of` 派生的代码由它读出有类型的宿主函数的参数；`Call` 和读它的方法只在 crate 里面（派生的代码和标签的构造函数用），宿主看不到。值参数在代码运行之前由语言按声明、按写出的顺序求好（实参是全局变量时直接读它的值），`print` 的 `x:a...` 这样每个实参各有类型的参数也是；代码看不到实参写成什么样。

**`Cx`**：宿主函数看得见的运行的上下文，显式地作为第一个参数传入，不放在线程的状态里，函数参数在调用时也拿它（`Step::call(cx, x)`）。进程里派生的代码每次调用宿主函数给它一个：借着所在运行的状态栈和层数，再记下这次调用，`RunStep`、`RunCond` 经它运行这次调用的函数参数；编译成 Rust 的程序的运行用 `Cx::new(max_depth)` 做一个（`rt::run` 做，第 10.2 节），宿主函数都收到它：

- `state::<T>()`、`with_state(v, f)`：状态栈：最里层的 `T`；`f` 期间把 `Rc<T>` 放在最里层，这次运行和它启动的运行都看得见（玩具宿主的 `scope` 放深一层的 `Depth`，`scopes` 读它）。`Fun::call` 是自己的运行，从空的状态栈开始（`call_with` 放进一个）。
- `scoped(f)`：`f` 作为一个作用域：里面的赋值到它结束为止（编译成 Rust 的程序里同时开生成的代码的全局变量的作用域 `rt::scope`）。
- `failed()`：当前运行里嵌套的运行记下、又没能返回的错误（第 6 节 `Error::fail`）。
- `output(text)`：把 `text` 写到这次运行的输出口（第 6 节 `Options::output`）；std 的 `print` 就是这样写出一行的。

运行号不在语言里：要按运行分开记录的宿主自己记号（mba 的 `regions` 记下它在等哪一个 `best`）。

**`Step`、`Cond`**：有类型的宿主函数收到的函数参数和条件，都拿宿主函数收到的 `cx`。`Step<A, B>`：`call(cx, x) -> Result<B, Error>`、`id(cx)`（同 `Fun::id`）、`name(cx)`、`native(cx)`（同 `Fun::native`，给出的 `NativeCall` 带着它的 `Fun`；默认 `None`，只有进程里的 `RunStep` 给出，编译成 Rust 的代码交的函数参数没有）。`Cond<A>`：`holds(cx, &x) -> Result<bool, Error>`、`id(cx)`、`name(cx)`。`&S` 也是 `Step`（`&C` 也是 `Cond`），所以 `&dyn Step<A, B>` 可以作一个类型参数，宿主在自己的代码里按需要擦掉类型（mba 的 `Sub` 收 `&S` 后存成 `&dyn Step`，算法的模块不必是泛型的）。进程里派生的代码给的是 `RunStep<A, B>`、`RunCond<A>`：调用的第 `i` 个参数，经 `cx` 记下的调用（`Call::run`）在调用所在的运行里运行；`id`、`name`、`native` 每次用时由这次调用做一个 `Fun`，要反复用的宿主自己留着结果（mba 的 `Sub` 第一次用时留下号和 `NativeCall`）。

**`Fun`**：一个函数参数，作成可以反复调用的句柄；宿主从 `NativeCall::with_values`（下面）和 `Compiled::function` 拿到它（crate 里面由调用的 `Call::fun(i)` 做）：

- `call(x)`：在 `x` 上运行它，作为一次单独的运行，深一层；`call_with(x, state)` 运行时把 `state` 放在状态栈的最里层。
- `id()`：在缓存键里区分函数：一个进程里可能给出不同结果的两个函数从不同号，没变的同一项一直同号（原样交过去的定义在哪里写都是它的号，别的是写出的那一项的号，运行时做的项各有新号；改写了它开头的库或序言里的函数的程序，共有的项在它里面另有号）；读所在运行的变量的函数是 `None`，结果不该缓存；写出的一项读所在运行的变量，而这次运行在代码里它前面还没绑定过局部变量（也没有参数和最后一个参数）时，仍是写出的那一项的号；它前面绑定过的，是 `None`（会话里一次喂入的各项是一次运行，前面喂入的留下的变量算绑定过）；函数值不复制所在运行的变量时有号，复制的是 `None`；它自己先绑定再读的变量不算（序列里前面的赋值、`case` 的分支绑定的名字），展开的 `@inline` 函数体里的也不算，包括调用留给上一步的输出的参数（`(index 0) |> (else 0) |> list.one` 有 `id`）。
- `name()`：函数名，或它在源文本里写的那一段（原样，第 6 节的层数的错误同），用于报错。
- `failed()`：同 `Cx::failed`。
- `Compiled::function(full)`：程序里全名 `full`、除了最后一个参数没有参数的定义，作成 `Fun`（没有这个定义时 `None`），给程序外面的代码调用，它的调用是自己的运行（层数默认 2000）；在运行里调用（`execute_then`），借着 `Compiled`（宿主的测试由它拿库的源里的定义，像内置函数收到的函数参数那样调用）。
- `native()`：**快路径**。函数体只是一个内置函数的调用、最后一个参数留给上一步的输出、值参数不读那个输出时（`toy.memo` 收到的 `(caps limit)`），给出 `NativeCall`：`builtin()` 是被调用的内置函数（登记的 `extern`；读程序时做的标签构造函数、`case` 和方法没有快路径），`with_values(f)` 深一层、用这次调用的值参数的值和函数参数（`&[Fun<'_>]`）调用 `f`：值参数每次调用 `with_values` 时求出（函数参数的代码只做一次），都只在 `f` 里有效；纯的值参数照《[求值](evaluation.md#model)》 第 0 节可以用上次的值，同一处写出的调用的各次求值共用保存的值。`junction()` 是检查给这个调用选的 `@junction` 定义。库按 `Builtin::id`（或模块和名字）认出这个内置函数，直接调用它的 Rust 代码，不经值：

```rust
fn run_fast<S: Step<Vec<Sym>, Vec<Sym>>>(cx: &Cx, p: &S, g: Vec<Sym>) -> Result<Vec<Sym>, Error> {
    let direct = p.native(cx).filter(|n| {
        let b = n.builtin();
        b.module == "toy" && b.name == "caps" && n.junction().is_some_and(|d| d.is("toy.map"))
    });
    match direct {
        Some(n) => n.with_values(|vals, _| {
            FAST_CALLS.with(|f| f.set(f.get() + 1));
            let k = match vals[0] {
                Value::Word(k) => usize::try_from(k).unwrap_or(usize::MAX),
                _ => unreachable!("a number"),
            };
            g.iter().map(|v| capitals(k, v)).collect()
        }),
        None => p.call(cx, g),
    }
}
```

<a id="install"></a>
## 5. `install`、`check` 和一致性检查

`install(libs)` 每个进程一次，装的恰好是 `libs`，按给的次序：核心不另加库，语言自己的库 `std` 也由宿主写出（`install(vec![tenon_lang::std::library(), toy::library()])`，一般放在第一个，它的源先读）。它检查名字和外部类型的路径（下面的前十二条和外部类型的路径），建好登记表（泄漏成 `&'static`），然后按依赖的顺序读各个源：外部类型、trait、类型、`extern` 声明连同代码（核对代码合声明的各条）、序言。宿主的入口先调它，失败时 panic；`tenon-lang` 的语言文件的测试和 `tests/host.rs` 装 `[std, toy]`，单元测试装 `[std, table]`，`tests/bare.rs` 只装一个不含 std 的库（第 5.1 节）。

- 同一组库（按库名的顺序比较）再 `install` 一次什么也不做，给出第一次的结果；另一组报 `the libraries std toy are installed; std cannot be installed too`（前面是已装的，后面是这次的）。
- `installed()` 给出登记表 `Registry`；没装时 panic `no libraries are installed: call tenon_lang::install first`。
- 源里的项读错（`extern` 的声明、`foreign` 项、`trait` 项……）或打开的模块的源检查出错，`install` 返回错误：`the source of sym: line 8: ...`。
- 登记表在核对代码之前就设好了，核对失败时表留着，`install` 返回错误。

`check(libs)` 做同样的检查但不安装：名字的检查，再用**已装的**库的类型和 trait 读 `libs` 的 `extern` 声明、核对代码；声明读错报 `the source of t1: line 2: ...`。单元测试 `tenon-lang/src/tests/builtins.rs` 的 `install_reports_*` 用它查每种报错（不是元素的外部类型 `tally` 的一条在 `tenon-lang/tests/host.rs`）。

检查和报错（`NAME` 是库名，`t` 是测试的库名、`t1` 是它的模块）：

| 检查 | 报错 |
|---|---|
| 各库的源的模块互不相同 | `library t: module t1 has two sources` |
| 源能读成项（括号配对） | `library t: the source of t1: unclosed declaration: ...` |
| `foreign` 项的载体认得 | `library t: the source of t1: line 2: thing: unknown carrier words` |
| `opens` 的是本库的源 | `library t opens module list, which is none of its sources` |
| 一个全名只声明一次 | `library t: t1.f is declared twice` |
| 一个全名的代码只登记一次 | `library t: the code of t1.f is registered twice` |
| 每份代码都有本库的 `extern` | `library t: the code of t1.g is registered, and its sources declare no extern t1.g` |
| 每个 `extern`（`impl` 的方法也是）都有代码 | `library t: extern t1.f has no code: register it`、`library t: extern t1.(show num).show has no code: register it` |
| Rust 类型只登记一次 | `library t: the Rust type of table is registered twice` |
| 载体 `word` 的类型由 `word` 登记 | `library c: u64 (cw) is carried as word: register it with Library::word` |
| 登记的 Rust 类型有本库的 `foreign` 项 | `library t: Table (table) is registered for the foreign type table, which its sources do not declare` |
| 载体一致 | `library t: the foreign type table is carried as word; its Rust type Table is carried as obj` |
| 每个 `foreign` 项都有 Rust 类型 | `library t: the foreign type thing has no Rust type: register it (Library::foreign)` |
| 声明带 `@tail` 参数的代码是给出 `Tail` 的有类型的宿主函数，给出 `Tail` 的代码的声明带 `@tail` 参数；`TailParam` 正对着 `@tail` 参数，`Tail<A>` 的 `A` 合每个 `@tail` 参数的参数类型 | `(extern (t1.plain @tail p:a->a x:a) a): a parameter is @tail, so its code is a typed host function that gives a Tail`、`(extern (t1.tail_first p:a->a x:a) a): its code gives a Tail, so a function parameter is @tail`、`... takes a @tail parameter on any value as parameter 2` |
| 约束了 `extern`（`impl` 的方法也是）的 trait 都声明 Rust trait（只有声明的库也查） | `(extern ...): trait M.T declares no Rust trait: write (trait @rust PATH (T a) ...) in its source` |
| 有 `Typed` 的代码紧接着 `cx` 收字典，每个约束一个（每个实参各有类型的 `x:a...` 的约束除外） | `(extern @pure (t1.f l:[a]) [a] where a: eq): tenon_lang::tests::builtins::no_dictionary (...) takes 0 dictionaries right after the context; it takes one for each constraint of the declaration, 1` |
| 有 `Typed` 的代码，参数个数（不算字典） | `(extern ...): PATH (SIG) takes 2 parameters` |
| 有 `Typed` 的代码，每个参数的形状 | `(extern @pure (t1.f x:num) num): tenon_lang::tests::builtins::text_of (fn(&str) -> u64) takes a text as parameter 1`、`... takes a tally as parameter 1` |
| 有 `Typed` 的代码，结果的形状 | `(extern @pure (t1.f x:num) num): ... gives a text` |
| 有 `Typed` 的代码只在第一个参数拿 `&Cx` | `(extern (t1.context_second n:num t:sym) num): host::context_second (...) takes the context as parameter 2: a host function takes it first` |
| 有 `Typed` 的代码的项声明 Rust 路径，和 `typed!` 给的相同（`crate::` 是登记它的 crate；泛型函数的类型参数不比） | `... is registered, and its item declares no Rust path: write (rust MODULE) in its source or @rust PATH on it`、`... is registered, and its item declares the Rust path crate::other::f` |
| 每个登记了 Rust 类型的 `foreign` 项声明 Rust 路径，和登记的相同 | `library t: the foreign type thing declares no Rust path: write (foreign @rust host::Thing ...)`、`library t: the foreign type thing is declared @rust crate::Other, and its Rust type is host::Thing` |
| 源至多一项 `(rust MODULE)`，一项至多一个 `@rust`，路径用 `::` | `library t: the source of t1: line 2: a source has one (rust MODULE)`、`... @rust is written once`、`... a Rust path is written with ::, not .: host.f` |

形状和类型的对法：`Value`（任何值）配任何类型；`&RunStep<A, B>` 配函数类型 `X->Y`（`A` 对 `X`、`B` 对 `Y`），`&RunCond<A>` 配结果的载体是 `word` 的函数类型 `X->Y`（只看载体，不按名字认 `num`；给出 `word` 的函数两种都能取，看宿主要那个值还是只要真假），`&[RunStep<A, B>]` 配写 `...` 的函数参数，`TailParam<A>` 配 `@tail` 的函数参数 `X->Y`（`A` 对 `X`），`&[&dyn Apply<R>]` 配每个实参各有类型的 `x:a...`；结果 `()` 配没有结果的声明；`u64`、`i32`、`u8` 这样的配载体是 `word` 的类型，`f64`、`f32` 配 `float` 的，`&str`、`String` 配 `str` 的，`Vec<T>`、`&[Value]` 配 `seq` 的（元素再对 `T`），`&T`、`T`（`T: Foreign`）配 Rust 类型的 `TypeId` 是 `T` 的外部类型，`Option<A>` 配 `X?`，`(A, B)` 配元组。`word`、`float`、`str` 只看载体，不看 `TypeId`。形状写在报错里：`a word`、`a float`、`a text`、`a sequence of ...`、`a tally`（外部类型的名字）、`none or ...`、`any value`、`a function from ... to ...`、`a condition on ...`、`several of ...`、`the context`、`a @tail parameter on ...`、`a @tail parameter's call on ...`、`a dictionary`、`a value with its dictionary giving ...`、`no value`。

### 5.1 缺的钩子

核心认的写法和角色都由装好的库的源给出：`X?` 是带 `@postfix` 的类型，`[X]` 是带 `@brackets` 的外部类型，字面量的类型由看得见的 `(literal ...)` 项定，写出值用 `@display` 的 trait，`==` 是 `@equality` 的 trait 的方法（《[语言的模块](std.md)》）。没有库给出其中一个时照样装得上，用到它才报错：

| 用到 | 报错 |
|---|---|
| 程序写 `X?`（检查错误；登记的源写的是 `install`、`check` 的错误） | `... no installed source declares a type @postfix, which X? writes` |
| 写 `[X]`（同上） | `... no installed source declares a foreign type @brackets, which [X] writes` |
| 有类型的宿主函数收或给 `Option`（`install`、`check` 的错误） | `(extern @pure (m.maybe x:w) w): PATH (SIG) takes or gives an Option, and no installed source declares a type @postfix, which X? writes` |
| 字面量没有看得见的绑定（检查错误） | `no (literal integer ...) is visible: 3 has no type`、`no (literal string ...) is visible: "a" has no type` |
| 给出要写出的值（检查错误；会话写出一项的值时同样） | `the program writes its value one: no installed source declares a trait @display`、`the session writes its value: ...` |
| 程序的类型写 `@postfix` | `NAME: @postfix is declared by a registered source` |

`@equality`、`@order` 的 trait 只经它们的方法用到：`==`、`<`、`<=` 是库用 `(infix ...)` 项声明的运算符，没有库声明时写它们报 `== is no infix operator here: ...`，`where` 写的 trait 没有时报 `unknown trait`。测试 `tenon-lang/tests/bare.rs` 装一个不含 std 的库（一个字载体的类型 `w`、`+`、几个 `extern`，和不打开的模块 `lits`，它写 `(literal integer w)`），跑一个程序，并查上表的每一条；`install` 每个进程一次，所以它是一个单独的测试程序。

## 6. 运行

- **`Program`**：读程序的状态。`Program::new()` 在模块 `program` 里，`Program::named(m)` 在模块 `m` 里，`Program::of_file(path)` 在文件名去掉 `.tn` 的模块里（不读文件）；`read(text)` 读一段源文本（可以分几次读，导入的文件按当前目录找；读入错误的行号从这一段数起）；`text` 是 `impl Into<Text>`：`String` 移进来，`&'static str` 借用，都不复制，程序的字面量和项都借用这一份文本（`Text`，一份共享的源文本，`From<String>`、`From<&'static str>`、`From<Cow<'static, str>>`，`Deref<Target = str>`）；只有借来的 `&str` 的调用方自己写 `.to_string()`，复制在调用处看得见；`finish()` 检查并给出 `(Compiled, 警告)`。字段 `passes` 是读到这里的 `Compiled`。
- **`run(source, &options)`**：读、查、跑，给出 `Outcome { value, warnings }`；`source` 同 `Program::read` 的，`impl Into<Text>`。
- **`execute(&compiled, &options)`**：跑读好的程序，给出 `Ran { value, written }`：`value` 是最后一个顶层语句的值（最后是定义或赋值时没有），`written` 是它照类型的 `show` 写出的文本。
- **`execute_then(&compiled, &options, f)`**：同 `execute`，然后在程序最外层的作用域里调用 `f`（全局变量还是程序给的值），给出 `(Ran, f 的结果)`；测试用它在默认程序的变量下调用库的代码。
- **`Options { max_depth, output }`**：`max_depth` 是嵌套调用的最多层数，默认（`Options::default()`）2000（《[函数定义](functions.md#redefinition-recursion)》 第 6 节）；层数按这次运行数，原生代码里再 `execute` 的运行从 0 数起，`Fun::call` 和它所在的运行合起来数。`output`（`Option<Rc<dyn Fn(&str)>>`）是这次运行的输出口：宿主函数每次 `Cx::output(text)` 调用它一次，给出 `text`（std 的 `print` 每次给出写的一行连同换行，`"a 1
"`）；`None`（默认）是启动这次运行的运行的输出口——原生代码在运行里再 `execute` 的运行写到外面的运行的输出口，最外层是进程的 stderr。输出口是线程的状态，运行结束时恢复。核心自己不往输出口写：`assert` 的失败是错误，警告是返回的。宿主要给全局变量设值时把 `NAME = VALUE` 写进程序的源（《[程序](program.md#run-api)》 第 3 节），eggy1 的命令行走闭包编译时就是这样写 `mba.num_type = "u8"` 的；编译成 Rust 的程序用生成的 `Settings`（第 10.2 节）。
- **编译成 Rust 的程序**：读入、检查在构建时做完，运行时进程不用 `install`；生成的模块给出 `run`、`run_with(cx, &settings)`，在 `rt::run(&options, ..)` 里跑，全局变量的值由 `Settings` 给（第 10.2 节）。
- **`Error`**：读、查、跑的错误都是它，`run`、`execute`、`install`、`check` 和原生代码都返回 `Result<_, tenon_lang::Error>`。消息是私有的：`Error::new(msg)` 做一个，`message()` 读，`Display` 写出它。`fail()` 把它记成当前运行的错误，给嵌套的运行用：在 `Fun::call` 里失败、又不能返回 `Result` 的代码（只给出 `Option` 的回调）调 `e.fail()`，之后这个运行的每一步都给出这个错误；外层用 `Cx::failed()`、`Fun::failed()` 查。

跑的程序只经 `Compiled`：宿主不碰语法树。宿主要给程序配上自己的东西时（比如运行前要设好的外部状态），包一个 `Compiled`，`Deref` 到它，运行时调 `tenon_lang::execute`。

读、检查、运行一个程序做出的东西（语法树、检查写下的类型、接点和字典、读程序时做的标签构造函数、`case` 和方法、各处第一次运行时编出的代码）都归持有它们的 `Compiled`、`Session` 或运行：最后一个持有者丢掉时一起释放，反复编译、运行、丢掉程序或往会话里喂项，进程不会按程序增长。每个进程留下的只有登记表、序言和至多 8 个程序开头导入的库（按最近用过的留）；全局变量和标签的名字按名字留，新名字才增加。

- **`Session`**：交互式会话（《[交互式会话](repl.md)》），一个逐项增长的程序，自己不读不写，读行、写出由调用方做。`Session::new(libs)` 装好 `libs`（同 `install`）并开始模块 `program` 里的一个程序；`feed(text)`（`text` 同 `Program::read` 的，`impl Into<Text>`）把 `text` 的项作为程序的下一项读入、只检查新的、执行它们，给出 `Reply { value, shown, warnings }`（`value` 是它的语句给出的值，定义、导入、赋值没有；`shown` 是照类型的 `show` 写出的文本，文本加引号，函数值和含函数值的值是它的类型；`warnings` 不含交互时没有意义的两种）；出错时给出 `Error`，会话回到这一项之前。`load(path)` 是 `feed` 一个 `(import "PATH")`，读过的文件再读一遍。`set_output(out)` 设之后读入的项的输出口，同 `Options::output`。不改变会话的查询：`type_of(expr)`（不执行，类型的文本）、`info(name)`（函数、内置函数、变量的说明，多行文本）、`browse(m)`（模块 `m` 的列表，`None` 是程序自己的模块）、`show()`（到现在的程序，一项一行，供阅读）、`history()`（读入成功的项，照 `tenon repl` 读的写法，`:save` 写出的）、`complete(prefix)`（以 `prefix` 开头、程序看得见的名字，排好序）。`Session` 里有 `Value`，不跨线程；全局变量的值是它自己的，不影响同一线程上别的运行。
- **`shell::main(libs, args)`**：命令行 `tenon` 的主体：装好 `libs`，按 `args`（不含程序名）运行 `FILE`、`-e SOURCE` 或 `-`（从 stdin 读），或 `repl` 开始交互式会话（《[交互式会话](repl.md)》，在 `Session` 上读行、写出；feature `repl` 打开时终端上有行编辑）；`FILE` 是文件名去掉 `.tn` 的模块，`import` 按它所在的目录找，别的在模块 `program`，按当前目录找；警告和错误写到 stderr（出错时退出码 1，用法不对时 2），程序的值照它的 `show` 写到 stdout。`tenon-lang` 的 bin `tenon` 只装 std；宿主装自己的库的 bin 照此叫 `tenon-库名`，用法相同，同在一个 target 目录里不会互相覆盖。
- **Python**：crate `tenon-py` 的 `tenon_py::module(m, libs)` 把这些入口做成宿主的 Python 模块（《[Python 绑定](python.md)》）。
- **`testing`**（feature `testing`）：两个 crate 共用的测试运行器。`lang_files(&LangFiles { dir, libs })` 是不用 libtest 的测试的 `main`：`dir` 下每个 `.tn` 的每段程序在一个子进程里读、查、跑，结果和 `# expect` 行比较（`UPDATE_GOLDEN=1` 重写）；`golden(&Golden { dir, root, name, command, cut })` 在 `root` 里跑 `dir/cases.txt` 的每个命令行，和 `dir/out/` 的快照比较；`[repl]` 一组的每行是一个文件，它的行从 stdin 喂给 `repl`。

## 7. 值和 Rust 类型

**`Value`** 是进程里运行的值（编译成 Rust 的代码不用它，值是各自的 Rust 类型，第 10.3 节；宿主读它的全局变量时才换成 `Value`，第 8 节），变体按载体分：`Word(u64)`（载体 `word`：`num`、`bool` 的条件，std 的别的整数类型存 Rust 的 `x as u64`，无符号零扩展、有符号符号扩展）、`Float(f64)`（`float`：`f64`，`f32` 无损扩展）、`Str(Rc<Arc<str>>)`（`str`：`text`）、`Seq(Rc<Vec<Value>>)`（`seq`：列表）、`Obj(Obj)`（`obj`：宿主的外部值）、`Fn(...)`（函数值）、`Tuple(Rc<Vec<Value>>)`、`Sum(Sym, Option<Rc<Value>>)`（和类型的值，`X?` 也是：标签是标签名的 `Sym`，按编号比较；`Value::none()`、`Value::some(v)`、`Value::opt(o)`、`as_some()`、`into_some()`，`tag_name()` 给出标签的 `Sym`）、`Nothing`（没有值的位置）。`Value` 是 16 字节（`Result<Value, Error>` 经寄存器返回），列表和元组由克隆共享；`elems()`、`into_elems()` 读列表（`into_elems()` 在列表不共享时取走，不复制），`same(o)` 是元素的相等（外部值按 `Foreign::same`，`Float` 按 IEEE 754 的 `==`：`NaN` 不等于任何值，`0.0` 等于 `-0.0`）。

一个宿主的外部类型 `T` 要：

1. 实现 **`Foreign`**：`const NAME`（登记的名字，`"sym"`）、`same(&self, o)`（相等，`distinct`、`first`、`same` 用）、`show(&self)`（写法）。
2. 实现 `Clone`（值是共享的，克隆应当便宜：`Sym`、`Tally` 里是 `Rc`）。于是 `T` 有 **`Rep`**（载体 `obj`：`from_value`、`into_value`），能按值作参数和结果；**`RepRef`**（`&T` 借用读出）对每个 `Foreign` 都有。
3. 在源里写 `(foreign @clone NAME obj)`（`@clone`：编译成 Rust 的代码也直接存 `T`、按 `Clone` 复制，宿主函数可以收 `Vec<T>`、`&[T]`；不写时存 `Rc<T>`，《[语言的模块](std.md#foreign-declarations)》 第 1.1 节），在 `Library` 里 `foreign::<T>(path)`；要比较、写出时在源里写 `(impl @structural (eq NAME) (extern @pure (== x:NAME y:NAME) num))`、`(impl @structural (show NAME) (extern @pure (show t:NAME) text))`，代码调用 `Foreign::same`、`Foreign::show`；`@structural` 说代码就是它们，运行时于是直接调 `Value::same`、`Foreign::show`，不经代码（`distinct` 的快路，《[trait 和实现](traits.md)》 第 2、7 节）。比较、写出有别的规则的不标。

`Obj` 是共享的外部值：`Obj::new(v)`、`get::<T>()`、`same(o)`、`show()`、`type_name()`。

参数和结果的 Rust 类型（`NativeFn::of`）：

- `Arg`（值参数）：`u64`、`usize`、`isize`、`u32`、`u8`、`u16`、`i8`、`i16`、`i32`、`i64` 取 `word`，按 `as` 截取（std 的同名类型的值存的就是它们，所以给出的是值本身，有符号的带符号；声明成 `num` 时截取低位，`0x100000005` 给 `u32` 的参数是 5）；`bool` 取 `word`，不是 0 就是真；`f64`、`f32` 取 `float`；`Arc<str>`、`String` 取 `str`；`Vec<T: Rep>`、`Vec<Value>` 取 `seq`；`Value`（任何值，泛型的函数在它上面实例化）；`&T`（`T: RepRef`，借用，不复制：`&Sym`、`&str`、`&[Value]`、`&Value`）；`Option<A>`（`X?`）；`(A, B)`……（元组，至多 12 个位置）。`HostArg` 是有类型的宿主函数的参数：每个 `Arg`，加上 `&RunStep`、`&RunCond`、`&[RunStep]`、`TailParam`、`&Cx` 和字典 `&RunDict`（第 3 节）；`EachArg` 是最后一个参数 `&[&dyn Apply<R>]`。`word`、`float`、`str`、`obj` 的参数不分配。
- `Ret`（结果）：任何 `Rep` 的类型、`Value`、`Vec<Value>`、`Option<T>`（`None` 是 none，`Some(x)` 是 `x` 的 `some`）、`(A, B)`……（至多 12 个位置）、`()`（没有结果的声明，`print`、`assert`）、`Result<T, Error>`（代码自己的失败）。`HostRet` 是有类型的宿主函数的结果：每个 `Ret`，加上 `Tail<A>`、`Result<Tail<A>, Error>`（第 3 节）。
- `Rep` 有实现的类型：`u64`、`usize`、`isize`、`u32`、`bool`、`u8`、`u16`、`i8`、`i16`、`i32`、`i64`（`word`，整数给回 `x as u64`，`bool` 给回 1 和 0），`f64`、`f32`（`float`），`Arc<str>`、`String`（`str`），`Vec<T: Rep>`（`seq`），`Foreign + Clone`（`obj`）。`from_value` 不会失败：检查已经保证实参是参数的类型。

**值不跨线程**：`Value` 里有 `Rc`（`Obj`、元组、和类型），不是 `Send`；全局变量的值、状态栈和缓存都是每个线程各自的。登记表是整个进程的，所以 `NativeFn`、有类型的宿主函数、`on_start` 要 `Send + Sync`，代码要用线程的状态时放在 `thread_local!` 里（玩具宿主的 `TIME_LIMIT`、`MEMO`、`FAST_CALLS`）。每个线程各自跑自己的程序；要并行时用多个进程。

## 8. 全局变量：`Global`

原生代码不按名字读语言的变量：`on_start` 里用 `Start::global(full)` 按全名（`Full`，宿主在进程里驻留一次，如放进 `LazyLock`）找一次（程序没定义这个变量时是 `None`），得到 `Global`，之后读它：

- `word()`：当前作用域里绑定的数，`Option<u64>`；变量还没有值时（不在运行里、定义之前）是 `None`。全局变量没有默认值。
- `value()`：当前绑定的值；还没有值时是 `Value::Nothing`。
- `with(v, f)`：`f` 期间变量是 `v`，同一个只有赋值的序列，之后恢复（测试用）。

`Compiled::global(full)` 也给出 `Global`（命令行、测试；`full` 是文本 `M.n`）。编译成 Rust 的程序开始时（生成的 `run_with`，第 10.2 节）同样调用已装的库的 `on_start`，`Start::global` 给出它的每个类型里没有函数值的全局变量：类型的载体是 `word` 的读生成代码里的格子，别的经 `rt::Conv` 和值互转（生成的 `value_gI`、`bind_gI`，生成的和类型的 `Conv` 按标签的 `Sym` 转：每个和类型一个 `rt::Tags`，进程里第一次用时驻留它的标签名，之后按编号比较），`value()` 给出值，`with` 在 `rt::scope` 里绑定；类型里有函数值的全局变量不给（它的值作不成 `Value`）；进程没有 `install` 时不调用 `on_start`，宿主在运行前自己做它做的事：生成的模块的 `global(full)`（`full` 是 `Full`）给出同样的 `Global`（`GLOBALS` 是全部，一个 `rt::Globals`：按模块和名字写出，有库带 `on_start` 时第一次开始驻留成 `Full`，之后按编号找，没驻留时按文本比），eggy1 的 `compiled::run` 这样找到 `mba.time_limit`。两条路上 `Global` 的读法相同。玩具宿主读时限和别的变量：

```rust
fn start(s: &Start) {
    static NAMES: LazyLock<[Full; 2]> = LazyLock::new(|| ["toy.time_limit", "toy.mode"].map(Full::of_text));   // 每个进程驻留一次
    let [time_limit, mode] = *NAMES;
    TIME_LIMIT.with(|t| t.set(s.global(time_limit)));
    MODE.with(|m| m.set(s.global(mode)));   // 一个文本变量，读 value()
    MEMO.with(|m| m.borrow_mut().clear());        // 每个程序从空的缓存开始
    // ...
}
fn past() -> bool {
    let Some(g) = TIME_LIMIT.with(Cell::get) else { return false };
    let Some(at) = g.word().filter(|at| *at != UNLIMITED) else { return false };   // toy.tn 的 unlimited，u64::MAX
    clock_ns() >= at.saturating_mul(1_000_000)
}
```

`clock_ns()`（std 的 Rust，`tenon_lang::std::time::clock_ns`）是进程第一次读时钟以来的纳秒数，语言的 `clock` 给出的是它的毫秒。时间限制是库自己的事：核心没有截止时间，库从它的全局变量读限制、用 std 的时钟比；“不限”也是库自己定的值（玩具宿主的 `unlimited`，最大的数）。

## 9. 视图

宿主看函数体、列出模块时只读视图，不碰语法树；名字照程序看得见的写法写出（《[名字和模块](modules.md#printing-names)》 第 6 节）。会话的 `show()`（第 6 节）一项一行写出到此为止的程序。

- **`Expr`**：`Compiled::def_body(full)` 给出的函数体：`text()`（一行）。
- `Compiled` 的查询：`full_names(n)`（不带模块的名字在程序里指哪些全名）、`global(full)`、`variables(m)`（程序定义的模块 `m` 的变量名，按首次定义的顺序，如 `toy` 的 `keep`、`limit`、`use_upper`……）、`did_you_mean(said, n, known)`（未知名字的报错加上建议）、`signature(name)`、`def_signatures(keep)`、`value_type()`。
- **`Registry::modules()`**：登记的模块，`Module { name, about, opened }`，每个程序都打开的在前；**`Registry::module_listing(m, &compiled)`**：模块 `m` 的声明，各带说明，外部类型在前，然后是 `compiled` 在这个模块里的 `def` 的签名。宿主列出它的库时由这两个写出。`Registry::builtins()` 是全部内置函数，按 `Builtin::id` 排（`Builtin` 的 `name`、`module`（`Sym`）、`sig`、`id`、`typed()`）。

<a id="rust"></a>
## 10. 编译成 Rust

读完、检查完的固定程序可以编译成 Rust 源码，和宿主的 Rust 一起编译：crate `tenon-rust`（目录 `tenon-lang/tenon-rust/`，库 `tenon_rust` 和命令 `tenonc`；它依赖 `tenon-lang`，`tenon-lang` 不依赖它）。它读的 IR（`tenon_lang::ir`）和进程里运行的是同一份：降低（`ir::lower`）把检查完的程序变成带类型的多态 A-normal form，接点、转换、`@inline` 的展开、捕获、算层的调用、自尾调用、`Fun::id` 的规则都只在这里定下，两条路一样；生成的代码里没有 `Value`，值是各自的 Rust 类型，内置函数按项声明的 Rust 路径直接调用。运行时才给出的程序（重定义、`tenon -e`、`repl`、`Session`、Python 的 `run`）只在进程里运行（第 10.7 节）。

两条路从降低出来的 IR 起分开：

| | 进程里（闭包编译） | 编译成 Rust |
|---|---|---|
| 读的 IR | 多态的 IR，不单态化 | `ir::compile`：降低之后再做单态化（`ir::mono`）和所有权（`ir::ownership`）两遍，每遍后 `ir::lint` |
| 什么时候降低 | 一个函数第一次被调用时降低它（所以启动不贵） | 一次降低顶层和从它够得着的全部函数 |
| 类型变量和 `where` 的字典 | 运行时传字典；字典已知的方法调用直接调方法的代码 | 每个（函数，类型）一个实例，字典在实例里换成具体的 |
| 值 | `Value`（按载体 `word`、`float`、`str`、`seq`、`obj`），数在帧里按字存（`float` 的值按一般的 `Value` 存） | 各自的 Rust 类型（第 10.3 节） |
| 借用和转移 | 不用所有权那一遍 | 按所有权那一遍的推断传 `&T` 或 `T`，移走最后一次使用 |
| 产出 | 闭包，存在程序的代码表里 | Rust 源码，交给 rustc |

所以一条语言规则改在降低里，两条路一起变；单态化和所有权只影响生成的 Rust 怎样写，不改语义。

### 10.1 `tenonc` 和 `tenon_rust` 的函数

- `tenonc FILE.tn [-o OUT.rs] [--ir] [--main]`：装 std 和 `FILE` 导入的库的源（同下面的 `tenonc build`），读、查 `FILE`（模块是文件名去掉 `.tn`，`import` 按它所在的目录找），把它的 Rust 模块写到 stdout 或 `OUT.rs`；`--ir` 写出它的 IR（`ir::dump`），`--main` 写出一个 crate 的 `main.rs`：运行程序，值照它的 `show` 写到 stdout，错误写成 `error: ...` 到 stderr、退出码 1，同 `tenon`。`tenonc` 自己出错时写 `error: ...`，退出码 1；用法不对时 2。
<a id="tenonc-build"></a>
- `tenonc build FILE.tn [-o DIR] [--debug]`：把程序编成一个 crate 并构建它。先找出 `FILE` 导入的库的源（带 `(crate ...)` 或 `(rust ...)` 的文件，经它导入的文件导入的也算；`tenon_lang::library_files`），每个登记成一个只有声明的库（库名、模块名都是它的模块名，`Library::source_file`），和 std 一起装上，再读、查程序；`tenonc FILE.tn` 也这样装。然后写 `DIR/Cargo.toml`（包名是程序的模块名，`edition = "2024"`；依赖 `tenon-lang`（path 依赖，指向构建这个 `tenonc` 的源码树，`default-features = false`）和各库的 `(crate ...)`（`Registry::crates`：版本原样，`@path` 写成绝对路径；同一个包名几个库写得不同时报 `crate "NAME" is declared differently by A and B`）；自带 `[workspace]`；`[profile.release] lto = "thin"`）和 `DIR/src/main.rs`（`main_source`），在 `DIR` 里跑 `cargo build --release`（`--debug` 不加 `--release`；cargo 是环境变量 `CARGO` 的，没有时 `cargo`；它的输出写到 stderr），成功时把可执行文件的路径写到 stdout（在 `CARGO_TARGET_DIR`（有时）或 `DIR/target` 下的 `release`/`debug` 里，名字是包名）。`-o` 省略时 `DIR` 是当前目录下的包名。cargo 失败时报 `cargo build of DIR failed`，退出码 1。库的函数按项声明的路径直接调用，参数和结果经 `rt::Pass`、`rt::Back` 转换（第 10.4 节），只接得上它们认得的 Rust 类型（std 的数类型 `num`（`u64`）、`u8`……`i64`、`f64`、`f32` 是 Rust 的同名类型；`usize`、`isize`、`u32`、`bool` 也可以声明成 `num`，按 `as` 转换，`isize` 的负数是它的位模式；`text` 可以是 `&str`、`String`、`&String`、`Cow<str>`、`&Path`、`PathBuf` 等；`Vec`、切片、`Option`、元组；泛型函数在路径上写出类型参数，`plain_lib::shapes::chars_of::<&str>`），库的函数给出的 `Result<T, E: Display>` 的错误是运行时错误（第 10.6 节）。例子：`tenon-lang/tenon-rust/tests/plain/`（`plain.tn` 声明一个不依赖 Tenon 的包 `tests/plain-lib`，`prog.tn` 调用它），测试 `tenon-rust/tests/build.rs`。
<a id="tenonc-tenon"></a>
- `tenonc tenon FILE.tn ... [--name NAME] [-o DIR] [--debug]`：构建一个装了 std 和这些库的 `tenon`，在进程里运行调用它们的程序。库是每个 `FILE` 自己（它是库的源时）和它导入的库的源（`tenon_lang::library_files`，同一个文件一次），每个先登记成只有声明的库装上；然后写 crate `NAME`（`--name` 省略时是 `tenon`，可执行文件同名；只能有 ASCII 字母、数字、`-`、`_`；`DIR` 省略时是当前目录下的 `NAME`；`Cargo.toml` 同 `tenonc build`），它的 `src/main.rs` 是 `tenon_rust::registration` 给出的登记代码加上 `main`：`tenon_lang::shell::main(vec![std::library(), library_M(), ...], &args)`，用法同 `tenon`（`FILE`、`-e SOURCE`、`-`、`repl`）；构建、输出同 `tenonc build`。程序 `import` 那些库的源的文件（登记时记下了规范路径）或模块名都读到登记的源。没有库的源时报 `FILE ... declare and import no library source (a file with (crate ...) or (rust ...))`。
- `tenon_rust::registration(&[Source { module, file, text }])`：已经装上的这些库的登记代码（先读一段 `(import @qualified "M")` 的程序，让 `impl` 的 `extern` 方法的声明读进来）：每个库一个 `pub fn library_M() -> tenon_lang::Library`（`Library::new`、`source_file` 写进源的文本、每个外部类型、每个 `extern` 的代码），前面是它们用到的 `use`。每个 `extern` 项（`ir::module_externs`，`impl` 的方法也是）一个包装函数，按项声明的 Rust 路径登记（`Library::typed(full, Named { f, path })`，所以路径的核对照旧）：参数是调用给的值（`rt::Taken`，签名上算拿走；方法是 `&Value`，字典比较、打印时借给它），经 `rt::Conv` 换成编译后的类型，再照编译后的代码调用（`rt::Pass`、`rt::Given`、`rt::wrap(..).ok("M.NAME")?`、`rt::Back`），结果经 `rt::Conv::value` 换回 `Value`。外部类型（`ir::module_types`）：`obj` 且没有 `@clone`、没有类型参数的登记成 `rt::Held<PATH>`（`carried`，路径是声明的），`@clone` 的是 `Library::foreign::<PATH>`（库自己实现 `Foreign`）；别的载体、带参数的、有约束、函数参数、`@tail`、`...` 参数、`X?` 以外的和类型报 `... does not run in process`。
- `tenon_rust::file_libraries(path)`：程序文件 `path` 导入的库的源，每个作一个只有声明的库，按装的次序（被导入的在前）。`tenon_lang::library_files(path)`：那些文件（`LibraryFile`：模块、规范路径、文本），按 `import` 找文件的规则递归找，没有文件的导入（登记的源）不管。
- `tenon_rust::read(source)`：在模块 `program` 里读、查一段源（`import` 按当前目录找；`source` 同 `Program::read` 的，`impl Into<Text>`；`build` 把读到的程序文件的 `String` 移进来，不泄漏也不复制）。`compile(&compiled)`：检查好的程序的 Rust 模块（`ir::compile`，再 `generate`）。`generate(&program)`：所有权那一遍之后的 IR 的 Rust 模块。`main_source(module)`：放着 `module` 的 `main.rs`（`--main` 写的）。`ALLOW`：生成的代码不守的 lint，放在装它的模块或 crate 上。

<a id="build-rs"></a>
### 10.2 `build.rs` 的写法和生成的模块

宿主在 `build.rs` 里调 `tenon_rust::build(Build { libraries, programs, out, registration })`：

```rust
let toy = tenon_rust::declared("toy", &[("sym", "../../tests/toy/sym.tn"), ("toy", "../../tests/toy/toy.tn")], &["sym"]);
toy.and_then(|toy| {
    tenon_rust::build(tenon_rust::Build {
        libraries: vec![tenon_lang::std::library(), toy],
        programs: &[("memo", "programs/memo.tn"), ("steps", "programs/steps.tn")],
        out: "programs.rs",
        registration: None,
    })
})
.unwrap_or_else(|e| panic!("{e}"));
```

- `tenon_rust::declared(name, sources, opens)` 是宿主的库，只登记源：`Library::declared(name)` 登记 `sources`（模块和文件的路径，相对包的根）和 `opens`（第 2.3 节），`build.rs` 里不运行宿主的代码，宿主的 crate 也不是 build-dependency；
- 按次序装上 `libraries`（`install`，第 5 节；程序用 std 时 `tenon_lang::std::library()` 放在第一个，它的代码就在 `tenon-lang` 里）；
- 读、查 `programs` 的每个文件（Rust 模块的名字和文件的路径），出错时给出 `PATH: 消息`，`build.rs` 就此失败；
- 把每个程序写成 `#[allow(ALLOW)] pub mod NAME { ... }`，一起写到 `OUT_DIR/out`；读过的每个文件（`declared` 的源和程序）发出 `cargo:rerun-if-changed`；
- `registration: Some((modules, file))` 时再把宿主的库（模块 `modules`，已装上）的登记代码写到 `OUT_DIR/file`（`tenon_rust::host_registration(modules)`）：一个 `pub(crate) fn register(l: &mut Library)`，对每个外部类型和每个 `extern` 项（`impl` 的方法也是），宿主还没登记的（`Library::has_type`、`has_code`）按它声明的 Rust 路径登记：`obj` 的 `l.foreign::<PATH>(PATH)`、`word` 的 `l.word::<PATH>(NAME, PATH)`、别的载体 `l.carried`，项 `l.typed(FULL, Named { f: PATH, path: PATH })`。项的函数要是按语言的类型写的宿主函数（第 3 节）。收函数的、类型里有类型变量的、有约束的项在 Rust 里是泛型，实例化的类型只有宿主知道（`best::<RunStep<..>>`、`skip::<Value>`），生成的代码不登记，宿主在调 `register` 之前自己登记；带类型参数的外部类型也是。只在类型上泛型的函数可以在声明的路径上写出实例化（`@rust eggy1::builtin_passes::show::<eggy1::cand::Cand>`），编译后的代码也照这个路径调用。宿主在登记库的模块里 `include!(concat!(env!("OUT_DIR"), "/FILE"))`，`library()` 里先登记源、`opens`、泛型的项，再 `register(&mut l)`、`on_start`。eggy1 的 mba 这样做（`build.rs`、`builtin_passes::library`）；玩具宿主没有 `build.rs`（它编进 `tenon-lang` 自己的测试，`tenon-lang` 不能依赖 `tenon-rust`），生成的 `tests/toy/registered.rs` 放在仓库里，`tenon-rust` 的测试 `registered` 核对它是生成的那份（`UPDATE_GOLDEN=1` 重写）。

宿主的 crate 依赖 `tenon-lang`，build-dependency 是 `tenon-rust` 和 `tenon-lang`（`std::library()`），在要放模块的地方写 `include!(concat!(env!("OUT_DIR"), "/OUT"))`。`tenon-lang/tenon-rust/toy-build`（包 `tenon-rust-toy`）是玩具宿主的例子：`build.rs` 编 `programs/*.tn`，`src/lib.rs` 是玩具宿主的代码（`#[path] pub mod toy`）和 `include!`；eggy1 的 `build.rs` 把 `src/command.tn` 编成 `compiled::command`（《[eggy1 的程序](../../docs/mba/program.md#command-line)》 第 3 节）。

生成的模块公开的只有这些（各个 `def` 的函数不公开）：

- `run(cx: &Cx) -> Result<Option<String>, Error>`：`run_with(cx, &Settings::default())`。
- `run_with(cx, &settings)`：把每个全局变量放回没有绑定的状态，转换程序的带后缀的整数和字符串字面量（每个调它的 `(literal ...)` 项的函数一次，存进线程局部的格子，读时克隆；一个失败就以它的错误结束），开最外层的作用域，调用已装的库的 `on_start`（`rt::start(&GLOBALS)`，`Start::global` 给出 `GLOBALS` 的；进程没有 `install` 时不调用），从上到下执行程序，给出程序的值照它的类型的 `show` 写出的文本（没有值时 `None`）。
- `Settings`：每个类型的载体是 `word`、`float` 或 `str` 的全局变量一个可以不给的值；`Settings::default()` 什么都不给，`set_word(full, v)`（`v: u64`，变量的 Rust 类型不是 `u64` 时经 `rt::Word::from_word`，按 `as` 截取到变量的位宽，有符号的符号扩展：`u32` 的变量给 `0x100000005` 是 5）、`set_float(full, v)`（`v: f64`，`f32` 的变量经 `rt::Float::from_float` 舍入）、`set_str(full, v)`（`v: &str`）给全名 `full` 的变量一个值，程序没有这个名字、载体的变量时给出 `false`。给了值的变量的定义执行时绑定这个值，右边不求值（《[程序](program.md#run-api)》 第 3 节）。
- `GLOBALS`、`global(full)`：宿主读得到的全局变量（类型里没有函数值的），按全名（`Full`），作 `Global`（第 8 节）。进程没有装这个库时 `on_start` 不运行，宿主在运行前从这里取它要的变量。

运行它：`tenon_lang::rt::run(&options, |cx| m::run_with(cx, &settings))`：输出口是 `options.output`（同 `Options`，第 6 节），清掉上次记下的失败，用 `Cx::new(options.max_depth)` 做这次运行的上下文。eggy1 的 `compiled::run` 就这样跑（`mba` 没有装，它自己先找到 `mba.time_limit`）。

### 10.3 类型

| Tenon | Rust |
|---|---|
| 外部类型 | 它的 `foreign` 项声明的 Rust 路径（`@rust`），类型参数换成实参的 Rust 类型：std 的 `num` 是 `u64`，`f64` 是 `f64`，`u8`……`i64`、`f32` 是同名的 Rust 类型，`text` 是 `std::sync::Arc<str>`，`[X]` 是 `std::vec::Vec<X>`；宿主的同样（`crate::` 是登记它的 crate）；载体是 `obj`、没有 `@clone` 的是 `Rc<PATH>`（`ir::in_rc`） |
| 不带后缀的浮点字面量 | 它的值的最短的 Rust 字面量（`1.5f64`、`1e20f64`），别的 `float` 类型经 `rt::Float::from_float`；整数字面量是 `3u64`，别的 `word` 类型经 `rt::Word::from_word`；带后缀的字面量（`200u8`、`1.5_f32`）由转换函数在程序开始时算出，存在线程局部的格子里 |
| `X?` | `Option<X>` |
| 元组（至多 12 个位置） | Rust 的元组 |
| 别的和类型 | 每种形状一个生成的 `enum`：变体按标签的顺序，带的值放在 `Rc` 里，`#[derive(Clone)]`，生成的 `rt::Same`；同一个类型的各种写法（递归的和类型展开或不展开、互相递归的几个）是同一个 `enum` |
| 函数类型 | `rt::FnVal<A, B>`（`Rc<dyn Fn(&Cx, A) -> Result<B, Error>>`，加上名字和号；几个参数时 `A` 是元组） |

方法调用的字典已知、实现是不收字典的 `extern` 时，生成的代码按那个 `extern` 的路径调用它，同别的内置函数（第 10.6 节；`num` 的 `+` 是 `tenon_lang::std::num::add(..)`）。别的 `show`、`==`、`<` 和 `<=` 由生成的代码按类型写成字典函数（每个方法一个：`eq_K`、`lt_K`、`le_K`、`show_K`）：`num`、`text` 按结构，列表、`X?` 调用它们的 `extern`（`tenon_lang::std::num::eq_list` 这样，内层的字典是生成的字典类型，第 10.6 节），元组按位置，`@derive` 的和类型照《[trait 和实现](traits.md#builtin-traits)》 第 7 节，`def` 写的方法调用它的实例，外部类型调它的 `extern` 方法；实现是结构化的 `==`（IR 的 `Same`）是 `rt::Same`（`f64`、`f32` 的按 IEEE 754 的 `==`）。

### 10.4 函数、函数值和号

- 每个不带 `@inline` 的 `def` 按用到的类型各编一个 Rust 函数（类型变量和 `where` 的字典在单态化里换掉），给出 `Result<_, Error>`；值参数按所有权那一遍借用（`&T`）或拿走（`T`），类型的载体是 `word` 的按值；函数参数是泛型参数 `&F`（`F: rt::Func<A, B> + ?Sized`），rustc 按传入的闭包类型各做一份、内联它，同有类型的宿主函数的函数参数；把参数原样传下去的调用用同一个类型。会经调用回到自己的函数（调用图里同一个环上、都收函数参数）之间，类型由调用者的类型参数做成的实参（新写的闭包、自尾调用给了新实参的参数）传成 `&dyn rt::Func<A, B>`，所以 rustc 做的实例有限；自尾调用给函数参数新实参时，参数在循环里是 `rt::FnArg<'_, F, A, B>`（调用者的 `&F`，或新造的 `rt::FnVal`）。函数体要用上下文时才有第一个参数 `cx: &Cx`。
- 写在函数参数位置的一步是借用这次运行的局部变量的 Rust 闭包；它会赋值的局部变量放在 `Cell`、`RefCell` 里。函数值（`rt::FnVal`）在造出时复制它读的变量，每次调用都从这些副本开始（《[函数定义](functions.md#function-values)》 第 8 节）。
- 宿主函数收到的函数参数是生成的闭包 `&rt::StepFn(..)`，宿主函数在它的类型上单态化；`@tail` 的参数是 `rt::tail_param::<A>(k)`；`Step::native(cx)` 是 `None`。
- **号**（`Step::id`）：照第 4 节 `Fun::id` 的规则（IR 的 `IdRule`，`IfBare` 按同样的"造出时这次运行在代码里还没绑定过局部变量"判断）：哪些有号、哪些相等，两条路相同，号本身不同（编译后的号是 IR 的键，进程里的是进程里的编号），所以按号缓存的东西不在两条路之间共用。部分应用没有号，经转换的函数值是那个函数的号。

### 10.5 层数、自尾调用、全局变量、错误

- **层数**：IR 标出的每一层是一次 `rt::deeper(cx, NAME, ..)`：`def` 的调用按它自己的名字，函数值的应用一层（写成 `(f x)` 的再加一层，名字照写），经函数的转换一层。`NAME` 和 `rt::FnVal::new`、`rt::Frozen` 的名字是闭包写在源文本里的那一段：每个用到的源文本（程序、导入的文件、登记的源）在模块里写一次，`static S{k}: &str`，名字是它的切片 `&S{k}[a..b]`，所以输出的长度随嵌套的深度线性增长；两条路给出同样的名字。上限、超过时的错误和剩余栈不够时换栈段都和进程里的相同（《[函数定义](functions.md#redefinition-recursion)》 第 6 节）。
- **自尾调用**：函数体是 `'top: loop`，自尾调用把新的实参放好后 `continue 'top`，不算层；这一轮的作用域把保存的全局变量的旧值交给外面的作用域，每个变量只留最老的（同进程里，《[函数定义](functions.md#redefinition-recursion)》 第 6 节）。
- **全局变量**：每个变量一个线程局部的格子（类型的载体是 `word` 的是 `rt::WordCell`：程序读写的数（变量的 Rust 类型不是 `u64` 时经 `rt::Word` 存取，存的是 `x as u64`，同进程里的 `Value::Word`），和只有 `Global::word` 读的“有没有值”标记，没有值时 `Global::word` 给出 `None`；别的是 `RefCell<Option<T>>`，`None` 是还没有值，读到它是内部错误），赋值把被盖住的值记在最里层的作用域（`rt::scope`）里，作用域结束时放回，动态作用域照《[变量与作用域](variables.md)》。
- **错误**：`assert`、层数和宿主函数自己的失败（`Error`，或库自己的错误类型，第 10.6 节）是 `Error`，`?` 一路传出，由 `run_with` 给出；`print` 经 `Cx::output` 写到 `rt::run` 给的输出口。

<a id="host-calls"></a>
### 10.6 宿主函数的调用和 Rust 路径

每个内置函数（std 的和每个宿主的）都这样调用：`rt::wrap(rt::host(cx, PATH, (args,))).ok("M.NAME")?`。`PATH` 是项声明的 Rust 路径，生成的代码只读声明，所以只有声明的库（`build.rs`）也生成得出；进程里有它的 `Typed`、知道它不取 `&Cx` 时直接调用 `rt::wrap(PATH(args)).ok("M.NAME")?`，调用它的函数就不为它要 `cx`（运算符的实现都是这样）：

- `rt::host` 按函数的 Rust 签名决定传不传 `&Cx`；`rt::wrap(..).ok("M.NAME")` 收结果：`Result<T, tenon_lang::Error>` 原样，别的 `Result<T, E>`（`E: Display`，库自己的错误，如 `ParseIntError`）的错误是运行时错误 `M.NAME: E`（`M.NAME` 是内置函数的全名，`E` 按 `Display` 写），别的结果是值；
- 值参数经 `rt::Pass::pass(&x, &mut Default::default())` 换成函数要的 Rust 类型（`T` 的引用、复制的 `T`；`usize`、`isize`、`u32`、`bool` 及其 `Option`、`Vec`、切片从 `u64`（宿主图方便的写法：`num` 的参数，经 `rt::Word::from_word`，整数按 `as` 截取，`bool` 不是 0 就是真；std 的类型 `u32` 的值本来就是 `u32`，按复制的 `T` 交）；`&str`、`String`、`&String`、`Box<str>`、`Cow<str>`、`&Path`、`PathBuf`、`&[u8]`、`Vec<u8>` 从 `Arc<str>`，`Option<&str>`、`Option<String>`、`Option<&Path>`、`Option<PathBuf>` 从 `Option<Arc<str>>`，`Vec<&str>`、`Vec<String>`、`Vec<PathBuf>`、`&[&str]`、`&[String]` 从 `Vec<Arc<str>>`；`&[T]` 从 `Vec<T>`；`Option<&T>`；元组按位置）；第二个实参是调用的语句里的临时值（`Pass::Store`，多半是 `()`），要借一份复制出来的值的（`&String`、`&[String]`、`&[&str]`、数的切片）放在那里；类型变量的值原样交（拿走）；
- 函数由 rustc 按实参推出 Rust 类型，所以泛型的库函数要在路径上写出类型参数：`(extern @rust plain_lib::shapes::chars_of::<&str> (chars_of s:text) num)`（路径里 `::<...>` 和路径是一个记号，里面不能有空白和括号）；参数位置的 `impl Trait`（`fn f(s: impl AsRef<str>)`）写不出类型参数，接不上（rustc 报 `type annotations needed`）。方法照 Rust 的完整路径写，第一个参数是 `self`：`(extern @rust plain_lib::Point::norm (norm p:point) i64)`（`&self`）、`plain_lib::Point::moved`（`self`，拿走），关联函数 `plain_lib::Point::new` 一样；
- 函数参数按声明的类型交：`@tail` 的是 `TailParam<A>`，别的是 `&rt::StepFn(..)`：它是 `Step<A, B>`，给出的 Rust 类型是 `rt::Word` 时也是 `Cond<A>`（不是 0 为真），宿主函数的参数类型定用哪个（`S: Step<A, B>` 或 `C: Cond<A>`），所以生成的代码不必知道，只有声明的库也一样；每个实参一个自己的闭包类型，rustc 由它推出类型参数；`p...` 的实参各是一个闭包，没有共同的类型，所以交 `&[e1 as &dyn Step<A, B>, ...] as &[&dyn Step<A, B>]`（`HostSig` 说那个参数是 `Shape::Many(Shape::Cond(..))` 时是 `&dyn Cond<A>`）（`S` 是 `&dyn Step<A, B>`；没写实参时是这个类型的空切片），每个实参一次动态调用（`union`、`first`、`best` 每张列表调一次，不逐个元素）；只写一个实参时交 `std::slice::from_ref(e1)`，`S` 是它的闭包类型；给出 `Tail` 的，生成的代码再按 `rt::tail_parts` 调用选中的那个参数的实参（在尾位置时仍是尾调用）；
- **字典**：签名的每个约束（每个实参各有类型的 `x:a...` 的除外）在 `cx` 之后交一个 `&D3`：`D3` 是生成的零大小的类型，每个用到的（trait，Rust 类型）一个，实现那个 trait 的 Rust trait（`trait` 项的 `@rust`，第 3 节），每个方法调用这个类型的字典函数（没有角色的 trait，如 `number`，直接调用这个类型的实现的 `extern` 方法；那样的方法要不收字典），结果经 `rt::Back::back` 换成方法的结果类型；rustc 由 `&D3` 推出 `E`，单态化、内联：

  ```rust
  pub struct D3;
  impl tenon_lang::std::num::Eq<u64> for D3 {
      #[inline]
      fn eq(&self, cx: &Cx, x0: &u64, x1: &u64) -> Result<u64, Error> {
          Ok(rt::Back::back(eq_2(cx, x0, x1)?))
      }
  }
  let l7: Vec<u64> = rt::wrap(rt::host(cx, tenon_lang::std::list::distinct, (&D3, l6))).ok("list.distinct")?;
  ```

  嵌套的约束（`eq [a]` 要 `a: eq`）在字典函数里交内层的类型：`tenon_lang::std::num::eq_list(cx, &D4, a, b)`。生成器只要 `trait` 项的 `@rust` 路径、方法的 Rust 名字和签名的约定（`ir::rust_trait`），不按名字认 std 的函数。
- **每个实参各有类型的 `x:a...`**（`print`）：每个实参一个 `&P1(&x) as &dyn tenon_lang::Apply<R>`，`P1` 是生成的类型（每个（trait，Rust 类型）一个），包着实参的引用，`apply(cx, k)` 调用 `D3` 的第 `k` 个方法；没写实参时是收到的值；
- 存在 `Rc` 里的外部类型（`obj`、没有 `@clone`）和它的列表、`X?` 的实参交 `rt::Given::given(x, &mut Default::default(), "M.NAME")?`（`ir::holds_rc`）：函数收 `&T`、`Option<&T>`、`Vec<&T>` 时借（`Rc` 放在调用的语句的临时值里），收 `T`、`Option<T>`、`Vec<T>`、`&[T]` 时每个元素 `Rc::try_unwrap`（`&[T]` 要连续的 `T`，所以也取出），共享着时是运行时错误 `M.NAME takes its argument, which the program still holds: ...`。所有权那一遍把签名未知（只有声明的库）的内置函数的这种参数当作拿走，所以变量最后一次用到时移进去，不共享；元组里的这种位置交它的复制（`Rc::clone`），只能借；
- 结果经 `rt::Back::back` 换回（`Rc<T>` 从 `T`、`Option<T>`、`Vec<T>`；`u64` 从 `usize`、`isize`、`u32`、`bool` 及其 `Option`、`Vec`，`Arc<str>` 从 `String`、`&str`、`Box<str>`、`Cow<str>`、`PathBuf`（不是 UTF-8 的部分按 `to_string_lossy` 换），`Option<String>`、`Option<&str>`、`Option<PathBuf>`、`Vec<String>`、`Vec<&str>`、`Vec<PathBuf>` 同样，元组按位置），结果的类型带类型变量或不读时不换。

没有结果的内置函数（`print`、`assert`）没有声明的最后一个参数：少写参数时 IR 的 `last` 是上一步的输出，填下一个参数（`x |> print` 的 `x`）；写全时最后一个参数是写一次的，`last` 是它的实参（`(assert c m)` 的 `m`），是 `x:a...` 的没有 `last`。生成的代码把 `last` 和写出的实参一样交给它的参数。std 的函数是 `tenon_lang::std` 的泛型函数（《[语言的模块](std.md#rt)》 第 1.2 节）。

**Rust 路径和生成的代码所在的 crate**：项声明的路径（`@rust PATH`、`(rust MODULE)` 的 `MODULE::NAME`，《[语言的模块](std.md#rust-paths)》 第 1 节）原样写进生成的代码，所以它要在**编进生成的代码的那个 crate** 里指得到那个函数或类型：

- `crate::` 开头的路径指登记它的 crate：用这个库的程序只能编进那个 crate（由它自己的 `build.rs` 编）。玩具宿主写 `(rust crate::toy)`，编进每个把它的代码放在模块 `toy` 里的 crate（测试 `lang_files`、`host`、对比测试的 crate、`toy-build`）。
- 以 crate 名开头的路径（`eggy1::builtin_passes`）在看得见那个名字的地方都指得到：依赖它的 crate 里（项要是 `pub` 的），和登记它的 crate 自己里，那时它的根要写 `extern crate self as NAME;`。mba 写 `eggy1::…`，eggy1 的 `lib.rs` 有 `extern crate self as eggy1;`。std 写 `tenon_lang::std::…`，任何依赖 `tenon-lang` 的 crate 里都指得到。
- `install` 核对路径时（第 5 节），`typed!`、`rust_path!` 给的路径里 `crate::` 已换成 crate 的名字（`CARGO_CRATE_NAME`），声明的 `crate::` 配任何 crate 名，别的要完全相同。

### 10.7 只在进程里的

- 运行时才给出的程序和定义：`run`、`execute`、`Session`、`Compiled::function`、命令 `tenon`，Python 的模块（《[Python 绑定](python.md)》）。宿主自己决定什么时候跑编译好的程序（eggy1 的命令行见《[eggy1 的程序](../../docs/mba/program.md#command-line)》 第 3 节）。
- 快路径 `Fun::native`、`Step::native`、`RunStep`（第 4 节）：编译后的代码没有，宿主走它的通用路径，结果相同；数快路径调用次数的东西（玩具宿主的 `fast_calls`）两条路不同。
- 纯的值参数用上次的值（《[求值](evaluation.md#model)》 第 0 节）：编译后的代码每次都求，程序分不出来。
- `tenonc tenon` 登记的库（第 10.1 节）：存在 `Rc` 里的值（`rt::Held<T>`：`Obj` 里放编译后同一个 `Rc<T>`）由 `Conv::of_taken` 交出：调用给的值除了调用没有别人持有（`Obj`、包着它的列表、`X?`、元组的 `Rc` 都只有一个持有者，最后一个参数是调用拥有的）时移出 `Rc`，否则复制 `Rc`，所以收 `T` 的函数和编译后一样只在最后一次用到时取得到。上面那条纯的值参数的值不为类型带这种值的参数保留（`kept_args`，`ir::holds_rc`），否则保留的值也算持有者。

对比测试 `tenon-lang/tenon-rust/tests/differential.rs` 把 `tenon-lang/tests/lang` 和 `tenon-lang/tests/bench` 里检查通过的每段程序（std 和玩具宿主）编进一个 crate（`target/tenon-rust-diff`）运行，和进程里运行的比较写出的行、值、错误和玩具宿主的缓存命中数；读 `fast_calls` 的程序只在进程里跑。`toy-build` 的测试 `tests/compiled.rs` 用同样的比较检查 `build.rs` 的写法。
