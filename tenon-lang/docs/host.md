# 宿主怎样登记

语言（crate `tenon-lang`，目录 `tenon-lang/`）不依赖任何宿主：它的内置函数、外部类型和每个程序都打开的模块，除了它自己的（`std`），都由**宿主**登记。`tenon-lang` 的测试有两个宿主：语言文件的测试和 `tests/host.rs` 登记玩具宿主 `toy`（`tenon-lang/tests/toy/`：`mod.rs` 和源 `sym.tn`、`toy.tn`），要用内部的单元测试登记 `table`（`tenon-lang/src/tests/table.rs`）。本文的例子取自玩具宿主。宿主把自己的源和 Rust 代码做成一个 `Library`，进程开头 `install` 一次；之后 `Program`、`run`、`execute` 读、查、跑的程序都看得见它们。`extern` 一侧的写法（声明、类型、`@pure`、运算符）见《[语言的模块](std.md#declarations)》 第 1 节，本文是 Rust 一侧。

## 1. 公开的名字

`tenon-lang` 的子模块除了 `shell` 和 `testing`（feature `testing`）都是 `pub(crate)`；宿主只用 `tenon-lang/src/lib.rs` 用 `pub use` 公开的名字，写成 `tenon_lang::NAME`（`tenon_lang::Library`、`tenon_lang::Value`），crate 的边界由编译器保证。要用内部的测试放在 `tenon-lang/src/tests/`。std 的 Rust 代码（`tenon-lang/src/std/`）还用核心的一些不公开的接口：扫描测试 `tenon-lang/src/tests/std_surface.rs`（`std_uses_only_the_listed_internals`）列出它们（`INTERNAL`：经路径读的 `MODULE::NAME`，类型的项 `TYPE::NAME`；方法按名字找，接收者的类型写在 std 里时只算那个类型的），std 用到单子以外的、或单子上的不再用时失败。这张单子就是 std 拆成单独的 crate 时要公开的东西。

公开的名字按用途分：

| 用途 | 名字 |
|---|---|
| 登记 | `Library`（`Library::declared` 见第 2.3 节）、`Named`（`native!` 给出）、`install`、`check`、`installed`、`Registry`、`Start`、`Global` |
| 原生代码 | `NativeFn`、`Typed`、`Call`、`Fun`、`NativeCall`、`Builtin`、`Last`、`Value`、`Error` |
| 值和 Rust 类型 | `Foreign`、`Obj`、`Carrier`、`Rep`、`RepRef`、`Arg`、`Ret` |
| 运行 | `Program`、`Compiled`、`run`、`execute`、`execute_then`、`Options`、`Outcome`、`Ran`；交互式会话 `Session`、`Reply` |
| 视图 | `Item`、`Expr`、`Module` |
| 签名 | `Sig`、`Param`、`Ty` |
| 文本和数 | `code_part`、`depth_of`、`quoted`、`is_name`、`top_assignment`、`INF`、`clock_ns` |
| 命令行和测试 | `shell::main`；`testing::{lang_files, LangFiles, golden, Golden}`（feature `testing`） |

宏 `rust_path!`、`native!` 由 `#[macro_export]` 放在 crate 的根上（宿主写 `tenon_lang::native!`）。

## 2. `Library`

`Library::new(name)` 是一个名为 `name` 的空库；下面的方法都返回 `&mut Library`，可以连着写。玩具宿主的（`tenon-lang/tests/toy/mod.rs`，有删节）：

```rust
pub fn library() -> Library {
    let mut l = Library::new("toy");
    l.source("sym", include_str!("sym.tn"), "the toy host's element type");
    l.source("toy", include_str!("toy.tn"), "the toy host's library");
    l.opens("sym");
    l.foreign::<Sym>(tenon_lang::rust_path!(Sym)).foreign::<Tally>(tenon_lang::rust_path!(Tally));
    l.func("sym.size", native!(size));
    l.func("sym.(show sym).show", native!(show_sym));
    l.func("toy.tally", native!(tally));
    l.native("toy.scopes", NativeFn::of_call(scopes));
    l.native("toy.scope", NativeFn::owned(scope));
    l.native("toy.memo", NativeFn::owned(memo));
    l.around(|sig, f| match TIMED.contains(&sig.name.as_str()) {
        true => timed(sig, f),
        false => f,
    });
    l.on_start(start);
    l
}
```

### 2.1 源、打开的模块、外部类型

- `source(module, text, about)`：模块 `module` 的源文本 `text`（一般是 `include_str!`），按登记的顺序读；`about` 是几个字的说明，列出模块时（`Module::about`，第 9 节）写在模块名旁边。源里只读 `foreign`、`trait`、`type`、`extern`、`impl` 项和定义（也包括 `@junction`、`@convert` 的 `def`）（《[语言的模块](std.md#declarations)》 第 1、1.1 节）。
- `opens(module)`：每个程序都打开 `module`，它必须是本库的一个源（`toy` 打开 `sym`）。别的源由程序 `(import "NAME")` 读入（`(import "toy")`）；每个程序都打开的不能导入。
- `foreign::<T>(path)`：外部类型 `T::NAME` 的值由 Rust 类型 `T` 存，载体 `obj`；`path` 是 `T` 的 Rust 路径，明确写出（`"lang_files::toy::Sym"`，或 `rust_path!(Sym)`），不用 `std::any::type_name`（它的写法不保证稳定），留给以后把程序编译成 Rust 的后端。登记的源里同时要有 `(foreign NAME obj)` 项。std 也经同一条路登记 `num`（`u64`，`word`）、`text`（`std::sync::Arc<str>`，`str`）、`array`（`std::vec::Vec<a>`，`seq`，参数的字母代表参数的 Rust 类型）。`Registry::rust_type(name)` 给出登记的 `TypeId`、路径和载体。

### 2.2 代码

每个 `extern` 项（`impl` 的 `extern` 方法也是）的代码按**全名**登记：`"sym.size"`、`"toy.memo"`、方法写 `"sym.(show sym).show"`、`"toy.(show tally).show"`（模块、`.`、`(TRAIT 类型)`、`.`、方法名）。短名不认：登记 `"f"` 而源声明的是 `t1.f` 时报 `the code of f is registered, and its sources declare no extern f`。

- `define(full, f)`：`f` 拿到声明（`&'static Sig`）给出 `NativeFn`；用在代码要看声明的地方（比如按结果是 `X` 还是 `X?` 给出不同的包装，按参数的布局读函数参数）。
- `native(full, f)`：代码 `f: NativeFn` 不看声明。
- `func(full, native!(f))`：普通的 Rust 函数 `f`，即 `native(full, NativeFn::of(native!(f)))`（第 3 节）。
- `around(f)`：本库的每个 `extern` 的代码做好后再经 `f(sig, code)` 包一层，一个库至多一个（再写替换前一个）。玩具宿主用它给表 `TIMED` 里的内置函数加时限：过了 `toy.time_limit` 就把最后一个参数的值作成结果类型的值给出（原样、它的 `some` 或只有它的列表），不再运行代码；包装做出的 `NativeFn` 没有 `Typed`。
- `on_start(f)`：每次程序开始运行（`execute`，第 6 节）、第一步之前调用 `f(&Start)`；一个库至多一个。玩具宿主在这里找到 `toy.time_limit`（第 8 节）。

### 2.3 只有声明的库

`Library::declared(name)` 是一个只登记源和 `opens` 的库，没有代码、没有外部类型的 Rust 类型：装了它的进程能读入、检查、降低（feature `ir`，`tenon_lang::ir`）程序，不能运行。用处是构建时的工具（`build.rs`）在没有宿主代码的进程里读宿主的源。它的每个 `extern`（`impl` 的方法也是）的代码是"只有声明"（运行到时报 `NAME is declared without code, which a program read to be lowered does not run`）；给它登记代码或 Rust 类型是错误（`library mba is declared without code, and the code of mba.f is registered`、`... and a Rust type is registered for term`）。下一节表里依赖代码的检查对它不做：每个 `extern` 都有代码、每个 `foreign` 项都有 Rust 类型、代码合声明（运算符的代码、`@tail` 和 `NativeFn::tail`、`Typed` 的参数和结果的形状）；`around` 对它没有作用。读入时依赖代码的还有一处：`@pure`、没有参数、给出字面量类型的 `extern` 的值在运行前算好（`inf`），只有声明的库的这种调用留在程序里。

宏：

- `rust_path!(p)`：写在哪个模块里，就给出那个模块的路径接上 `p`（`concat!(module_path!(), "::", stringify!(p))`）。在测试 `lang_files` 的模块 `toy` 里写 `rust_path!(Sym)` 得 `lang_files::toy::Sym`。从别处引入的名字得到的是登记处的路径（在 `toy` 里写 `native!(other::f)` 得 `lang_files::toy::other::f`，不是 `f` 定义处的路径），后端要用前得改成完整路径。
- `native!(f)`：`Named { f, path: rust_path!(f) }`，函数和它的路径，交给 `func` 或 `NativeFn::of`。

## 3. `NativeFn`

一个内置函数的 Rust 代码：`Fn(&Call, Last) -> Result<Value, Error>`，`Send + Sync`。`Call` 是这次调用（第 4 节）；`Last` 是声明的最后一个参数的类型的一个值（`Last::Own(Value)` 或 `Last::Ref(&Value)`，`get()` 借用，`value()` 取走；没有最后一个参数的声明拿到 `Value::Nothing`）；结果是声明的结果类型的值。值怎样交给最后一个参数（经哪个 `@junction`、`@convert` 定义）检查时已经定好（《[求值](evaluation.md#junctions)》 第 3 节），代码只看到声明的类型的值；它不再判断类型，`Value` 的变体不对时是 `unreachable!`。

做法有五种：

| 做法 | 写法 | 有 `Typed` |
|---|---|---|
| `NativeFn::new(f)` | `f: Fn(&Call, Last) -> Result<Value, Error>`：`(move \|c, x\| match past() { true => Ok(give(x.value())), false => f.call(c, x) })`（玩具宿主的时限包装） | 没有 |
| `NativeFn::owned(f)` | `f: Fn(&Call, Value) -> Result<Value, Error>`，最后一个参数的值取走：`NativeFn::owned(scope)` | 没有 |
| `NativeFn::of(native!(f))` | 普通的 Rust 函数：前面的参数依次取值参数的值，最后一个取最后一个参数的值，结果转成值 | 有 |
| `NativeFn::of_call(f)` | 同 `of`，`f` 的第一个参数另是 `&Call`：`fn scopes(c: &Call) -> u64` | 没有 |
| `NativeFn::tail(f)` | `f: Fn(&Call, Last) -> Result<(usize, Value), Error>`：声明带 `@tail` 参数的内置函数，`f` 给出要调用的参数的位置和交给它的值，由调用内置函数的代码去调用（std 的 `if`：`Ok((if c.holds(0, x.get()) { 1 } else { 2 }, x.value()))`），所以调用在尾位置时那一个参数也在尾位置（《[语言的模块](std.md#declarations)》 第 1 节）；别的代码用 `call` 运行它时，它自己经 `Call::run` 调用 | 没有 |

`of`、`of_call` 的函数最多六个参数（不算 `&Call`），按 `Arg` 读参数、按 `Ret` 做结果（第 7 节）：

```rust
l.func("sym.size", native!(size));               // (extern @pure (size s:sym) num)，fn size(s: &Sym) -> usize
l.func("toy.tally", native!(tally));             // (extern (tally n:num from:tally) tally)，fn tally(n: u64, from: &Tally) -> Tally
l.func("list.index", crate::native!(index));     // (extern @pure (index i:num l:[a]) a?)，fn index(i: u64, l: &[Value]) -> Option<Value>
l.func("toy.drop_first", native!(drop_first));   // (extern (drop_first s:sym) sym?)，fn drop_first(s: &Sym) -> Option<Sym>
```

带函数参数的（`best`、`union`、`memo`、`scope`）写成 `new`、`owned`，用 `Call` 和 `Fun` 调用函数参数；只要读调用的状态的写成 `of_call`；把收到的值原样传下的（`id`、`skip`）用 `owned` 拿走值而不复制。

**`Typed`**：`NativeFn::of` 做的代码还留着包装前的 Rust 函数，`NativeFn::typed()`、`Builtin::typed()` 给出：`f`（函数本身，`Arc<dyn Any + Send + Sync>`）、`path`（`native!` 写的路径）、`sig`（它作为 `fn` 类型的 `std::any::type_name`）、`params`（参数的形状，最后一个参数在最后）、`borrowed`（按位：参数 `i` 借用（`&T`、`&[T]`、`&str`，及其 `Option`、元组）时第 `i` 位是 1，取得时是 0）、`result`（结果的形状）。它给 `install` 核对载体和 Rust 类型（第 5 节），也留给以后的后端直接调用，不经 `Value`。`new`、`owned`、`of_call` 和 `around` 包过的代码没有 `Typed`，不核对。

公开的接口做不出的两种代码只在 crate 里面写（`Library` 的 `pub(crate)` 方法 `imp`）：读 `where` 约束的字典的（`Call::dicts`，`table` 的 `put`、`get`），和不是结构化的 `eq`、`show` 方法（`Impl::Unstructural`，std 的 `(show num)`，《[trait 和实现](traits.md#builtin-traits)》 第 7 节）。经 `native`、`define`、`func` 登记的方法都是结构化的：玩具宿主的 `sym.(show sym).show` 就是 `Foreign::show`。

## 4. `Call`、`Fun`、`NativeCall`

`Call` 是一次调用，每次在栈上做出：

| 方法 | 给出 |
|---|---|
| `values()` | 值参数的值，按参数的位置；函数参数的位置是 `Value::Nothing` |
| `value(i)` | 第 `i` 个参数的值 |
| `arg::<A>(i)` | 第 `i` 个参数按 `A: Arg` 读出（`c.arg::<&str>(0)`） |
| `arg_count()` | 调用写出的参数个数 |
| `run(i, v)` | 第 `i` 个（函数）参数用在 `v` 上，结果作成那个参数的结果类型的值 |
| `holds(i, v)` | 第 `i` 个（条件）参数对 `v` 不是 0 |
| `scoped(f)` | `f` 作为一个作用域：里面的赋值到它结束为止 |
| `state::<T>()`、`with_state(v, f)` | 运行的状态栈：最里层的 `T`；`f` 期间把 `Rc<T>` 放在最里层，这次运行和它启动的运行都看得见（玩具宿主的 `scope` 放深一层的 `Depth`，`scopes` 读它） |
| `failed()` | 当前运行里嵌套的运行记下、又没能返回的错误（第 6 节 `Error::fail`） |
| `run_id()` | 区分同时进行的各个运行的一个数（按运行分开记录的代码用它作键） |

值参数在代码运行之前由语言按声明求好（实参是全局变量时直接读它的值）；代码看不到实参写成什么样。`print` 的 `x:a...` 这样每个实参各有类型的参数不求值。

**`Fun`**：一个函数参数，作成可以反复调用的句柄，`Fun::of(call, i)`：

- `call(x)`：在 `x` 上运行它，作为一次单独的运行，深一层；`call_with(x, state)` 运行时把 `state` 放在状态栈的最里层。
- `id()`：在缓存键里区分函数：一个进程里可能给出不同结果的两个函数从不同号，没变的同一项一直同号（原样交过去的定义在哪里写都是它的号，别的是写出的那一项的号，运行时做的项各有新号；改写了它开头的库或序言里的函数的程序，共有的项在它里面另有号）；读所在运行的变量的函数是 `None`，结果不该缓存；它自己先绑定再读的变量不算（序列里前面的赋值、`case` 的分支绑定的名字），展开的 `@inline` 函数体里的也不算，包括调用留给上一步的输出的参数（`(index 0) | (else 0) | list.one` 有 `id`）。
- `name()`：函数名或写出的项，用于报错。
- `failed()`：同 `Call::failed`。
- `Compiled::function(full)`：程序里全名 `full`、除了最后一个参数没有参数的定义，作成 `Fun`（没有这个定义时 `None`），给程序外面的代码调用，它的调用是自己的运行（层数默认 2000）；在运行里调用（`execute_then`），借着 `Compiled`（宿主的测试由它拿库的源里的定义，像内置函数收到的函数参数那样调用）。
- `native()`：**快路径**。函数体只是一个内置函数的调用、最后一个参数留给上一步的输出、值参数不读那个输出时（`toy.memo` 收到的 `(caps limit)`），给出 `NativeCall`：`builtin()` 是被调用的内置函数（登记的 `extern`；读程序时做的标签构造函数、`case` 和方法没有快路径），`with_values(f)` 深一层、用这次调用的值参数的值和函数参数（`&[Fun]`）调用 `f`：`Fun` 在第一次用时做好、之后重用，值参数每次求值，纯的照《[求值](evaluation.md#model)》 第 0 节可以用上次的值。`junction()` 是检查给这个调用选的 `@junction` 定义。库按 `Builtin::id`（或模块和名字）认出这个内置函数，直接调用它的 Rust 代码，不经值：

```rust
fn run_fast(p: &Fun, g: Value) -> Result<Value, Error> {
    let direct = p.native().filter(|n| {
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
            Value::Seq(g.elems().iter().map(|v| Value::Obj(Obj::new(caps(k, of_sym(v))))).collect())
        }),
        None => p.call(g),
    }
}
```

## 5. `install`、`check` 和一致性检查

`install(libs)` 每个进程一次：在 `libs` 前面放上语言自己的库 `std`（宿主不写它），检查名字（下面的前十二条），建好登记表（泄漏成 `&'static`），然后按依赖的顺序读各个源：外部类型、trait、类型、`extern` 声明连同代码（核对最后四条）、序言。宿主的入口先调它，失败时 panic；`tenon-lang` 的语言文件的测试和 `tests/host.rs` 装 `[toy]`，单元测试装 `[table]`。

- 同一组库（按库名的顺序比较）再 `install` 一次什么也不做，给出第一次的结果；另一组报 `the libraries std toy are installed; std cannot be installed too`（前面是已装的，后面是这次的，都含 `std`）。
- `installed()` 给出登记表 `Registry`；没装时 panic `no libraries are installed: call tenon_lang::install first`。
- 源里的项读错（`extern` 的声明、`foreign` 项……）在 `install` 时 panic：`the source of sym: line 8: ...`。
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
| 登记的 Rust 类型有本库的 `foreign` 项 | `library t: Table (table) is registered for the foreign type table, which its sources do not declare` |
| 载体一致 | `library t: the foreign type table is carried as word; its Rust type Table is carried as obj` |
| 每个 `foreign` 项都有 Rust 类型 | `library t: the foreign type thing has no Rust type: register it (Library::foreign)` |
| 代码合声明：运算符的是在字上算的代码，个数对；别的是原生代码 | `(extern @pure (t1.! a:num) num): no code that fits its declaration` |
| 声明带 `@tail` 参数的代码由 `NativeFn::tail` 做，`tail` 做的代码的声明带 `@tail` 参数（`around` 包过的不再是） | `(extern (t1.f @tail p:a->a x:a) a): a parameter is @tail, so its code is made by NativeFn::tail`、`(extern (t1.f p:a->a x:a) a): its code is made by NativeFn::tail, so a function parameter is @tail` |
| 有 `Typed` 的代码，参数个数 | `(extern ...): PATH (SIG) takes 2 parameters` |
| 有 `Typed` 的代码，每个参数的形状 | `(extern @pure (t1.f x:num) num): tenon_lang::tests::builtins::text_of (fn(&str) -> u64) takes a text as parameter 1`、`... takes a tally as parameter 1` |
| 有 `Typed` 的代码，结果的形状 | `(extern @pure (t1.f x:num) num): ... gives a text` |

形状和类型的对法：`Value`（任何值）配任何类型；`u64` 这样的配载体是 `word` 的类型，`&str`、`String` 配 `str` 的，`Vec<T>`、`&[Value]` 配 `seq` 的（元素再对 `T`），`&T`、`T`（`T: Foreign`）配 Rust 类型的 `TypeId` 是 `T` 的外部类型，`Option<A>` 配 `X?`，`(A, B)` 配元组。`word`、`str` 只看载体，不看 `TypeId`。形状写在报错里：`a word`、`a text`、`a sequence of ...`、`a tally`（外部类型的名字）、`none or ...`、`any value`。

## 6. 运行

- **`Program`**：读程序的状态。`Program::new()` 在模块 `program` 里，`Program::named(m)` 在模块 `m` 里，`Program::of_file(path)` 在文件名去掉 `.tn` 的模块里（不读文件）；`read(text)` 读一段源文本（可以分几次读，导入的文件按当前目录找）；`show_from_here()` 让 `Compiled::items` 从下一项开始；`finish()` 检查并给出 `(Compiled, 警告)`。字段 `passes` 是读到这里的 `Compiled`。
- **`run(source, &options)`**：读、查、跑，给出 `Outcome { value, warnings }`。
- **`execute(&compiled, &options)`**：跑读好的程序，给出 `Ran { value, written }`：`value` 是最后一个顶层语句的值（最后是定义或赋值时没有），`written` 是它照类型的 `show` 写出的文本。
- **`execute_then(&compiled, &options, f)`**：同 `execute`，然后在程序最外层的作用域里调用 `f`（全局变量还是程序给的值），给出 `(Ran, f 的结果)`；测试用它在默认程序的变量下调用库的代码。
- **`Options { max_depth, print }`**：`max_depth` 是嵌套调用的最多层数，默认（`Options::default()`）2000（《[函数定义](functions.md#redefinition-recursion)》 第 6 节）；层数按这次运行数，原生代码里再 `execute` 的运行从 0 数起，`Fun::call` 和它所在的运行合起来数。`print`（`Option<Rc<dyn Fn(&str)>>`）是 `print` 写出的去处：每次 `print` 调用它一次，给出写的一行连同换行（`"a 1
"`）；`None`（默认）是启动这次运行的运行的去处——原生代码在运行里再 `execute` 的运行写到外面的运行的去处，最外层是进程的 stderr。去处是线程的状态，运行结束时恢复。语言写出的只有 `print`：`assert` 的失败是错误，警告是返回的。宿主要给全局变量设值时把 `NAME = VALUE` 写进程序的源（《[程序](program.md#run-api)》 第 3 节），eggy1 的命令行就是这样写 `mba.num_type = "u8"` 的。
- **`Error`**：读、查、跑的错误都是它，`run`、`execute`、`install`、`check` 和原生代码都返回 `Result<_, tenon_lang::Error>`。消息是私有的：`Error::new(msg)` 做一个，`message()` 读，`Display` 写出它。`fail()` 把它记成当前运行的错误，给嵌套的运行用：在 `Fun::call` 里失败、又不能返回 `Result` 的代码（只给出 `Option` 的回调）调 `e.fail()`，之后这个运行的每一步都给出这个错误；外层用 `Call::failed()`、`Fun::failed()` 查。

跑的程序只经 `Compiled`：宿主不碰语法树。宿主要给程序配上自己的东西时（比如运行前要设好的外部状态），包一个 `Compiled`，`Deref` 到它，运行时调 `tenon_lang::execute`。

读、检查、运行一个程序做出的东西（语法树、检查写下的类型、接点和字典、读程序时做的标签构造函数、`case` 和方法、各处第一次运行时编出的代码）都归持有它们的 `Compiled`、`Session` 或运行：最后一个持有者丢掉时一起释放，反复编译、运行、丢掉程序或往会话里喂项，进程不会按程序增长。每个进程留下的只有登记表、序言和至多 8 个程序开头导入的库（按最近用过的留）；全局变量和标签的名字按名字留，新名字才增加。

- **`Session`**：交互式会话（《[交互式会话](repl.md)》），一个逐项增长的程序，自己不读不写，读行、写出由调用方做。`Session::new(libs)` 装好 `libs`（同 `install`）并开始模块 `program` 里的一个程序；`feed(text)` 把 `text` 的项作为程序的下一项读入、只检查新的、执行它们，给出 `Reply { value, shown, warnings }`（`value` 是它的语句给出的值，定义、导入、赋值没有；`shown` 是照类型的 `show` 写出的文本，文本加引号，函数值和含函数值的值是它的类型；`warnings` 不含交互时没有意义的两种）；出错时给出 `Error`，会话回到这一项之前。`load(path)` 是 `feed` 一个 `(import "PATH")`，读过的文件再读一遍。`set_print(sink)` 设之后读入的项的 `print` 的去处，同 `Options::print`。不改变会话的查询：`type_of(expr)`（不执行，类型的文本）、`info(name)`（函数、内置函数、变量的说明，多行文本）、`browse(m)`（模块 `m` 的列表，`None` 是程序自己的模块）、`show()`（到现在的程序，一项一行，供阅读）、`history()`（读入成功的项，照 `tenon repl` 读的写法，`:save` 写出的）、`complete(prefix)`（以 `prefix` 开头、程序看得见的名字，排好序）。`Session` 里有 `Value`，不跨线程；全局变量的值是它自己的，不影响同一线程上别的运行。
- **`shell::main(libs, args)`**：命令行 `tenon` 的主体：装好 `libs`，按 `args`（不含程序名）运行 `FILE`、`-e SOURCE` 或 `-`（从 stdin 读），或 `repl` 开始交互式会话（《[交互式会话](repl.md)》，在 `Session` 上读行、写出；feature `repl` 打开时终端上有行编辑）；`FILE` 是文件名去掉 `.tn` 的模块，`import` 按它所在的目录找，别的在模块 `program`，按当前目录找；警告和错误写到 stderr（出错时退出码 1，用法不对时 2），程序的值照它的 `show` 写到 stdout。`tenon-lang` 的 bin `tenon` 只装 std；宿主装自己的库的 bin 照此叫 `tenon-库名`，用法相同，同在一个 target 目录里不会互相覆盖。
- **Python**：crate `tenon-py` 的 `tenon_py::module(m, libs)` 把这些入口做成宿主的 Python 模块（《[Python 绑定](python.md)》）。
- **`testing`**（feature `testing`）：两个 crate 共用的测试运行器。`lang_files(&LangFiles { dir, libs, show_obj })` 是不用 libtest 的测试的 `main`：`dir` 下每个 `.tn` 的每段程序在一个子进程里读、查、跑，结果和 `# expect` 行比较（`UPDATE_GOLDEN=1` 重写）；`golden(&Golden { dir, root, name, command, cut })` 在 `root` 里跑 `dir/cases.txt` 的每个命令行，和 `dir/out/` 的快照比较；`[repl]` 一组的每行是一个文件，它的行从 stdin 喂给 `repl`。

## 7. 值和 Rust 类型

**`Value`** 的变体是核心存值的方式：`Word(u64)`（载体 `word`：`num`、`bool` 的条件）、`Str(Arc<str>)`（`str`：`text`）、`Seq(Vec<Value>)`（`seq`：列表）、`Obj(Obj)`（`obj`：宿主的外部值）、`Fn(...)`（函数值）、`Tuple(Rc<[Value]>)`、`Sum(tag, Option<Rc<Value>>)`（和类型的值，`X?` 也是：`Value::none()`、`Value::some(v)`、`Value::opt(o)`、`as_some()`、`into_some()`）、`Nothing`（没有值的位置）。`elems()`、`into_elems()` 读列表，`same(o)` 是元素的相等（外部值按 `Foreign::same`）。

一个宿主的外部类型 `T` 要：

1. 实现 **`Foreign`**：`const NAME`（登记的名字，`"sym"`）、`same(&self, o)`（相等，`distinct`、`first`、`same` 用）、`show(&self)`（写法）。
2. 实现 `Clone`（值是共享的，克隆应当便宜：`Sym`、`Tally` 里是 `Rc`）。于是 `T` 有 **`Rep`**（载体 `obj`：`from_value`、`into_value`），能按值作参数和结果；**`RepRef`**（`&T` 借用读出）对每个 `Foreign` 都有。
3. 在源里写 `(foreign NAME obj)`，在 `Library` 里 `foreign::<T>(path)`；要比较、写出时在源里写 `(impl (eq NAME) (extern @pure (== x:NAME y:NAME) num))`、`(impl (show NAME) (extern @pure (show t:NAME) text))`，代码调用 `Obj::same`、`Obj::show`。

`Obj` 是共享的外部值：`Obj::new(v)`、`get::<T>()`、`same(o)`、`show()`、`type_name()`。

参数和结果的 Rust 类型（`NativeFn::of`、`of_call`、`Call::arg`）：

- `Arg`（参数）：`u64`、`usize`、`u32`（`inf` 和更大的数是 `u32::MAX`）、`bool`（1 和 0）取 `word`；`Arc<str>`、`String` 取 `str`；`Vec<T: Rep>` 取 `seq`；`&T`（`T: RepRef`，借用，不复制：`&Sym`、`&str`、`&[Value]`、`&Value`）；`Option<A>`（`X?`）；`(A, B)`（元组）。`word`、`str`、`obj` 的参数不分配。
- `Ret`（结果）：任何 `Rep` 的类型、`Value`、`Vec<Value>`、`Option<T>`（`None` 是 none，`Some(x)` 是 `x` 的 `some`）、`(A, B)`、`Result<T, Error>`（代码自己的失败）。
- `Rep` 有实现的类型：`u64`、`usize`、`u32`、`bool`（`word`），`Arc<str>`、`String`（`str`），`Vec<T: Rep>`（`seq`），`Foreign + Clone`（`obj`）。`from_value` 不会失败：检查已经保证实参是参数的类型。

**值不跨线程**：`Value` 里有 `Rc`（`Obj`、元组、和类型），不是 `Send`；全局变量的值、状态栈和缓存都是每个线程各自的。登记表是整个进程的，所以 `NativeFn`、`around`、`on_start` 要 `Send + Sync`，代码要用线程的状态时放在 `thread_local!` 里（玩具宿主的 `TIME_LIMIT`、`MEMO`、`FAST_CALLS`）。每个线程各自跑自己的程序；要并行时用多个进程。

## 8. 全局变量：`Global`

原生代码不按名字读语言的变量：`on_start` 里用 `Start::global(full)` 按全名找一次（程序没定义这个变量时是 `None`），得到 `Global`，之后读它：

- `word()`：当前作用域里绑定的数；不在运行里时是 `INF`。
- `value()`：当前绑定的值。
- `with(v, f)`：`f` 期间变量是 `v`，同一个只有赋值的序列，之后恢复（测试用）。

`Compiled::global(full)` 也给出 `Global`（命令行、测试）。玩具宿主读时限：

```rust
fn start(s: &Start) {
    TIME_LIMIT.with(|t| t.set(s.global("toy.time_limit")));
}
fn past() -> bool {
    let Some(g) = TIME_LIMIT.with(Cell::get) else { return false };
    let at = g.word();
    at != INF && clock_ns() >= at.saturating_mul(1_000_000)
}
```

`clock_ns()` 是进程第一次读时钟以来的纳秒数，语言的 `clock` 给出的是它的毫秒。

## 9. 视图

宿主打印程序或列出模块时只读视图，不碰语法树；名字照程序看得见的写法写出（《[名字和模块](modules.md#printing-names)》 第 6 节）。

- **`Compiled::items()`**：程序库之后（或 `Program::show_from_here` 之后）的项，`Item`：`Assign { full, shown, defines, value }`（`NAME = VALUE`：全名、程序写的名字、是定义还是赋值、右边）、`Import { path, qualified }`、`Statement(文本)`（一条语句，各步用 ` | ` 连成一行）、`TypeItem(文本)`、`Def { comment, pretty, one_line }`（签名注释、多行和一行的写法）。顺序：先是本模块的类型和 trait，再是语句、赋值、导入和 `def` 按读入的先后；每个函数只列一次，写最后的定义，在第一次定义的位置。宿主列出程序时由它写出。
- **`Expr`**：程序的一部分（`Item::Assign` 的右边、`Compiled::def_body(full)` 给出的函数体）：`word()`（写的是数时给出它）、`call_of(full)`（是全名 `full` 的内置函数的调用时给出各个参数，如认出 `time_limit = clock + MS` 这样的右边）、`text()`（一行）、`pretty()`（多行，每行约 100 列以内）。
- `Compiled` 的查询：`full_names(n)`（不带模块的名字在程序里指哪些全名）、`global(full)`、`variables(m)`（程序定义的模块 `m` 的变量名，按首次定义的顺序，如 `toy` 的 `keep`、`limit`、`use_upper`……）、`did_you_mean(said, n, known)`（未知名字的报错加上建议）、`signature(name)`、`def_signatures(keep)`、`value_type()`。
- **`Registry::modules()`**：登记的模块，`Module { name, about, opened }`，每个程序都打开的在前；**`Registry::module_listing(m, &compiled)`**：模块 `m` 的声明，各带说明，外部类型在前，然后是 `compiled` 在这个模块里的 `def` 的签名。宿主列出它的库时由这两个写出。`Registry::builtins()` 是全部内置函数，按 `Builtin::id` 排（`Builtin` 的 `name`、`module`、`sig`、`id`、`typed()`）。
