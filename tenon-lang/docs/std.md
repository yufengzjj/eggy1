# 语言的模块（std）

语言自己带七个模块：`opt`、`list`、`pipe`、`num`、`io`、`time`、`f64`，合称 **std**。它们的声明写在 `tenon-lang/src/std/{opt,list,pipe,num,io,time,f64}.tn` 里，Rust 代码在 `tenon-lang/src/std/mod.rs`（`tenon-lang` 的模块 `std` 的库 `std`，`tenon_lang::std::library()`），宿主把它同自己的库一起交给 `install`，一般放在第一个（核心不另加它，《[宿主怎样登记](host.md#install)》 第 5 节）；装了它的程序都打开前六个（《[名字和模块](modules.md#modules)》 第 2 节），所以程序写 `filter`、`index` 不用写模块；`f64` 不打开，程序要写 `(import "f64")` 或 `(import @qualified "f64")`（第 8 节）。本文是这些模块的参考：内置函数怎样声明（第 1 节），各模块的外部类型、函数、trait 和实现（第 2–8 节）。签名照 `--show-builtins` 的写法写（全名；它还在每个声明前写一行说明，这里略去）；它们怎样接到管线里（缺的参数、接点、单独写的函数名）是语言的一般规则，见《[求值](evaluation.md)》，本文只写各函数做什么。宿主登记的库见各库的文档，宿主怎样登记见《[宿主怎样登记](host.md)》。

例子都先写《[求值](evaluation.md#choosing)》 第 3.2 节的那组接点定义，再写下面几行，`#` 后是程序的值或写到 stderr 的：

```
(def (inc n:num) n + 1)
(def (dup n:num) (list.concat (list.one n) (list.one n)))
l = (list.concat (list.one 1) (list.one 2))     # [1, 2]
```

<a id="declarations"></a>
## 1. 内置函数的声明和实现

内置函数的签名用 `extern` 声明在它所属模块登记的源里：语言的七个源，和宿主登记的源（《[宿主怎样登记](host.md)》）；进程开头 `install` 时全部读入。宿主用 `Library::opens` 列出每个程序都打开的模块，别的模块的函数要在程序 `import` 它之后才看得见。函数体在 Rust 里实现；完整的签名以这些源为准（`--show-builtins` 按模块列出，写全名）：

```
(extern [@ATTR ...] (NAME [@tail] PARAM:TYPE ... LAST:TYPE) [RESULT] [where a: TRAIT + ..., b: TRAIT])
```

<a id="rust-paths"></a>
- **Rust 路径**：每个 `extern`（`impl` 的 `extern` 方法也是）和 `foreign` 项指向实现它的 Rust 函数或存它的值的 Rust 类型，写在源里，只读 `.tn` 就知道（编译成 Rust 的后端按它直接调用）。一个源至多写一项 `(rust MODULE)`，它的 `extern` 默认在 Rust 模块 `MODULE` 里，路径是 `MODULE::NAME`（名字是 Rust 的标识符时；运算符和 `impl` 的方法名一般写不成）；属性 `@rust PATH` 写在 `extern`、`foreign` 的其他属性中间，给这一项另写路径：`(extern @rust tenon_lang::std::pipe::if_then (if ...) b)`、`(impl (eq num) (extern @rust tenon_lang::std::num::eq_num @pure (== x:num y:num) num))`、`(foreign @rust eggy1::cand::Cand term obj)`；外部类型没有 `@rust` 时同样取 `MODULE::NAME`。`PATH` 是 `NAME::NAME...`，可以带类型参数（`std::vec::Vec<a>`，字母代表参数的 Rust 类型），`extern` 的路径可以带 Rust 的泛型实参（`plain_lib::f::<&str>`，`::<...>` 里不能有空白和括号），以 crate 名开头；`crate::` 开头的是登记它的那个 crate（玩具宿主编进几个测试 crate，写 `(rust crate::toy)`）；编译成 Rust 的代码原样写这个路径，它和生成的代码所在的 crate 的关系见《[宿主怎样登记](host.md#rust)》 第 10.6 节。写成 `MODULE.NAME` 报 `a Rust path is written with ::, not .: host.f`，一个源写两项报 `a source has one (rust MODULE)`，一项写两个 `@rust` 报 `@rust is written once`；程序里写 `(rust ...)` 报 `Rust paths are only declared by the sources the language and the host register`。路径是一个词：`NAME::NAME...`（连同 `::<...>`）读成一个记号，类型参数另读。路径只由登记表读（`Registry::rust_path`，IR 的 `HostFn::path`），`install` 核对它们（《[宿主怎样登记](host.md)》 第 5 节）；程序读登记的源时跳过 `extern`、`foreign` 和 `(rust ...)` 项（这些只由登记表读，程序不再读一遍），`impl` 的 `extern` 方法的 `@rust` 不用，`--show-builtins` 也不写。std 的源各写 `(rust tenon_lang::std::MODULE)`，函数在 `tenon_lang::std`（第 1.2 节）。
<a id="crates"></a>
- **Rust 包**：源里的 `(crate "NAME" "VERSION")`、`(crate "NAME" @path "DIR")`、`(crate "NAME" @path "DIR" "VERSION")` 写它的 Rust 代码所在的包，`tenonc build` 把它写进生成的 crate 的 `Cargo.toml`（《[宿主怎样登记](host.md#tenonc-build)》 第 10.1 节）：`NAME` 是 Cargo 的包名（字符串，`-` 照写，只有字母、数字、`-`、`_`），`VERSION` 是 Cargo 的版本要求，原样写进去；`@path` 的 `DIR` 相对源所在的文件的目录（`Library::source_file`；别的登记的源照写的），可以再带版本。一个源可以写几项，同一个包名写两次报 `crate "regex" is written twice`；没有版本也没有 `@path` 报 `(crate "regex") needs a version or @path`。登记表读这些项（`Registry::crates`），程序读登记的源时跳过它们；程序里写报 `Rust packages are only declared by the sources the language and the host register`。带 `(crate ...)` 或 `(rust ...)` 的文件是**库的源**（《[模块和名字](modules.md#import)》 第 3 节）。库的函数可以给出 `Result<T, E>`（`E: Display`，库自己的错误类型）：`extern` 照 `T` 声明结果（`Result<(), E>` 不声明结果），`Err(e)` 是运行时错误，消息是 `extern` 的全名加 `e` 的 `Display`（`plain.parse: invalid digit found in string`）；给出 `Result<T, tenon_lang::Error>` 的宿主函数的错误原样（《[宿主怎样登记](host.md#host-calls)》 第 10.6 节）。

- `where` 写类型变量要的 trait 的实现（《[trait 和实现](traits.md#impl)》 第 2、3、7 节）：`(extern @pure (distinct l:[a]) [a] where a: eq)`、`impl` 的 `extern` 方法 `(extern @pure (== x:[a] y:[a]) num where a: eq)`。trait 是登记的源声明的（语言的 `eq`、`ord`、`arith`、`show`），这些源的 trait 在读 `extern` 声明之前读好；写本模块的、每个程序打开的模块的 trait 名，或全名；未知的报 `NAME: unknown trait eqq`，字母不是声明的类型变量报 `NAME: unknown type a in where`。调用照约束传实现，Rust 的实现把这些实现的字典作为泛型的类型参数收下（按签名写约束的次序，每个一个 `&E`；trait 的 `@rust` 给出 `E` 要实现的 Rust trait，《[宿主怎样登记](host.md#dictionaries)》 第 3 节），字典是结构化的时比较就是 `Value::same`、写出就是按结构写，不运行方法。
- 类型（写法见《[词法和语法](syntax.md#types)》 第 4 节）：外部类型（语言的 `num`、`text`，宿主登记的，第 1.1 节；带类型参数的写成 `(table a b)`）、列表 `[X]`（模块 `list` 的外部类型 `(array X)`，声明带 `@brackets`）、`X?`（`X` 或 none：`list.index` 的结果，`same` 的 `r`；模块 `opt` 带 `@postfix` 的别名 `(opt X)`，登记的源的 `type` 项在读 `extern` 声明之前读好，所以声明里可以写 `X?`）、元组 `(A, B, ...)`、函数类型 `A->B`。声明用**类型变量**（一个小写字母，每个声明各自的一套）写多态的签名：`(extern (filter c:a->num l:[a]) [a])`、`(extern (union p:[a]->[b]... l:[a]) [b])`；每个调用处给它们新的推断变量，按参数定下。`TYPE...` 只写在函数参数上（任何函数类型，不看结果是什么）和没有结果的函数的最后一个参数上，别处报 `only function parameters take ...`。只有最后一个 `TYPE...` 参数用到、别的参数和结果都不用的类型变量（`(print x:a...) where a: show` 的 `a`）在每个实参处各是那个实参的类型，它的约束对每个实参各要一次（`(print 1 "a")` 要 `show num` 和 `show text`）；只有没有结果的函数能这样写，它的实参由实现按写法读出（`print`），同样在用到任何一个之前按写出的顺序全部求值。最后一个参数是 `TYPE...` 时，一个实参都没写算作最后一个参数没写，由上一步的输出填入一个值（《[求值](evaluation.md#partial)》 第 8 节）；别的 `TYPE...` 可以一个实参都不写，得到自然的空的情形（`(union)`、`(first)` 没有分支，给出空列表）；没有别的可以省略的参数。
- 作参数时只分两种（《[函数定义](functions.md#params)》 第 2 节）：**值参数**（不是函数类型的任何类型：`num`、`text`、外部类型、列表、`X?`、元组、类型变量）在调用时、函数运行之前求一次值（`index` 的下标、`assert` 的 `msg`），实参是任何给出这个类型的值的一项；**函数参数**（`p:[a]->[b]`、`c:a->num`、`f:a->b`）不求值，原样传进去，在函数里运行：只有一个参数、结果不是函数的函数类型，写在那里的一步是函数值，里面没写最后一个参数的调用读这个函数被给的值（《[求值](evaluation.md#model)》 第 0、5 节），给出数的（`filter`、`any`、`all`、`if` 的 `c:a->num`）和给出列表的一样按一步读，运算符表达式也是一步。任何位置的参数都可以是任何类型（`same` 的 `r:a?` 不是最后一个）。每个内置函数都一样：值参数由语言在调用时、实现运行之前按写出的顺序求好，实参是全局变量时直接读它的值；实现拿到的是这些值（按参数的位置）和函数参数的实参（闭包：写下的样子和所在的运行），不看值参数写成什么样。`print` 的 `x:a...` 由它按写法读出：先按写出的顺序求出全部实参，再逐个写出，不收函数值（《[函数定义](functions.md#function-values)》 第 8 节）。
- 调用少写最后一个参数时由上一步的输出填入；也可以写出（《[函数定义](functions.md#calls-closures)》 第 3 节）。一个值怎样交给它由程序或库的接点定义按声明的类型选（《[求值](evaluation.md#choosing)》 第 3.2 节），所以实现只看到它声明的类型的值：那组接点下 `(extern @pure (index i:num l:[a]) a?)` 在 `l |> (index 0)` 里收整个列表，给出 1，`(extern @pure (one x:a) [a])` 在 `3 |> one` 里收 3，给出 `[3]`。返回类型写在最后；不写返回类型的声明（`(extern (print x:a...) where a: show)`、`(extern (assert c:num msg:text))`）没有返回值（同没有函数体的 `def`，《[函数定义](functions.md#def)》 第 1 节：头后面什么也没有，`extern` 在那里写结果类型，`def` 写函数体），作一步时原样传下收到的值；它们的最后一个参数同别的函数，没写时由上一步的输出填入（`1 |> print` 写 `1`；`1 |> assert` 把 `1` 填进 `msg:text`，检查报类型错误）。没有参数的声明（`(extern (empty) [a])`、`(extern (clock) num)`）是一个值，每次求值时调用它的代码；检查时不跑宿主的代码。
- 声明前紧挨着的一行注释是它的说明。
- 属性有 `@pure` 和 `@rust PATH`（上面）。`@pure`：同样的参数和变量的值给出同样的值，此外什么也不做（不打印、不读时钟、不改状态）。std 里带它的有：`num` 的 `inf nan !`、数的转换函数、字面量的转换函数和 `eq`、`ord`、`arith`、`number` 的方法、`io` 的 `show` 的方法、`list` 的 `filter any all empty index distinct map flat_map filter_map one concat`、`pipe` 的 `id union same`、`f64` 的全部；`first`、`if`、`clock`、`print`、`assert` 不带。检查由它推出一个参数是不是纯的（《[求值](evaluation.md#model)》 第 0 节）：字面量、变量的读、元组、运算符、`@pure` 内置函数和函数体是纯的 `def` 的调用，参数也都是纯的；赋值、函数值的应用不算，`case` 的分支和每次展开的 `@inline` 函数体绑定的名字除外：它们各有自己的名字，只在这个参数里读（`(else 0 (index 0 l))` 是纯的）。宿主的库给自己的函数照同样的意思写 `@pure`。
- 参数前可以写属性 `@tail`：内置函数的结果就是调用这个函数参数得到的值，`(extern (if c:a->num @tail p:a->b @tail q:a->b x:a) b)`。实现只给出调用哪一个参数、交给它什么值（给出 `Tail` 的有类型的宿主函数，《[宿主怎样登记](host.md)》 第 3 节），由调用内置函数的代码去调用它，所以调用在尾位置时，选中的参数的实参也在尾位置，在那里调用自己的 `def` 不算层（《[函数定义](functions.md#redefinition-recursion)》 第 6 节）。只能写在结果类型就是内置函数的结果类型的函数参数上：写在值参数上报 `f: @tail n: only a function parameter is @tail, and n is a value`，函数参数的结果类型不同报 `f: @tail p: a @tail parameter gives what the function gives, and p gives another type`，别的参数属性报 `f: unknown attribute @tails of a parameter; known: @tail`，trait 的方法的参数不带属性。std 里带它的只有 `if` 的 `p`、`q`。
- **运算符**：名字是运算符名的函数只照《[表达式](expressions.md#operators)》 第 1 节写成中缀或前缀（`!` 和前缀的 `-` 写在前面，`@prefix`），不能按名字调用（`(+ 1 2)` 报错）；它们和别的函数一样按名字查找。std 的都是模块 `num` 的（第 5 节），级别和结合由 `num` 的声明项给出。名字是运算符名的函数没有最后一个参数（调用写出全部操作数）：中缀的恰好两个，前缀的恰好一个；`extern` 的运算符的每个操作数是值参数、写一次（`+: an operator declared extern takes values, each written once`），并且写 `@rust PATH`。`@inline` 定义的运算符可以有函数参数，它读所在这一步的值（《[求值](evaluation.md#operator-reading)》 第 5 节）：`&&`、`||` 是 `if` 上的定义，后面的操作数是函数参数，只在 `if` 选中的分支里求值——从左到右，结果一旦确定（`&&` 遇到 0、`||` 遇到非 0）就不再求后面的（短路，来自 `if`，核心没有短路的规则）。运行时，运算符的调用是普通的内置函数调用：`!` 调用它的 `extern`，`&&`、`||` 展开成 `if` 的调用，`== < <= + - * /` 和前缀的 `-` 调用检查给方法定下的实现，字典已知、实现是不收字典的 `extern` 时直接调用它，不经字典。它们的代码是有类型的宿主函数（第 1.2 节）；进程里参数和结果都是字的经字快路径直接在字上算，操作数是字面量、变量或嵌套的这种调用时不分配（《[宿主怎样登记](host.md)》 第 3 节）；`!= > >=` 的展开在操作数是字面量、变量或纯的调用时把它们放进函数体，也落在这种调用上。
- `extern` 只能写在语言和宿主登记的源里，写在导入的文件或管线里报错。赋值不是函数，没有声明。
- 实现按全名对上声明，经同一个登记表：std 的由模块 `std` 的库 `std` 登记（`list.index`、`pipe.if`、`num.(ord num).<`……，也给出条件是不是 0、`num`、`text` 的名字），宿主的由宿主的库登记（《[宿主怎样登记](host.md)》）。核心只经登记表读代码，不叫 `num`、`text` 的名字。`eq`、`show` 的实现默认不是结构化的，是的由源在 `impl` 项上标 `@structural`（std 标了 `(eq num)`、`(eq f64)`、十个数类型其余的 `eq`、`(eq text)`、`(eq [a])`、`(eq a?)`、`(show num)`、`(show text)`，《[trait 和实现](traits.md)》 第 2、7 节）；字面量照它的类型的 `show` 的实现写出，核心经 trait 找这个实现，不按名字；元组的位置用拆开绑定读出，不经内置函数（《[元组](tuples.md#reading)》 第 2 节）。

解析照签名读参数：值参数是一项，读法同赋值的右边（数、字符串、名字、元组、括号里的调用或管线；运算符表达式也是一项，`l |> (filter inc > 2)` 是 `l |> (filter (inc > 2))`，给出 `[2]`），函数参数 `p:A->B...` 是零个或多个步骤，其他函数参数各是一项（含 `|>` 的管线写在括号里，《[词法和语法](syntax.md#precedence)》 第 5 节）。位置、参数个数和类型的检查都照签名做（《[检查与警告](errors.md)》），报错时附上签名。

解析后，每个内置函数的调用（包括 `if` 这些带函数参数的函数、数值函数和运算符）都是“函数 + 参数”的一次应用，`def` 的调用也是同一种应用，应用的是那个 `def`；检查时定下的接点（`ast::Joint`：选中的 `@junction` 和 `@convert` 的调用，`ast::RoleCall`）和调用一起降低成 IR（`tenon_lang::ir`），运行时照它把值交给缺的参数：进程里的执行器经 Rust 里的一张分派表（`tenon-lang` 的 `builtins::BUILTINS`，每个声明一项）调用它的实现，编译成 Rust 的代码按声明的 Rust 路径直接调用实现它的 Rust 函数（《[宿主怎样登记](host.md#rust)》 第 10 节）。实现的形状是 `NativeFn`：拿到调用（`Call`：函数参数的实参、值参数求好的值）和声明的最后一个参数的类型的一个值（没有最后一个参数时是 `Value::Nothing`），给出声明的结果类型的值；没有函数参数的内置函数写成普通的 Rust 函数，由 `NativeFn::of` 做成这种形状（《[宿主怎样登记](host.md)》）。运算符的实现也是这样的函数：进程里参数和结果都是字的由 `NativeFn::of` 另外做出在字上算的代码（宿主函数内联进调用的代码，不经函数指针，没有分配），编译后按声明的路径调用 `tenon_lang::std::num` 的函数；两条路读同一份 IR，一步给出一个值，数和文本也一样。`install` 检查每个声明都有实现，每个实现都有声明。

解析结果（`tenon-lang` 的 `ast::Pipe`）只有这几种节点：应用（内置函数或 `def`；写出的最后一个参数跟在别的参数后面，`(index 0 l)`；参数填不满时是函数值）、字面量（数、名字、字符串）、变量的读（全局变量按下标，局部变量按名字并记下它是值变量还是函数变量，参数按位置）、管线字面量（序列，给出最后一步给出的值，不管是什么类型，`l |> ((filter (id > 1)) |> distinct)`：前面的步骤作为一个作用域在当前运行里跑完，再在它们的结果上求最后一步）、一种绑定 `x = e`（全局变量和局部的值变量、函数变量都是它；值变量的类型由检查定，《[变量与作用域](variables.md#locals)》 第 5、6 节）和单独写成值的函数（`Pipe::FnValue`，《[函数定义](functions.md#function-values)》 第 8 节）。

<a id="foreign-declarations"></a>
### 1.1 外部类型的声明

外部类型由登记的源里的 `(foreign ...)` 项声明，项前紧挨着的一行注释是它的说明：

```
(foreign [@ATTR] [@rust PATH] NAME CARRIER)       # 不带参数：(foreign @rust u64 num word)
(foreign [@rust PATH] (NAME PARAM ...) CARRIER)   # 带类型参数：(foreign @brackets @rust std::vec::Vec<a> (array a) seq)
```

- 参数是各不相同的一个小写字母，个数就是写类型时要给的参数的个数（《[值、类型和管线](pipeline.md#foreign)》 第 4 节）；名字不能和别的外部类型重名（`type num is declared twice`）。声明里可以用参数写别的声明的类型：`(extern @pure (get k:a t:(table a b)) b? where a: eq)`。
- `CARRIER` 是**载体**，核心按它存、传这个类型的值，不知道值的意思：`word`（一个机器字，`Value::Word`）、`float`（一个 IEEE 754 的双精度浮点数，`Value::Float`，编译后是 Rust 的 `f64`）、`str`（文本，`Value::Str`）、`seq`（值的序列，`Value::Seq`，元素是这个类型唯一的参数的值）、`obj`（宿主的不透明对象，`Value::Obj`）。`seq` 只给恰好一个参数的类型，别的报 `w: seq carries the values of the one parameter of a type, as in (array a)`；不认识的报 `unknown carrier words; carriers: word float str seq obj`。
- 属性 `@brackets` 标出类型的写法 `[X]`（《[值、类型和管线](pipeline.md#foreign)》 第 4 节）：`[X]` 是声明 `@brackets` 的类型给参数 `X`。至多一个类型有它（`@brackets is declared on array and on vec: one type has it`），载体要是 `seq`（`w: @brackets needs the carrier seq; found obj`）；别的属性报 `unknown attribute @floats; known: @brackets @clone`。这些都是读登记的源时的错误。字面量的类型不由外部类型的属性标出，由 `(literal ...)` 项给（《[词法和语法](syntax.md#literals)》 第 8 节）。
- 属性 `@clone` 只给载体 `obj` 的类型（别的报 `int: @clone is for a type carried as obj; found word`），说编译成 Rust 的代码直接存它的 Rust 类型、按 `Clone` 复制（宿主自己实现了 `Foreign + Clone` 的类型：mba 的 `term`、玩具的 `sym`）；不写时编译后的代码把值存在 `Rc` 里，Rust 类型不必实现 `Clone`、`Foreign`（库的类型，`regex::Regex`）：函数收 `&T` 时借，收 `T` 时在程序最后一次用到这个值时取出，程序还持有它时（全局变量、之后还读的变量）是运行时错误 `M.NAME takes its argument, which the program still holds: ...`（《[宿主怎样登记](host.md#host-calls)》 第 10.6 节）；这样的值没有 `Value` 的形式，宿主读不到存它的全局变量（`Global::value`）。进程里（`tenon`、Python）`obj` 的值总是 `Value::Obj`，`@clone` 不改变什么。
- 外部值只经 trait 比较、写出（《[trait 和实现](traits.md#builtin-traits)》 第 7 节）：登记它的源给它写 `eq`、`show` 的 `extern` 实现，没有实现的外部类型的值不能比较、不能写出。Rust 类型实现了 `PartialEq`、`Display`、`Debug` 的，实现可以指向 rt 的泛型函数，库不写代码：`(impl (eq point) (extern @rust tenon_lang::rt::eq @pure (== p:point q:point) num))`、`(impl (show point) (extern @rust tenon_lang::rt::display @pure (show p:point) text))`（`Debug` 的是 `tenon_lang::rt::debug`）。宿主的 Rust 类型怎样登记见《[宿主怎样登记](host.md)》 第 2.1、7 节。带类型参数的类型，它存的元素是语言的值（`Value`），Rust 一侧不按参数区分；类型参数只在检查里。
- std 的外部类型：`num` 的 `(foreign @rust u64 num word)`、`(foreign @rust f64 f64 float)`、`(foreign @rust u8 u8 word)` 等七个整数类型和 `(foreign @rust f32 f32 float)`，`io` 的 `(foreign @rust std::sync::Arc<str> text str)`，`list` 的 `(foreign @brackets @rust std::vec::Vec<a> (array a) seq)`；数、浮点数、文本和列表的值就是这四个载体的值。std 不写接点：列表在接点上怎样交给下一步，由程序或库的 `@junction`、`@convert` 定义给出（《[求值](evaluation.md#choosing)》 第 3.2 节）。`--show-builtins` 在每个模块的开头写它的 `(foreign ...)` 项（不写 Rust 一侧的 `@rust`、`@clone`）。

<a id="rt"></a>
### 1.2 std 的 Rust 函数

std 的源声明的 Rust 函数和 Rust trait 在公开的模块 `tenon_lang::std` 里，每个 std 模块一个子模块（`tenon_lang::std::num`、`io`、`list`、`pipe`、`time`，`f64` 的是 `tenon_lang::std::float`，`f64` 的运算符和 `show` 的实现也在那里），同一个模块里还有 std 的登记 `tenon_lang::std::library()`。std 的 Rust 同宿主一样只用 crate 公开的名字，用 `tenon_lang::rt`（编译成 Rust 的代码的运行时）也只用它的 `pub` 项（扫描测试 `std_surface`，《[宿主怎样登记](host.md)》 开头）。它们都是有类型的宿主函数（《[宿主怎样登记](host.md)》 第 3 节），声明是多态的就是泛型的，函数参数和约束的字典也是泛型的类型参数：函数参数 `&S`（`S: Step<A, B>`）、`&C`（`C: Cond<A>`）、`&[S]`（`tenon_lang::std::list::map<A, B, S: Step<A, B>>(cx: &Cx, f: &S, l: Vec<A>)`），字典（`tenon_lang::std::list::distinct<A, E: Eq<A>>(cx: &Cx, eq: &E, l: Vec<A>)`，`(impl (eq [a]) ...)` 的 `tenon_lang::std::num::eq_list<A, E: Eq<A>>(cx, eq, x: &[A], y: &[A])`），`print` 收 `&[&dyn Apply<Arc<str>>]`，`assert` 是 `assert(c: bool, msg: &str)`（`msg` 是文本，没写时由上一步的输出填入）。编译成 Rust 的代码按自己的类型和生成的字典类型调用它们，同宿主的函数；进程里它们在 `Value`、`RunDict`、`RunStep`、`RunCond` 上实例化后由 `typed!` 登记（`tenon_lang::std::pipe::id::<Value>`、`tenon_lang::std::list::distinct::<Value, RunDict>`、`tenon_lang::std::list::map::<Value, Value, RunStep<Value, Value>>`）。trait 的 Rust trait 是 `tenon_lang::std::num::Eq`、`Ord`、`Arith`、`Number`，`tenon_lang::std::io::Show`，std 用 `run_dict!` 为 `RunDict` 实现它们。结构化的实现在源里标 `@structural`（`num.tn`、`io.tn`），std 的 Rust 不另标。运算符的代码也在这里：`num` 的 `== < <= + - * /` 和前缀 `-` 的实现是 `tenon_lang::std::num::eq_num`、`less_num`、`le_num`、`add`、`sub`、`mul`、`div`、`neg`（`u64` 上的普通函数，算术回绕），`!` 是 `tenon_lang::std::num::not`；`&&`、`||` 是 `if`（`tenon_lang::std::pipe::if_then`）上的 `@inline` 定义，没有自己的 Rust 函数。

<a id="opt"></a>
## 2. 模块 opt

可能没有的值。`X?` 是 `(opt X)` 的写法，也照它打印（《[值、类型和管线](pipeline.md#opt)》 第 3 节）。

```
(type @postfix @default else (opt a) <none | some: a>)
@inline (opt.else d x)
```

- `(opt a)`：`a` 的一个值（`some v`）或 none；标签 `none`、`some` 是这个别名的构造子（《[和类型、case 和类型别名](sums.md#tags)》 第 3 节），`case` 拆开它。`@postfix` 让 `X?` 写它，`@default else` 让 `X?` 给要 `X` 的地方时报错提示写 `else`（《[和类型、case 和类型别名](sums.md#default)》 第 7 节）。
- `(else d x)`：`@inline` 定义 `(def @inline (else d x) (case (some v) v none d x))`，照 `(else d:a x:a?) a` 用：`x` 有值时给出它，none 时给出 `d`；见《[表达式](expressions.md#numeric-functions)》 第 3 节。

```
(else 0 (list.index 5 l))      # 0
l |> (index 1) |> (else 0)       # 2
```

<a id="list"></a>
## 3. 模块 list

列表：一种类型的值的有序序列，第一个在前，不去重（《[值、类型和管线](pipeline.md#lists)》 第 2 节）。`[a]` 是 `(array a)` 的写法，也照它打印。

```
(foreign @brackets (array a) seq)
(extern @pure (list.filter c:a->num l:[a]) [a])
(extern @pure (list.any c:a->num l:[a]) num)
(extern @pure (list.all c:a->num l:[a]) num)
(extern @pure (list.empty) [a])
(extern @pure (list.index i:num l:[a]) a?)
(extern @pure (list.distinct l:[a]) [a] where a: eq)
(extern @pure (list.map f:a->b l:[a]) [b])
(extern @pure (list.flat_map f:a->[b] l:[a]) [b])
(extern @pure (list.filter_map f:a->b? l:[a]) [b])
(extern @pure (list.one x:a) [a])
(extern @pure (list.concat x:[a] y:[a]) [a])
```

| 函数 | 含义 | 空列表、顺序 |
|---|---|---|
| `(filter C)` | 对每个元素单独求 `C`，只保留成立的 | 保持原来的顺序；空列表给出空列表 |
| `(any C)`、`(all C)` | 有一个元素单独满足 `C`；列表不空，且每个元素都单独满足（《[表达式](expressions.md#numeric-functions)》 第 3 节） | 空列表上都得 0；`(any 1)` 就是“列表不空” |
| `empty` | 空列表，一个值；类型 `[a]` 由用它的地方定 | — |
| `(index I R)` | `R` 的第 `I` 个（从 0 起）元素，给出 `a?`（《[表达式](expressions.md#numeric-functions)》 第 3 节） | `I` 超出时是 none |
| `distinct` | 去掉重复的元素，每个留第一次出现的（相等照元素的类型的 `eq`，《[值、类型和管线](pipeline.md#equality-printing)》 第 5 节）。语言的其他函数都不去重 | 保持第一次出现的先后 |
| `(map f)` | 对每个元素调用 `f`，结果按原来的顺序；`f` 给出列表时它是结果的一个元素，不接起来。普通函数：`f` 由 `map` 自己对每个元素调用，不经接点 | 空列表给出空列表 |
| `(flat_map f)` | 对每个元素调用 `f`，给出的列表按原来的顺序接起来 | 空列表给出空列表 |
| `(filter_map f)` | 对每个元素调用 `f`，留下有值的结果带的值，按原来的顺序，去掉 none | 空列表给出空列表 |
| `one` | 只含 `x` 的列表；`x` 是列表时给出只含这个列表的列表 | — |
| `(concat X)` | `x` 的元素，再接上 `y` 的元素（`g \|> (concat X)` 是 `X` 在前）。std 没有 `++` 这样的运算符 | 一边为空时是另一边 |

`C` 是条件（`a->num`，非 0 为真），`f` 是函数参数；写在那里的一步读每个元素（《[求值](evaluation.md#operator-reading)》 第 5 节）。`map`、`flat_map`、`filter_map` 是普通的函数，例子那组接点里的 `map`、`each`、`keep_some` 就是用它们写的。

```
l |> (filter (id > 1))                         # [2]
(print (any (id > 1) l) (all (id > 1) l))     # 1 0
l |> (concat (list.one 1)) |> distinct          # [1, 2]
(print (l |> (flat_map dup)) (l |> (map dup)))  # [1, 1, 2, 2] [[1, 1], [2, 2]]
(list.filter_map (index 1) (list.one l))      # [2]
```

<a id="pipe"></a>
## 4. 模块 pipe

管线的组合子。

```
(extern @pure (pipe.id x:a) a)
(extern @pure (pipe.union p:[a]->[b]... l:[a]) [b])
(extern (pipe.first p:[a]->[a]... l:[a]) [a] where a: eq)
(extern (pipe.if c:a->num @tail p:a->b @tail q:a->b x:a) b)
(extern @pure (pipe.same r:a? x:a?) num where a: eq)
```

| 函数 | 含义 | 空列表、顺序 |
|---|---|---|
| `id` | 收到的值原样给出 | — |
| `(union a b ...)` | 每个都在收到的同一个值上运行，输出按分支顺序接起来，不去重 | 某支给出空列表时只是不贡献；一支都不写的 `(union)` 给出空列表 |
| `(first a b ...)` | 依次运行，返回第一个非空、且与收到的值不同的结果；都没有就返回收到的值。“不同”按元素的 `eq` | 一支都不写的 `(first)` 给出空列表 |
| `(if C a b)` | 对 `x` 求 `C`，真时运行 `a`，否则运行 `b`（什么都不做就写 `id`），给出它给出的值；两个分支给同一个类型，条件读整个 `x`，一个列表就是整个列表。`a`、`b` 带 `@tail`：`if` 在尾位置时，运行的分支也在尾位置 | — |
| `(same r)` | 数值函数：`r`、`x` 都有值且相等时为 1，有一个是 none 时为 0（元素经 `@convert some` 当 `some`，《[表达式](expressions.md#numeric-functions)》 第 3 节） | 两个空列表的第一个元素比较得 0 |

`a |> b` 不是函数：依次执行，前一步的值交给后一步，是作用域；`... |> t` 从变量 `t` 的值开始，丢掉前一步的值（《[求值](evaluation.md#passing)》 第 2 节）。循环是递归写的 `def`，语言没有循环的语法；在尾位置调用自己的 `def` 不算层，循环的次数不受限制（《[函数定义](functions.md#redefinition-recursion)》 第 6 节）。

```
l |> (union id (filter (id > 1)))                # [1, 2, 2]
l |> (first (filter (id > 5)) (map inc))         # [2, 3]
l |> (if (any (id > 1)) (map inc) id)            # [2, 3]
```

<a id="num"></a>
## 5. 模块 num

数的类型、比较和算术、条件、数之间的转换。

```
(foreign num word)
(literal integer num)
(foreign f64 float)
(literal float f64)
(foreign u8 word)
(foreign u16 word)
(foreign u32 word)
(foreign i8 word)
(foreign i16 word)
(foreign i32 word)
(foreign i64 word)
(foreign f32 float)
(literal integer u8 num.u8_literal)
...
(literal integer i64 num.i64_literal)
(literal float f32 num.f32_literal)
(extern @pure (num.u8_literal @literal digits) u8)
...
(extern @pure (num.f32_literal @literal digits) f32)
(infix left 1 ||)
(infix left 2 &&)
(prefix 3 !)
(infix none 4 == != < <= > >=)
(infix left 5 + -)
(infix left 6 * /)
(prefix 7 -)
(extern @pure (num.inf) f64)
(extern @pure (num.nan) f64)
(extern @prefix @pure (num.! a:num) num)
(trait @equality (eq a) @pure (== x:a y:a) num)
(trait @order (ord a) @pure (< x:a y:a) num @pure (<= x:a y:a) num)
(trait (arith a) @pure (+ x:a y:a) a @pure (- x:a y:a) a @pure (* x:a y:a) a @pure (/ x:a y:a) a @prefix @pure (- x:a) a)
(trait (number a) @pure (bits x:a) num @pure (float_value x:a) f64 @pure (kind x:a) num)
(impl @structural (eq num) (extern @pure (== x:num y:num) num))
(impl @structural (eq f64) (extern @pure (== x:f64 y:f64) num))
(impl @structural (eq text) (extern @pure (== x:text y:text) num))
(impl @structural (eq [a]) (extern @pure (== x:[a] y:[a]) num where a: eq))
(impl @structural (eq a?) (extern @pure (== x:a? y:a?) num where a: eq))
(impl (ord num) (extern @pure (< x:num y:num) num) (extern @pure (<= x:num y:num) num))
(impl (ord f64) (extern @pure (< x:f64 y:f64) num) (extern @pure (<= x:f64 y:f64) num))
(impl (ord text) (extern @pure (< x:text y:text) num) (extern @pure (<= x:text y:text) num))
(impl (arith num)
  (extern @pure (+ x:num y:num) num)
  (extern @pure (- x:num y:num) num)
  (extern @pure (* x:num y:num) num)
  (extern @pure (/ x:num y:num) num)
  (extern @prefix @pure (- x:num) num))
(impl (arith f64)
  (extern @pure (+ x:f64 y:f64) f64)
  (extern @pure (- x:f64 y:f64) f64)
  (extern @pure (* x:f64 y:f64) f64)
  (extern @pure (/ x:f64 y:f64) f64)
  (extern @prefix @pure (- x:f64) f64))
(impl @structural (eq T) ...)  (impl (ord T) ...)  (impl (arith T) ...)   # T 是 u8 u16 u32 i8 i16 i32 i64 f32
(impl (number T) (extern @pure (bits x:T) num) (extern @pure (float_value x:T) f64) (extern @pure (kind x:T) num))   # T 是十个数类型
(extern @pure (num.num x:a) num where a: number)
(extern @pure (num.T x:a) T where a: number)   # T 是 u8 u16 u32 i8 i16 i32 i64 f64 f32
@inline (num.!= x y)
@inline (num.&& a b)
@inline (num.|| a b)
@inline (num.> x y)
@inline (num.>= x y)
```

- `num`：0 到 2^64 - 1 的整数，算术模 2^64 回绕，没有无穷（不限由库定义，《[变量与作用域](variables.md#global-values)》 第 2 节）；`(literal integer num)` 让它是不带后缀的整数字面量的类型（《[词法和语法](syntax.md#literals)》 第 8 节），值是核心读出的 `u64`，直接用。
- `f64`：IEEE 754 的双精度浮点数，载体 `float`；`(literal float f64)` 让它是不带后缀的浮点字面量（`1.5`、`2.0e-3`）的类型，值是核心读出的 `f64`，直接用。运算照 IEEE 754：`+ - * /` 按 IEEE 舍入，除以 0 给出 `inf`、`-inf`，`0.0 / 0.0` 给出 `nan`，都不是错误；前缀的 `-` 翻转符号（`-0.0` 是负零）；`==` 照 IEEE 比较：`nan` 和谁（连它自己）都不相等，`0.0 == -0.0` 是 1；`(eq f64)` 标 `@structural`，所以 `Value::same`、`distinct`、`same`、`first` 和备忘的比较用的是同一个相等，没有按位的相等（`distinct` 留下每个 `nan`，把 `0.0`、`-0.0` 当作一个）。`<`、`<=` 在有 `nan` 时给出 0，所以和 `nan` 比较时 `== < <= > >=` 都给出 0，`!=` 给出 1，同 IEEE。`num` 和 `f64` 不混算：`1 + 1.5` 是检查错误 `1 + 1.5 has operands of two types: num and f64`，`1.5 == 1` 报 `1.5 == 1 compares f64 and num`；数的类型之间只经转换函数显式转换（下面）。代码是 `tenon_lang::std::float` 的有类型宿主函数。
- `u8 u16 u32 i8 i16 i32 i64`：8、16、32 位无符号，8、16、32、64 位有符号（补码）的整数，载体 `word`：机器字存的是 Rust 的 `x as u64`，即无符号的零扩展、有符号的符号扩展的 64 位；编译后是 Rust 的同名类型。`u64` 就是 `num`，没有另一个类型。字面量带类型名作后缀：`200u8`、`5i32`、`0xff_i8`（以 a–f 开头的后缀要 `_`，《[词法和语法](syntax.md#literals)》 第 8 节）；数字只要小于 2^n（n 是类型的位数）就收，值是它在 n 位里的位模式：`255i8`、`0xff_i8` 是 -1，`128i8` 是 -128，`-128i8` 是对 `128i8` 取负，也是 -128；不小于 2^n 是读入错误，报在字面量上（`256u8: number too large; u8 literals are at most 255`）。运算都回绕（模 2^n）：`+ - *` 同 Rust 的 `wrapping_*`；`/` 向 0 截断，除以 0 得全 1（无符号是最大值，有符号是 -1，同 `num`，RISC-V 的约定），最小值除以 -1 回绕成最小值；前缀 `-` 是回绕的取负（`-(-128i8)` 是 -128）；有符号的按有符号比较。`show` 写十进制，不带后缀，负数带 `-`。`eq` 标 `@structural`。
- `f32`：IEEE 754 的单精度浮点数，载体 `float`（进程里是值无损扩展成的 `f64`，编译后是 Rust 的 `f32`）。字面量带后缀 `f32`（`1.5_f32`，浮点的后缀和整数的分开绑定，`5_f32` 是未知的后缀），值是离数字最近的 `f32`；超过最大的有限 `f32` 是读入错误（`1.0e39_f32: number too large; f32 literals are at most 3.4028235e38`），太小的舍入成 `0.0`。运算同 `f64`，只是每次运算按单精度舍入（就是 Rust 的 `f32` 运算）；`show` 同 `f64` 的写法，数字是读回来是同一个 `f32` 的最短的那些（`0.1_f32` 写 `0.1`，`f64` 写 `0.10000000149011612`）。`eq` 标 `@structural`。
- 这些字面量的转换函数 `num.u8_literal` 等是带一个 `@literal` 参数的 `@pure` `extern`，程序不能调用（`u8_literal converts literals; a program does not call it`）；检查读到字面量时就调用它一次（装了它的代码时），它不收的数字是那时的读入错误，程序开始时再转换一次。
- 十个数类型 `num u8 u16 u32 i8 i16 i32 i64 f64 f32` 都放在 `num` 里，因为字面量的绑定只在打开的模块里看得见（《[词法和语法](syntax.md#literals)》 第 8 节）。不同的数类型不混算：`1i32 + 1` 报 `1i32 + 1 has operands of two types: i32 and num`。
- trait `number`：数，转换函数读它。三个方法：`bits` 是整数的 64 位补码（有符号的符号扩展；浮点数给出它等于的 `f64` 的位），`float_value` 是离它最近的 `f64`（`f32` 无损扩展），`kind` 是种类：0 无符号、1 有符号、2 浮点。十个数类型都实现它（Rust 是 `tenon_lang::std::num::Number`）。
- 转换：每个数类型 `T` 有同名的函数 `(T x:a) T where a: number`，收任何数类型，结果逐位同 Rust 的 `x as T`：整数之间保留位，截到宽度，从有符号的类型符号扩展（`(u8 300)` 是 44，`(u8 (-1i32))` 是 255，`(num (-1i8))` 是 18446744073709551615）；浮点到整数向 0 取整并饱和，NaN 是 0（`(u8 (-1.5))` 是 0，`(i32 inf)` 是 2147483647）；到浮点是最近的那个（`(f32 16777217)` 是 `16777216.0`，`(f32 1.0e300)` 是 `inf`）。代码按 `kind` 从 `u64`、`i64` 或 `f64` 走一条 `as`，整数不经 `f64` 中转，没有两次舍入（`(f32 x)` 对 `i64` 的 `x` 就是 Rust 的 `x as f32`）。类型和函数是不同的名字空间，函数 `num` 和类型 `num`、函数 `f64` 和类型 `f64`、模块 `f64` 并存（`(f64 3)` 是函数，`f64.round` 是模块 `f64` 的 `round`）。`(def (twice x) (f64 x) * 2.0)` 的签名是 `(twice x:a) f64 where a: number`。
- 运算符的声明：`||` 1、`&&` 2、`!` 3（前缀）、比较 4（不结合，`a < b < c` 是错误）、`+ -` 5、`* /` 6，都左结合，`-` 7（前缀）；`!a < b` 是 `!(a < b)`，`!a && b` 是 `(!a) && b`，`-a * b` 是 `(-a) * b`（《[词法和语法](syntax.md#fixity)》 第 7 节）。打开 `num` 的源（每个程序）从开头起看得见它们，另一个看得见的声明给同一个符号（同为中缀或同为前缀）是错误。
- `inf`、`nan`：`f64` 的 +∞（比别的 `f64` 都大，`-inf` 是 −∞）和 NaN（和谁都不相等，连它自己；也是 `0.0 / 0.0`），没有参数的 `extern`（`tenon_lang::std::float::inf`、`nan`）。
- `! && ||`：条件，得 1 或 0；`&&`、`||` 从左到右短路（第 1 节）。`!` 和 `eq`、`ord`、`arith` 的 `num`、`text` 实现的代码是 `tenon_lang::std::num` 的有类型宿主函数（第 1.2 节，`f64` 的在 `tenon_lang::std::float`，`f32` 的在 `tenon_lang::std::float::f32`，`u8`……`i64` 的在 `tenon_lang::std::int::u8`……`int::i64`），同别的内置函数一样调用。
- `&&`、`||` 是 `if` 上的 `@inline` 定义：`(def @inline (&& a b) (if (a == 0) 0 (if b 1 0 a) a))`、`(def @inline (|| a b) (if (a == 0) (if b 1 0 a) 1 a))`；`b` 读所在这一步的值，不读 `if` 交给它的 `a`（《[求值](evaluation.md#operator-reading)》 第 5 节）。
- trait `eq`、`ord`、`arith` 和它们的实现，元组的 `eq`、`ord` 由语言的规则给出：《[trait 和实现](traits.md#builtin-traits)》 第 7 节。`@equality`、`@order` 标出核心用的那两个 trait（`==`、`distinct`、`same`、`first` 用 `eq`，`<`、`<=` 用 `ord`）。
- `!= > >=` 是 `@inline` 定义：`(def @inline (!= x y) !(x == y))`、`(def @inline (> x y) y < x)`、`(def @inline (>= x y) y <= x)`。
- 各运算给出什么（回绕、除以 0）见《[表达式](expressions.md#arithmetic)》 第 2 节；运算符表达式怎样读见同一文件第 1 节。

```
(print (5 - 7) (7 / 0) (-1) (1 < 2 && 2 < 3))   # 18446744073709551614 18446744073709551615 18446744073709551615 1
l |> (id != 1)                                   # [0, 1]
```

<a id="io"></a>
## 6. 模块 io

文本，程序写出和检查的。

```
(foreign text str)
(literal string text io.of_literal)
(extern @pure (io.of_literal @literal s) text)
(extern (io.print x:a...) where a: show)
(extern (io.assert c:num msg:text))
(trait @display (show a) @pure (show x:a) text)
(impl @structural (show num) (extern @pure (show x:num) text))
(impl (show f64) (extern @pure (show x:f64) text))
(impl (show T) (extern @pure (show x:T) text))   # T 是 u8 u16 u32 i8 i16 i32 i64 f32
(impl @structural (show text) (extern @pure (show x:text) text))
(impl (show [a]) (extern @pure (show x:[a]) text where a: show))
(impl (show a?) (extern @pure (show x:a?) text where a: show))
```

| 函数 | 含义 |
|---|---|
| `text` | 文本；`(literal string text io.of_literal)` 让它是字符串字面量的类型 |
| `of_literal` | 字符串字面量的转换：程序开始时把每个字符串字面量去掉转义后的内容变成文本（`tenon_lang::std::io::of_literal`，收 `&str`）；参数标 `@literal`，程序不能调用（《[词法和语法](syntax.md#literals)》 第 8 节） |
| `(print X ...)` | 没有返回值：先按写出的顺序求出各个值，再逐个照它的类型的 `show` 写出（《[trait 和实现](traits.md#builtin-traits)》 第 7 节），用空格隔开、换行结尾写到运行的输出口（`Cx::output`，《[宿主怎样登记](host.md)》 第 4、6 节；宿主没给时是 stderr），收到的值原样传下。每个值：表达式照 `num` 参数求值，写成十进制的数；文本原样；变量和步骤（调用、括号里的管线）按它的值写（《[值、类型和管线](pipeline.md#equality-printing)》 第 5 节）：列表写成 `[a, b, ...]`，一个元素只写那个元素，none 写 `none`，别名的值照它的 `show`；单独写的函数名照《[求值](evaluation.md#bare-names)》 第 4 节的规则：只少最后一个参数、又有上一步的输出时求值，写出结果（在列表上 `l \|> (print inc)` 照接点的规则 map，写 `[2, 3]`）；否则（程序顶层开头没有上一步的输出、还少别的参数）是函数值，函数类型没有 `show`，检查报错（`print writes inc: num->num has no show: function values have no impls`；函数变量、给出函数值或含函数值的值的写法也一样）；别的名字照表达式读，不是变量、函数的名字是未知的名字（`unknown name zzz`） |
| `(assert C "MSG")` | 没有返回值：求一次 `C`，不是 0 时收到的值原样传下；是 0 时这次运行以错误 `MSG` 结束（运行时错误，和其他错误一样返回，不 panic，《[检查与警告](errors.md#runtime)》） |
| `show` | trait `show` 的方法：值的写法，`print` 和程序的值用它（《[trait 和实现](traits.md#builtin-traits)》 第 7 节）。`num` 的实现写十进制（最大的数写 `18446744073709551615`），`u8`……`i64` 的也写十进制，不带后缀，负数带 `-`；`f64`、`f32` 的见下；元组的由语言的规则给出，写成 `(a, b, ...)` |

```
l |> (print "l" l (show 3)) |> (assert (any 1) "empty")    # 写 l [1, 2] 3，给出 [1, 2]
(print "x") |> (assert 0 "stop")                          # 写 x，运行以错误 stop 结束
```

- `f64` 的 `show` 写出读回来是同一个值的最短的文本，总带小数点，所以读回来还是浮点字面量：取 Rust 的 `{:?}`（最短的能读回的十进制数字；绝对值小于 `1.0e-4` 或不小于 `1.0e16` 时写指数），它在指数前没有小数点时（`1e20`、`1e-7`）补上 `.0`：`1.0`、`0.1`、`1000000000000000.0`、`1.0e16`、`1.0e20`、`1.0e-5`、`1.5e300`、`5.0e-324`；`-0.0` 写 `-0.0`。无穷和 NaN 写 `inf`、`-inf`、`nan`，负数带 `-`；这几种读回来也是同一个值：`-1.5` 是前缀的 `-` 作用在 `1.5` 上，`-inf` 作用在 `inf` 上，`nan` 是 `num` 的 `nan`（第 5 节）。不标 `@structural`。`f32` 的 `show` 同样，数字是 Rust 对 `f32` 的 `{:?}`（读回来是同一个 `f32` 的最短的数字）。

<a id="time"></a>
## 7. 模块 time

```
(extern (time.clock) num)
```

`clock` 是进程第一次读时钟以来的毫秒数，没有参数，不带 `@pure`（每次读时钟）。程序用它和自己的变量写时限（《[变量与作用域](variables.md#time)》 第 3 节）。时钟是 std 的 Rust：`tenon_lang::std::time::clock` 给毫秒，`tenon_lang::std::time::clock_ns` 给同一个时钟的纳秒，宿主的库用它和自己的时限比（《[宿主怎样登记](host.md)》 第 8 节）；核心没有时钟，也没有截止时间。

<a id="f64"></a>
## 8. 模块 f64

浮点数取整到整数值。类型 `f64`、它的字面量、运算符、`inf`、`nan` 和数之间的转换在 `num`、`io` 里（第 5、6 节），每个程序都看得见；这个模块没有库打开（它的 `round` 等短名会和程序自己的定义冲突，《[名字和模块](modules.md#lookup)》 第 4 节），程序写 `(import "f64")` 后用短名，或 `(import @qualified "f64")` 后写全名 `f64.round`；都不写时写 `round` 报 `unknown name round; round is f64.round, which this program does not import: (import "f64")`。模块 `f64` 和 `num` 的函数 `f64` 并存。Rust 代码在 `tenon_lang::std::float`（源写 `(rust tenon_lang::std::float)`：Rust 的模块名 `f64` 会遮住原生类型 `f64`）。

```
(extern @pure (f64.round x:f64) f64)
(extern @pure (f64.floor x:f64) f64)
(extern @pure (f64.ceil x:f64) f64)
```

| 函数 | 含义 |
|---|---|
| `(round X)` | 最近的整数值，正好一半时离 0 远的那个（`2.5` 给 `3.0`，`-2.5` 给 `-3.0`），仍是 `f64`；无穷和 NaN 原样 |
| `(floor X)`、`(ceil X)` | 不大于、不小于 `X` 的最大、最小的整数值，仍是 `f64`（`floor (-1.5)` 是 `-2.0`）；无穷和 NaN 原样 |

它们只收 `f64`；`f32` 先转成 `f64`（无损），取整后要 `f32` 再转回去（`(f32 (round (f64 x)))`），整数要整数类型时用转换函数（`(num (round x))`、`(i64 (floor x))`，饱和，第 5 节）。

```
(import "f64")
(print (round 2.5) (num (round 2.5)) (floor (-1.5)) (i64 (ceil (-1.5))) (num 2.7) (num nan))   # 3.0 3 -2.0 -1 2 0
```
