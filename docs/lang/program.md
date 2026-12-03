# 程序

一个程序怎样组成、读入和执行：顶层项、程序的库和序言、执行程序的 Rust 函数、命令行写出的程序，以及读入、写出项的 `parse`、`show`。顶层的语句怎样连成一条序列、程序的值是什么见《[求值](evaluation.md#top-level)》 第 6 节；`import` 和模块见《[名字和模块](modules.md#import)》 第 3 节；顶层定义全局变量见《[变量与作用域](variables.md#top-level-definitions)》 第 7 节。

<a id="program"></a>
## 1. 程序和顶层项

一个**程序**是一段源文本，由顶层项组成，一行一项（《[词法和语法](syntax.md#lines)》 第 2 节），按顺序执行一次：

- 定义：`(def ...)`（《[函数定义](functions.md)》）；`(type ...)`：类型别名和它的标签（《[和类型、case 和类型别名](sums.md#aliases)》 第 2 节），之后的项读在它后面；`(trait ...)`、`(impl ...)`：trait 和它的方法、实现（《[trait 和实现](traits.md)》），trait 之后的项读在它后面；`(def @junction ...)`、`(def @convert ...)`：一步的值怎样交给下一步，核心不带任何这样的定义（《[函数定义](functions.md#junction-defs)》 第 10 节，《[求值](evaluation.md#junctions)》 第 3 节）；`NAME = VALUE`：**定义**变量 `NAME`（《[变量与作用域](variables.md#top-level-definitions)》 第 7 节，《[化简库的变量](../lang-lib/variables.md)》）。
- `(import "PATH")`：只能写在顶层，解析时处理（不是运行时的函数），读入并打开一个模块，见《[名字和模块](modules.md#import)》 第 3 节；对程序的序列它是没有值的一步，原样传下收到的值，模块自己的语句在那里执行，自成一条序列（《[名字和模块](modules.md#module-statements)》 第 3.1 节）。
- **语句**：任何步骤或管线（`(parse num_type "x + y") | simplify | main | show`、`(print "hello world")`、`1 + 2`）；它的值不管是什么类型，照它的类型的 `show` 写出。

顶层的语句连成一条序列，开头没有上一步的输出（导入的模块的语句不在这条序列里）；每条语句怎样接着前一条给出的值走、程序的**结果**是什么，见《[求值](evaluation.md#top-level)》 第 6 节。

<a id="library"></a>
## 2. 程序的库、序言和 mba.pipe

**程序的库**：程序开头的导入（在它之前什么也没读）是这个程序的库。读好的库按文件和文本缓存在进程里，之后的程序以同样的导入开头时从这份拷贝开始，不再读一遍；所有文件都一样，不只 `"mba"`。库里的定义同别的导入的模块的定义一样不做"定义了却没用到"的警告（《[检查与警告](errors.md#library-warnings)》 第 3.1 节），`--show-passes` 从库之后的项开始写出。

**序言**：每个程序先读入语言的模块 `src/lang/core/{opt,list,pipe,num,io,time}.pipe` 和宿主登记成每个程序都打开的模块（`Library::opens`；化简部分是 `src/term.pipe`）（`Program::new`，`source::prelude()`），各在自己的模块里，并打开它们（《[名字和模块](modules.md#import)》 第 3 节）。它们声明内置函数，另外定义 `else`（《[表达式](expressions.md#numeric-functions)》 第 3 节）；不定义接点和转换。`repeat`、`repeat_then`、`main` 和化简库用的接点在 `mba` 里（《[化简库的内置函数](../lang-lib/builtins.md)》 第 3 节）。

**`mba.pipe` 是库**（模块 `mba`）：只有定义（全局变量和它们的默认值、`def`、化简库内置函数的 `extern` 声明），没有要执行的语句。它定义的 `(def (simplify g:[term]) g | check_limits | pipeline | (if !(any 1) g id) | settle)` 是一次化简：先 `check_limits`，再 `pipeline`，`pipeline` 给出空列表时用 `g`，最后 `settle` 记下统计。

<a id="run-api"></a>
## 3. 执行函数（Rust）

**执行函数**（Rust，`lang::run`）：`run(source, options)` 解析、检查、执行，返回结果和警告（`Outcome { value, warnings }`），错误是 `lang::Error`（解析和检查的错误、运行时的错误都是，`message()` 是它的文字）。`options` 是这次运行的设定（`Options`，`Options::default()` 是核心的默认值）：`globals` 是在程序之前执行的 `NAME = VALUE`（默认没有；名字照程序读，`("num_type", "\"u8\"")` 是 `mba.num_type = "u8"`），程序（包括它导入的 `mba.pipe`）里这个变量的定义照《[变量与作用域](variables.md#top-level-definitions)》 第 7 节替换它们；`max_depth` 是运行时嵌套调用的最多层数（默认 `DEFAULT_MAX_DEPTH`，2000；《[函数定义](functions.md#redefinition-recursion)》 第 6 节），eggy1 用默认值。程序在模块 `program` 里读；`Program::named(M)` 给它别的模块名，`Program::of_file(PATH)` 用文件名。`Program` 可以分几次读入文本（`read`），`finish` 检查并给出警告，`execute(compiled, options)` 执行读好的程序。这些和宿主登记库的接口见《[宿主怎样登记](../lang-lib/host.md)》。

<a id="command-line"></a>
## 4. 命令行写出的程序、--show-passes 和 --show-builtins

**命令行**写出的程序（`--show-passes` 开头的注释照这个样子每项一行写出）：

```
(import "mba")
mba.num_type = "u32"    # -n
mba.restarts = 2        # -m
mba.iter_limit = 10     # -i
mba.trace = 1           # 只在 --trace 时
<--passes 的各项写成的源文本>（《[命令行和 --passes](../cli.md)》）
(parse num_type "EXPR") | simplify | main | show
```

这些定义写全名（程序在模块 `program` 里，不带模块写会定义 `program` 自己的变量），照《[变量与作用域](variables.md#top-level-definitions)》 第 7 节在 `mba.pipe` 里的定义的位置替换它们，所以 `mba.pipe` 里排在后面、读它们的定义（`semi_leaves = max_leaves`）读到的是命令行给的值。

`eggy1` 打印程序给出的文本。时限是 `mba` 的事：`mba` 的函数过了 `mba.time_limit` 给回最后一个参数的值并计数（`builtin_passes::skips`，不是语言里能读的值），`eggy1` 读这个计数，有跳过时在 stderr 写 `time limit reached: ...`，bench 据此记 `cut`。bench 的子进程、测试写同样的程序；`fuzz --prepass` 写 `(parse num_type "EXPR") | (prepass prepass_steps)`。

`--show-passes` 先打印注释行 `# The program:`，再把上面的程序（`EXPR` 照写）每项写成一行注释（`# (import "mba")`、`# mba.num_type = "i64"`……，去掉 `# ` 就能当程序读），再打印 `--passes` 写法的全部设置（从 `--passes` 的项开始），所以它的输出可以原样传给 `--passes`。`--show-builtins` 按模块分节（`# --- module opt`、`# --- module list` ……`# --- module mba`），节里按源里的顺序列出内置函数的说明和用全名写的声明（`(extern (list.index i:num l:[a]) a?)`，《[化简库的内置函数](../lang-lib/builtins.md)》 第 2 节），每节最后是这个模块的 `def` 的签名；程序（`--passes`）定义的 `def` 最后一节。

<a id="parse-show"></a>
## 5. 解析和打印项：parse、show 和 num_type

- `(parse ty s)`：`ty` 是数值类型的名字（文本，`i64 u64 i32 u32 i16 u16 i8 u8` 之一；导入 `mba` 的程序写 `num_type`），`s` 是文本（字符串字面量，或 `show` 给出的文本：`(parse num_type (show main))`、`main | show | (parse num_type)`），一个中缀表达式（命令行读的写法）或一个 egglog 项（`(Add (Var "x") (Num 1))`），读成这个类型的一个 `term`，来源 `input`；类型名不是这几个之一时这次运行以错误结束（库函数自己的失败，`parse: no numeric type u7; the types are i64 u64 i32 u32 i16 u16 i8 u8`）；要列表的地方照接点的规则作成只含它的列表（《[求值](evaluation.md#junctions)》 第 3 节）。最后一个参数写出了，所以不读上一步的输出（写在 `|` 后面时前一步的值被丢掉，《[求值](evaluation.md#passing)》 第 2 节）。
- `(show t)`：trait `show` 的方法（《[trait 和实现](traits.md#builtin-traits)》 第 7 节），项给出它的中缀（`term -> text`），常数照这个项的类型的打印方式（和 eggy1 的输出一样）。它的参数是类型变量，值原样交给它：列表给出整个列表的文本（`[x, (x + y)]`），`term?` 给出 `text`（none 写成 `none`）；要第一个元素的文本写 `main | show` 或 `(show (main t))`。它给出的文本和别的值一样往下传：交给下一步（`main | show | (parse num_type)`）、要文本的参数（`(tag (show main) trace p)`、`print`、`def` 的值参数），或作程序的值，也可以存在局部变量里（《[变量与作用域](variables.md#locals)》 第 5 节）。
- **项带着自己的数值类型**：`parse` 读入时定下，pass 造出的项随它收到的项。`show`、`print`、`egglog`、`reprint`、最小性证明和各 pass 都从项取类型和位宽（`scope` 的上下文从它收到的第一个元素取），不读变量；egglog 程序按类型在第一次用到时生成。**`num_type`** 是模块 `mba` 的全局变量，存文本，`mba.pipe` 定义成 `"i64"`，命令行 `-n u32` 写 `mba.num_type = "u32"`；它只是写给 `parse` 的参数，库里没有别的地方读它。不导入 `mba` 的程序直接写类型名：`(parse "u8" "x")`。
