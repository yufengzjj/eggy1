# 管线语言

eggy1 执行的是语言写的程序：调用方给出一段源文本，从上到下执行一次。化简的流程由几条管线描述，默认的写在库 `src/mba.pipe` 里，程序用 `(import "mba")` 读入；命令行 `eggy1` 把选项写成这样一段程序再执行它，`--passes` 的项是它的简写，`--show-passes` 打印当前的全部设置。本文是这门语言的参考：程序、名字、数据模型、语法、变量与作用域、函数定义、表达式、内置函数、`--passes` 的写法、静态检查。文中的例子用到化简库的名字（`num_type`、`rewrite`、`main`……）时，程序都先写 `(import "mba")`。

- [词法和语法](syntax.md)
- [列表、元素和管线](pipeline.md)
- [求值](evaluation.md)
- [变量与作用域](variables.md)
- [函数定义](functions.md)
- [元组](tuples.md)
- [和类型、case 和类型别名](sums.md)
- [trait 和实现](traits.md)
- [表达式](expressions.md)
- [检查与警告](errors.md)
- [化简库的内置函数](../lang-lib/builtins.md)
- [化简库的变量](../lang-lib/variables.md)
- [宿主怎样登记](../lang-lib/host.md)
- [命令行和 --passes](../cli.md)

语言里的名字只有两类：**变量**（《[变量与作用域](variables.md)》，《[化简库的变量](../lang-lib/variables.md)》）、**函数**（内置的见《[化简库的内置函数](../lang-lib/builtins.md)》 第 2 节，《[表达式](expressions.md)》 第 3 节，《[化简库的内置函数](../lang-lib/builtins.md)》 第 3、4 节，用户定义的见《[函数定义](functions.md)》）。值是数、文本、函数值、**列表**（`[X]`：一种类型的值的有序序列，不去重，第一个元素在前；空列表是值 `empty`；模块 `list` 的外部类型 `(array X)` 的写法）、**外部值**（库登记的类型的值，如化简库的 `term`）、`X?`（`X` 的一个值或 none，模块 `opt` 的别名 `(opt X)`），**元组**（固定个数的值，各位置类型可以不同，《[元组](tuples.md)》），或**和类型**的值（几个标签之一，可以带一个值，由类型别名的构造子造出、`case` 拆开，《[和类型、case 和类型别名](sums.md)》）；见《[列表、元素和管线](pipeline.md)》 第 1 节。函数只有参数；调用少写最后一个参数时由上一步的输出填入（《[求值](evaluation.md)》 第 0、1 节）；函数返回它的签名写的类型的一个值，也可以没有返回值（`print`、`assert`）。核心函数的签名带类型变量（`(list.filter c:a->num l:[a]) [a]`），`def` 的签名由函数体推出，可以是多态的（《[函数定义](functions.md)》 第 2 节）。eggy1 的化简流程由几个**定义的函数**（管线）描述。

## 1. 程序

一个**程序**是一段源文本，由顶层项组成，一行一项（《[词法和语法](syntax.md)》 第 2 节），按顺序执行一次：

- 定义：`(def ...)`（《[函数定义](functions.md)》）；`(type ...)`：类型别名和它的标签（《[和类型、case 和类型别名](sums.md)》 第 2 节），之后的项读在它后面；`(trait ...)`、`(impl ...)`：trait 和它的方法、实现（《[trait 和实现](traits.md)》），trait 之后的项读在它后面；`(def @junction ...)`、`(def @convert ...)`：一步的值怎样交给下一步，核心不带任何这样的定义（《[函数定义](functions.md)》 第 10 节，《[求值](evaluation.md)》 第 3 节）；`NAME = VALUE`：**定义**变量 `NAME`（《[化简库的变量](../lang-lib/variables.md)》，第 1.1 节）。
- `(import "PATH")`：只能写在顶层，解析时处理（不是运行时的函数）。先按导入它的文件所在的目录找（调用方给的文本按当前目录），再找宿主登记的源文件（化简部分把 `src/mba.pipe` 编进程序，登记为 `"mba"`），都没有时报错。被导入文件的各项在导入的位置展开：定义照常登记，顶层语句在那里执行。同一个程序里一个文件只导入一次（再写只是在这里也打开它），成环报错并列出环上的文件（`import cycle: a.pipe -> b.pipe -> a.pipe`）。一个文件是一个模块，`import` 读入并打开它，`(import @qualified "PATH")` 只读入（《[词法和语法](syntax.md)》 第 3.2 节）。语言的模块和宿主的 `term` 不经 `import`，每个程序都打开。
- **语句**：任何步骤或管线（`(parse num_type "x + y") | simplify | main | show`、`(print "hello world")`、`1 + 2`）；它的值不管是什么类型，照它的类型的 `show` 写出。

顶层的语句连成一条序列，开头没有上一步的输出；每条语句怎样接着前一条给出的值走、程序的**结果**是什么，见《[求值](evaluation.md)》 第 6 节。

**程序的库**：程序开头的导入（在它之前什么也没读）是这个程序的库。读好的库按文件和文本缓存在进程里，之后的程序以同样的导入开头时从这份拷贝开始，不再读一遍；所有文件都一样，不只 `"mba"`。库里的定义不做"定义了却没用到"的警告，`--show-passes` 从库之后的项开始写出。

**执行函数**（Rust，`lang::run`）：`run(source, options)` 解析、检查、执行，返回结果和警告（`Outcome { value, warnings }`），错误是 `lang::Error`（解析和检查的错误、运行时的错误都是，`message()` 是它的文字）。`options` 是这次运行的设定（`Options`，`Options::default()` 是核心的默认值）：`globals` 是在程序之前执行的 `NAME = VALUE`（默认没有；名字照程序读，`("num_type", "\"u8\"")` 是 `mba.num_type = "u8"`），程序（包括它导入的 `mba.pipe`）里这个变量的定义照第 1.1 节替换它们；`max_depth` 是运行时嵌套调用的最多层数（默认 `DEFAULT_MAX_DEPTH`，2000；《[函数定义](functions.md)》 第 6 节），eggy1 用默认值。程序在模块 `program` 里读；`Program::named(M)` 给它别的模块名，`Program::of_file(PATH)` 用文件名。`Program` 可以分几次读入文本（`read`），`finish` 检查并给出警告，`execute(compiled, options)` 执行读好的程序。这些和宿主登记库的接口见《[宿主怎样登记](../lang-lib/host.md)》。

**`mba.pipe` 是库**（模块 `mba`）：只有定义（全局变量和它们的默认值、`def`、化简库内置函数的 `extern` 声明），没有要执行的语句。它定义的 `(def (simplify g:[term]) g | check_limits | pipeline | (if !(any 1) g id) | settle)` 是一次化简：先 `check_limits`，再 `pipeline`，`pipeline` 给出空列表时用 `g`，最后 `settle` 记下统计。

**序言**：每个程序先读入语言的模块 `src/lang/core/{list,pipe,num,io,time}.pipe` 和宿主登记成每个程序都打开的模块（`Library::opens`；化简部分是 `src/term.pipe`）（`Program::new`，`source::prelude()`），各在自己的模块里，并打开它们（《[词法和语法](syntax.md)》 第 3.2 节）。它们声明内置函数，另外定义 `else`（《[表达式](expressions.md)》 第 3 节）；不定义接点和转换。`repeat`、`repeat_then`、`main` 和化简库用的接点在 `mba` 里（《[化简库的内置函数](../lang-lib/builtins.md)》 第 3 节）。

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

这些定义写全名（程序在模块 `program` 里，不带模块写会定义 `program` 自己的变量），照第 1.1 节在 `mba.pipe` 里的定义的位置替换它们，所以 `mba.pipe` 里排在后面、读它们的定义（`semi_leaves = max_leaves`）读到的是命令行给的值。

`eggy1` 打印程序给出的文本。时限是 `mba` 的事：`mba` 的函数过了 `mba.time_limit` 给回最后一个参数的值并计数（`builtin_passes::skips`，不是语言里能读的值），`eggy1` 读这个计数，有跳过时在 stderr 写 `time limit reached: ...`，bench 据此记 `cut`。bench 的子进程、测试写同样的程序；`fuzz --prepass` 写 `(parse num_type "EXPR") | (prepass prepass_steps)`。

`--show-passes` 先打印注释行 `# The program:`，再把上面的程序（`EXPR` 照写）每项写成一行注释（`# (import "mba")`、`# mba.num_type = "i64"`……，去掉 `# ` 就能当程序读），再打印 `--passes` 写法的全部设置（从 `--passes` 的项开始），所以它的输出可以原样传给 `--passes`。`--show-builtins` 按模块分节（`# --- module opt`、`# --- module list` ……`# --- module mba`），节里按源里的顺序列出内置函数的说明和用全名写的声明（`(extern (list.index i:num l:[a]) a?)`，《[化简库的内置函数](../lang-lib/builtins.md)》 第 2 节），每节最后是这个模块的 `def` 的签名；程序（`--passes`）定义的 `def` 最后一节。

### 1.1 定义变量

顶层的 `NAME = VALUE` 总是**定义** `NAME`：不带模块时是本模块的 `NAME`，即使打开的模块里有同名的变量；要替换别的模块的变量写全名（`mba.keep = 3`，《[词法和语法](syntax.md)》 第 3.2 节）。同一个名字在顶层再定义一次时，后面的定义**在前一个的位置**替换它（同后面的 `def` 替换前面的）：它在前一个定义所在的地方执行，所以读这个名字的地方，在前在后，读到的都是最后的定义。它定义的是全局变量，类型是右边的类型（《[变量与作用域](variables.md)》 第 6 节）。替换的定义要给出同一类型的值，否则报 `NAME holds A, so it cannot be bound to B: ...`；顶层的函数变量（`f:term->num = size`）要换成同一类型的函数值，否则报 `NAME is defined before as A; a later definition replaces it only with the same kind of value, not B`。

```
n = 2
(print n)      # 3
n = 3
```

右边在它执行的位置求值，所以定义不能读它自己定义的名字：替换 `mba.pipe` 里 `iter_limit = inf` 的 `mba.iter_limit = iter_limit * 2` 报 `iter_limit = iter_limit * 2 reads iter_limit, the name it defines`。同样，一个顶层的步骤（定义或语句）不能读一个定义在它后面执行的变量：`mba.pipe` 先定义 `iter_limit` 后定义 `max_leaves`，所以替换它们的 `mba.max_leaves = 5`、`mba.iter_limit = max_leaves * 2` 报 `iter_limit = max_leaves * 2 reads max_leaves before it is defined`。这条规则在检查时用，看步骤直接读的变量，也看它调用的函数体（按最后的定义）读的变量，减去这一步自己绑定的。新的名字的定义写在最后，读得到之前的所有定义。写错名字（`kep = 3`）定义本模块的一个新的变量，由警告 `kep is defined and never read; did you mean keep?` 指出（《[检查与警告](errors.md)》）。管线里的 `NAME = VALUE` 只在所在序列的其余部分绑定 `NAME`（《[变量与作用域](variables.md)》 第 1 节）。

### 1.2 解析和打印

- `(parse ty s)`：`ty` 是数值类型的名字（文本，`i64 u64 i32 u32 i16 u16 i8 u8` 之一；导入 `mba` 的程序写 `num_type`），`s` 是文本（字符串字面量，或 `show` 给出的文本：`(parse num_type (show main))`、`main | show | (parse num_type)`），一个中缀表达式（命令行读的写法）或一个 egglog 项（`(Add (Var "x") (Num 1))`），读成这个类型的一个 `term`，来源 `input`；类型名不是这几个之一时这次运行以错误结束（库函数自己的失败，`parse: no numeric type u7; the types are i64 u64 i32 u32 i16 u16 i8 u8`）；要列表的地方照接点的规则作成只含它的列表（《[求值](evaluation.md)》 第 3 节）。最后一个参数写出了，所以不读上一步的输出（写在 `|` 后面时前一步的值被丢掉，《[求值](evaluation.md)》 第 2 节）。
- `(show t)`：trait `show` 的方法（《[trait 和实现](traits.md)》 第 7 节），项给出它的中缀（`term -> text`），常数照这个项的类型的打印方式（和 eggy1 的输出一样）。它的参数是类型变量，值原样交给它：列表给出整个列表的文本（`[x, (x + y)]`），`term?` 给出 `text`（none 写成 `none`）；要第一个元素的文本写 `main | show` 或 `(show (main t))`。它给出的文本和别的值一样往下传：交给下一步（`main | show | (parse num_type)`）、要文本的参数（`(tag (show main) trace p)`、`print`、`def` 的值参数），或作程序的值，也可以存在局部变量里（《[变量与作用域](variables.md)》 第 5 节）。
- **项带着自己的数值类型**：`parse` 读入时定下，pass 造出的项随它收到的项。`show`、`print`、`egglog`、`reprint`、最小性证明和各 pass 都从项取类型和位宽（`scope` 的上下文从它收到的第一个元素取），不读变量；egglog 程序按类型在第一次用到时生成。**`num_type`** 是模块 `mba` 的全局变量，存文本，`mba.pipe` 定义成 `"i64"`，命令行 `-n u32` 写 `mba.num_type = "u32"`；它只是写给 `parse` 的参数，库里没有别的地方读它。不导入 `mba` 的程序直接写类型名：`(parse "u8" "x")`。
