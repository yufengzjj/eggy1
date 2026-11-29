# 管线语言

eggy1 执行的是语言写的程序：调用方给出一段源文本，从上到下执行一次。化简的流程由几条管线描述，默认的写在库 `src/default.pipe` 里，程序用 `(import "default")` 读入；命令行 `eggy1` 把选项写成这样一段程序再执行它，`--passes` 的项是它的简写，`--show-passes` 打印当前的全部设置。本文是这门语言的参考：程序、名字、数据模型、语法、变量与作用域、函数定义、表达式、内置函数、`--passes` 的写法、静态检查。

- [词法和语法](syntax.md)
- [组、元素和管线](pipeline.md)
- [求值](evaluation.md)
- [变量与作用域](variables.md)
- [函数定义](functions.md)
- [元组](tuples.md)
- [表达式](expressions.md)
- [检查与警告](errors.md)
- [化简库的内置函数](../lang-lib/builtins.md)
- [化简库的变量](../lang-lib/variables.md)
- [命令行和 --passes](../cli.md)

语言里的名字只有三类：**变量**（《[变量与作用域](variables.md)》，《[化简库的变量](../lang-lib/variables.md)》）、**函数**（内置的见《[化简库的内置函数](../lang-lib/builtins.md)》 第 2 节，《[表达式](expressions.md)》 第 3 节，《[化简库的内置函数](../lang-lib/builtins.md)》 第 3、4 节，用户定义的见《[函数定义](functions.md)》）、**宏**（`on`、`off`，《[变量与作用域](variables.md)》 第 4 节）。值是数、文本、函数值、**组**（一个有序集合，它的元素是**项**（`term`），第一个元素在前；空组是值 `empty`），或**元组**（固定个数的值，各位置类型可以不同，《[元组](tuples.md)》）。函数的最后一个参数是**输入**（《[求值](evaluation.md)》 第 1 节）；函数返回一个数、一个组、一个项、一段文本或一个元组，也可以没有返回值（`print`、`assert`）。eggy1 的化简流程由几个**定义的函数**（管线）描述。

## 1. 程序

一个**程序**是一段源文本，由顶层项组成，一行一项（《[词法和语法](syntax.md)》 第 2 节），按顺序执行一次：

- 定义：`(def ...)`（《[函数定义](functions.md)》）；`NAME = VALUE`：**定义**变量 `NAME`（《[化简库的变量](../lang-lib/variables.md)》，第 1.1 节）。
- `(import "PATH")`：只能写在顶层，解析时处理（不是运行时的函数）。先按导入它的文件所在的目录找（调用方给的文本按当前目录），再找宿主登记的源文件（化简部分把 `src/default.pipe` 编进程序，登记为 `"default"`），都没有时报错。被导入文件的各项在导入的位置展开：定义照常登记，顶层语句在那里执行。同一个程序里一个文件只导入一次（再写不起作用），成环报错并列出环上的文件（`import cycle: a.pipe -> b.pipe -> a.pipe`）。不分命名空间，重名照现有规则报错。`src/builtins.pipe` 不经 `import`，内置函数登记时就带上了。
- **语句**：任何步骤、管线或表达式（`(parse "x + y") | simplify | main | show`、`(print "hello world")`、`1 + 2`）。

顶层的语句连成一条序列，开头没有输入；每条语句怎样接着前一条给出的值走、程序的**结果**是什么，见《[求值](evaluation.md)》 第 6 节。

**程序的库**：程序开头的导入（在它之前什么也没读）是这个程序的库。读好的库按文件和文本缓存在进程里，之后的程序以同样的导入开头时从这份拷贝开始，不再读一遍；所有文件都一样，不只 `"default"`。库里的定义不做"定义了却没用到"的警告，`--show-passes` 从库之后的项开始写出。

**执行函数**（Rust，`lang::run`）：`run(source, globals)` 解析、检查、执行，返回结果和警告（`Outcome { value, warnings }`），错误是一段文字（解析和检查的错误、运行时的错误都是）。`globals` 是在程序之前执行的 `NAME = VALUE`；程序（包括它导入的 `default.pipe`）里同名的定义照第 1.1 节替换它们。`Program` 可以分几次读入文本（`read`），`finish` 检查并给出警告，`execute` 执行读好的程序。

**`default.pipe` 是库**：只有定义（全局变量和它们的默认值、`def`），没有要执行的语句。它定义的 `(def (simplify g:group) g | check_limits | pipeline | (if !(any 1) g id) | settle)` 是一次化简：先 `check_limits`，再 `pipeline`，`pipeline` 给出空组时用输入，最后 `settle` 记下统计。

**序言**：每个程序先读入语言自带的 `src/lang/prelude.pipe`（`Program::new`，`source::prelude()`），它只定义 `(def @inline (main g) (index 0 g))`（《[表达式](expressions.md)》 第 3 节）。

**命令行**写出的程序（`--show-passes` 开头的注释照这个样子每项一行写出）：

```
(import "default")
num_type = u32          # -n
restarts = 2            # -m
iter_limit = 10         # -i
trace = 1               # 只在 --trace 时
<--passes 的各项写成的源文本>（《[命令行和 --passes](../cli.md)》）
(parse "EXPR") | simplify | main | show
```

这些定义照第 1.1 节在 `default.pipe` 里同名定义的位置替换它们，所以 `default.pipe` 里排在后面、读它们的定义（`semi_leaves = max_leaves`）读到的是命令行给的值。

`eggy1` 打印程序给出的文本。运行是否因时限截断（开关 `cut` 开着时有一步过了截止时刻被跳过）是运行的结果，不是语言里能读的值：`lang::run`、`lang::execute` 的返回值里带着它（`cut`），`eggy1` 截断时在 stderr 写 `time limit reached: ...`，bench 据此记 `cut`。bench 的子进程、测试写同样的程序；`fuzz --prepass` 写 `(parse "EXPR") | (prepass prepass_steps)`。

`--show-passes` 先打印注释行 `# The program:`，再把上面的程序（`EXPR` 照写）每项写成一行注释（`# (import "default")`、`# num_type = i64`……，去掉 `# ` 就能当程序读），再打印 `--passes` 写法的全部设置（从 `--passes` 的项开始），所以它的输出可以原样传给 `--passes`。`--show-builtins` 按调用方式列出全部内置函数的签名和说明（《[化简库的内置函数](../lang-lib/builtins.md)》 第 2 节），最后列出 `def` 的签名：`default.pipe` 的（`cand`、`simplify`）一组，`--passes` 里有 `def` 时再一组。

### 1.1 定义变量

顶层的 `NAME = VALUE` 总是**定义** `NAME`。同一个名字在顶层再定义一次时，后面的定义**在前一个的位置**替换它（同后面的 `def` 替换前面的）：它在前一个定义所在的地方执行，所以读这个名字的地方，在前在后，读到的都是最后的定义。替换的定义要存同一种值（数、组、同一类型的函数值、同一类型的元组），否则报 `NAME is defined before as A; a later definition replaces it only with the same kind of value, not B`。

```
n = 2
(print n)      # 3
n = 3
```

右边在它执行的位置求值，所以定义不能读它自己定义的名字：替换 `default.pipe` 里 `iter_limit = inf` 的 `iter_limit = iter_limit * 2` 报 `iter_limit = iter_limit * 2 reads iter_limit, the name it defines`。同样，一个顶层的步骤（定义或语句）不能读一个定义在它后面执行的变量：`default.pipe` 先定义 `iter_limit` 后定义 `max_leaves`，所以替换它们的 `max_leaves = 5`、`iter_limit = max_leaves * 2` 报 `iter_limit = max_leaves * 2 reads max_leaves before it is defined`。这条规则在检查时用，看步骤直接读的变量，也看它调用的函数体（按最后的定义）读的变量，减去这一步自己绑定的。新的名字的定义写在最后，读得到之前的所有定义。写错名字（`kep = 3`）定义一个新的变量，由警告 `kep is defined and never read; did you mean keep?` 指出（《[检查与警告](errors.md)》）。管线里的 `NAME = VALUE` 只在所在序列的其余部分绑定 `NAME`（《[变量与作用域](variables.md)》 第 1 节）。

### 1.2 解析和打印

- `(parse s)`：`s` 是文本（字符串字面量，或 `show` 给出的文本：`(parse (show main))`、`main | show | parse`），一个中缀表达式（命令行读的写法）或一个 egglog 项（`(Add (Var "x") (Num 1))`），按 `num_type` 读成只含它的组，来源 `input`。不看输入，所以是一个值（写在 `|` 后面时前一步的值被丢掉，《[求值](evaluation.md)》 第 2 节）；不带 `@timed`，过了截止时刻照样读入。
- `(show t)`：一个项的中缀（`term -> text`），常数照 `num_type` 的打印方式（和 eggy1 的输出一样）；`t` 为 none 时报错（`show takes a term; its input is an empty group`）。输入是一个项，所以在组上写 `main | show` 或 `(show (main t))`（《[求值](evaluation.md)》 第 3 节）。它给出的文本和别的值一样往下传：交给下一步（`main | show | parse`）、要文本的参数（`(tag (show main) p)`、`print`、`def` 的文本参数），或作程序的值，也可以存在局部变量里（《[变量与作用域](variables.md)》 第 5 节）。
- **`num_type`** 是全局变量，值是类型名 `i64 u64 i32 u32 i16 u16 i8 u8` 之一（`num_type = u32`，右边只收类型名），`default.pipe` 定义成 `i64`。`parse`、`show`、`print`、`egglog`、`reprint`、最小性证明和各 pass 都按它（顶层每一步按当时的值定位宽）；egglog 程序按类型在第一次用到时生成。
