# eggy1 的程序

eggy1 是 Tenon 的一个宿主：它登记化简库（模块 `mba`、`term`），把命令行写成一段程序再运行它。语言本身见《[Tenon](../../tenon-lang/docs/README.md)》；本文是 eggy1 一侧：它的库、命令行写出的程序、带 mba 的 `tenon`、`--show-passes`、`--show-builtins`，以及读入、写出项的 `parse`、`show`。

<a id="library"></a>
## 1. 化简库、序言和 mba.tn

**序言**里宿主的模块：eggy1 登记成每个程序都打开的模块是 `term`（`Library::opens`，源 `src/term.tn`：外部类型 `term` 和它的函数 `size`、`vars`、`depth`、`mul`、`bitconst`、`arith_in_bit`、`shift`、`div`、`parse`，`eq`、`show` 的实现）。`mba` 不打开，程序写 `(import "mba")` 读入（登记的源，`src/mba.tn` 编进程序）。程序的库（《[程序](../../tenon-lang/docs/program.md#library)》 第 2 节）的缓存对所有文件都一样，不只 `"mba"`；`--show-passes` 从库之后的项开始写出。

**`mba.tn` 是库**（模块 `mba`）：只有定义（全局变量和它们的默认值、`def`、化简库内置函数的 `extern` 声明），没有要执行的语句。它定义的 `(def (simplify g:[term]) g | check_limits | pipeline | (if !(any 1) g id) | settle)` 是一次化简：先 `check_limits`，再 `pipeline`，`pipeline` 给出空列表时用 `g`，最后 `settle` 记下统计。`repeat`、`repeat_then`、`main`、`on_main`、`all_of` 也在 `mba` 里（《[化简库的内置函数](builtins.md)》 第 3 节）。

**`mba` 的接点**：`mba.tn` 写的接点和转换就是《[求值](../../tenon-lang/docs/evaluation.md#choosing)》 第 3.2 节的那一组（`apply`、`map`、`each`、`keep_some`、`@convert some`、`one`；`tests/lang/imports/flow.tn` 是同样一组），所以导入 `mba` 的程序不再写它们（再写 `@junction apply` 报 `@junction apply and apply both ...`，《[函数定义](../../tenon-lang/docs/functions.md#junction-defs)》 第 10 节）。`mba` 不给 `X?` 写接点：要第一个元素上的值写 `case` 或 `(on_main D f)`（第一个元素上的 `f`，列表为空时 `D`）。

<a id="run"></a>
## 2. tenon

`tenon FILE.tn` 运行一个程序文件，`tenon -e SOURCE` 运行一段源文本，`tenon -` 从标准输入读（《[宿主怎样登记](../../tenon-lang/docs/host.md)》 第 6 节的 `shell::main`）。`tenon-lang` 的 bin `tenon` 只有 std；能 `(import "mba")` 的是 eggy1 的 feature `tenon` 编出的 `tenon-mba`（`cargo run --features tenon --bin tenon-mba -- FILE`），用法相同。程序的值写到 stdout，`print`、警告（`warning: ...`）和错误写到 stderr；`bench` 的父进程同样打印警告，`bench --one` 子进程不打印。`tenon FILE` 读的文件是文件名去掉 `.tn` 的模块（`tenon prog.tn` 是 `prog`，不是名字时报 `the module name of ... is ..., not a name: rename the file`）；别的程序（`tenon -e`、`tenon -`、命令行写出的程序、`tenon_lang::run` 给的文本）是模块 `program`。

警告（《[检查与警告](../../tenon-lang/docs/errors.md#warnings)》 第 3 节）在这里的用处：定义了却没人读的全局变量的警告发现 `--passes kep=3` 这样写错的名字（Rust 代码读的变量算读过）；`--passes file=PATH` 导入的文件同导入的模块，不做"定义了却没用到"的两条。默认管线没有警告：`mba.tn` 的 `def` 除了给程序调用的 `simplify` 都用到了，`mba.tn` 定义的变量除了给程序写进 `parse` 的 `num_type` 都有管线读，执行完 `mba.tn` 后为数 `inf` 的变量正好是 `time_limit`，没有命令行时还有 `restarts`、`iter_limit`（都有测试检查）。库函数自己的失败（《[检查与警告](../../tenon-lang/docs/errors.md#runtime)》 第 2 节）如 `(parse num_type "x +")` 读不了的文本。

<a id="command-line"></a>
## 3. 命令行写出的程序、--show-passes 和 --show-builtins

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

这些定义写全名（程序在模块 `program` 里，不带模块写会定义 `program` 自己的变量），照《[变量与作用域](../../tenon-lang/docs/variables.md#top-level-definitions)》 第 7 节在 `mba.tn` 里的定义的位置替换它们，所以 `mba.tn` 里排在后面、读它们的定义（`semi_leaves = max_leaves`）读到的是命令行给的值。调用方设变量都这样写进源里（运行入口不另给变量的值，《[程序](../../tenon-lang/docs/program.md#run-api)》 第 3 节）；eggy1 用默认的递归层数。

**编译好的程序**：eggy1 的 `build.rs` 把 `src/command.tn`（`(import "mba")`、`expression = ""`、`(parse num_type expression) | simplify | main | show`）编译成 Rust（`tenon_rust::build`；mba 只按它的源登记，`build.rs` 里不运行 eggy1 的代码；《[宿主怎样登记](../../tenon-lang/docs/host.md)》 第 6 节）。命令行的每一项都只给变量一个数或文本时，`eggy1`、bench 的子进程、`eggy1::simplify`/`simplify_cut` 和 Python 的 `eggy1.simplify` 跑这个编译好的程序，不读入、不检查：`-n`、`-m`、`-i`、`--trace`，`--passes` 的 `NAME=VALUE`（`NAME` 是 mba 里唯一的这个名字的变量或全名，值是数、`inf` 或不含 `\` 和 `"` 的文本）、写全名的 `M.NAME = VALUE`、`off=`、`pre=`、`time_limit=MS`（`clock + MS` 在 Rust 里算出）和要化简的表达式（`program.expression`）进生成的 `Settings`，在各自的定义处代替右边，所以结果同上面那段程序。别的项（重定义函数、`schedule`、`file=`、读别的变量的表达式、程序自己的变量、认不出的名字或类型不合的值）和 `--show-passes`、`--show-builtins`、`tenon-mba`、Python 的 `run` 读入上面那段程序，走闭包编译，错误也由它报。环境变量 `EGGY_CLOSURE=1` 让命令行和 `simplify` 总走闭包编译（对比用）；两条路的结果和 `--stats` 的计数相同。

`eggy1` 打印程序给出的文本。时限是 `mba` 的事：`mba` 的函数过了 `mba.time_limit` 给回最后一个参数的值并计数（`builtin_passes::skips`，不是语言里能读的值），`eggy1` 读这个计数，有跳过时在 stderr 写 `time limit reached: ...`，bench 据此记 `cut`。bench 的子进程、测试写同样的程序；`fuzz --prepass` 写 `(parse num_type "EXPR") | (prepass prepass_steps)`。程序的检查错误由命令行报成 `--passes` 的错误。

`--show-passes` 先打印注释行 `# The program:`，再把上面的程序（`EXPR` 照写）每项写成一行注释（`# (import "mba")`、`# mba.num_type = "i64"`……，去掉 `# ` 就能当程序读，《[词法和语法](../../tenon-lang/docs/syntax.md#lines)》 第 2 节），再打印 `--passes` 写法的全部设置（从 `--passes` 的项开始），所以它的输出可以原样传给 `--passes`。`--show-builtins` 按模块分节（`# --- module opt`、`# --- module list` ……`# --- module mba`），节里按源里的顺序列出内置函数的说明和用全名写的声明（`(extern (list.index i:num l:[a]) a?)`，《[语言的模块](../../tenon-lang/docs/std.md#declarations)》 第 1 节），每节最后是这个模块的 `def` 的签名；程序（`--passes`）定义的 `def` 最后一节。

**打印 `def`**：`--show-passes` 把 `def` 写在各条管线之前，每个前一行注释是它的签名（`# (twice p:a->a g:a) a`，`@junction`、`@convert` 带属性：`# @junction (apply step:a->b x:a) b`），定义照写的样子写出（《[函数定义](../../tenon-lang/docs/functions.md#def)》 第 1 节）；`--show-builtins` 在每个模块一节的最后列出 `def` 的签名，`--passes` 定义的在最后一节。看函数的签名和类型就用这两个工具。

<a id="parse-show"></a>
## 4. 解析和打印项：parse、show 和 num_type

- `(parse ty s)`：`ty` 是数值类型的名字（文本，`i64 u64 i32 u32 i16 u16 i8 u8` 之一；导入 `mba` 的程序写 `num_type`），`s` 是文本（字符串字面量，或 `show` 给出的文本：`(parse num_type (show main))`、`main | show | (parse num_type)`），一个中缀表达式（命令行读的写法）或一个 egglog 项（`(Add (Var "x") (Num 1))`），读成这个类型的一个 `term`，来源 `input`；类型名不是这几个之一时这次运行以错误结束（库函数自己的失败，`parse: no numeric type u7; the types are i64 u64 i32 u32 i16 u16 i8 u8`）；要列表的地方照接点的规则作成只含它的列表（《[求值](../../tenon-lang/docs/evaluation.md#junctions)》 第 3 节）。最后一个参数写出了，所以不读上一步的输出（写在 `|` 后面时前一步的值被丢掉，《[求值](../../tenon-lang/docs/evaluation.md#passing)》 第 2 节）。
- `(show t)`：trait `show` 的方法（《[trait 和实现](../../tenon-lang/docs/traits.md#builtin-traits)》 第 7 节），项给出它的中缀（`term -> text`），常数照这个项的类型的打印方式（和 eggy1 的输出一样）。它的参数是类型变量，值原样交给它：列表给出整个列表的文本（`[x, (x + y)]`），`term?` 给出 `text`（none 写成 `none`）；要第一个元素的文本写 `main | show` 或 `(show (main t))`。它给出的文本和别的值一样往下传：交给下一步（`main | show | (parse num_type)`）、要文本的参数（`(tag (show main) trace p)`、`print`、`def` 的值参数），或作程序的值，也可以存在局部变量里（《[变量与作用域](../../tenon-lang/docs/variables.md#locals)》 第 5 节）。
- **项带着自己的数值类型**：`parse` 读入时定下，pass 造出的项随它收到的项。`show`、`print`、`egglog`、`reprint`、最小性证明和各 pass 都从项取类型和位宽（`scope` 的上下文从它收到的第一个元素取），不读变量；egglog 程序按类型在第一次用到时生成。**`num_type`** 是模块 `mba` 的全局变量，存文本，`mba.tn` 定义成 `"i64"`，命令行 `-n u32` 写 `mba.num_type = "u32"`；它只是写给 `parse` 的参数，库里没有别的地方读它。不导入 `mba` 的程序直接写类型名：`(parse "u8" "x")`。
