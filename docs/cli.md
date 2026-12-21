# 命令行

`eggy1` 把命令行写成一段程序再运行它（《[eggy1 的程序](mba/program.md#command-line)》 第 3 节）：`-n`、`-m`、`-i`、`--trace`、`--time-limit` 是程序里的定义，`--program FILE` 的文件的各项排在它们之后、化简的语句之前。只有前面这几个选项时命令行跑编译好的程序，结果相同（第 5 节）。

程序文件不经 `eggy1` 运行，用 `tenon`（`tenon-lang` 的 `tenon` 只有 std；eggy1 的 feature `tenon` 编出装了 mba 的 `tenon-mba`，用法相同：`cargo run --features tenon --bin tenon-mba -- FILE`）：`tenon FILE.tn` 执行一个程序文件（文件里的 `import` 按它所在的目录找），`tenon -e SOURCE` 执行一段源代码字符串，`tenon -` 从标准输入读入程序（这两种的 `import` 按当前目录找）：警告和错误写到 stderr（`warning: ...`、`error: ...`，出错时退出码 1），程序的值写到 stdout：数写十进制，文本照写，列表写成 `[a, b, ...]`，元素（单独的也一样，如以 `main` 结束的程序）按它自己的类型写成中缀，none 写成 `none`，元组写成 `(v1, v2)`，函数值写成 `function`；最后一条语句没有值时什么都不写。`print` 写到 stderr。

`eggy1 --show-builtins` 按模块写出内置函数：每个模块一节，节里按源里的顺序写每个声明的说明和用全名写的 `extern` 声明（核心的带类型变量和 `where`），再写这个模块的 `type`、`trait`、`impl` 项（`opt` 一节是 `(type @postfix @default else (opt a) <none | some: a>)`，节末是 `@inline (opt.else d x)`；`num`、`io` 两节各加一行注释说明元组的规则，《[trait 和实现](https://github.com/tenon-pl/tenon/blob/master/docs/traits.md#builtin-traits)》 第 7 节），节末是这个模块的 `def` 的签名；有 `--program` 时，程序自己定义的 `def` 的签名在最后一节。

## 1. 选项

| 选项 | 程序里的定义 |
|---|---|
| `-n T` | `mba.num_type = "T"`（`i64 u64 i32 u32 i16 u16 i8 u8`，默认 `i64`） |
| `-m N` | `mba.restarts = N`（默认 2） |
| `-i N` | `mba.iter_limit = N`（默认 10） |
| `--trace` | `mba.trace = 1` |
| `--time-limit MS` | `mba.time_limit = clock + MS`：从程序开始执行起 `MS` 毫秒（《[化简库的变量](mba/variables.md)》 第 3 节）；`0` 是已经过去的截止时刻；`inf` 不限，写成 `mba.time_limit = unlimited`（`clock + MS` 会超过最大的数时也是）；不写时是 `mba.tn` 的 `unlimited`。`MS` 不是十进制的数或 `inf` 时报 `invalid value ... for '--time-limit <MS>'`，退出码 2 |
| `--program FILE` | 文件里的各项（第 2 节） |

这些定义写全名，照《[变量与作用域](https://github.com/tenon-pl/tenon/blob/master/docs/variables.md#top-level-definitions)》 第 7 节在 `mba.tn` 里的定义的位置替换它们，所以 `mba.tn` 里排在后面、读它们的定义（`semi_leaves = max_leaves`）读到的是命令行给的值。`--stats` 把各个 pass 的计数、时间写到 stderr，不改程序。

<a id="program"></a>
## 2. --program

`--program FILE` 的文件是普通的程序项（第 3 节），一行一项：变量的定义（`mba.max_leaves = 7`）、函数的定义（`(def (mba.rewrite g) g |> P)`、程序自己的 `def`）、`import`。命令行读入的顺序是序言（`(import mba)` 和第 1 节的定义）、这个文件、化简的语句，所以：

- 文件里 `mba.NAME = VALUE` 在 `mba.tn` 的定义的位置替换它，也替换第 1 节写的（`mba.iter_limit = 6` 替换 `-i` 的，`mba.time_limit = unlimited` 替换 `--time-limit` 的）；不带模块的 `NAME = VALUE` 定义程序（模块 `program`）自己的变量。值可以是表达式，在那个位置求值，所以不能读它自己定义的名字或在那个位置之后才定义的名字（`mba.iter_limit = iter_limit * 2` 报 `iter_limit = iter_limit * 2 reads iter_limit, the name it defines`）。顶层的定义在表达式之前执行，那时还没有上一步的输出：要按要化简的项算的值写进管线里。
- `(def (mba.NAME ...) ...)` 重新定义 `mba.tn` 的函数（《[化简库的内置函数](mba/builtins.md)》 第 1 节），所有调用都跑新的定义；`mba.tn` 定义的函数（`first_round`、`later`、`gates`、`rebuild_main`、`rebuild`、`finish`……）都能用。
- 文件读成模块 `program` 的一段源文本，它的 `import` 按当前目录找。

文件读不到时报 `invalid value ... for '--program <FILE>'`，退出码 2；读入、检查的错误写成 `error: line N: ...`（`N` 是文件里的行），退出码 1；警告写成 `warning: ...`（写错的名字是一个新的变量：`kep = 3` 警告 `kep is defined and never read; did you mean keep?`）。超过上限的值在化简开始时由 `check_limits` 报（`mba.max_leaves = 7` 报 `max_leaves is at most 6`）。有 `--program` 时命令行总是读入、检查整个程序，走闭包编译（第 5 节）。bench 的 `--program FILE` 把它交给每个用例的子进程，`scripts/bench-shards.py` 再交给 bench。

常用的写法（左列是原来的 `--passes` 项，命令行已经没有它）：

| `--passes` 项 | 程序项 |
|---|---|
| `NAME=VALUE` | `mba.NAME = VALUE`（有这个变量的模块，如 `mba.max_leaves = 7`；都没有时是程序自己的 `NAME = VALUE`） |
| `NAME = VALUE`（带空格） | 原样 |
| `time_limit=MS` | 选项 `--time-limit MS`，或文件里 `mba.time_limit = clock + MS` |
| `off+=a` | `mba.use_a = 0`（《[化简库的变量](mba/variables.md)》 第 1 节） |
| `off-=a` | `mba.use_a = 1` |
| `off=a,b` | `mba.use_a = 0`、`mba.use_b = 0`，其余每个 `mba.use_NAME = 1`；`mba.tn` 里 `use_semi_peel_shapes` 是 0，所以 `off=` 也打开它。只关 `a`、`b` 就只写前两项 |
| `pre+=a`、`pre-=a` | `mba.pre_a = 1`、`mba.pre_a = 0` |
| `pre=a,b` | `mba.pre_a = 1`、`mba.pre_b = 1`，其余每个 `mba.pre_NAME = 0`（`unified no_wide split_bits halve_first over_products over_const_bitwise over_shared_bitwise halve_input unclustered`） |
| `pipeline=P`、`prepass=P`、`polish=P`、`rewrite=P`、`simba=P` | `(def (mba.pipeline g) g \|> P)`、`(def (mba.prepass_steps g) g \|> P)`、`(def (mba.polish_steps g) g \|> P)`、`(def (mba.rewrite g) g \|> P)`、`(def (mba.simba_steps g) g \|> P)`；`mba.rewrite` 不带缓存，要缓存写 `(memo "rewrite" memo_key rewrites region_lims P)` |
| `polish=a,b` | `mba.tn` 的 `(def (polish_steps g) ...)` 只留 `a`、`b` 两行、按这个顺序，名字写全名：`(def (mba.polish_steps g) g \|> (scope (rewrites = (counter polish_rewrites rewrites) \|> (repeat_smaller polish_wins ((smaller "polish_push_not" (polish_push_not \|> drop_identities)) \|> (smaller "polish_factor" (polish_factor \|> drop_identities)))))))` 是 `polish=push_not,factor` |
| `(def ...)` | 原样 |
| `file=PATH` | `(import "PATH")`，或把那个文件的项写进 `--program` 的文件 |
| `schedule=...` | 没有：每轮 egglog 的步骤是固定的（`src/schedule.rs`） |

例如关掉 `relate` 再化简：

```
# no_relate.tn
mba.use_relate = 0
```

```
eggy1 --program no_relate.tn -n u32 "expr"
python -I scripts/bench-shards.py -j 26 -o out/no_relate --cases scripts/quick-deep.tsv --program no_relate.tn
python -I scripts/pass-value.py out/base relate=out/no_relate
```

## 3. 源文件

`src/mba.tn`、`import` 读的文件和 `--program` 的文件都是源文件，由《[程序](https://github.com/tenon-pl/tenon/blob/master/docs/program.md#program)》 第 1 节的顶层项组成，一行一项（《[词法和语法](https://github.com/tenon-pl/tenon/blob/master/docs/syntax.md#lines)》 第 2 节；`import` 读的文件是一个模块，名字是文件名去掉 `.tn`，《[名字和模块](https://github.com/tenon-pl/tenon/blob/master/docs/modules.md#import)》 第 3 节）；`mba.tn` 只写定义：

- 括号形式 `(def ...)`（`extern` 只在语言和宿主登记的源里），可以跨行；
- 定义行 `NAME = VALUE`，到行尾为止。它**定义** `NAME`：之后它就是《[变量与作用域](https://github.com/tenon-pl/tenon/blob/master/docs/variables.md#global-scope)》 第 1 节的全局变量，值是这一步的结果。是程序顶层的一步，在导入的位置按出现的顺序执行；后面（程序里、命令行写的）同名的定义在它的位置替换它（《[变量与作用域](https://github.com/tenon-pl/tenon/blob/master/docs/variables.md#top-level-definitions)》 第 7 节）。`mba.tn` 里的定义（`restarts = unlimited`、`time_limit = unlimited`、`rewrites = (new_counter unlimited)`……）也是这样的定义。
- 语句（《[程序](https://github.com/tenon-pl/tenon/blob/master/docs/program.md#program)》 第 1 节），`mba.tn` 里没有。
- `#` 到行尾是注释。

```
keep = 2
use_relate = 1
max_leaves = 6
semi_leaves = max_leaves
rewrites = (new_counter unlimited)
(def (later rebuilt:[term]->[term] seen:[term]->[term] g) g |> rebuilt |> seen |> (if (prove_minimal && (minimal minimal_lims)) (take_minimal minimal_lims) (egglog "later" iter_limit match_limit ban_length trace)) |> seen)
(def (pipeline g)
  g |> pre_of = empty
  |> ...)
```

变量名不能和函数、`def` 名、特征名同名；`mba.prepass_steps = P` 这样给函数赋值报错（`prepass_steps is a function: a source file defines it as (def (prepass_steps ...) ...)`）。

## 4. Python 模块 `eggy1`

crate `eggy1-py`（目录 `py/`）编出 Python 模块 `eggy1`：Tenon 的 Python 绑定装上 mba（《[Python 绑定](https://github.com/tenon-pl/tenon/blob/master/docs/python.md)》，`run`、`check`、`Program`、`Session`、`Error` 等都有，程序 `(import mba)` 用化简库），加上命令行的化简：

| 函数 | 给出 |
|---|---|
| `simplify(expr, num_type="i64", iter_limit=10, restarts=2, time_limit=None, program=None)` | 同 `eggy1 -n NUM_TYPE -i ITER_LIMIT -m RESTARTS --time-limit TIME_LIMIT --program FILE EXPR` 打印的化简结果（文本），`program` 是那个文件的文本；`time_limit` 是毫秒，`None` 是不限 |
| `simplify_cut(...)` | 参数同上，给出 `(结果, 是否因时限跳过了一步)` |

- 出错（表达式读不了、`num_type` 不认得、`program` 读入或检查的错误、化简时的失败）是 `eggy1.Error`。
- 每次调用同命令行：没有 `program` 时跑编译好的程序，有时读、查、跑一个程序（库的源每个进程只读一次；第 5 节）。
- 调用期间释放 GIL：几个 Python 线程可以同时化简，各在自己的线程上跑。
- 编译、测试：`maturin develop --release -m py/Cargo.toml`；`python -I scripts/py-tests.py` 跑它的测试（《[Python 绑定](https://github.com/tenon-pl/tenon/blob/master/docs/python.md#build)》 第 1 节）。
- 说明：`help(eggy1)`、`help(eggy1.simplify)` 等写出每个名字的说明，即 `py/src/lib.rs` 和 Tenon 的 `tenon-py` 的文档注释。
- 类型存根 `py/eggy1.pyi` 由 maturin 和 `py.typed` 一起放进 wheel。它由 `tenon-py` 的 `stubs.py` 生成（《[Python 绑定](https://github.com/tenon-pl/tenon/blob/master/docs/python.md#stubs)》 第 6 节）：`python -I scripts/py-tests.py --stubs` 重写它；不带 `--stubs` 时先核对它和编出的模块相同，不同就失败。改了 `py/src/lib.rs` 或 Tenon 的 rev 后重写，再看 diff。

<a id="compiled"></a>
## 5. 编译好的程序和闭包编译

`eggy1`（化简一个表达式时）、bench 的子进程、`eggy1::simplify`/`simplify_cut` 和 Python 的 `eggy1.simplify`/`simplify_cut` 没有 `--program` 时跑**编译好的程序**：构建时由 `build.rs` 把 `src/cli/command.tn` 编译成 Rust 的那一个（《[eggy1 的程序](mba/program.md#command-line)》 第 3 节），运行时不读入、不检查。命令行的值进它的 `Settings`，在对应的变量的定义处代替右边，和读入第 1 节写成的程序的结果相同（输出和 `--stats` 的计数都相同）：

| 选项 | 进 `Settings` 的 |
|---|---|
| 要化简的表达式 | `program.expression`（换行换成空格） |
| `-n`、`-m`、`-i`、`--trace` | `mba.num_type`、`mba.restarts`、`mba.iter_limit`、`mba.trace` |
| `--time-limit MS` | `mba.time_limit` 是开始运行前的 `clock` 加 `MS`（在 Rust 里算好，加到超过最大的数时是最大的数，即 `unlimited`；`inf` 是 `unlimited`） |

有 `--program` 时由**闭包编译**跑：命令行照第 1、2 节写出整个程序，在进程里读入、检查，由 Tenon 的执行器运行（`tenon-lang` 把降低后的 IR 做成闭包），错误也由检查报。`--show-builtins`、`tenon-mba` 和 Python 的 `run`、`Program`、`Session` 也总是读入程序。

环境变量 `EGGY_CLOSURE=1` 让 `eggy1`、bench 和 `simplify` 总走闭包编译，用来对比两条路。时限在两条路上相同：mba 的函数读同一个变量，过了时限跳过的步数同样记下（`time limit reached`、bench 的 `cut`）。
