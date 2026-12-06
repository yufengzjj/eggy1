# 命令行和 --passes

`--passes` 的值是若干**项**。命令行把每一项写成程序源文本里的一项（下表），排在 `(import "mba")`、`-n`、`-m`、`-i` 的定义之后、化简的语句之前（《[eggy1 的程序](mba/program.md#command-line)》 第 3 节）；`NAME=VALUE`、`pipeline=P`、`off=a,b` 这样的项只是命令行的简写。只给变量一个数或文本的项不必读入程序：命令行把它们交给编译好的程序，结果相同（第 5 节）。

程序文件不经 `eggy1` 运行，用 `tenon`（`tenon-lang` 的 `tenon` 只有 std；eggy1 的 feature `tenon` 编出装了 mba 的 `tenon-mba`，用法相同：`cargo run --features tenon --bin tenon-mba -- FILE`）：`tenon FILE.tn` 执行一个程序文件（文件里的 `import` 按它所在的目录找），`tenon -e SOURCE` 执行一段源代码字符串，`tenon -` 从标准输入读入程序（这两种的 `import` 按当前目录找）：警告和错误写到 stderr（`warning: ...`、`error: ...`，出错时退出码 1），程序的值写到 stdout：数、文本照写，`inf` 写成 `inf`，列表写成 `[a, b, ...]`，元素（单独的也一样，如以 `main` 结束的程序）按它自己的类型写成中缀，none 写成 `none`，元组写成 `(v1, v2)`，函数值写成 `function`；最后一条语句没有值时什么都不写。`print` 写到 stderr。

`eggy1 --show-builtins` 按模块写出内置函数：每个模块一节，节里按源里的顺序写每个声明的说明和用全名写的 `extern` 声明（核心的带类型变量和 `where`），再写这个模块的 `type`、`trait`、`impl` 项（`opt` 一节是 `(type @postfix @default else (opt a) <none | some: a>)`，节末是 `@inline (opt.else d x)`；`num`、`io` 两节各加一行注释说明元组的规则，《[trait 和实现](../tenon-lang/docs/traits.md#builtin-traits)》 第 7 节），节末是这个模块的 `def` 的签名。

## 1. 分项

- `;` 总是分项。
- 括号外的空白：后面一段以 `KEY=`、`KEY+=`、`KEY-=` 或 `(def` 开头，或是一个名字、再后面一段是单独的 `=`（`NAME = VALUE`），且前一段不以 `|` 结尾时，开始新的一项，否则接在上一项后面。所以 `prepass=a | split_runs=4 | b` 是一项，`prepass=a split_runs=4` 是两项。
- `#` 到行尾是注释。

命令行写出的程序一项一行（《[词法和语法](../tenon-lang/docs/syntax.md#lines)》 第 2 节），项里的换行写成空格。

## 2. 项

| 项 | 含义 |
|---|---|
| `NAME=VALUE` | 程序的一项定义 `M.NAME = VALUE`，`M` 是 `mba` 或语言里有这个变量的那个模块（`max_leaves=7` 是 `mba.max_leaves = 7`；`NAME` 也可以写全名，`mba.max_leaves=7`；都没有时是程序自己的变量 `NAME = VALUE`，名字是函数时报错）：在原来定义的位置替换它（《[变量与作用域](../tenon-lang/docs/variables.md#top-level-definitions)》 第 7 节），所以 `mba.tn` 里读它的定义（`semi_leaves = max_leaves`）读到这个值。值同管线里的写法，可以是表达式，在那个位置求值，所以不能读它自己定义的名字或在那个位置之后才定义的名字（`iter_limit=iter_limit*2` 报 `iter_limit = iter_limit * 2 reads iter_limit, the name it defines`）。写错名字是一个新的变量，警告 `kep is defined and never read; did you mean keep?`。项里的空格只在后一段不像新的一项（不以 `KEY=` 开头）时才接在这一项里：`keep=keep + 1` 是一项（`Display` 就这样写），`keep=keep +1` 也是；要稳妥就不写空格 |
| `time_limit=MS` | 写成 `mba.time_limit = clock + (MS)`：从这一项执行时起 `MS` 毫秒（《[化简库的变量](mba/variables.md)》 第 3 节）；`time_limit=inf` 是 `clock + (inf)`，即不限。`--show-passes` 写回成 `time_limit=MS` |
| `NAME = VALUE` | `=` 两边有空格：源文件的写法（第 3 节），原样成为程序的一项：不带模块时定义程序（模块 `program`）自己的变量，替换 `mba` 的变量要写 `mba.NAME = VALUE`。`--show-passes` 用它写出 `file=PATH` 定义的变量（用全名，`a.times = ...`） |
| `off=a,b`、`off+=a`、`off-=a` | 对 pass 开关 `use_NAME`（《[化简库的变量](mba/variables.md)》 第 1 节）的赋值，名字写 pass 名：`off+=a` 是 `mba.use_a = 0`，`off-=a` 是 `mba.use_a = 1`，`off=a,b` 按 `mba.tn` 定义的顺序给模块 `mba` 里每个名字以 `use_` 开头的变量赋值，`use_a`、`use_b` 是 0，其余是 1。`--show-passes` 把这样一串赋值写回成 `off=`、`off+=`、`off-=` |
| `pipeline=P`、`prepass=P`、`polish=P`、`rewrite=P`、`simba=P` | 重新定义 `mba.tn` 的这个函数：`(def (mba.pipeline g) g \| P)`、`(def (mba.prepass_steps g) g \| P)`、`(def (mba.polish_steps g) g \| P)`、`(def (mba.rewrite g) g \| P)`、`(def (mba.simba_steps g) g \| P)` 的简写（《[化简库的内置函数](mba/builtins.md)》 第 1 节；`P` 或前面的项写到 `g` 这个名字时，参数改叫 `g1`、`g2`……）；`rewrite=P` 不带缓存，要缓存写 `rewrite=(memo "rewrite" memo_key P)` |
| `polish=a,b,...` | 全是 polish pass 名时：依次尝试这些 `polish_NAME`，变小才保留，有一个变小就重来，至多保留 `polish_wins` 次（`repeat_smaller`） |
| `(def [@inline] (NAME PARAM ...) P)` | 定义函数（《[函数定义](../tenon-lang/docs/functions.md)》）：不带模块的 `NAME` 是程序自己的函数，`(def (mba.NAME g) g \| P)` 重新定义 `mba` 的。`mba.tn` 定义的函数（`first_round`、`later`、`gates`、`rebuild_main`、`rebuild`、`finish`……）也能用 |
| `file=PATH` | `(import "PATH")`（《[名字和模块](../tenon-lang/docs/modules.md#import)》 第 3 节） |
| `pre=a,b`、`pre+=a`、`pre-=a` | 预处理造哪些重建，对开关 `pre_NAME`（《[化简库的变量](mba/variables.md)》 第 1 节）的定义（写成 `mba.pre_NAME = ...`）：`pre=a,b` 把 `pre_a`、`pre_b` 设成 1、其余 `pre_*` 设成 0，`pre+=a` 是 `pre_a = 1`，`pre-=a` 是 `pre_a = 0`；名字是 `unified no_wide split_bits halve_first over_products over_const_bitwise over_shared_bitwise halve_input unclustered` |
| `schedule=...`、`schedule+=`、`schedule-=` | 每轮 egglog 的步骤，逗号分隔的 `run:RS`（back-off 调度）、`once:RS`、`sat:RS`（饱和），`RS` 是 `default-ruleset canonicalization constant-folding analysis identity-zero-element simplify` 之一 |

各项按出现顺序成为程序的项；`schedule` 项没有语言的写法，由命令行直接改程序的调度。`--show-passes` 怎样写出 `def` 见《[函数定义](../tenon-lang/docs/functions.md#def)》 第 1 节。顶层的定义在表达式之前执行，那时还没有上一步的输出，所以 `split_runs=(vars main)*3` 报 `main gives [a]->a? here, where vars takes t:term (the program starts with no previous output)`（要按要化简的项算就写进管线里）；在列表上单独的 `vars` 给出 `[num]`，赋给全局变量时报错，要写出元素 `(on_main 0 vars)`（《[求值](../tenon-lang/docs/evaluation.md#junctions)》 第 3、6 节）。

命令行的 `-n T`、`-m N`、`-i N`、`--trace` 也是程序里的定义（`mba.num_type = "T"`、`mba.restarts = N`、`mba.iter_limit = N`、`mba.trace = 1`），同样替换 `mba.tn` 里的定义。

## 3. 源文件

`src/mba.tn` 和 `import` 读的文件都是源文件，由《[程序](../tenon-lang/docs/program.md#program)》 第 1 节的顶层项组成，一行一项（《[词法和语法](../tenon-lang/docs/syntax.md#lines)》 第 2 节；一个文件是一个模块，名字是文件名去掉 `.tn`，《[名字和模块](../tenon-lang/docs/modules.md#import)》 第 3 节）；`mba.tn` 只写定义：

- 括号形式 `(def ...)`（`extern` 只在语言和宿主登记的源里），可以跨行；
- 定义行 `NAME = VALUE`，到行尾为止。它**定义** `NAME`：之后它就是《[变量与作用域](../tenon-lang/docs/variables.md#global-scope)》 第 1 节的全局变量，值是这一步的结果。是程序顶层的一步，在导入的位置按出现的顺序执行；后面（程序里、命令行写的）同名的定义在它的位置替换它（《[变量与作用域](../tenon-lang/docs/variables.md#top-level-definitions)》 第 7 节）。`mba.tn` 里的定义（`restarts = inf`、`time_limit = inf`、`rewrites = (new_counter inf)`……）也是这样的定义。
- 语句（《[程序](../tenon-lang/docs/program.md#program)》 第 1 节），`mba.tn` 里没有。
- `#` 到行尾是注释。

```
keep = 2
use_relate = 1
max_leaves = 6
semi_leaves = max_leaves
rewrites = (new_counter inf)
(def (later rebuilt:[term]->[term] seen:[term]->[term] g) g | rebuilt | seen | (if (prove_minimal && (minimal minimal_lims)) (take_minimal minimal_lims) (egglog "later" iter_limit match_limit ban_length trace)) | seen)
(def (pipeline g)
  g | pre_of = empty
  | ...)
```

变量名不能和函数、`def` 名、特征名同名；`prepass_steps = P` 这样给函数赋值报错（`mba.prepass_steps = P` 报 `prepass_steps is a function: a source file defines it as (def (prepass_steps ...) ...)`）。`--passes` 的简写对应的完整形式：

| 简写 | 完整形式 |
|---|---|
| `NAME=VALUE` | 定义 `mba.NAME = VALUE`（有这个变量的模块） |
| `time_limit=MS` | `mba.time_limit = clock + (MS)` |
| `file=PATH` | `(import "PATH")` |
| `pipeline=P`、`prepass=P`…… | `(def (mba.pipeline g) g \| P)`、`(def (mba.prepass_steps g) g \| P)` 等（《[化简库的内置函数](mba/builtins.md)》 第 1 节） |
| `polish=a,b` | `(def (mba.polish_steps g) g \| ...)`，函数体同 `mba.tn` 的写法 |
| `off=a,b` | 按定义的顺序给每个 `use_NAME` 定义：`mba.use_a = 0`、`mba.use_b = 0`，其余 `= 1` |
| `off+=a`、`off-=a` | `mba.use_a = 0`、`mba.use_a = 1` |
| `pre=a,b` | 按定义的顺序给每个 `pre_NAME` 定义：`mba.pre_a = 1`、`mba.pre_b = 1`，其余 `= 0` |
| `pre+=a`、`pre-=a` | `mba.pre_a = 1`、`mba.pre_a = 0` |

`schedule=` 没有对应的语言形式，只能写在 `--passes` 里。`--passes` 也可以直接写 `(def ...)` 和带空格的 `NAME = VALUE`。

## 4. Python 模块 `eggy1`

crate `eggy1-py`（目录 `py/`）编出 Python 模块 `eggy1`：Tenon 的 Python 绑定装上 mba（《[Python 绑定](../tenon-lang/docs/python.md)》，`run`、`check`、`Program`、`Session`、`Error` 等都有，程序 `(import "mba")` 用化简库），加上命令行的化简：

| 函数 | 给出 |
|---|---|
| `simplify(expr, num_type="i64", iter_limit=10, restarts=2, time_limit=None, passes="")` | 同 `eggy1 -n NUM_TYPE -i ITER_LIMIT -m RESTARTS --passes "time_limit=MS PASSES" EXPR` 打印的化简结果（文本）；`time_limit` 是毫秒，`None` 是不限 |
| `simplify_cut(...)` | 参数同上，给出 `(结果, 是否因时限跳过了一步)` |

- 出错（表达式读不了、`num_type` 不认得、`passes` 的项错）是 `eggy1.Error`。
- 每次调用同命令行：`passes` 的项只给变量数或文本时跑编译好的程序，否则读、查、跑一个程序（库的源每个进程只读一次；第 5 节）。
- 调用期间释放 GIL：几个 Python 线程可以同时化简，各在自己的线程上跑。
- 编译、测试：`maturin develop --release -m py/Cargo.toml`；`python -I scripts/py-tests.py` 跑两个模块的测试（《[Python 绑定](../tenon-lang/docs/python.md#build)》 第 1 节）。

<a id="compiled"></a>
## 5. 编译好的程序和闭包编译

`eggy1`（化简一个表达式时）、bench 的子进程、`eggy1::simplify`/`simplify_cut` 和 Python 的 `eggy1.simplify`/`simplify_cut` 默认跑**编译好的程序**：构建时由 `build.rs` 把 `src/command.tn` 编译成 Rust 的那一个（《[eggy1 的程序](mba/program.md#command-line)》 第 3 节），运行时不读入、不检查。命令行的值进它的 `Settings`，在对应的变量的定义处代替右边，和读入第 2 节写成的程序的结果相同（输出和 `--stats` 的计数都相同）。只有下面这些项能这样给：

| 项 | 进 `Settings` 的 |
|---|---|
| 要化简的表达式 | `program.expression`（换行换成空格） |
| `-n`、`-m`、`-i`、`--trace` | `mba.num_type`、`mba.restarts`、`mba.iter_limit`、`mba.trace` |
| `NAME=VALUE` | `NAME` 是全名，或库的变量里唯一叫这个短名的那个（`max_leaves` 是 `mba.max_leaves`）；`VALUE` 是十进制的数、`inf` 或加引号、不含 `\` 和 `"` 的文本，类型要和变量的相同 |
| `time_limit=MS` | `mba.time_limit` 是读到这一项时的 `clock` 加 `MS`（在 Rust 里算好）；`MS` 是十进制的数或 `inf` |
| `M.NAME = VALUE`（带空格，全名） | 库的变量 `M.NAME`，`VALUE` 同上（`mba.time_limit = 5000` 是 5000，不加 `clock`） |
| `off=`、`off+=`、`off-=`、`pre=`、`pre+=`、`pre-=` | 各个 `mba.use_NAME`、`mba.pre_NAME`，同第 2 节；写的名字都要有对应的变量 |

别的项都由**闭包编译**跑：命令行照第 2 节写出整个程序，在进程里读入、检查，由 Tenon 的执行器运行（`tenon-lang` 把降低后的 IR 做成闭包），错误也由检查报：`(def ...)` 和别的以 `(` 开头的项、`pipeline=`、`prepass=`、`polish=`（两种写法）、`rewrite=`、`simba=`、`file=`、`schedule` 的各种写法、值是表达式（读别的变量、十六进制的数……）的、不带空格的项给程序自己的变量（名字认不出）、带空格的项不写全名或写 `program.NAME` 的、类型不合的值。`--show-passes`、`--show-builtins`、`tenon-mba` 和 Python 的 `run`、`Program`、`Session` 也总是读入程序。

环境变量 `EGGY_CLOSURE=1` 让 `eggy1`、bench 和 `simplify` 不管写了什么项都走闭包编译，用来对比两条路。时限（`time_limit`）在两条路上相同：mba 的函数读同一个变量，过了时限跳过的步数同样记下（`time limit reached`、bench 的 `cut`）。
