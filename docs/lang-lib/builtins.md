# 化简库的内置函数

## 1. 交给 pass 的函数

Rust 代码不按名字调用语言里的管线：一个内置函数要运行的管线是它的**函数参数**（类型 `[term]->[term]`），调用处写出传哪个，例如 `(relate rewrite)`、`(prepass prepass_steps)`、`(simba simba_steps)`。参数名以 `sub` 开头的（`sub`、`sub_region`）是 pass 用来重建输入的**部分**（子项，或由子项重建出的形式）的函数；其余（`p`）作用在整个输入上。`mba.pipe` 定义了这几个不带参数的函数，`--passes` 的 `NAME=P` 项是重新定义它们的简写（《[命令行和 --passes](../cli.md)》）：

| 函数 | 简写 | 谁用 | 说明 |
|---|---|---|---|
| `pipeline` | `pipeline=P` | `simplify` | 整个化简：预处理、egglog 各轮、polish、从打印结果再跑一遍 |
| `prepass_steps` | `prepass=P` | `(prepass prepass_steps)`、`(opaque prepass_steps main)`、`(rebuilds prepass_steps main)` | 预处理：造出一个项的几种重建，按大小排好 |
| `polish_steps` | `polish=P` | `(polish polish_steps)` | 局部改写，只在变小时保留 |
| `rewrite` | `rewrite=P` | 预处理的步骤，和几乎每个 pass 的 `sub` 参数 | 一个项的重建：`(memo "rewrite" ...)`，带缓存（第 4.2 节） |
| `simba_steps` | `simba=P` | `(simba simba_steps)`、`poly_mba` 的线性余因子、`peel` 剩下的部分 | 线性区域的各种重建方法（第 4.3 节） |

调用它们和调用别的 `def` 一样是一次**运行**（《[函数定义](../lang/functions.md)》 第 4 节）；`prepass` 对每个元素是一次单独的运行（带 `trace`，输入是那个项），`polish` 也是。pass 在 Rust 里调用一个函数参数时，它也是一次单独的运行；参数是单项内置函数的调用时（`(rebuild rewrite)`、函数体只是 `(memo ...)` 的 `rewrite`），直接运行它，不像一个步骤那样计入统计。

## 2. 内置函数的签名

内置函数的签名用 `extern` 声明在它所属模块登记的源里（《[词法和语法](../lang/syntax.md)》 第 3.2 节）：语言的 `src/lang/core/{list,pipe,num,io,time}.pipe`，宿主的 `src/term.pipe`（项的函数）和 `src/mba.pipe`（化简库）；进程启动时全部读入，模块 `mba` 的函数要在程序 `(import "mba")` 后才看得见。函数体在 Rust 里实现；《[表达式](../lang/expressions.md)》 第 3 节，第 3、4 节的表是它们的说明，完整的签名以这些源为准（`--show-builtins` 按模块列出，写全名）：

```
(extern [@ATTR ...] (NAME PARAM:TYPE ... INPUT:TYPE) [RESULT])
```

- 类型：`num`（一个数）、`term`（列表的一个元素）、`term?`（一个项或 none：作返回类型（`list.index`、`main`），或可以为 none 的参数（`same` 的 `r`）；列表从不当作项，要一个列表的元素就写 `main`、`list.index`）、`[term]`（一个有序序列，元素是项，可以重复）、`text`（一段文本：字符串字面量、文本变量或参数、给出文本的 `def`，或 `show` 这样给出文本的函数的结果；统计名、来源名、标签都是文本，`(tag "rerun_printed" p)`）、`any`（只用来格式化的值，见 `print`；只能是最后一个参数 `x:any...`，不是多态）、元组 `(A, B, ...)`，以及函数类型 `A->B`（`A->B->C` 是 `A->(B->C)`）。`[term]->[term]` 是管线：原样传进去，在函数里运行；取它的函数类型写成 `([term]->[term])->[term]`。`[term]` 写在参数里（不是最后一个）时是一个列表变量，调用时写它的名字（`(label r:[term] g:[term]) [term]`）。`TYPE...` 是一个或多个；没有可以省略的参数。
- 作参数时，`num` 是调用时对输入求一次值的表达式（`best` 的个数），`text` 也在调用时求一次值；`term->num` 是对每个元素单独求值的条件（`filter`、`any`、`all`）；`[term]->num` 是对一个列表求值的条件（`if` 对输入，`retry` 对 `a` 的结果）。这两种函数类型的参数也写成表达式，就是以隐式输入为参数的函数（《[函数定义](../lang/functions.md)》 第 3 节的隐式输入），所以写法和 `num` 参数一样。内置函数的参数只用 `[term]->[term]`、`term->num`、`[term]->num` 这几种函数类型。
- 最后一个参数是**输入**（`term`、`[term]`，`parse` 的是 `text`），调用少写它时由这一步的输入填入；也可以显式写出（《[函数定义](../lang/functions.md)》 第 3 节）。返回类型写在最后；不写返回类型的声明（`(extern (print x:any...))`、`(extern (assert c:num msg:text))`）没有输入也没有返回值，作一步时原样传下输入。没有参数也没有输入的声明（`(extern (empty) [term])`、`(extern (clock) num)`）是一个值。
- 声明前紧挨着的一行注释是它的说明。
- 属性：`@timed`：过了截止时刻调用被跳过、原样返回输入（《[变量与作用域](../lang/variables.md)》 第 3 节），不带它的函数照常执行。单项 pass 和 alternative 的开关是 `mba.pipe` 定义的变量 `use_NAME`（《[化简库的变量](variables.md)》 第 1 节），不是声明的属性。
- **运算符**：《[表达式](../lang/expressions.md)》 第 2 节的 `+ - * / < <= > >= == != && || !` 也是内置函数，名字是这些符号的声明就是运算符：`(extern (+ a:num b:num) num)`、`(extern (! a:num) num)`。运算符没有输入，参数全部写出，不带属性，只在表达式里照《[表达式](../lang/expressions.md)》 第 2 节写成中缀（`!` 写在前面），不能按名字调用（`(+ 1 2)` 报错）。`&&`、`||` 声明成 `(extern (&& a:num b:[term]->num...) num)`：第一个操作数是数，后面的是以输入为参数的函数，由运算符决定调不调用——从左到右求值，结果一旦确定（`&&` 遇到 0、`||` 遇到非 0）就不再求后面的（短路）；其余运算符每个操作数都求值。
- `extern` 只能写在语言和宿主登记的源里，写在 `--passes`、导入的文件或管线里报错。赋值不是函数，没有声明。
- 实现按全名对上声明（`lang::builtins::IMPLS` 的 `list.index`、`pipe.if`……；化简库的实现 `builtin_passes::implementation` 按名字）；元组的 `tuple.index` 不是内置函数，是语言的形式（《[元组](../lang/tuples.md)》 第 2 节）。

调用方式由输入和返回类型按列表和元素的规则（《[求值](../lang/evaluation.md)》 第 3 节）得出，`--show-builtins` 按它分组：

| 输入 → 返回 | 调用方式 |
|---|---|
| `[term] → [term]` | 整个列表 |
| `term → term` | 对每个元素调用；结果不变时保留原元素（单项、polish pass、`polish`） |
| `term → term?` | 对每个元素调用；没有结果时去掉这个元素（alternative） |
| `term → [term]` | 对每个元素调用，结果列表接起来（`prepass`、`reprint`） |
| `term → num` | 对一个项求值（`size`、`mixed` 等形状和性质）；列表上解析时报错，none 时运行时报错 |
| `[term] → num` | 对整个列表求值，列表为空时也是（`any`、`all`、`minimal` 在空列表上得 0） |
| `[term] → term?` | 从整个列表里取一个元素，没有时为 none（`list.index`；`list` 里的 `def` `main`） |
| `text → [term]` | 从文本读出列表（`parse`） |
| `term → text` | 对一个项给出文本（`show`）；none 时运行时报错 |
| 没有返回值 | 没有输入，作一步时原样传下输入（`print`、`assert`） |
| `[term] → (A, B, ...)` | 对整个列表，给出元组（`used`） |
| 运算符 | 没有输入，在所在表达式的输入上对操作数求值 |
| 值 | 没有参数和输入（`empty`、`clock`） |

声明成 `term` 或 `term?` 的参数和显式输入只收 `(main g)`、`(list.index i g)`、单独的 `main` 这种项，写一个列表（列表变量、括号里的管线）报 `size takes t:term; r is a list — write (main r)`。`term?`（`main`、`index` 给出的）可以交给要 `term` 的输入，none 时数值函数和文本函数在运行时报 `size takes an element; its input is an empty list`。

解析照签名读参数：`num`、`term->num`、`[term]->num` 参数是一项，运算符表达式也是一项（`(filter size > 2)` 是 `(filter (size > 2))`），`[term]` 参数是一个名字，`text` 参数是字符串字面量、文本参数或给出文本的调用（`(show main)`），`[term]->[term]...` 是一个或多个步骤，其他 `[term]->[term]` 参数各是一项（含 `|` 的管线写在括号里，《[词法和语法](../lang/syntax.md)》 第 3 节）。位置、参数个数和种类的检查都照签名做（《[检查与警告](../lang/errors.md)》），报错时附上签名。

解析后，每个内置函数的调用（包括 `best`、`if` 这些带管线参数的函数、数值函数和运算符）都是“函数 + 参数”的一次应用，`def` 的调用也是同一种应用，应用的是那个 `def`；运行时按上表的调用方式交给它输入，再经 Rust 里的一张分派表（`lang::builtins::BUILTINS`，每个声明一项）调用它的实现，运算符的表项由求值直接算（不经函数指针，没有分配）。测试检查每个声明都有调用方式相符的实现，每个实现都有声明。

解析结果（`lang::ast::Pipe`）只有这几种节点：应用（内置函数或 `def`；返回数的函数写出的输入跟在参数后面，`(size (main r))`；不带参数写在 `print` 里、又求不了值时是函数值）、字面量（数、名字（`(r = id)` 这样按名字读的列表变量）、字符串）、变量的读（全局变量按下标，局部变量按名字并记下它存的是数、列表还是函数值，参数按位置）、管线字面量（序列；最后一步返回数时整个序列返回数，`(lowbits | size)`：前面的步骤作为一个作用域在当前运行里跑完，再在它们的结果上求最后一步）、一种绑定 `x = e`（全局变量、局部数变量、列表变量、函数变量都是它，种类在解析时由左边和右边的类型定，《[变量与作用域](../lang/variables.md)》 第 5、6 节）和单独写成值的函数（`Pipe::FnValue`，《[函数定义](../lang/functions.md)》 第 8 节）。

## 3. 带参数的列表函数

下表中 `p`、`a`、`b` 是管线，`C` 是条件（`if`、`retry` 的是 `[term]->num`，`filter` 的是 `term->num`），`N`、`K` 是次数（`num`），`R` 是列表变量。参数里有管线的是高阶函数；`a | b` 是序列，不是函数，列在这里是为了对照。

| 函数 | 含义 | 空列表、顺序 |
|---|---|---|
| `a \| b` | 依次执行，前一步的值交给后一步（《[求值](../lang/evaluation.md)》 第 2 节）；是作用域。`... \| t` 从列表变量 `t` 的列表开始，丢掉前一步的值 | — |
| `(union a b ...)` | 每个都在同一个输入上运行，输出按分支顺序连起来，不去重 | 某支给出空列表时只是不贡献 |
| `(best K a b ...)` | 同 `union`，再按大小排序（同样大小时保持原来的先后），保留最小的 `K` 个，至少 1 个。保留的第一个元素来自某个 alternative 时，记它一次 `won` | — |
| `(first a b ...)` | 依次运行，返回第一个非空、且与输入不同的结果；都没有就返回输入。"不同"只比较项 | — |
| `(if C a b)` | 对输入求 `C`，真时运行 `a`，否则运行 `b`（什么都不做就写 `id`） | — |
| `(retry C a b)` | 运行 `a`；`C` 对 `a` 的结果成立时，在原输入上运行 `b`，`b` 的第一个元素不比 `a` 的大时取 `b` | `b` 给出空列表时取 `a`；`a` 给出空列表、`b` 不空时取 `b` |
| `(filter C)` | 对每个元素单独求 `C`，只保留成立的 | — |
| `distinct` | 去掉重复的元素，每个留第一次出现的（相同的标准见《[列表、元素和管线](../lang/pipeline.md)》 第 1.1 节）。语言的其他函数都不去重；`mba.pipe` 在预处理和各轮里元素可能重复、又会逐个计数或交给 `egglog` 的地方写 `distinct`，`egglog` 自己也按文本去掉重复的根 | — |
| `(tag "NAME" p)` | 运行 `p`，记时间 `NAME/run`；第一个元素变了时记 `NAME/won` 和 `NAME/won/来源`，变小时把少掉的节点数记进 `NAME/gain`（`--trace` 时打印 `NAME: 原大小 -> 新大小`），来源改为 `NAME`；名字是文本参数 | — |
| `(origin "NAME" p)` | 运行 `p`，结果的来源都改为 `NAME`，记时间 `pre/NAME/made` | — |
| `(scope p)` | `p` 里对同一个项的各 pass 共用一个运行上下文（缓存）；是作用域。里面记下的 `used` 位也算在外面的 `scope` 上 | — |
| `(used p)` | 给出元组 `(p 给出的列表, 位)`：`p` 运行期间哪些 pass 给出了形式，`clustered` 是 1，`wide_blocks` 是 2，相加。位记在最里层 `scope` 的运行上下文上（不在 `scope` 里时是 0）：alternative `clustered`、`wide_blocks` 给出形式时、`cluster_regions` 采用分组重建时记下（`memo` 命中时照记，所以和缓存状态无关）；`p` 里没被选中的分支记的也算。`mba.pipe` 里 `(def (clustered_bit u:num) ...)`、`(def (wide_bit u:num) ...)` 用算术取出各位 | 空列表照常 |
| `(regions sub p)` | 对每个元素：如果它是一个线性区域，整体用 `p` 的第一个元素、其中的原子叶子用 `sub` 重建；否则对它的操作数用 `sub` | — |
| `(again sub p)` | 运行 `p`；第一个元素在"位运算的算术叶子"处有变化时，对它再做一次 `sub`，变小才保留 | — |
| `(label R)` | 只做统计：每个元素记 `stats::label`，与列表变量 `R` 的第一个元素来源不同时记 `pre/来源/differs`、`pre/来源/gain`；`--trace` 时打印它们 | — |
| `(assert C "MSG")` | 没有返回值（`(assert c:num msg:text)`）：对这一步的输入求一次 `C`，不是 0 时输入原样传下；是 0 时这次运行以错误 `MSG` 结束（运行时错误，和其他错误一样返回，不 panic）。不带 `@timed`，过了截止时刻照样检查 | — |
| `(print X ...)` | 没有返回值（`(print x:any...)`）：把各个值用空格隔开、换行结尾写到 stderr，输入原样传下。每个值：表达式照 `num` 参数在这一步的输入上求值，写成数（`inf` 写 `inf`）；文本（字符串、`(show main)`）原样；列表变量和步骤（`(drop_identities t)`、括号里的管线）按它的值写：列表写成 `[a, b, ...]`，元素是中缀（常数照最后输出的写法，按这次运行的数值类型），一个元素（`main`、`(main r)`、`(list.index i r)` 给出的，或存着它的列表变量）只写那个元素，none 写 `none`；单独写的函数名照《[求值](../lang/evaluation.md)》 第 4 节的规则：只少输入、这一步又有输入时求值，写成数或列表（`(print rewrite)`）；否则（程序顶层开头没有输入、还少别的参数）是函数值，写它的签名（`(lowbits t:term) term`、`(size t:term) num`，内置函数和 `def` 一样；函数变量写 `f:term->num`）；别的名字照表达式读，不是变量、函数的名字是未知的名字（`unknown name zzz in an expression`）。不带 `@timed`，过了截止时刻照样打印 | — |
| `(egglog "LABEL")` | 一轮 egglog：列表里所有元素并入一个 e-graph，饱和，提取出一个项。统计计在 `egglog/LABEL` 下 | — |

`tag`、`label`、`origin` 记的统计和改的来源都不影响结果（来源只用于统计和 `--trace`，《[列表、元素和管线](../lang/pipeline.md)》 第 1.2 节）。统计键里的名字就是语言里的名字（`polish_factor/run`、`final/polish_factor`、`pass/semi_shapes`），只有复合的键用 `/` 分隔各部分（`pre/NAME/made`、`NAME/won/ORIGIN`）。

**`cand`** 不是内置函数，是 `mba.pipe` 里的 `@inline @timed` 函数：

```
(def @inline @timed (cand enabled:num n p) (if enabled (origin n (bit_split_budget = cand_bit_splits | p)) empty))
```

`(cand pre_unified "unified" p)` 是预处理的一种重建：开关 `pre_unified` 为 0 时给出空列表，否则在 `bit_split_budget = cand_bit_splits` 下运行 `p`（括号里的序列是作用域，预算到此为止），来源都改为 `unified`，记 `pre/unified/made`。开关作为数值参数显式写出，因为语言里不能由文本 `n` 拼出变量名 `pre_n`；没有开关的写 `(cand 1 "first" p)`。

**循环**也不是内置函数，是递归的 `def`（没有循环的语法）：`repeat`、`repeat_then` 在语言的模块 `pipe` 里（`src/lang/core/pipe.pipe`，只用 `if`、`same`、`main`，每个程序都能用），按大小比较的 `smaller`、`repeat_smaller` 在 `mba` 里。`repeat` 的意思同 Stratego、Ltac 的 `repeat`：重复到第一个元素不再变化，`(repeat 0 p)` 和 `(repeat n id)` 都是 `id`。

```
(def (repeat_then n:num p:[term]->[term] rest:[term]->[term])
  (if (n > 0)
    (old = id | p | (if ((any 1) && (same (main old) main)) id (if (n > 1) (repeat_then (n - 1) p rest) rest)))
    rest))
(def (repeat n:num p:[term]->[term]) (repeat_then n p id))
(def (smaller n:text p:[term]->[term]) (tag n (old = id | p | (if ((any 1) && (size main) < (size (main old))) id old))))
(def (repeat_smaller n:num p:[term]->[term]) (if (n > 0) (old = id | p | (if ((any 1) && (size main) < (size (main old))) (repeat_smaller (n - 1) p) id)) id))
```

- `(repeat_then N p rest)` 重复 `p` 至多 `N` 次，第一个元素不再变化时停；第 `N` 次还在变时接着运行 `rest`（`N` 为 0 时直接运行 `rest`）。"不再变化"用 `same` 比较（结果为空时不算不变）。默认 `pipeline` 用它把各轮接起来：`(repeat_then 1 (first_round ...) (repeat_then (restarts - 1) (later ...) (repeat extra ...)))`，后面的轮只在前面的轮次数用完、结果还在变时运行。
- `(repeat N p)` 是没有后续的 `repeat_then`。
- `(smaller "NAME" p)` 运行 `p`，第一个元素严格变小才采用，否则返回输入；外面的 `tag` 记时间 `NAME/run`，采用时记 `NAME/won`、`NAME/gain`，来源改为 `NAME`。
- `(repeat_smaller N p)` 重复 `p`，一轮让第一个元素变小就再来一轮，至多 `N` 轮；`N` 为 0 时不运行 `p`。

次数在调用时求一次值；嵌套的调用数在运行时的深度上限之内（《[函数定义](../lang/functions.md)》 第 6 节）。过了截止时刻，循环体里带 `@timed` 的调用被跳过，第一个元素不再变化，循环自己停下。

**留下见过的最小的项**：默认 `pipeline` 把至今见过的最小的项存在列表变量 `low` 里。开头 `low = empty`；每次预处理、每次提取之后（还有 polish 之后、各轮之后），一步

```
low = (newest = id | low | (best 1 id newest))
```

把这一步的列表和 `low` 合起来取最小的一个（同样大小时 `low` 里的在前，所以留下的是最先见到的那个），输入原样传下。这一步作为参数 `seen` 传给 `@inline` 函数 `(first_round seen)`、`(later seen)`（它们在各自的预处理和提取后面写 `| seen`），它在调用处的运行里读写 `low`。最后

```
(def (smallest_first low:[term] g:[term]) g | (union (low | (filter ((any 1 g) && size < (size (main g))))) id))
```

在 `low` 的项比结果的第一个元素严格更小时把它放到最前面，否则原样返回。`best` 带 `@timed`、`union`、`filter` 和 `smallest_first` 不带，所以过了截止时刻 `low` 不再更新，`smallest_first` 照常把截止前记下的项放到前面。

## 4. 列表函数（pass）

这些函数习惯上叫 pass。按调用方式分四种：整个列表、单项、alternative、polish（第 2 节，由签名决定）。参数是它要运行的函数（第 1 节）：`sub` 用来重建输入的部分，默认传 `rewrite`（`over_*`、`split_bits`、`shift_cases` 传 `(rebuild rewrite)`）；不带参数的写成名字。

### 4.1 整个列表

调用方式见各自的签名：`prepass`、`reprint`、`polish` 对每个元素调用（`prepass`、`reprint` 的结果列表接起来；只对第一个元素做时写 `main | (prepass p)`），其余对整个列表。列表为空时都原样返回。

| pass | 含义 |
|---|---|
| `id` | 原样返回 |
| `empty` | 空列表：一个值，不要输入（写在 `\|` 后面时丢掉前一步的值） |
| `(prepass p)` | 对每个元素运行预处理 `p`（每次是一次单独的运行），给出它的结果：第一个是主重建，其后是要一起并入 e-graph 的，来源是 `pre/来源`；同一个线程上最近一次的结果留着（`opaque`、`rebuilds` 和随后的这一步常对同一个项问） |
| `(polish p)` | 对每个元素单独运行 `p`（每次是一次单独的运行），结果的第一个元素变小时替换 |
| `take_minimal` | 第一个被证明最小的元素（`minimal`）；没有就原样返回 |
| `reprint` | 每个元素打印成中缀再读回 |
| `within` | 当前的 `rewrites` 用完时给出空列表，否则原样返回 |
| `(pre_done t0)` | 预处理的结尾：统计保留的元素，来源改为 `pre/来源`；`--trace` 时打印列表变量 `t0`（预处理的输入）的大小和保留的元素。第一个元素与输入是同一个项时换回 `t0` 里输入原来的写法，这一步写在 `mba.pipe` 里：`(if (same (main t0) main) (union (t0 \| main) id) id)` |

### 4.2 单项

对每个元素单独运行，用结果替换它；没有结果或结果不变时保留原元素（alternative 除外）。

| pass | 含义 |
|---|---|
| `lowbits` | 已知位推理：只碰已知位的位运算改成加法、低位截断、按求值确定的低位 |
| `unshift` | 把 `c·(a >> s)` 等写成掩码形式，使区域成为半线性的 |
| `tfunc_whole` | 整个项换成更小的 T-函数形式（≤ `tfunc_max_vars` 个变量）；不适用时没有结果 |
| `tfunc` | 对子项做同样的替换 |
| `(memo n p)` | 在 `p` 上运行这个项，结果按项、`p`（哪个定义或哪处写的函数，第 1 节）和读到的变量缓存在 `scope` 里，每算一个新结果用掉一次 `rewrites`；统计计在 `pass/n` 下，`n` 是文本（`rewrite` 的函数体是 `(memo "rewrite" ...)`） |
| `(rewrite_top p)` | 运行 `p`，统计计在 `rewrite_top` 下 |
| `(cluster_regions sub)`、`(cluster_top sub)` | 对结果的每个区域做 `clustered` 式的分组重建；`cluster_top` 只是统计名不同 |
| `(relate sub)` | 把位运算的算术叶子换成占位变量，加上它们之间的零关系再用 `sub` 重建（相等的证明也用 `sub`：差重建成 0）；结果按项和 `sub` 缓存 |
| `unify_operands` | 统一位运算操作数的写法，让更多叶子能共享 |
| `(recombine sub)` | 把 `c·P1·Q1 + c·P2·Q2` 合回一个乘积（还原 `a·b` 的拆分），证明和因子的重建用 `sub` |
| `(cut_products sub)` | 按另一个因子的尾零截断乘积因子里的常数，截断后的因子用 `sub` 重建比较 |
| `shifted_xor` | `2^k·(a ^ K) + c` 写成 `(2^k·a) ^ (2^k·K + c)` |
| `simplify_rebuilt` | 只用于重建结果的 `lowbits` 部分（截断乘数等） |
| `(finish sub)` | 重建结果的收尾：`recombine`、`cut_products`（都用 `sub`）、`shifted_xor`，再 `lowbits` |
| `(halve sub)` | `2^k·a + c` 形式的操作数拆半：`2^k·(a op b) + (c op d)`，操作数用 `sub` 重建 |
| `(over_const_bitwise sub)`、`(over_shared_bitwise sub)` | 把与常数的位运算、或共享的位运算子项抽象成变量，用 `sub` 重建，再代回 |
| `(over_products sub)` | 把乘积抽象成变量，用 `sub` 重建，再代回 |
| `(split_bits sub)` | 按单个变量位分情况用 `sub` 重建，还原 Hikari/OLLVM 式的选择 |
| `drop_identities` | 去掉加 0、乘 1 |
| `(rebuild sub)` | 不带 `relate` 的一次重建：`lowbits`、`unshift`、`sub`、用 `sub` 的 `cluster_regions`、`tfunc` |

### 4.3 Alternative

也是单项函数，但对项整体运行。找不到形式时**给出 none**（这个元素被去掉，而不是保留原元素）；给出的项来源是自己的名字，所以 `best` 能记哪一个胜出。

| pass | 含义 |
|---|---|
| `(simba p)` | 在线性区域上运行 `p`（默认 `simba_steps`） |
| `small_blocks` | 按合取基里的块（≤ 3 个叶子）逐块重建 |
| `wide_blocks` | 宽区域的分块重建；给出形式时记 `used` 的位 2 |
| `(poly_mba sub sub_region)` | 多项式 MBA 的展开（叶子和带常数位运算的因子用 `sub` 重建）、约化和因式分解，线性余因子用 `sub_region` 重建（按项和 `sub_region` 缓存；默认传 `cofactor_steps`，即不带 `one_wide_term` 的 `simba_steps`） |
| `(drop_unused sub)` | 把值不依赖的叶子置 0 后用 `sub` 重建 |
| `(clustered sub)` | 按用到的叶子把项分组，各组用 `sub` 分别重建；给出形式时记 `used` 的位 1 |
| `(peel sub_region)`、`(peel_clustered sub_region)` | 剥掉一个项，其余部分用 `sub_region` 重建 |
| `(semi_linear sub)` | 带常数掩码区域的逐位重建，`bit_split` 的两边用 `sub` 重建 |
| `rebuild_values` | 按区域在 {0,1}^n 上的取值重建 |
| `common_multiple` | 提出系数相近的公倍数 `c·(v_1 + ... + v_k)` |
| `related_leaves` | 加上叶子间零关系的小倍数后重建 |
| `one_wide_term` | 整个区域写成一个位运算项 |

### 4.4 Polish

写作 `polish_NAME`，单项函数，用在 `polish_steps` 函数里：`push_not`、`join_constants`、`join_linear`、`over_const_bitwise`、`over_shared_bitwise`、`over_products`、`recombine`、`shift_cases`、`decompose`、`factor`。`join_constants`、`join_linear`、`recombine` 带 `sub`（默认 `rewrite`），`over_*`、`shift_cases` 带 `sub`（默认 `(rebuild rewrite)`，`shift_cases` 也用它证明各情况相等）。`--passes` 的 `polish=a,b,...` 是这些名字的简写（《[命令行和 --passes](../cli.md)》）。

## 5. 重建子项的函数

pass 重建子项（或由子项得到的形式）时运行它的 `sub` 参数（第 1 节），`mba.pipe` 里写出传哪个：

| 传 `rewrite` | 传 `(rebuild rewrite)` |
|---|---|
| `clustered`、`cluster_regions` 的每一列表；`relate`；`semi_linear` 里 `bit_split` 的两边；`halve` 的操作数；`drop_unused`；`recombine`、`finish`、`cut_products`；`poly_mba` 的叶子；`regions`、`again`；`polish_join_constants`、`polish_join_linear`、`polish_recombine` | `over_products`、`split_bits`、`over_const_bitwise`、`over_shared_bitwise`（预处理和 polish 的）、`polish_shift_cases` |

换掉某处的函数就在那个调用里写别的：`(def (by_parts) rewrite | tfunc) simba=... (clustered by_parts) ...`。

## 6. 例子

```
# 只在没有乘积时关掉 poly_mba（按输入形状选 pass）
use_poly_mba = use_poly_mba && (mul main) > 0

# 从同一个起点做两种重建，取小的
t = id | (best 1 rewrite (t | use_clustered = 0 | rewrite))

# 另一种重建，只在它确实不同且更小时加进列表里
t = id | (union id (cand pre_halve_input "halve_input" (t | (halve rewrite) | (filter (!(same (main t)) && size < (size (main t)))) | (rebuild rewrite))))

# 先存默认值，条件满足时覆盖
b = id | (if (mixed main) (rewrite | b = id) id) | (b | id)

# 列表变量存另一条管线的结果，输入原样传下去
t = (lowbits | unshift) | rewrite | (filter (size < (size (main t))))

# 给一段步骤限时，到期后跳过它们，接着运行后面的
lowbits | time_limit = clock + 500 | (relate rewrite) | tfunc | time_limit = inf | (finish rewrite)

# 只在这一段里改限值，值按输入算
(split_runs = (vars main) * 2 | (split_bits (rebuild rewrite))) | rewrite

# 局部改写：每步只在变小时采用，一轮变小了就再来一轮，至多 8 轮
(scope (rewrites = polish_rewrites
  | (repeat_smaller 8
      ((smaller "polish_push_not" polish_push_not)
      | (smaller "polish_factor" polish_factor)))))
```

命令行上：

```bash
eggy1 --show-passes                                         # 命令行写的程序（注释行）和当前的全部设置
eggy1 --passes "extra=0 off=relate" -n u32 "expr"
eggy1 --passes "prepass=lowbits | (if (mixed main) rewrite id)" -n u32 "expr"
eggy1 --passes "prepass=lowbits | use_relate=0 | rewrite time_limit=2000" -n u32 "expr"   # 前一项里的赋值，后一项是时限
eggy1 --passes "file=my.pipe" -n u32 "expr"
cargo run --release --example bench -- --passes "pre-=halve_input" bench-data/a.txt
python -I scripts/bench-shards.py ... "--passes=off=relate;extra=0"   # 写成一个参数
```
