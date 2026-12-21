# 化简库的内置函数

## 1. 交给 pass 的函数

Rust 代码不按名字调用语言里的管线：一个内置函数要运行的管线是它的**函数参数**（类型 `[term]->[term]`），调用处写出传哪个，例如 `(relate relate_lims memo_key rewrite)`、`(prepass prepass_steps)`、`(simba simba_steps)`。参数名以 `sub` 开头的（`sub`、`sub_region`）是 pass 用来重建它收到的项的**部分**（子项，或由子项重建出的形式）的函数；其余（`p`）作用在它收到的整个值上。`mba.tn` 定义了这几个不带参数的函数，程序写 `(def (mba.NAME g) g |> P)` 重新定义它们（《[命令行](../cli.md#program)》 第 2 节）：

| 函数 | 简写 | 谁用 | 说明 |
|---|---|---|---|
| `pipeline` | `pipeline=P` | `simplify` | 整个化简：预处理、egglog 各轮、polish、从打印结果再跑一遍 |
| `prepass_steps` | `prepass=P` | `(prepass prepass_steps)` | 预处理：造出一个项的几种重建，按大小排好 |
| `polish_steps` | `polish=P` | `(polish polish_steps)` | 局部改写，只在变小时保留 |
| `rewrite` | `rewrite=P` | 预处理的步骤，和几乎每个 pass 的 `sub` 参数 | 一个项的重建：`(memo "rewrite" memo_key ...)`，带缓存（第 4.2 节） |
| `simba_steps` | `simba=P` | `(simba simba_steps)`、`poly_mba` 的线性余因子、`peel` 剩下的部分 | 线性区域的各种重建方法（第 4.3 节） |

调用它们和调用别的 `def` 一样是一次**运行**（《[函数定义](https://github.com/tenon-pl/tenon/blob/master/docs/functions.md#inline)》 第 4 节）；`prepass` 对一个项是一次单独的运行，`polish` 对每个元素也是。pass 在 Rust 里调用一个函数参数时，它也是一次单独的运行，里面的步骤照常计入统计（`(rebuild rewrite)` 的 `lowbits`、`unshift`……）；参数是单项内置函数的调用时（函数体只是 `(memo ...)` 的 `rewrite`），直接运行它，不像一个步骤那样计入统计。

语言的规则在化简库里的几处用法（《[函数定义](https://github.com/tenon-pl/tenon/blob/master/docs/functions.md)》）：

- **先调用后定义、晚绑定**（第 6 节）：`mba.tn` 里 `rewrite` 和 `simba_steps` 互相调用。后面的 `def`（程序里的、`--program` 的文件里的）重新定义上表的函数时，替换它们的所有调用，也包括 `mba.tn` 里的、传给 pass 的函数参数；`(def (mba.rewrite g) g)` 之后 `rewrite` 仍是 `(rewrite g:[term]) [term]`。`@inline` 没有晚绑定：重新定义 `gates` 不会改变已经读好的 `prepass_steps`。
- **递归**（第 6 节）：`rewrite` 经过 `(again rewrite p)`、`(regions rewrite p)`、`(poly_mba poly_lims rewrite cofactor_steps)` 回到自己，`simba_steps` 经过 `peel` 回到自己；`mba.tn` 的 `repeat_then`、`repeat_smaller` 是递归写的循环。eggy1 用默认的递归层数（2000），`prepass=lowbits |> prepass_steps`、`rewrite=(again rewrite rewrite)` 在运行时报 `recursion deeper than 2000 calls in ..., the run's limit`。正常的程序嵌套的层数和它重建的项的深度相当（deep、Tigress、LLVM 数据上最多 128 层）。
- **函数参数是闭包**（第 3 节）：局部变量的读写检查对函数参数在调用处做，它可能运行多次或不运行（同 `repeat` 的 `p`）。`mba.tn` 的 `pipeline` 就这样把更新变量 `low` 的一步 `low = (newest = all_of |> low |> (best 1 id newest))` 作为参数 `seen` 传给 `first_round`、`later`，它们每做完一次预处理、一次提取就运行它。没有名字的运行状态只有 `scope` 的缓存，它跟着函数参数实际运行的位置走（同 `best` 拿到函数参数时）；在 `scope` 里调用的 `def` 里，单项 pass 仍共用那个 `scope` 的缓存。
- **值参数**（第 2.1 节）不进缓存键（缓存键是 `memo_key` 的那几个全局变量，第 4.5 节）；赋给有上限的变量时不检查，要检查就在赋值后写 `check_limits`（`(def (f n g) g |> max_leaves = n |> check_limits |> rewrite)` 调用成 `(f 8)` 时这次运行报 `max_leaves is at most 6`，《[化简库的变量](variables.md#limits-check)》 第 4 节）。文本不能拼成变量名：`(cand pre_unified "unified" p)` 把开关和来源名分开传。

## 2. 化简库的声明

内置函数的声明、类型、参数、`@pure`、运算符和实现的一般规则，和语言自己的模块（std：`opt`、`list`、`pipe`、`num`、`io`、`time`）的函数，见《[语言的模块](https://github.com/tenon-pl/tenon/blob/master/docs/std.md)》。化简库的函数声明在宿主登记的两个源里：`src/term.tn`（模块 `term`，外部类型 `term` 的函数，每个程序都打开）和 `src/mba.tn`（模块 `mba`，化简库，程序 `(import mba)` 后才看得见）；本文第 3、4 节的表是它们的说明，完整的签名以这两个源为准（`--show-builtins` 按模块列出，写全名）。

- 类型：外部类型 `term`（第 3.1 节）、`counter`（预算，第 4.1 节）和存各族 pass 的限值的 `NAME_lims`（第 4.7 节）；统计名、来源名、标签都是文本（`(tag "rerun_printed" trace p)`）。库的声明都是单态的。`TYPE...` 的函数参数可以一个实参都不写：`(best K)` 没有分支，给出空列表。
- 值参数（`term`、`counter`、`NAME_lims` 也是）在调用时、函数运行之前求一次值（`best` 的个数、`tag` 的名字、`label` 的列表、`memo` 的计数器）；函数参数（`p:[term]->[term]`、`sub:[term]->[term]`，`retry` 的 `c:[term]->num`）原样传进去，在函数里运行，`memo` 的缓存键用到它的地址。每个内置函数都一样（`label`、`counter`、`egglog`、`memo`、`relate`、`best`、单项 pass）。
- 一个值怎样交给它由 `mba` 的接点定义按声明的类型选（《[求值](https://github.com/tenon-pl/tenon/blob/master/docs/evaluation.md#choosing)》 第 3.2 节），所以实现只看到它声明的类型的值：`(extern (lowbits lim:lowbits_lims t:term) term)` 在列表上经 `map` 对每个元素调用，`(extern (small_blocks lim:block_lims t:term) term?)` 经 `keep_some` 去掉 none，`(extern (prepass p:[term]->[term] t:term) [term])` 经 `each` 把结果接起来，一个项给 `g:[term]` 经 `@convert one` 成为只含它的列表。
- **时限**：`mba` 的单项 pass、alternative、polish pass，`prepass`、`polish`、`egglog`、`take_minimal`、`reprint` 和高阶函数 `best`、`retry`、`scope`、`regions`、`again`、`tag`、`origin` 在调用时先比较 `clock` 和 `mba.time_limit`（《[化简库的变量](variables.md)》 第 3 节）：已经过了就不运行，给回最后一个参数的值（结果是 `term?` 的给出它的 `some`，取 `term` 给出 `[term]` 的给出只含它的列表），计一次跳过。值参数照常求值，函数参数不运行。这是宿主的做法（`builtin_passes` 里这些有类型的宿主函数各自在开头查 `past_deadline`，读时限经 `Global`，《[宿主怎样登记](https://github.com/tenon-pl/tenon/blob/master/docs/host.md)》 第 2.2、8 节），声明上没有属性；这些函数都不带 `@pure`。`mba` 的别的函数（`used`、`label`、`settle`、`skip`、计数器、特征、条件）照常执行。
- **`@pure`**：`term` 的 `size vars depth mul bitconst arith_in_bit shift div parse`、`mba` 的 `opaque mixed` 和 14 个限值构造函数 `new_NAME_lims`（第 4.7 节）带它；`new_counter`、`counter`、`left`、读 `scope` 的上下文的（`selects`、`wide`……）和查时限的不带。单项 pass 和 alternative 的开关是 `mba.tn` 定义的变量 `use_NAME`（《[化简库的变量](variables.md)》 第 1 节），不是声明的属性：管线用 `if` 测它（`(if use_relate (relate relate_lims memo_key rewrite) id)`），开关管的是内置函数里面的步骤时作参数传给那个函数（`(semi_linear semi_lims semi_switches semi_leaves bit_split_budget rewrite)`）。
- 实现按全名对上声明：化简库的由 `builtin_passes::library` 登记（《[宿主怎样登记](https://github.com/tenon-pl/tenon/blob/master/docs/host.md)》）。

### 2.1 化简库的外部类型

宿主的外部类型：`src/term.tn` 的 `term`，`src/mba.tn` 的 `counter` 和 14 个 `NAME_lims`，都是载体 `obj`（`(foreign term obj)`；声明的写法见《[语言的模块](https://github.com/tenon-pl/tenon/blob/master/docs/std.md#foreign-declarations)》 第 1.1 节）。Rust 类型用 `Library::foreign::<T>(path)` 登记（《[宿主怎样登记](https://github.com/tenon-pl/tenon/blob/master/docs/host.md)》 第 2.1、7 节）：`same` 是相等，`show` 是写法。宿主在登记的源里给它们写 `(impl @structural (eq term) (extern @pure (== x:term y:term) num))`、`(impl @structural (show term) (extern @pure (show t:term) text))`，Rust 的实现就是 `same`、`show`，所以标 `@structural`，运行时直接比较、写出（`term` 两个都有：结构完全相同时相等（第 3.1 节），写成中缀，常数照最后输出的写法，按这次运行的数值类型；`counter` 和 14 个 `NAME_lims` 只有 `show`，写成 `counter(N)`、`NAME(...)`；都没有 `ord`、`arith`；`mba` 的 `repeat_then`、`repeat` 调用 `same`，取 `[term]`，用 `term` 的实现）。Tenon 仓库的单元测试另外登记模块 `table`（`src/tests/table.tn`，`(foreign (table k v) obj)`），只在那里的 `cargo test --lib` 里有。

### 2.2 用 Rust 写内置函数

`extern` 项的 Rust 代码是有类型的宿主函数，由宿主按全名登记（`l.typed("term.size", typed!(crate::cand::Cand::size))`），它的 Rust 路径就是源里声明的（`src/mba.tn`、`src/term.tn` 的 `(rust eggy1::builtin_passes)`，个别的 `@rust PATH`：`eggy1::lims::new_NAME`、`eggy1::counter::Counter::new`……）；`install` 时核对每个声明恰有一份代码、路径、载体和 Rust 类型合声明。单项 pass 和 polish pass 由 `builtin_passes` 的宏 `passes!` 各生成一个具名函数（值参数、函数参数 `&S`（每个一个类型参数 `S: Step<Vec<Cand>, Vec<Cand>>`，进程里登记为 `RunStep<Vec<Cand>, Vec<Cand>>`；函数体里收进 `Sub`，存成 `&dyn Step`）、最后是 `&Cand`）。函数参数的 `Step`、上下文 `Cx`、参数和结果的 Rust 类型（`Rep`、`RepRef`、`Arg`、`Ret`）和各种报错见《[宿主怎样登记](https://github.com/tenon-pl/tenon/blob/master/docs/host.md)》。

## 3. 带参数的列表函数

化简库的组合子和带管线参数的函数。语言的 `union`、`first`、`if`、`filter`、`distinct`、`map`……见《[语言的模块](https://github.com/tenon-pl/tenon/blob/master/docs/std.md)》 第 3、4 节。下表中 `p`、`a`、`b` 是管线，`C` 是条件（`retry` 的是 `[term]->num`），`K` 是次数（`num`），`R` 是一个变量。

| 函数 | 含义 | 空列表、顺序 |
|---|---|---|
| `(best K a b ...)` | 同 `union`，再按大小排序（同样大小时保持原来的先后），保留最小的 `K` 个，至少 1 个。保留的第一个元素来自某个 alternative 时，记它一次 `won` | 一支都不写的 `(best K)` 给出空列表 |
| `main` | 模块 `mba` 的 `@inline` 定义 `(def @inline (main l) l \|> (index 0))`（照 `(main l:[a]) a?` 用）：列表的第一个元素，`(main R)` 是 `R` 的，单独写在要元素的地方是上一步输出的 | 空列表给出 none |
| `(retry C a b)` | 运行 `a`；`C` 对 `a` 的结果成立时，在收到的值上运行 `b`，`b` 的第一个元素不比 `a` 的大时取 `b` | `b` 给出空列表时取 `a`；`a` 给出空列表、`b` 不空时取 `b` |
| `(tag "NAME" trace p)` | 运行 `p`，记时间 `NAME/run`；第一个元素变了时记 `NAME/won` 和 `NAME/won/来源`，变小时把少掉的节点数记进 `NAME/gain`（数 `trace` 不为 0 时打印 `NAME: 原大小 -> 新大小`，`mba.tn` 传变量 `trace`），来源改为 `NAME`；名字是值参数 | — |
| `(origin "NAME" p)` | 运行 `p`，结果的来源都改为 `NAME`，记时间 `pre/NAME/made` | — |
| `(scope p)` | `p` 里对同一个项的各 pass 共用一个运行上下文（缓存，位宽取收到的第一个元素的类型；收到空列表时 `p` 不带上下文运行）；是作用域。里面记下的 `used` 位也算在外面的 `scope` 上 | — |
| `(used p)` | 给出元组 `(p 给出的列表, 位)`：`p` 运行期间哪些 pass 给出了形式，`clustered` 是 1，`wide_blocks` 是 2，相加。位记在最里层 `scope` 的运行上下文上（不在 `scope` 里时是 0）：alternative `clustered`、`wide_blocks` 给出形式时、`cluster_regions` 采用分组重建时记下（`memo` 命中时照记，所以和缓存状态无关）；`p` 里没被选中的分支记的也算。`mba.tn` 里 `(def (clustered_bit u:num) ...)`、`(def (wide_bit u:num) ...)` 用算术取出各位 | 空列表照常 |
| `(regions sub p)` | 对每个元素：如果它是一个线性区域，整体用 `p` 的第一个元素、其中的原子叶子用 `sub` 重建；否则对它的操作数用 `sub` | — |
| `(again sub p)` | 运行 `p`；第一个元素在"位运算的算术叶子"处有变化时，对它再做一次 `sub`，变小才保留 | — |
| `(label trace R)` | 只做统计：每个元素记 `stats::label`，与变量 `R`（`[term]`）的第一个元素来源不同时记 `pre/来源/differs`、`pre/来源/gain`；`trace` 不为 0 时打印它们 | — |
| `(egglog "LABEL" iter_limit match_limit ban_length trace)` | 一轮 egglog：列表里所有元素并入一个 e-graph，按调度重复 `iter_limit` 次（back-off 调度器的 `match_limit`、`ban_length`），提取出一个项；e-graph 的规则按第一个元素的类型。统计计在 `egglog/LABEL` 下；`trace` 不为 0 时打印 `egglog/LABEL: root 原大小 extracted 新大小`。`mba.tn` 传同名的变量 | — |

`tag`、`label`、`origin` 记的统计和改的来源都不影响结果（来源只用于统计和 `--trace`，第 3.1 节）。统计键里的名字就是语言里的名字（`polish_factor/run`、`final/polish_factor`、`pass/semi_shapes`），只有复合的键用 `/` 分隔各部分（`pre/NAME/made`、`NAME/won/ORIGIN`）。

**`cand`** 不是内置函数，是 `mba.tn` 里的 `@inline` 函数，过了时限给出它收到的值（不论开关），用库里写的跳过函数 `timed`：

```
(def @inline (unlimited) 0x7fffffffffffffff)
time_limit = unlimited
(extern (clock) num)
(def (past) clock >= time_limit)
(extern (skip x:a) a)
(def @inline (timed p) (if past skip p all_of))
(def @inline (cand enabled:num n p:[term]->[term]) (timed (if enabled (origin n (bit_split_budget = (counter cand_bit_splits bit_split_budget) |> p)) empty all_of)))
```

`past` 在 `clock` 到了 `time_limit` 时给出 1；`skip` 原样给出收到的值并计一次跳过（同内置函数的跳过）；`timed` 是 `(timed p:a->a) a`，给出别的类型的步骤要自己写转换（`(if past some p)`）。

`(cand pre_unified "unified" p)` 是预处理的一种重建：开关 `pre_unified` 为 0 时给出空列表，否则在最多 `cand_bit_splits` 对的 `bit_split_budget` 下运行 `p`（括号里的序列是作用域，这个计数器到此为止），来源都改为 `unified`，记 `pre/unified/made`。开关作为值参数显式写出，因为语言里不能由文本 `n` 拼出变量名 `pre_n`；没有开关的写 `(cand 1 "first" p)`。

**循环**也不是内置函数，是递归的 `def`（没有循环的语法）：`repeat`、`repeat_then` 和按大小比较的 `smaller`、`repeat_smaller` 都在 `mba` 里，写成 `[term]` 的（`(repeat_then n:num p:[term]->[term] rest:[term]->[term] g:[term]) [term]`）。`all_of` 是原样给出列表 `g:[term]` 的 `@inline` 定义，在 `id` 会在 `apply` 和 `map` 之间分不出的地方写它；`(on_main D f)` 是第一个元素上的 `f`，列表为空时 `D`。`repeat` 的意思同 Stratego、Ltac 的 `repeat`：重复到第一个元素不再变化，`(repeat 0 p)` 和 `(repeat n id)` 都是 `id`。

```
(def @inline (main l) l |> (index 0))
(def @inline (all_of g:[term]) g)
(def @inline (on_main d f g:[term]) g |> main |> (case some f none d))
(def (smaller n:text p:[term]->[term] g)
  g |> (tag n trace
    (old = all_of |> p |> (if ((on_main unlimited size) < (on_main unlimited size old)) id old all_of))))
(def (repeat_smaller n:num p:[term]->[term] g)
  g |> (if (n > 0)
    (old = all_of
     |> p
     |> (if ((on_main unlimited size) < (on_main unlimited size old)) (repeat_smaller (n - 1) p) id all_of))
    id
    all_of))
(def (repeat_then n:num p:[term]->[term] rest:[term]->[term] g:[term])
  g |> (if (n > 0)
    (old = all_of
     |> p
     |> (if ((any 1) && (same (index 0 old) (index 0)))
         id
         (if (n > 1) (repeat_then (n - 1) p rest) rest all_of)
         all_of))
    rest
    all_of))
(def (repeat n:num p:[term]->[term] g:[term]) g |> (repeat_then n p id))
```

- `(repeat_then N p rest)` 重复 `p` 至多 `N` 次，第一个元素不再变化时停；第 `N` 次还在变时接着运行 `rest`（`N` 为 0 时直接运行 `rest`）。"不再变化"用 `same` 比较（结果为空时不算不变）。默认 `pipeline` 用它把各轮接起来：`(repeat_then 1 (first_round ...) (repeat_then (less_one restarts) (later ...) (repeat extra ...)))`，后面的轮只在前面的轮次数用完、结果还在变时运行。
- `(repeat N p)` 是没有后续的 `repeat_then`。
- `(smaller "NAME" p)` 运行 `p`，第一个元素严格变小才采用，否则返回收到的值；外面的 `tag` 记时间 `NAME/run`，采用时记 `NAME/won`、`NAME/gain`，来源改为 `NAME`。
- `(repeat_smaller N p)` 重复 `p`，一轮让第一个元素变小就再来一轮，至多 `N` 轮；`N` 为 0 时不运行 `p`。

次数在调用时求一次值；嵌套的调用数在运行时的深度上限之内（《[函数定义](https://github.com/tenon-pl/tenon/blob/master/docs/functions.md#redefinition-recursion)》 第 6 节）。过了截止时刻，循环体里查时限的调用给回最后一个参数的值，第一个元素不再变化，循环自己停下。

**留下见过的最小的项**：默认 `pipeline` 把至今见过的最小的项存在变量 `low`（`[term]`）里。开头 `low = empty`；每次预处理、每次提取之后（还有 polish 之后、各轮之后），一步

```
low = (newest = all_of |> low |> (best 1 id newest))
```

把这一步的列表和 `low` 合起来取最小的一个（同样大小时 `low` 里的在前，所以留下的是最先见到的那个），收到的值原样传下。这一步作为参数 `seen` 传给 `@inline` 函数 `(first_round seen)`、`(later seen)`（它们在各自的预处理和提取后面写 `|> seen`），它在调用处的运行里读写 `low`。最后

```
(def (smallest_first low:[term] g:[term]) g |> (union (low |> (filter (size < (on_main 0 size g)))) id))
```

在 `low` 的项比结果的第一个元素严格更小时把它放到最前面，否则原样返回。`best` 过了时限给回最后一个参数的值，`union`、`filter` 和 `smallest_first` 照常执行，所以过了截止时刻 `low` 不再更新，`smallest_first` 照常把截止前记下的项放到前面。

### 3.1 项、相等、来源和去重

- 化简库的外部类型 `term` 是一个项及其附带的信息。**大小**是项的树节点数：每个变量、常数、运算各算 1，共享的子项按出现次数重复计算。两个项**相等**指结构完全相同：不按交换律、结合律归一，常数按值比较，不看附带信息（`Cand::same`）；`distinct`、`first`、`same` 和 `best` 的去重都用它。
- **来源**（origin）是附带的信息：产生它的 pass、`cand` 名等；`--stats` 和 `--trace` 按它计数。改它的是 alternative、`origin`（`cand`）、`tag`（`smaller`）、`pre_done`、`prepass`、`egglog`。单项 pass 的结果继承收到的项的来源，结果没变时给回收到的对象。`prepass`、`reprint`、`egglog`、`polish`、`take_minimal` 给出的项和收到的某个元素相等时，用那个元素（连同它的信息，`cand::kept`）；这是化简库的规则，语言对结果不做这种替换。来源不影响结果：没有条件和函数读它，比较元素也不看它。
- **去重**：语言不隐式去重，`mba.tn` 在列表可能有相等的元素、接着又会逐个计数或把每个元素交给 `egglog` 的地方写 `|> distinct`：第一轮和带原来的项重跑的那一轮里 `egglog` 之前的 `(union id (main |> (prepass prepass_steps) |> seen))`、预处理里 `(finish rewrite)` 之前的那个 `union`、`(label b)` 之前的 `(union id a h)`、`pre_done` 之前的 `union`，以及预处理给回原来的项时的 `(union (t0 |> main) id)`。`egglog` 自己也按文本去掉重复的根，`best` 排序前去重。

<a id="shapes"></a>
### 3.2 项的形状和性质、main 和 on_main

**形状**（模块 `term` 的函数，一个项的数）：`size`（节点数）、`vars`、`depth`、`mul`（乘积数）、`bitconst`（与常数的位运算数）、`arith_in_bit`（位运算下的算术数）、`shift`、`div`。最后一个参数是 `term` 的数值函数在列表上经 `map`，得 `[num]`（`(parse num_type "x") |> (union id (parse num_type "x + y")) |> size` 是 `[1, 3]`）。`term?`（`main`、`list.index` 给出的）不交给要 `term` 的数值函数：第一个元素上的数写 `(on_main D f)`（列表为空时是 `D`），别的写 `case`（`(list.index i r) |> (case some size none 0)`）。

**性质**（模块 `mba` 的函数，1 或 0；除另有说明外看一个项，在列表上写 `(on_main 0 mixed)` 等）：

| 名字 | 为 1 时 |
|---|---|
| `opaque` | 有移位、除法或 `mulhi` |
| `(minimal lim)` | 列表里某个元素被证明最小：没有更小的项与它相等（证明的限值是 `minimal_lims`；默认管线只在 `prove_minimal` 开着时问它） |
| `mixed` | 位运算下直接有算术或常数 |
| `tiny` | 至多 `tiny_size` 个节点（`mba.tn` 里的 `@inline` 函数） |
| `fits_split` | 至多 `split_size` 个节点（同上） |
| `(replaceable lim)` | 整体有更小的 T-函数形式（`tfunc_lims`） |
| `no_leaves` | 是没有叶子的线性区域 |
| `(wide lim)` | 是叶子多于 `lim`（`region_lims`）的 `max_leaves` 个的线性区域 |
| `const_bitwise` | 有与常数的位运算 |

性质只看项本身或它的附带信息。

**`main` 和 `on_main`**：
- `main` 是模块 `mba` 里的宏 `(def @inline (main l) l |> (index 0))`，展开后给出 `a?`：`(main R)` 是 `R` 的第一个元素，单独作一步时是上一步输出的第一个元素；`R` 为空时是 none。`main |> (else t0)` 同 `(else t0 main)`；`(same (main R) main)`，在 `filter` 里 `(same (main R))`，两个空列表的 `(same (main R) main)` 是 0。
- `(on_main D f R)`：模块 `mba` 里的宏 `(def @inline (on_main d f g:[term]) g |> main |> (case some f none d))`，`R` 第一个元素上的 `f`（`(on_main 0 size R)` 是它的大小），`R` 为空时是 `D`；不写 `R` 时读上一步的输出。

默认管线在可能为空的地方都显式处理：`repeat_then` 比较 `((any 1) && (same (index 0 old) (index 0)))`，`smaller`、`repeat_smaller` 比较 `((on_main unlimited size) < (on_main unlimited size old))`，`pipeline` 写 `(printed && (any 1) && !(same (main input) main))`。

变量（《[化简库的变量](variables.md)》）作操作数时读当前绑定的值：`(if rerun_input ...)`、`(repeat (printed - 1) later)`、`(filter (size <= split_size))`。值参数（`repeat`、`repeat_smaller` 的次数、`best` 的个数）在调用时、函数运行之前求值；`retry` 的条件读 `a` 的结果；最后一个参数是列表的数值函数 `minimal` 在空列表上得 0。

`t` 的线性区域有 5 个叶子、`max_leaves` 是默认的 6 时，`(print "B" (t |> (max_leaves = 3 |> (wide region_lims main))))` 和 `n = (t |> (max_leaves = 3 |> (wide region_lims main))) |> (print "B" n)` 都写 `B 1`：括号里的管线前面各步的赋值对最后给出数的一步也起作用。

## 4. 列表函数（pass）

这些函数习惯上叫 pass。按声明的类型分四种：整个列表（最后一个参数是 `[term]`）、单项（`term -> term`）、alternative（`term -> term?`）、polish（`polish_NAME`，`term -> term`）；一个值怎样交给它们由接点的规则定（第 2 节）。参数是它要运行的函数（第 1 节）：`sub` 用来重建收到的项的部分，默认传 `rewrite`（`over_*`、`split_bits`、`shift_cases` 传 `(rebuild rewrite)`，第 4.6 节）；不带参数的写成名字。

### 4.1 整个列表

`prepass`、`reprint` 的最后一个参数是 `t:term`、结果是 `[term]`，在列表上对每个元素调用，结果接起来（只对第一个元素做时写 `main |> (prepass p)`）；其余的最后一个参数是 `g:[term]`，收整个列表。列表为空时都原样返回。

| pass | 含义 |
|---|---|
| `id` | 原样返回 |
| `empty` | 空列表：一个值，没有参数（写在 `\|>` 后面时丢掉前一步的值） |
| `(prepass p)` | 对一个项运行预处理 `p`（一次单独的运行），给出它的结果：第一个是主重建，其后是要一起并入 e-graph 的，来源是 `pre/来源`。不缓存：`mba.tn` 的 `pipeline` 把最近一次的结果和它的项存在局部变量里，同一个项再问时直接用 |
| `(polish p)` | `(polish p:[term]->[term] g:[term]) [term]`：对每个元素单独运行 `p`（每次是一次单独的运行），结果的第一个元素变小时替换 |
| `(take_minimal lim)` | 第一个被证明最小的元素（`minimal`，证明的限值是 `minimal_lims`）；没有就原样返回 |
| `reprint` | 每个元素打印成中缀再读回 |
| `(new_counter n)` | 有 `n` 次的计数器（`counter`，预算）；`unlimited` 不限，写出时是 `counter(unlimited)`，别的写 `counter(n)` |
| `(counter n from)` | 最多有 `from` 剩下的次数、至多 `n` 次的计数器；从它用掉一次时 `from` 也少一次 |
| `(left c)` | 计数器 `c` 剩下的次数（数值函数） |
| `(pre_done trace t0)` | 预处理的结尾：统计保留的元素，来源改为 `pre/来源`；`trace` 不为 0 时打印 `t0`（预处理开始时的项）的大小和保留的元素。第一个元素与开始时的项相同时换回 `t0` 里原来的写法，这一步写在 `mba.tn` 里：`(if (same (main t0) main) ((union (t0 \|> (on_main empty list.one)) id) \|> distinct) id all_of)` |

### 4.2 单项

声明成 `term -> term`：对一个项运行；在列表上照接点的规则对每个元素各一次。结果不变时给回原来的元素。下面和第 4.3、4.4 节的 `lim` 是这个 pass 所属的一族的限值（第 4.7 节），`mba.tn` 传同名的不带参数的函数（`(lowbits lowbits_lims)`），它在调用时用变量的当前值做出这个值。

| pass | 含义 |
|---|---|
| `(lowbits lim)` | 已知位推理（`lowbits_lims`）：只碰已知位的位运算改成加法、低位截断、按求值确定的低位 |
| `unshift` | 把 `c·(a >> s)` 等写成掩码形式，使区域成为半线性的 |
| `(tfunc_whole lim)` | 整个项换成更小的 T-函数形式（`tfunc_lims`）（≤ `tfunc_max_vars` 个变量）；不适用时没有结果 |
| `(tfunc lim)` | 对子项做同样的替换 |
| `(memo n k c lim p)` | 在 `p` 上运行这个项，结果按项和 `p`（哪个定义或哪处写的函数，第 1 节）缓存在 `scope` 里，每个项至多 `lim`（`region_lims`）的 `memo_contexts` 个结果，每算一个新结果从计数器 `c` 用掉一次，`c` 用完时原样返回；统计计在 `pass/n` 下，`n` 是文本（`rewrite` 的函数体是 `(memo "rewrite" memo_key rewrites region_lims ...)`）。`k` 是缓存键（第 4.5 节）；计数器不在键里 |
| `(rewrite_top p)` | 运行 `p`，统计计在 `rewrite_top` 下 |
| `(cluster_regions lim c sub)`、`(cluster_top lim c sub)` | 对结果的每个区域做 `clustered` 式的分组重建，`c` 是 `clustered` 的开关（为 0 时不分组，`mba.tn` 传 `use_clustered`）；`cluster_top` 只是统计名不同 |
| `(relate lim k sub)` | 把位运算的算术叶子换成占位变量，加上它们之间的零关系再用 `sub` 重建（相等的证明也用 `sub`：差重建成 0）；结果按项、`sub` 和缓存键 `k` 缓存（第 4.5 节）。叶子多于 `k` 的 `relate_leaves` 的区域只按部分处理，`k` 的 `relate_parts` 为 0 时不处理 |
| `(unify_operands lim)` | 统一位运算操作数的写法（`relate_lims`），让更多叶子能共享 |
| `(recombine sub)` | 把 `c·P1·Q1 + c·P2·Q2` 合回一个乘积（还原 `a·b` 的拆分），证明和因子的重建用 `sub` |
| `(cut_products lim sub)` | 按另一个因子的尾零截断乘积因子里的常数，截断后的因子用 `sub` 重建比较 |
| `shifted_xor` | `2^k·(a ^ K) + c` 写成 `(2^k·a) ^ (2^k·K + c)` |
| `(simplify_rebuilt lim)` | 只用于重建结果的 `lowbits` 部分（截断乘数等，`lowbits_lims`） |
| `(selects lim)` | 数值函数：项里有按一位选择的乘积（一个因子是 0 或 `2^k`，按 `lowbits_lims` 的已知位）时为 1 |
| `(halve sub)` | `2^k·a + c` 形式的操作数拆半：`2^k·(a op b) + (c op d)`，操作数用 `sub` 重建 |
| `(over_const_bitwise sub)`、`(over_shared_bitwise sub)` | 把与常数的位运算、或共享的位运算子项抽象成变量，用 `sub` 重建，再代回 |
| `(over_products lim sub)` | 把乘积抽象成变量，用 `sub` 重建，再代回 |
| `(split_bits lim sub)` | 按单个变量位分情况用 `sub` 重建，还原 Hikari/OLLVM 式的选择 |
| `drop_identities` | 去掉加 0、乘 1 |

### 4.3 Alternative

声明成 `term -> term?`，对项整体运行。找不到形式时**给出 none**（在列表上 map 时这个元素被去掉）；给出的项来源是自己的名字，所以 `best` 能记哪一个胜出。

| pass | 含义 |
|---|---|
| `(simba p)` | 在线性区域上运行 `p`（默认 `simba_steps`） |
| `(small_blocks lim)` | 按合取基里的块（≤ `block_max_block` 个叶子）逐块重建（`block_lims`） |
| `(wide_blocks lim on)` | 宽区域的分块重建，开关 `on` 为 0 时不给出形式（`mba.tn` 传 `use_wide_blocks`，它在缓存键里）；给出形式时记 `used` 的位 2 |
| `(poly_mba lim k masked sub sub_region)` | 多项式 MBA 的展开（叶子和带常数位运算的因子用 `sub` 重建）、约化和因式分解，线性余因子用 `sub_region` 重建（按项、`sub_region` 和缓存键 `k` 缓存，第 4.5 节；默认传 `cofactor_steps`，即不带 `one_wide_term` 的 `simba_steps`）；`masked` 不为 0 时也试按掩码展开（`mba.tn` 传 `use_poly_masked`） |
| `(drop_unused lim sub)` | 把值不依赖的叶子置 0 后用 `sub` 重建 |
| `(clustered lim on sub)` | 按用到的叶子把项分组，各组用 `sub` 分别重建，开关 `on` 为 0 时不给出形式（`mba.tn` 传 `use_clustered`，它在缓存键里）；给出形式时记 `used` 的位 1 |
| `(peel lim sub_region)`、`(peel_clustered lim sub_region)` | 剥掉一个项，其余部分用 `sub_region` 重建 |
| `(semi_linear lim on n c sub)` | 带常数掩码、叶子不多于 `n` 个的区域的逐位重建（`mba.tn` 传 `semi_leaves`，它在缓存键里，读它也算读了键的那个位置），`bit_split` 的两边用 `sub` 重建，每对从计数器 `c` 用掉一次（`mba.tn` 传 `bit_split_budget`）；元组 `on` 是 9 种来源（`semi_grouped` …… `semi_short_consts`）的开关，`mba.tn` 传 `semi_switches` |
| `(rebuild_values lim)` | 按区域在 {0,1}^n 上的取值重建（`linear_lims`，下同） |
| `(common_multiple lim)` | 提出系数相近的公倍数 `c·(v_1 + ... + v_k)` |
| `(related_leaves lim)` | 加上叶子间零关系的小倍数后重建 |
| `(one_wide_term lim)` | 整个区域写成一个位运算项 |

### 4.4 Polish

写作 `polish_NAME`，单项函数，用在 `polish_steps` 函数里：`push_not`、`join_constants`、`join_linear`、`over_const_bitwise`、`over_shared_bitwise`、`over_products`、`recombine`、`shift_cases`、`decompose`、`factor`。`join_constants`、`join_linear`、`recombine` 带 `sub`（默认 `rewrite`），`over_*`、`shift_cases` 带 `sub`（默认 `(rebuild rewrite)`，`shift_cases` 也用它证明各情况相等）。`join_constants`、`join_linear`、`shift_cases` 带 `polish_lims`，`over_products`、`recombine` 带 `lowbits_lims`，`decompose` 带 `dec_lims`，都写在 `sub` 前面：`(polish_join_linear polish_lims rewrite)`。

### 4.5 缓存键

`memo`、`relate`、`poly_mba` 的第一个元组参数 `k:(num, num, num, num, num)` 是缓存键，`mba.tn` 传 `memo_key`：`(def @inline (memo_key) (semi_leaves, use_clustered, use_wide_blocks, relate_leaves, relate_parts))`，即管线在一个 `scope` 里会改、而 pass 又读的几个变量，位置固定（Rust 按位置认它们；`relate` 的 `relate_leaves`、`relate_parts` 就从这里读，`semi_linear` 的叶子数、`clustered`、`wide_blocks` 的开关另作参数传，读的时候也算读了键的那个位置）。缓存的每个结果记下计算时读过键的哪几个位置，在这些位置上和调用时的键相同才拿来用，所以没读到 `use_clustered` 的结果在 `use_clustered = 0` 里照样命中。规则：pass 读的、又不在键里的全局变量在一个 `scope` 里不能改（`mba.tn` 只在顶层或 `scope` 开头改它们）；违反时结果仍然正确，只是可能用上按别的值算的结果（`EGGY_CHECK_MEMO=1` 每次命中都重算一遍比较，查得出来）。过了时限跳过了步骤的计算不进缓存。

### 4.6 `rebuild` 和 `finish`

这两个是 `mba.tn` 用上面的单项 pass 写成的 `def`，最后一个参数是 `t:term`（在列表上对每个元素运行）；`rebuild` 给出 `[term]`（`first` 的结果），`finish` 给出 `term`：

```
(def (rebuild sub:[term]->[term] t:term)
  t |> (if use_lowbits (lowbits lowbits_lims) id) |> (if use_unshift unshift id)
  |> (first (if use_tfunc_whole (tfunc_whole tfunc_lims) id all_of)
      (sub |> (if use_cluster_top (cluster_top wide_lims use_clustered sub) id all_of) |> (if use_tfunc (tfunc tfunc_lims) id all_of))))

(def (finish sub:[term]->[term] t:term)
  t
  |> (if (use_recombine && !(selects lowbits_lims)) (recombine sub) id)
  |> (if use_cut_products (cut_products lowbits_lims sub) id)
  |> (if use_shifted_xor shifted_xor id)
  |> (if use_simplify_rebuilt (old = id |> (simplify_rebuilt lowbits_lims) |> (if (size < (size old)) id old)) id))
```

- `(rebuild sub)`：不带 `relate` 的一次重建，`over_*`、`split_bits`、`shift_cases` 用它重建抽象后的项。每一步查自己的开关，和预处理里的同名步骤一样，所以 `gates` 关掉 `lowbits` 时这里也不做。
- `(finish sub)`：预处理的重建结果的收尾，这几步更早做会拆散重建要关联的子项。有按一位选择的乘积时不做 `recombine`，留给下一轮的 `split_bits`（Hikari）；`simplify_rebuilt` 只在变小时采用。
- 统计：每一步照常计在自己的 `pass/NAME` 下（`rebuild` 的聚类计在 `pass/cluster_top`），没有 `pass/rebuild`、`pass/finish`。

### 4.7 限值的外部类型

pass 的限值（《[化简库的变量](variables.md)》 第 4 节）是普通的全局变量，按读它们的 pass 分成几族；每族的值是化简库的一种外部类型 `NAME_lims`，存这几个数，pass 收它作值参数（写在最前面）。一族的 pass 在 Rust 里还调用另一族的 pass 时，它的值里含那一族的值（`tfunc_lims` 含 `proof_lims`）。

| 类型 | 字段（`mba` 的变量） | 用它的 |
|---|---|---|
| `proof_lims` | `tfunc_max_carries tfunc_max_states tfunc_max_factor` | T-函数证明，在 `tfunc_lims`、`lowbits_lims` 里 |
| `tfunc_lims` | `tfunc_max_vars tfunc_max_size tfunc_points tfunc_max_try`，`proof_lims` | `tfunc`、`tfunc_whole`、`replaceable` |
| `lowbits_lims` | 13 个 `lowbits_*`，`proof_lims` | `lowbits`、`simplify_rebuilt`、`cut_products`、`over_products`、`polish_over_products`、`polish_recombine`、`selects` |
| `split_lims` | `splits split_depth split_runs split_max_unknown_bits`，`lowbits_lims` | `split_bits` |
| `dec_lims` | 5 个 `decompose_*` | `polish_decompose`，在 `linear_lims`、`block_lims` 里 |
| `region_lims` | `max_leaves max_wide_leaves used_leaves_budget memo_contexts` | `drop_unused`、`memo`、`wide`，在别的大多数里 |
| `linear_lims` | `common_multiple_min common_multiple_tries overlap_max_values overlap_max_choices overlap_max_terms related_rebuilds related_leaves_max_arith`，`region_lims`、`dec_lims` | `rebuild_values`、`common_multiple`、`related_leaves`、`one_wide_term`，在 `semi_lims` 里 |
| `semi_lims` | `bit_splits semi_split_max_combos semi_half_flips semi_max_merges semi_max_code_groups shapes_max_size`、5 个 `pairs_*`，`linear_lims` | `semi_linear` |
| `block_lims` | 5 个 `block_*`、9 个 `wide_blocks_*`，`region_lims`、`dec_lims` | `small_blocks`、`wide_blocks` |
| `wide_lims` | `cluster_depth peel_min_size peel_spread_points`，`region_lims` | `clustered`、`cluster_regions`、`cluster_top`、`peel`、`peel_clustered` |
| `poly_lims` | 18 个 `poly_*`，`region_lims` | `poly_mba`，在 `relate_lims` 里 |
| `relate_lims` | `related relate_max_written_out relate_max_free_product relate_max_parts relate_wide_max_percent unify_operands_max_leaves`，`region_lims`、`poly_lims` | `relate`、`unify_operands` |
| `polish_lims` | 2 个 `join_constants_*`、4 个 `join_linear_*`、3 个 `shift_cases_*`，`region_lims` | `polish_join_constants`、`polish_join_linear`、`polish_shift_cases` |
| `minimal_lims` | 6 个 `minimal_*` | `minimal`、`take_minimal` |

- 每种有一个构造函数 `(new_NAME_lims ...)`，按表里的顺序收字段：数（`unlimited` 照数读）和所含的值（`(new_tfunc_lims 3 7 24 256 proof_lims)`），声明在 `mba.tn` 末尾，参数名就是变量名。
- `mba.tn` 为每种定义一个同名、不带参数的 `@inline` 函数，用变量调用构造函数（`(def @inline (tfunc_lims) (new_tfunc_lims tfunc_max_vars ... proof_lims))`），默认管线在 pass 的调用里写它（`(tfunc tfunc_lims)`）。所以 pass 看到调用时变量的值：程序里的定义（`mba.max_leaves = 5`）和管线里的赋值（`(tfunc_max_size = 2 |> (tfunc tfunc_lims))`）同别的全局变量一样生效。`check_limits` 查变量。
- 值的相等（`same`）和缓存的键都用它的键：构造时算一次的、全部字段（含所含的值）的哈希。跨调用的缓存按它们读的值的键分开：`rebuild_table` 的结果按 `linear_lims`，`semi_linear` 的分组和成对的式子按 `semi_lims`，`lowbits` 的子项的值按 `lowbits_lims`，`wide_blocks` 的线程级缓存按 `block_lims`。`print` 写出各字段：`tfunc_lims(3, 7, 24, 256, proof_lims(64, 512, 255))`，字段是它的类型的最大值时写 `unlimited`。

## 5. 重建子项的函数

pass 重建子项（或由子项得到的形式）时运行它的 `sub` 参数（第 1 节），`mba.tn` 里写出传哪个：

| 传 `rewrite` | 传 `(rebuild rewrite)` |
|---|---|
| `clustered`、`cluster_regions` 的每一列表；`relate`；`semi_linear` 里 `bit_split` 的两边；`halve` 的操作数；`drop_unused`；`recombine`、`cut_products`（`finish` 里的）；`poly_mba` 的叶子；`regions`、`again`；`polish_join_constants`、`polish_join_linear`、`polish_recombine` | `over_products`、`split_bits`、`over_const_bitwise`、`over_shared_bitwise`（预处理和 polish 的）、`polish_shift_cases` |

换掉某处的函数就在那个调用里写别的：`(def (by_parts g) g |> rewrite |> (tfunc tfunc_lims)) simba=... (clustered wide_lims by_parts) ...`。

## 6. 例子

```
# 只在没有乘积时关掉 poly_mba（按项的形状选 pass）
use_poly_mba = use_poly_mba && (on_main 0 mul) > 0

# 从同一个起点做两种重建，取小的
t = all_of |> (best 1 rewrite (t |> use_clustered = 0 |> rewrite))

# 另一种重建，只在它确实不同且更小时加进列表里
t = all_of |> (union id (cand pre_halve_input "halve_input" (t |> (halve rewrite) |> (filter (!(same (main t)) && size < (on_main unlimited size t))) |> (rebuild rewrite))))

# 条件满足时才改写，存下结果，后面再并进来
b = (if (on_main 0 mixed) rewrite id all_of) |> (lowbits lowbits_lims) |> (union id b)

# 变量存另一条管线的结果，收到的值原样传下去
t = ((lowbits lowbits_lims) |> unshift) |> rewrite |> (filter (size < (on_main unlimited size t)))

# 给一段步骤限时，到期后其中 mba 的函数给回最后一个参数的值，接着运行后面的
(lowbits lowbits_lims) |> time_limit = clock + 500 |> (relate relate_lims memo_key rewrite) |> (tfunc tfunc_lims) |> time_limit = unlimited |> (finish rewrite)

# 只在这一段里改限值（`split_lims` 由 `split_runs` 等变量造出），值按上一步的输出算
(split_runs = (on_main 0 vars) * 2 |> (split_bits split_lims (rebuild rewrite))) |> rewrite

# 局部改写：每步只在变小时采用，一轮变小了就再来一轮，至多 8 轮
(scope (rewrites = (counter polish_rewrites rewrites)
  |> (repeat_smaller 8
      ((smaller "polish_push_not" (polish_push_not |> drop_identities))
      |> (smaller "polish_factor" (polish_factor |> drop_identities))))))
```

命令行上，这样的管线写进 `--program` 的文件（《[命令行](../cli.md#program)》 第 2 节）：

```
# my.tn
mba.extra = 0
mba.use_relate = 0
(def (mba.prepass_steps g) g |> (lowbits lowbits_lims) |> (if (on_main 0 mixed) rewrite id all_of))
```

```bash
eggy1 --program my.tn --time-limit 2000 -n u32 "expr"
cargo run --release --example bench -- --program my.tn bench-data/a.txt
python -I scripts/bench-shards.py -j 26 -o out/my --program my.tn bench-data/a.txt
```
