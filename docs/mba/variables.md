# 化简库的变量

全局变量都在 `src/mba.tn` 里定义，属于模块 `mba`（全名 `mba.max_leaves`，《[名字和模块](https://github.com/tenon-pl/tenon/blob/master/docs/modules.md#modules)》 第 2 节；程序顶层替换它们要写全名 `mba.max_leaves = 5`，`--program` 的文件也这样写，《[命令行](../cli.md#program)》 第 2 节），默认值也写在那里；下面各表的"默认"就是那里的值。Rust 代码不读这些变量：管线用 `if` 测开关，或者把变量作参数传给内置函数（`(egglog "first" iter_limit match_limit ban_length trace)`、`(semi_linear ... semi_leaves ...)`）；限值由 `mba.tn` 的函数按族放进化简库的外部类型的值里（第 4.1 节），作参数传给 pass；数值类型在项里（`num_type` 只是 `parse` 的参数）。时限 `time_limit` 也是这里的普通变量，由宿主的内置函数读（第 3 节）；语言自己不读任何变量。开关和 `rerun_input`、`prove_minimal`、`relate_parts`、`relate_leaves`、`extra`、`printed`、`pre_*`（第 1 节）、`unclustered_relate_leaves`、`unclustered_rewrites`、`unclustered_after`、`unified_rewrites`、`cand_bit_splits`、`polish_rewrites`、`polish_wins` 只有默认管线读；预算 `rewrites`、`bit_split_budget`（第 3 节）是计数器，默认管线作参数传给用它们的内置函数。上限（`max_leaves` 最多 6 等）由 `mba.tn` 的 `check_limits` 检查（第 4 节），下表的"上限"就是那里写的值。`num` 没有无穷，`mba.tn` 定义 `(def @inline (unlimited) 0x7fffffffffffffff)`：最大的数，作预算、次数、时限时是不限（Rust 里是 `eggy1::UNLIMITED`）。

## 1. 开关

每个内部 pass `NAME` 有一个开关变量 `use_NAME`，和其他全局变量一样在 `mba.tn` 里定义（`use_relate = 1`），值为 0 时它被关掉：在一串步骤里返回它收到的值，作为 alternative 时不给出形式。开关和函数不同名，所以 `relate` 只是函数，`use_relate` 只是变量。开关是普通的变量，Rust 代码不按位置读它们，起作用的地方都写在 `mba.tn` 里：

- 一步就是这个 pass 的，写成 `(if use_NAME NAME id)`（一串步骤里）或 `(if use_NAME NAME empty)`（alternative）：`lowbits unshift tfunc_whole relate tfunc unify_operands recombine cut_products shifted_xor simplify_rebuilt cluster_regions cluster_top simba small_blocks poly_mba rebuild_values common_multiple related_leaves one_wide_term semi_linear drop_unused peel peel_clustered`（`recombine` 到 `simplify_rebuilt` 在 `finish` 里；`rebuild` 里的 `lowbits unshift tfunc_whole cluster_top tfunc` 也查各自的开关，《[化简库的内置函数](builtins.md)》 第 4.6 节）。
- 开关管的是内置函数里面的步骤的，作参数传给那个函数：`semi_*` 9 个是 `semi_linear` 的元组参数 `semi_switches`，`poly_masked` 是 `poly_mba` 的参数 `use_poly_masked`。
- `clustered`、`wide_blocks` 的开关在缓存键 `memo_key` 里（《[化简库的内置函数](builtins.md)》 第 4.5 节），作参数传：`(clustered wide_lims use_clustered rewrite)`、`(wide_blocks block_lims use_wide_blocks)`，为 0 时不给出形式；`cluster_regions`、`cluster_top` 也收 `use_clustered`。

Rust 代码按 pass 名记统计（`pass/semi_shapes`）。全部 pass（开关是前面加 `use_`，按 `mba.tn` 定义的顺序）：

`lowbits unshift tfunc_whole relate tfunc unify_operands recombine cut_products shifted_xor simplify_rebuilt cluster_regions cluster_top simba small_blocks wide_blocks poly_mba poly_masked rebuild_values common_multiple related_leaves one_wide_term semi_linear drop_unused clustered peel peel_clustered semi_grouped semi_peel_grouped semi_shapes semi_pairs semi_peel_shapes semi_split semi_scaled semi_bit_split semi_short_consts`

`mba.tn` 关掉的是 `semi_peel_shapes`（定义成 `use_semi_peel_shapes = 0`），其余的开关定义成 1。预处理按要化简的项的形状关掉几个（`gates`：`use_poly_mba = use_poly_mba && (on_main 0 mul) > 0` 这样的赋值）。命令行的 `off=` 认的是模块 `mba` 里名字以 `use_` 开头的变量。

**预处理各种重建的开关**（开的是 `cand` 造的一种项，不是一个 pass，所以前缀是 `pre_`，和 pass 的 `use_` 分开：`over_const_bitwise` 这样的名字既是 pass 又是一种重建）：`pre_unified pre_no_wide pre_split_bits pre_halve_first pre_over_products pre_over_const_bitwise pre_over_shared_bitwise pre_halve_input pre_unclustered`，在 `mba.tn` 里定义成 1，只有默认 `prepass` 读：`(cand pre_unified "unified" p)` 在 `pre_unified` 为 0 时不造这种重建（《[化简库的内置函数](builtins.md)》 第 3 节）。`first`、`no_wide_abstracted` 两种没有开关（写成 `(cand 1 ...)`）。

其他开关：

| 名字 | 默认 | 含义 |
|---|---|---|
| `rerun_input` | 1 | 结果是 `mixed` 时带上原输入重跑第一轮 |
| `prove_minimal` | 1 | 尝试证明项最小：默认管线写 `(if (prove_minimal && (minimal minimal_lims)) (take_minimal minimal_lims) ...)` |
| `relate_parts` | 1 | `relate` 对叶子多于 `relate_leaves` 的区域也按部分处理；不带 `clustered` 的重建里设成 0。`relate` 从缓存键 `memo_key` 读它 |


pass `NAME` 的开关是 `mba.tn` 定义的 `use_NAME = 1`，读它们的是库的管线：`(if use_relate (relate relate_lims memo_key rewrite) id)`，或者作参数传给内置函数，`(wide_blocks block_lims use_wide_blocks)`。关掉一个 pass 就是给它的开关赋 0，绑定照《[变量与作用域](https://github.com/tenon-pl/tenon/blob/master/docs/variables.md#global-scope)》 第 1 节到所在作用域结束：

```
(use_wide_blocks = 0 |> rebuild_main)                       # 只在这条分组序列里关掉 wide_blocks
use_poly_mba = use_poly_mba && (on_main 0 mul) > 0        # 按上一步输出的形状关掉，已经关掉的仍然关着
```

关掉一个 pass 就在 `--program` 的文件里写 `mba.use_NAME = 0`（《[命令行](../cli.md#program)》 第 2 节）。

## 2. 运行

| 名字 | 默认 | 含义 |
|---|---|---|
| `restarts` | 来自 `-m` | 总轮数；默认 `pipeline` 写 `(repeat_then (less_one restarts) later ...)`，因为第一轮单独写出（`less_one` 是 `mba.tn` 的 `@inline` 定义 `n - (n > 0)`，0 时是 0，所以 `-m 0` 也只跑第一轮）。程序没给时它和 `iter_limit` 是 `unlimited` |
| `iter_limit` | 来自 `-i` | 每轮 egglog 重复调度几次；默认管线作参数传给 `egglog` |
| `keep` | 2 | 预处理保留几个重建（`(best keep id)`；`best` 至少保留一个，所以 `keep = 0` 也留一个） |
| `extra` | 2 | 预处理还在改变结果时，额外跑几轮 |
| `printed` | 2 | 从打印结果再跑几轮（0 不跑）；默认 `pipeline` 写 `(repeat (printed - 1) later)` |
| `match_limit` | 64 | back-off 调度：一条规则每次运行最多匹配几次，超过就被禁用；作参数传给 `egglog`，下一轮 egglog 起生效 |
| `ban_length` | 3 | back-off 调度：被禁用的规则先停几次运行；作参数传给 `egglog`，下一轮 egglog 起生效 |
| `num_type` | 来自 `-n`（`mba.tn` 定义成 `"i64"`） | 数值类型的名字（文本），`parse` 的参数：`(parse num_type "EXPR")`；读入的项带着类型（《[eggy1 的程序](program.md#parse-show)》 第 4 节） |
| `trace` | 来自 `--trace`（`mba.tn` 定义成 0，关） | 不为 0 时把预处理的各个重建和每轮的大小写到 stderr；作参数传给打印它们的 `tag`、`label`、`pre_done`、`egglog` |

`mba.tn` 先定义 `iter_limit` 后定义 `max_leaves`，所以替换它们的 `mba.max_leaves = 5`、`mba.iter_limit = max_leaves * 2` 报 `iter_limit = max_leaves * 2 reads max_leaves before it is defined`；替换 `mba.tn` 里 `iter_limit = unlimited` 的 `mba.iter_limit = iter_limit * 2` 报 `iter_limit = iter_limit * 2 reads iter_limit, the name it defines`（《[变量与作用域](https://github.com/tenon-pl/tenon/blob/master/docs/variables.md#top-level-definitions)》 第 7 节）。

## 3. 预算与时限

化简库的预算不是照最内层绑定起作用的变量，而是外部类型 `counter` 的值：里层绑定一个由外层的值做出的计数器（`rewrites = (counter 8 rewrites)`），用掉的也从外层扣。全局变量的作用域里，`scope` 也是一个作用域（同序列、一次运行），`(if C (split_runs = 1) id)` 的绑定落在 `if` 所在的序列里；`semi_leaves = 2 |> polish` 里 `polish` 读到 2（动态作用域）。

预算是化简库的外部类型 `counter` 的值（计数器）：`(new_counter n)` 做一个有 `n` 次的计数器（`unlimited` 不限，但用掉一次就少一次），`(counter n from)` 做一个最多有 `from` 剩下的次数的计数器，从它用掉的也从 `from` 扣，`(left c)` 是 `c` 剩下的次数（《[化简库的内置函数](builtins.md)》 第 4.1 节）。给预算变量绑定一个由外层的值做出的计数器，就把作用域里的次数限在外层剩下的之内，用掉的外层也少了：`(rewrites = (counter unified_rewrites rewrites) |> ...)`。用它的内置函数把它当参数收：`(memo "rewrite" memo_key rewrites region_lims ...)`、`(semi_linear semi_lims semi_switches semi_leaves bit_split_budget rewrite)`。

| 名字 | 默认 | 含义 |
|---|---|---|
| `rewrites` | `(new_counter unlimited)` | 剩下的未缓存 `rewrite` 调用次数，`memo` 每算一个新结果用掉一次，用完后原样返回；`within` 在它用完时给出空列表 |
| `bit_split_budget` | `(new_counter unlimited)` | 剩下的 `bit_split` 拆分对数，`semi_linear` 用；每个 `cand` 绑定成 `(counter cand_bit_splits bit_split_budget)`（`cand_bit_splits` 是默认管线读的限值，Rust 不读） |
| `time_limit` | `unlimited`（全名 `mba.time_limit`） | 截止时刻，`clock`（`mba.clock`，宿主给出的时钟）的毫秒（进程第一次读时钟以来的毫秒数）：`time_limit = clock + 2000` 是从此刻起 2000 ms，`time_limit = 0` 是已经过去的截止时刻，`unlimited` 不限；读它得到截止时刻本身，没过截止时刻时剩下的毫秒数写 `time_limit - clock`（过了它是负数）。过了它，`mba` 的内置函数和 `timed` 给回最后一个参数的值（见下）。命令行的 `--time-limit MS` 写成 `mba.time_limit = clock + MS`，`--time-limit inf` 写成 `mba.time_limit = unlimited`。bench 用 `-t` 乘以它的 `--time-limit` 比例（默认 0.8）作每个用例的时限，比例为 0 时不限；`--program` 的文件里的定义在它之后，所以优先 |

`time_limit` 是普通的全局变量，照《[变量与作用域](https://github.com/tenon-pl/tenon/blob/master/docs/variables.md#global-scope)》 第 1 节最内层的绑定起作用，里层的绑定可以晚于外层：

```
a |> time_limit = clock + 1000 |> b |> time_limit = unlimited |> c     # 只限 b
a |> (time_limit = clock + 1000 |> b) |> c                           # 同上
a |> time_limit = clock + 1000 |> b |> c                             # b、c 共用 1000 ms
a |> time_limit = clock + 1000 |> (time_limit = unlimited |> b) |> c  # b 不限，c 限 1000 ms
```

- 查时限的是 `mba` 的内置函数（《[化简库的内置函数](builtins.md)》 第 2 节）和 `mba.tn` 的 `timed`：过了截止时刻它们不运行，给回最后一个参数的值，计一次跳过。别的步骤（序列、赋值、`print`、`assert`、std 的 `if`、`first`、`union`、`filter`，`mba.tn` 的 `pipeline`、`simplify`、`smallest_first`、`within`）照常执行：`if` 照常算条件、运行一支，里面 `mba` 的函数各自给回最后一个参数的值。所以任何时候停下来结果都正确，`time_limit = 0` 之后 `simplify` 照常给出 `g` 并记下截断，`smallest_first` 照常把记下的最小的项放到前面。
- 时限只在调用这些函数时检查，打断不了正在运行的单个调用（一轮 egglog、一次大的 `poly_mba` 展开）。一轮 egglog 开始前按上一轮用的时间估计：估计会超过截止时刻就给回最后一个参数的值。
- 跳过的次数由宿主计数（`builtin_passes::skips`，也计入统计 `time_limit/skipped`），不是语言里能读的值；算不算截断由调用方定：`eggy1` 有跳过时在 stderr 写 `time limit reached`，bench 把有跳过、没解出的用例记作 `cut`。截断时得到的结果不进缓存。

## 4. 限值

<a id="limits-check"></a>
**上限的检查**：有上限的变量（`max_leaves` 最多 6）的上限不在 Rust 里，而是 `mba.tn` 的检查 `(def @inline (check_limits) ...)`：一串 `(assert (NAME <= CAP) "NAME is at most CAP")`。`simplify` 开始时执行它一次（`simplify` 读到的是读它时的定义，之后重新定义 `check_limits` 不影响 `simplify`）。赋值本身不检查；程序给的值超过上限（`unlimited` 也算超过）时 `simplify` 停下，返回这个错误（`max_leaves is at most 6`），所以 `--program` 的文件里的 `mba.max_leaves = 7` 在化简开始时报。管线里的赋值（`(max_leaves = 7 |> rewrite)`）不检查，超限的值交给 Rust，后果自负；需要时在赋值后面自己写 `check_limits` 或 `assert`。不经 `simplify` 直接调用 pass 的程序（`(parse num_type s) |> (prepass prepass_steps)`）也不检查。上限类变量（`split_runs`……）是 `unlimited` 就是不限；开关写 1 或 0（`use_relate = 0`、`prove_minimal = 1`）。


限值都是存数的普通全局变量，下表是它们的默认值和意思。`semi_leaves`（作参数传给 `semi_linear`，也在缓存键 `memo_key` 里）、`relate_leaves`（在缓存键 `memo_key` 里传给 `relate`）、`tiny_size`、`split_size`、`unclustered_*`、`unified_rewrites`、`cand_bit_splits`、`polish_rewrites`、`polish_wins` 由管线直接读；其余的经第 4.1 节的外部类型的值交给 pass。

| 名字 | 默认 | 含义 |
|---|---|---|
| `semi_leaves` | `max_leaves` | 半线性区域最多几个叶子才重建 |
| `relate_leaves` | `max_wide_leaves` | `relate` 只处理叶子不多于此的区域；`relate` 从缓存键 `memo_key` 读它 |
| `unclustered_relate_leaves` | 10 | 不带 `clustered` 的重建里，`relate` 只处理这么多叶子以内的区域 |
| `unclustered_rewrites` | 256 | 不带 `clustered` 的重建最多调用 `rewrite` 的次数，超过就放弃 |
| `unclustered_after` | 1024 | 第一个重建未缓存的 `rewrite` 调用（重建前后 `(left rewrites)` 之差）不超过此值时，才尝试不带 `clustered` 的重建 |
| `unified_rewrites` | 128 | 统一操作数后重建的最多 `rewrite` 次数 |
| `related_rebuilds` | 8 | `related_leaves` 最多重建几种组合 |
| `related` | 4 | `relate` 每个区域最多试几个算术叶子 |
| `bit_splits` | 4 | `bit_split` 每个区域最多重建几种拆分 |
| `cand_bit_splits` | 8 | 每个 `cand` 最多几对 `P op Q` |
| `splits` | 4 | `split_bits` 对一个项最多试几个变量位 |
| `split_depth` | 2 | `split_bits` 最多嵌套几层 |
| `split_runs` | 16 | 一次 `split_bits` 最多几次重建 |
| `split_size` | 64 | `split_bits` 只处理不大于此的第一次重建 |
| `split_max_unknown_bits` | 2 | `split_bits`：乘积因子最多几个未知位才按位分情况 |
| `block_leaves` | 12 | `small_blocks` 最多处理几个叶子 |
| `block_combos` | 32768 | `small_blocks` 穷举的组合数上限，也是 `wide_blocks` 搜索的步数上限 |
| `block_max_block` | 3，上限 5 | `small_blocks`：一个块最多几个叶子；系数从至多这么多个 1 的点插值，每块试全部 `2^(2^k)` 个真值表 |
| `block_descent_rounds` | 4 | `small_blocks`：组合太多、不能穷举时，坐标下降最多几轮 |
| `block_spread_points` | 8 | `small_blocks`：完整检查前先查几个分散的点，多数区域早早被排除；不改变结果 |
| `cluster_depth` | 2 | `clustered` 最多嵌套几层 |
| `poly_builds` | 512 | `poly_mba` 穷举选择时最多构造几个乘积，之后每层只取第一种 |
| `poly_branch_monos` | 128 | 展开的单项式多于此时，从一开始就每层只取第一种 |
| `polish_rewrites` | 2000 | 一次 `polish` 最多几次未缓存的 `rewrite` |
| `polish_wins` | 8 | 默认 `polish`（和 `polish=a,b,...`）的 `repeat_smaller` 至多重复几轮：一轮让元素变小才再来一轮 |
| `tiny_size` | 3 | 不大于此的重建不再细找：`mba.tn` 的 `@inline` 函数 `tiny`；第一轮带上输入的，重建要大于它 |
| `max_leaves` | 6，上限 6 | 线性区域最多几个叶子才按 {0,1}^n 上的值重建（真值表是 `u64`） |
| `max_wide_leaves` | 16，上限 64 | 宽区域最多几个叶子才整体求值（`drop_unused`、`relate`、`peel`；用到的叶子是 `u64` 掩码） |
| `lowbits_max_bits` | 18，上限 63 | `lowbits`：一个子项最多枚举几个叶子位 |
| `lowbits_max_context_bits` | 18，上限 63 | `lowbits`：在上下文里证明时最多枚举几个叶子位 |
| `lowbits_narrow_context_bits` | 12 | `lowbits`：多于这么多叶子位的证明还要用 `lowbits_wide_budget` |
| `lowbits_max_try` | 256 | `lowbits`：枚举或在上下文里证明的子项最大多大 |
| `lowbits_max_values` | 4 | `lowbits`：子项最多几个不同的值时，才试着在上下文里换成其中之一 |
| `lowbits_max_product_bits` | 4 | `lowbits`：没有变量移位时，只枚举值由叶子低这么多位决定的含乘积子项 |
| `lowbits_budget` | 67108864 | `lowbits`：一次调用所有枚举的求值步数 |
| `lowbits_wide_budget` | 8388608 | `lowbits`：多于 `lowbits_narrow_context_bits` 位的证明的求值步数 |
| `lowbits_max_low_rebuild` | 64 | `cut_products`：截断常数后重建的乘积因子最大多大 |
| `lowbits_refine_bits` | 2 | `lowbits`：`refine_low` 在已知位之外多枚举几位 |
| `lowbits_max_refine_bits` | 12，上限 63 | `lowbits`：`refine_low` 总共最多枚举几个叶子位 |
| `lowbits_refine_budget` | 4194304 | `lowbits`：`refine_low` 一次调用的求值步数 |
| `lowbits_max_factor_terms` | 4 | `over_products`：多于这么多项的因子不展开 |
| `poly_max_monos` | 4096 | `poly_mba`：乘出来的积最多几个单项式，超过就不展开 |
| `poly_monos_per_node` | 4 | `poly_mba`：展开的单项式多于项的节点数的这么多倍时不重建 |
| `poly_factor_tries` | 3 | `poly_mba`：重建整个多项式时试几个公因子（下层只试一个） |
| `poly_max_factor_monos` | 64 | `poly_mba`：最多几个单项式的多项式才分解因式，也是按约化形式再重建一次的上限 |
| `poly_max_factor_vars` | 12 | `poly_mba`：最多几个合取的多项式才分解因式 |
| `poly_max_pivots` | 4 | `poly_mba`：分解因式时最多试几个主元合取 |
| `poly_max_roots` | 16 | `poly_mba`：系数方程的根多于此时只留几个可能的根 |
| `poly_max_factor_steps` | 4096 | `poly_mba`：分解因式时最多试几种根的组合 |
| `poly_max_solutions` | 8 | `poly_mba`：一个主元最多给出几种分解 |
| `poly_max_shifted` | 4 | `poly_mba`：最多几种分解把因子加减常数、和线性余项并列 |
| `poly_max_shifted_monos` | 4 | `poly_mba`：加减常数的因子最多几个单项式 |
| `poly_shifted_rest_ratio` | 2 | `poly_mba`：加减常数的分解旁边，线性余项最多是 `poly_max_shifted_monos` 的几倍个单项式 |
| `poly_max_atoms` | 4 | `poly_mba`：按掩码展开时最多把位分成几组 |
| `poly_max_masked_monos` | 16 | `poly_mba`：按掩码展开最多几个单项式（或普通展开的 `poly_masked_monos_ratio` 倍） |
| `poly_masked_monos_ratio` | 2 | `poly_mba`：按掩码展开也可以有普通展开的这么多倍个单项式 |
| `poly_max_masked_size` | 20 | `poly_mba`：只有一个两边都带常数的乘积时，按掩码展开的项最大多大 |
| `common_multiple_min` | 4 | `common_multiple`：提出的 `c` 的绝对值至少多大 |
| `common_multiple_tries` | 2 | `common_multiple`：最多试几个 `c` |
| `overlap_max_values` | 4 | `overlapping_terms`：表里不同的非零值多于此时不搜索 |
| `overlap_max_choices` | 16 | `overlapping_terms`：一个点的值是几组系数之和时，最多试几种取法 |
| `overlap_max_terms` | 3，上限 63 | `overlapping_terms`：最多搜几个位运算项的和 |
| `decompose_max_vars` | 5 | 找最短位运算式时，最多几个变量的真值表才试 `g(A) op h(B)` 分解（`decompose`） |
| `decompose_min_free_size` | 10 | `decompose`：要胜过的大小至少这么大时，才把自由点两种取值都试 |
| `decompose_max_free_classes` | 4，上限 63 | `decompose`：一边最多枚举几类自由点 |
| `decompose_fill_max_vars` | 3 | `decompose`：一边最多几个变量才填自由点 |
| `decompose_xor_max_shared` | 2 | `decompose`：`^` 两边最多共用几个变量，才把它们的函数异或进两边 |
| `related_leaves_max_arith` | 4 | `related_leaves`：最多几个和区域其他叶子相关的算术叶子 |
| `relate_max_written_out` | 2 | `relate`：试过 `related` 个算术叶子后，再试几个区域里也展开写出的叶子 |
| `relate_max_free_product` | 20 | `relate`：不是位运算操作数的乘积叶子最大多大才试 |
| `relate_max_parts` | 8 | `relate`：按部分处理宽区域时最多试几个算术叶子 |
| `relate_wide_max_percent` | 90 | `relate`：宽区域里没有叶子或项消掉时，结果至多是区域大小的百分之几才保留 |
| `unify_operands_max_leaves` | 8，上限 63 | `unify_operands`：算术操作数最多几个叶子才按 {0,1}^n 上的值比较 |
| `memo_contexts` | 4 | `rewrite`（`memo`）、`simba_memo`、`relate` 的缓存每个键最多存几个结果（在 `region_lims` 里），多了丢最早的（0 不缓存） |
| `join_constants_max_leaves` | 3 | `join_constants`：两个叶子组合起来和常数一起重建时，最多几个叶子 |
| `join_constants_max_sets` | 10 | `join_constants`：每个区域最多几次和常数一起的重建 |
| `join_linear_max_groups` | 12 | `join_linear`：区域最多几个叶子组才在组间移动叶子 |
| `join_linear_near_slack` | 4 | `join_linear`：一次移动最多多出几个节点，还能接着再移一次 |
| `join_linear_near_moves` | 3 | `join_linear`：最多几个这样的移动接着再移一次 |
| `join_linear_max_near_groups` | 8 | `join_linear`：区域最多几个叶子组才接着再移一次 |
| `shift_cases_depth` | 2 | `shift_cases`：最多嵌套按几个变量移位量分情况 |
| `shift_cases_max_size` | 64 | `shift_cases`：只处理不大于此的项（每个移位量最多重建 `2w` 种情况） |
| `shift_cases_amounts` | 2 | `shift_cases`：每层最多按几个移位量分情况 |
| `used_leaves_budget` | 33554432 | 宽区域在 {0,1}^n 上求值（`used_leaves`、`peel`）最多多少条指令乘点数 |
| `peel_min_size` | 16 | `peel`：区域的大小至少是叶子数的这么多倍才试 |
| `peel_spread_points` | 16 | `peel`：建位真值表之前，区域先要在几个分散的点上像位运算 |
| `wide_blocks_max_term_leaves` | 10，上限 63 | `wide_blocks`：一项最多几个叶子才展开 |
| `wide_blocks_max_block` | 10，上限 63 | `wide_blocks`：一个块最多几个叶子才重建成一项 |
| `wide_blocks_steps` | 4096 | `wide_blocks`：每个块、每个乘数找真值表的搜索步数 |
| `wide_blocks_max_tables` | 4096 | `wide_blocks`：不多于 6 个叶子的块最多收集几个真值表 |
| `wide_blocks_max_wide_tables` | 16 | `wide_blocks`：多于 6 个叶子的块最多收集几个真值表（按不相交分解写出，慢） |
| `wide_blocks_max_functions` | 64 | `wide_blocks`：每个块留几个最小的真值表给块间的搜索 |
| `wide_blocks_cache_size` | 4096 | `wide_blocks` 的线程级缓存最多存几个区域，满了清空 |
| `wide_blocks_descent_rounds` | 4 | `wide_blocks`：分支定界之前坐标下降最多几轮 |
| `wide_blocks_min_ratio` | 2 | `wide_blocks`：区域小于各块最小项大小之和的这么多倍时跳过（差不多已是块的形式） |
| `shapes_max_size` | 15，上限 15 | `semi_shapes`、`semi_pairs`：带自由常数的位运算式最大多大（第 15 层的表约 100 MB） |
| `pairs_max_groups` | 8 | `semi_pairs`：区域最多几个位组 |
| `pairs_budget` | 500000 | `semi_pairs`：一次调用最多检查几个式子 |
| `pairs_max_size` | 12 | `semi_pairs`：两个式子的大小之和最大多大 |
| `pairs_max_scales` | 12 | `semi_pairs`：最多试几个系数（从小的开始） |
| `pairs_max_carries` | 4096 | `semi_pairs`：进位 DP 每一位最多几个进位，超过就放弃 |
| `semi_split_max_combos` | 64 | `semi_split`：每个集合最多试几种其他集合常数的组合 |
| `semi_half_flips` | 2 | `semi_linear`：最多几个位组把 `-2^(r-1)` 也读成 `+2^(r-1)` |
| `semi_max_merges` | 16 | `semi_linear`：按高位合并位组时最多枚举几种 |
| `semi_max_code_groups` | 4 | `semi_linear`：最多几个位组用常数叶子编码（每种编码都试） |
| `tfunc_max_vars` | 3，上限 4 | `tfunc`：子项最多几个变量（或位运算原子）才查表（求值点是定长数组） |
| `tfunc_max_size` | 7 | `tfunc`：查找表里的式子最大多大 |
| `tfunc_points` | 24，上限 24 | `tfunc`：查表时在几个点上求值（值是定长数组） |
| `tfunc_max_try` | 256 | `tfunc`：最大试多大的子项（大的很少能换，证明也贵） |
| `tfunc_max_carries` | 64，上限 128 | T-函数证明（`tfunc`、`lowbits`）：最多几个进位（进位状态是 `u128`） |
| `tfunc_max_states` | 512 | T-函数证明：每一位最多几个可达的进位状态，超过就放弃 |
| `tfunc_max_factor` | 255 | T-函数证明：展开成加法器的常数乘数（或它的相反数）最大多大 |
| `minimal_points` | 64 | 最小性证明：在几个点上比较项和更小的项 |
| `minimal_lanes` | 16，上限 16 | 只含 `+ - * & \| ^ ~ neg` 的最小性证明：低位值向量有几个点（定长数组） |
| `minimal_budget` | 2097152 | 只含 `+ - * & \| ^ ~ neg` 的最小性证明：最多组合几对项 |
| `minimal_max_vars` | 3，上限 31 | 枚举的最小性证明：多于 `2k - 1` 个节点的项最多几个变量（变量集是 `u32`） |
| `minimal_max_size_4bit` | 7 | 只含 `+ - * & \| ^ ~ neg` 的最小性证明：在 4 位里证明的项最大多大 |
| `minimal_max_size_8bit` | 5 | 只含 `+ - * & \| ^ ~ neg` 的最小性证明：在 8 位里证明的项最大多大 |

`lowbits_budget`、`lowbits_wide_budget`、`lowbits_refine_budget` 是普通的限值（每次 `lowbits` 调用从它们开始计数），不是第 3 节的计数器。`poly_mba` 在每次展开开始时读它收到的 `poly_lims`；`poly_factor_tries` 只用于整个多项式那一层，下层总是只试一个公因子。
`decompose_max_vars`、`decompose_min_free_size`、`decompose_max_free_classes`、`decompose_fill_max_vars`、`decompose_xor_max_shared` 决定最短位运算式的搜索；线程级的真值表缓存按这五个值（`dec_lims`）分开存，所以不同的值各建一份表。`memo_contexts` 只决定缓存留多少结果，不改变结果。
`wide_blocks_cache_size` 和 `memo_contexts` 一样只决定缓存留多少；`wide_blocks` 的缓存键里有 `block_lims` 的键。带自由常数的位运算式按大小逐层建表，进程内共用；表里的式子与 `shapes_max_size` 无关，只是最大那一层的式子不当操作数，不存它们的真值表列表，所以值小时少建几层，值大时补上那一层的列表再接着建。
`tfunc` 的查找表进程内共用，按位宽、变量数和 `tfunc_max_vars`、`tfunc_max_size`、`tfunc_points` 分开建，所以不同的值各建一份，正常运行只建默认那一份；没用到的求值点上变量都是 0，值和第 0 个点相同，不改变查表的结果。`tfunc_max_carries`、`tfunc_max_states`、`tfunc_max_factor` 是 `proof_lims`，`tfunc_lims` 和 `lowbits_lims` 都含它，也决定 `lowbits` 在上下文里的证明。

### 4.1 传给 pass

读限值的 pass 按族收一个化简库的外部类型的值，它存几个数（`tfunc_lims`、`lowbits_lims`……，类型、字段和用它们的 pass 见《[化简库的内置函数](builtins.md)》 第 4.7 节）。`mba.tn` 为每种定义一个同名、不带参数的函数，用上表的变量调用它的构造函数：

```
(def @inline (proof_lims) (new_proof_lims tfunc_max_carries tfunc_max_states tfunc_max_factor))
(def @inline (tfunc_lims) (new_tfunc_lims tfunc_max_vars tfunc_max_size tfunc_points tfunc_max_try proof_lims))
...
```

默认管线在 pass 的调用里写这个函数（`(tfunc tfunc_lims)`），调用时读变量的当前值，所以限值同别的全局变量：程序里的定义（`mba.max_leaves = 5`）和管线里的赋值（`(max_leaves = 3 |> rewrite)`，到所在的序列结束）都改变 pass 看到的值。
