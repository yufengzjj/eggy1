# 表达式

## 1. 求值

- 表达式的结果是一个数（`inf` 也是数，+∞）；里面没写最后一个参数的调用读什么（上一步的输出、每个元素、`retry` 里 `a` 的结果），见《[求值](evaluation.md)》 第 5 节。
- 值参数（`repeat`、`repeat_smaller` 的次数、`best` 的个数）在调用时、函数运行之前求值（《[函数定义](functions.md)》 第 2.1 节）。
- 作条件用时，非 0 为真（`inf` 为真）。
- 作次数用时，`inf` 是不限。

## 2. 运算

| 运算 | 规则 |
|---|---|
| `a + b`、`a * b` | 溢出或有一边是 `inf` 时得 `inf` |
| `a - b` | 饱和：小于 0 时得 0；`inf - n` 是 `inf`，`n - inf` 是 0（`inf - inf` 也是 0） |
| `a / b` | 向下取整；`b` 为 0 时得 `inf`（`inf / 0` 也是）；`n / inf` 是 0（`inf / inf` 也是），`inf / n` 是 `inf` |
| 比较 | 照常比较，`inf` 大于所有整数，`inf == inf` |
| `a == b`、`a != b` | 两边是同一类型的值（数、文本、外部值、列表、元组、`X?`，不含函数），声明带 `@eq`（`(extern @eq (== a:a b:a) num)`）：数照常比，外部值照它的类型的相等，列表、元组逐个比；两边是 `X?` 时按可选值比：两边都是 none 为相等，none 和任何值不等（`!=` 相反），不报错；两边类型不同报错（`x == 3 compares term and num`） |
| `!a` | `a` 为 0 时得 1，否则得 0 |
| `a && b`、`a \|\| b` | 得 1 或 0；从左到右，结果确定后不再求后面的操作数 |

这些运算是《[化简库的内置函数](../lang-lib/builtins.md)》 第 2 节说的运算符，声明在模块 `num`（`--show-builtins` 的 `# --- module num` 一节）。运算符不对列表 map；`==`、`!=` 以外的只收数：给 `[num]` 报错并提示写出元素。

## 3. 数值函数

数值函数每次调用时现算，什么都不存。数值函数交给它的值照接点的规则（《[求值](evaluation.md)》 第 3 节）：最后一个参数是 `term` 的数值函数在列表上 map，得 `[num]`（`(parse "x") | (union id (parse "x + y")) | size` 是 `[1, 3]`），所以在要数的地方（条件、运算、`num` 参数、全局变量的右边）给它列表是错误，要写出元素：`(size main)`、`(size (list.index i r))`。在 `term?` 上它给出 `num?`：none 时（列表为空、`index` 超出）不调用，得 none，**要数的地方遇到 none 在运行时报错**（`==`、`!=` 除外，它们把 none 当可选值比）：`(size main) is none: it was given the element of an empty list`。最后一个参数是列表的数值函数（`any`、`all`、`minimal`）在空列表上照常求值，得 0。要处理空列表的地方显式写：`((any 1) && (size main) < (size (main old)))`（`&&` 在 `(any 1)` 为 0 时不再求后面的）、`(if (any 1) ...)`。程序顶层开头没有上一步的输出，不是空列表（《[求值](evaluation.md)》 第 6 节）；要在空列表上求值就从空列表开始：`e = ((parse "x") | (filter 0))` 之后 `(print (any 1 e))` 写 0（全局变量的类型要由定义定下，`empty` 给出的 `[a]` 定不下）。

**形状**（模块 `term` 的函数，一个项的数）：`size`（节点数）、`vars`、`depth`、`mul`（乘积数）、`bitconst`（与常数的位运算数）、`arith_in_bit`（位运算下的算术数）、`shift`、`div`。

**性质**（模块 `mba` 的函数，1 或 0；除另有说明外看一个项，在列表上写 `(mixed main)` 等）：

| 名字 | 为 1 时 |
|---|---|
| `opaque` | 有移位、除法或 `mulhi` |
| `minimal` | 列表里某个元素被证明最小：没有更小的项与它相等（默认管线只在 `prove_minimal` 开着时问它） |
| `mixed` | 位运算下直接有算术或常数 |
| `tiny` | 至多 `tiny_size` 个节点 |
| `fits_split` | 至多 `split_size` 个节点 |
| `replaceable` | 整体有更小的 T-函数形式 |
| `no_leaves` | 是没有叶子的线性区域 |
| `wide` | 是叶子多于 `max_leaves` 个的线性区域 |
| `const_bitwise` | 有与常数的位运算 |

性质只看项本身或它的附带信息。

**带参数的函数**：
- `main` 是模块 `list` 里的 `(def @inline (main l) (list.index 0 l))`，签名 `(main l:[a]) a?`：`(main R)` 是 `R` 的第一个元素，单独写在要元素的地方是上一步输出的第一个元素（`(size main)`），单独作一步时给出它（`a | main | prepass ...`）；`R` 为空时是 none。`(list.index I R)` 是第 `I` 个（从 0 起）元素；`I` 为 `inf` 或超出时是 none。
- `(size (main R))`：`R` 第一个元素的大小；`R` 为空时是 none，用在要数的地方时运行时报错。
- `(same r x)`（模块 `pipe`，`(same r:a? x:a) num`，带 `@eq`）：`x` 和 `r` 相等时为 1（《[列表、元素和管线](pipeline.md)》 第 1.1 节；`(same (main R) main)`，在 `filter` 里 `(same (main R))`）；`r` 为 none 时为 0。
- `(any C)`：有一个元素单独满足 `C`；`(all C)`：列表不空，且每个元素都单独满足（`C` 是 `a->num`）；空列表上都得 0。`(any 1)` 就是"列表不空"。

默认管线在可能为空的地方都先写 `(any 1)`：`repeat_then` 比较 `((any 1) && (same (main old) main))`，`smaller`、`repeat_smaller` 比较 `((any 1) && (size main) < (size (main old)))`，`pipeline` 写 `(printed && (any 1) && !(same (main input) main))`。

变量（《[化简库的变量](../lang-lib/variables.md)》）在表达式里读当前绑定的值：`(if rerun_input ...)`、`(repeat (restarts - 1) later)`、`(filter (size <= split_size))`。

**以数结束的管线**：管线的最后一步可以是给出数的步骤（数值函数、返回数的函数，可以带运算：`a | main | size > 3`），整条管线就给出一个数（《[求值](evaluation.md)》 第 2 节）。在表达式里写在括号里，凡是要数的地方都能写：赋值右边 `x = (rewrite | main | size)`、表达式参数 `(repeat (rewrite | main | size) p)`、比较和运算的一边 `((rewrite | main | size) < (size main))`、`def` 的值参数、`filter`、`any`、`all` 的条件。括号里 `|` 之前的位置是一个数值函数或返回数的函数时，那仍是它的调用（`(f 3 a | b)` 是 `f` 的最后一个函数参数）；否则括号里有一个不在更深括号里的 `|` 时就是这种管线。

- 从上一步的输出开始运行（以值开头的 `(t | rewrite | main | size)` 从那个值开始），各步是所在运行的步骤：读写所在运行的局部变量和参数（`((t = rewrite | main | size) > 0)` 之后 `t` 可读），过了截止时刻各步照常跳过，最后的数在当时的值上算。管线本身是一个作用域，里面的赋值不漏出来。
- 在 `filter`、`any`、`all` 里对每个元素单独运行。
- `--show-passes` 照写下的样子打印；`(minimal (lowbits | unshift))` 这样给数值函数写出的最后一个参数（一条管线）打印成 `(lowbits | unshift | minimal)`，意思相同。
