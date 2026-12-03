# 表达式

运算符表达式怎样读、各运算给出什么、数值函数和括号里的管线。表达式里没写最后一个参数的调用读什么值见《[求值](evaluation.md#reading-expressions)》 第 3.4、5 节；`eq`、`ord`、`arith` 这些 trait 见《[trait 和实现](traits.md#builtin-traits)》 第 7 节。

<a id="operators"></a>
## 1. 运算符表达式

- **运算符表达式是写成中缀的调用**：`a OP b`（`!a`）是看得见的、名字为 `OP` 的函数的调用，按一般的名字查找（运算符的符号只在登记的源里作名字，所以总是模块 `num` 的），优先级和结合是语法，和类型无关。核心不知道任何运算符的意思，它们都是模块 `num` 写的函数：
  - `==`、`<`、`+ - * /` 是 trait `eq`、`ord`、`arith` 的方法（《[trait 和实现](traits.md#builtin-traits)》 第 7 节），两个操作数是同一类型的值，类型由检查给，调用要那个类型的实现；类型不同报 `x < 3 has operands of two types: term and num`；
  - `!= > <= >=` 是 `@inline` 定义：`(def @inline (!= x y) !(x == y))`、`(def @inline (> x y) y < x)`、`(def @inline (<= x y) !(y < x))`、`(def @inline (>= x y) !(x < y))`，即 `a != b` 是 `!(a == b)`，`a > b` 是 `b < a`，`a <= b` 是 `!(b < a)`，`a >= b` 是 `!(a < b)`；操作数仍按写下的先后求值，照写下的样子打印，报错说写下的调用和操作数，不带 `in @inline` 的前缀；
  - `!`、`&&`、`||` 是 `num` 上的普通 `extern`：`(! a:num) num`、`(&& a:num b:a->num...) num`、`(|| a:num b:a->num...) num`（条件是数）。

  操作数的读法照参数的类型（《[函数定义](functions.md#params)》 第 2 节）：值参数的实参在调用处求一次值；`&&`、`||` 后面的操作数是函数参数，读所在这一步的值（《[求值](evaluation.md#operator-reading)》 第 5 节），它的参数类型 `a` 就是这一步的值的类型。所以表达式里单独写的没写类型的参数是值参数，类型由检查给，只用比较、算术的参数的签名带约束（`(def (lt m n) m < n)` 是 `(lt m:a n:a) num where a: ord`，`(def (add m n) m + n)` 是 `(add m:a n:a) a where a: arith`），字面量定下类型（`(def (f n) n + 1)` 是 `(f n:num) num`），读的时候不定类型。运算符表达式给出它的函数的结果（`inf` 是模块 `num` 的没有参数的函数，给出最大的数，算作 +∞）。操作数里没写最后一个参数的调用读什么（上一步的输出、每个元素、`retry` 里 `a` 的结果），见《[求值](evaluation.md#operator-reading)》 第 5 节。
- 运算符表达式写在哪里都是一个值：一步（给出它的值）、值参数的实参、函数类型的位置（读那个函数被给的值的一步，《[求值](evaluation.md#operator-reading)》 第 5 节）、赋值的右边。读法只看位置的类型是不是函数类型，不看要的是不是数（《[函数定义](functions.md#params)》 第 2 节）。
- 值参数（`repeat`、`repeat_smaller` 的次数、`best` 的个数）在调用时、函数运行之前求值（《[函数定义](functions.md#value-params)》 第 2.1 节）。
- 作条件用时，非 0 为真（`inf` 为真）。
- 作次数用时，`inf` 是不限。

<a id="arithmetic"></a>
## 2. 运算：算术、比较和逻辑

| 运算 | 规则 |
|---|---|
| `a + b`、`a * b` | 溢出或有一边是 `inf` 时得 `inf` |
| `a - b` | 饱和：小于 0 时得 0；`inf - n` 是 `inf`，`n - inf` 是 0（`inf - inf` 也是 0） |
| `a / b` | 向下取整；`b` 为 0 时得 `inf`（`inf / 0` 也是）；`n / inf` 是 0（`inf / inf` 也是），`inf / n` 是 `inf` |
| `a < b`、`a > b`、`a <= b`、`a >= b` | 两边是同一类型的值，照它的类型的 `ord` 的实现比较：数从小到大（`inf` 最大），文本逐个字节、前缀在前，元组按位置的字典序，别名照 `@derive ord` 或写出的实现；类型没有 `ord` 报错（`x < x: term has no ord: ...`） |
| `a == b`、`a != b` | 两边是同一类型的值，照它的类型的 `eq` 的实现比较（`==` 是 trait `eq` 的方法，`a != b` 读作 `!(a == b)`，《[trait 和实现](traits.md#builtin-traits)》 第 7 节）：数、文本照值，`term` 照结构，列表、元组逐个比，别名照 `@derive eq` 或写出的实现，两边是 `X?` 时都是 none 为相等，none 和任何值不等（`!=` 相反）；两边类型不同报错（`x == 3 compares term and num`），同其他 trait 的方法，一边是 `X?`、另一边是 `X` 也是类型不同，提示写出 `X`：`o == 3` 报 `o == 3 compares num? and num: write (else D o)`，类型没有 `eq` 报错（`(a 1) == (a 1): t has no eq: ...`，函数值没有） |
| `!a` | `a` 为 0 时得 1，否则得 0 |
| `a && b`、`a \|\| b` | 得 1 或 0；从左到右，结果确定后不再求后面的操作数 |

上面 `+ - * /` 的规则是 `num` 的 `arith` 的实现；`! && ||` 只收 `num`。这些函数声明、定义在模块 `num`（`--show-builtins` 的 `# --- module num` 一节）。操作数是值参数，不经接点：`[num]` 没有 `ord`、`arith`，给它报错（《[求值](evaluation.md#convert)》 第 3.3 节）；两个操作数的类型不同报 `1 + "x" has operands of two types: num and text`。

<a id="numeric-functions"></a>
## 3. 数值函数、main、on_main、else、same、any 和 all

数值函数每次调用时现算，什么都不存。数值函数交给它的值经接点（《[求值](evaluation.md#junctions)》 第 3 节，下面用 `mba` 的定义）：最后一个参数是 `term` 的数值函数在列表上经 `map`，得 `[num]`（`(parse num_type "x") | (union id (parse num_type "x + y")) | size` 是 `[1, 3]`），所以在要 `num` 的地方（条件、运算符的操作数、`num` 参数、存 `num` 的全局变量的右边）给它列表是错误，要写出元素。`mba` 不给 `X?` 写接点，`term?`（`main`、`list.index` 给出的）不交给要 `term` 的数值函数：第一个元素上的数写 `(on_main D f)`（列表为空时是 `D`），别的写 `case`（`(list.index i r) | (case some size none 0)`）。`num?` 给要 `num` 的地方（运算符的操作数，`==`、`!=` 也是，条件、`num` 参数、存 `num` 的全局变量）是检查错误（《[求值](evaluation.md#convert)》 第 3.3 节）；要数就用 `(else D X)` 写出 none 时用的数（见下）。最后一个参数是列表的数值函数（`any`、`all`、`minimal`）在空列表上照常求值，得 0。要处理空列表的地方显式写：`((on_main inf size) < (on_main inf size old))`（列表为空时为假）、`(if (any 1) ...)`。程序顶层开头没有上一步的输出，不是空列表（《[求值](evaluation.md#top-level)》 第 6 节）；要在空列表上求值就从空列表开始：`e = ((parse num_type "x") | (filter 0))` 之后 `(print (any 1 e))` 写 0（全局变量的类型要由定义定下，`empty` 给出的 `[a]` 定不下）。

**形状**（模块 `term` 的函数，一个项的数）：`size`（节点数）、`vars`、`depth`、`mul`（乘积数）、`bitconst`（与常数的位运算数）、`arith_in_bit`（位运算下的算术数）、`shift`、`div`。

**性质**（模块 `mba` 的函数，1 或 0；除另有说明外看一个项，在列表上写 `(on_main 0 mixed)` 等）：

| 名字 | 为 1 时 |
|---|---|
| `opaque` | 有移位、除法或 `mulhi` |
| `(minimal lim)` | 列表里某个元素被证明最小：没有更小的项与它相等（证明的限值是 `minimal_lims`；默认管线只在 `prove_minimal` 开着时问它） |
| `mixed` | 位运算下直接有算术或常数 |
| `tiny` | 至多 `tiny_size` 个节点（`mba.pipe` 里的 `@inline` 函数） |
| `fits_split` | 至多 `split_size` 个节点（同上） |
| `(replaceable lim)` | 整体有更小的 T-函数形式（`tfunc_lims`） |
| `no_leaves` | 是没有叶子的线性区域 |
| `(wide lim)` | 是叶子多于 `lim`（`region_lims`）的 `max_leaves` 个的线性区域 |
| `const_bitwise` | 有与常数的位运算 |

性质只看项本身或它的附带信息。

**带参数的函数**：
- `main` 是模块 `mba` 里的宏 `(def @inline (main l) l | (index 0))`，展开后给出 `a?`：`(main R)` 是 `R` 的第一个元素，单独作一步时是上一步输出的第一个元素；`R` 为空时是 none。`(list.index I R)` 是第 `I` 个（从 0 起）元素；`I` 为 `inf` 或超出时是 none。
- `(on_main D f R)`：模块 `mba` 里的宏 `(def @inline (on_main d f g:[term]) g | main | (case some f none d))`，`R` 第一个元素上的 `f`（`(on_main 0 size R)` 是它的大小），`R` 为空时是 `D`；不写 `R` 时读上一步的输出。
- `(else D X)`（模块 `opt` 的 `@inline` 定义 `(def @inline (else d x) (case (some v) v none d x))`，在调用处展开，照 `(else d:a x:a?) a` 用）：`X` 有值时是它，none 时是 `D`。`D` 是值参数，同所有值参数在每次调用时求值（《[函数定义](functions.md#value-params)》 第 2.1 节）。`X` 是最后一个参数：`main | (else t0)` 同 `(else t0 main)`。
- `(same r x)`（模块 `pipe`，`(same r:a? x:a?) num where a: eq`）：`r`、`x` 都有值、两个值相等时为 1（《[值、类型和管线](pipeline.md#equality-printing)》 第 5 节；`(same (main R) main)`，在 `filter` 里 `(same (main R))`，元素经 `@convert some` 当 `some`）；有一个是 none 时为 0，所以两个空列表的 `(same (main R) main)` 是 0。
- `(any C)`：有一个元素单独满足 `C`；`(all C)`：列表不空，且每个元素都单独满足（`C` 是 `a->num`）；空列表上都得 0。`(any 1)` 就是"列表不空"。

默认管线在可能为空的地方都显式处理：`repeat_then` 比较 `((any 1) && (same (index 0 old) (index 0)))`，`smaller`、`repeat_smaller` 比较 `((on_main inf size) < (on_main inf size old))`，`pipeline` 写 `(printed && (any 1) && !(same (main input) main))`。

变量（《[化简库的变量](../lang-lib/variables.md)》）作操作数时读当前绑定的值：`(if rerun_input ...)`、`(repeat (restarts - 1) later)`、`(filter (size <= split_size))`。

<a id="parenthesized"></a>
## 4. 括号里的管线

**括号里的管线**是普通的序列：给出最后一步给出的值，不管是什么类型（《[求值](evaluation.md#passing)》 第 2 节）。最后一步可以给出数（数值函数、返回数的函数，可以带运算：`a | (on_main 0 size) > 3`），在一个元素上是数，在列表上经 `map` 是 `[num]`；也可以给出文本（`(t | show)`）、项（`((parse num_type "x") | main)`）或别的值。写在哪里由检查看它给出的类型接不接得上：赋值右边 `x = (rewrite | (on_main 0 size))`、值参数 `(repeat (rewrite | (on_main 0 size)) p)`、运算符的操作数 `((rewrite | (on_main 0 size)) < (on_main 0 size))`、`def` 的值参数、`filter`、`any`、`all` 的条件。括号里有一个不在更深括号里的 `|` 时就是这种管线。

- 从上一步的输出开始运行（以值开头的 `(t | rewrite | (on_main 0 size))` 从那个值开始），各步是所在运行的步骤：读写所在运行的局部变量和参数（`((t = rewrite | (on_main 0 size)) > 0)` 之后 `t` 可读），最后的数在当时的值上算。它是一条普通的序列：前面各步的赋值对最后给出数的一步也起作用；全局变量在里面的绑定到整条管线结束为止，局部变量在里面的绑定留在所在的运行里（《[变量与作用域](variables.md#global-scope)》 第 1、5 节），所以上面的 `t` 之后可读。所以 `t` 的线性区域有 5 个叶子、`max_leaves` 是默认的 6 时，`(print "B" (t | (max_leaves = 3 | (wide region_lims main))))` 和 `n = (t | (max_leaves = 3 | (wide region_lims main))) | (print "B" n)` 都写 `B 1`。
- 在 `filter`、`any`、`all` 里对每个元素单独运行。
- `--show-passes` 照写下的样子打印：`(minimal minimal_lims ((lowbits lowbits_lims) | unshift))` 打印成这样，`((lowbits lowbits_lims) | unshift | (minimal minimal_lims))` 也照写下的样子；名字是运算符的符号的函数的调用照优先级写成中缀，不看类型。
