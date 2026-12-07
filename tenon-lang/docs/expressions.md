# 表达式

运算符表达式怎样读、各运算给出什么、数值函数和括号里的管线。表达式里没写最后一个参数的调用读什么值见《[求值](evaluation.md#reading-expressions)》 第 3.4、5 节；`eq`、`ord`、`arith` 这些 trait 见《[trait 和实现](traits.md#builtin-traits)》 第 7 节。

本文件的例子都先写《[求值](evaluation.md#choosing)》 第 3.2 节的那组接点定义，再写下面几行：

```
(def (inc n:num) n + 1)
l = (list.concat (list.one 1) (list.one 2))     # [1, 2]
keep = 2
(def (big n:num) n > keep)
```

<a id="operators"></a>
## 1. 运算符表达式

- **运算符表达式是写成中缀或前缀的调用**：`a OP b` 是看得见的、名字为 `OP` 的中缀函数的调用，`OP a` 是名字为 `OP` 的 `@prefix` 函数的调用，按一般的名字查找（《[名字和模块](modules.md#lookup)》 第 4 节）；中缀还是前缀看位置和空白，结合和级别看看得见的 `(infix ...)`、`(prefix ...)` 声明（《[词法和语法](syntax.md#precedence)》 第 5、7 节），和类型无关。登记的源和程序都能定义运算符名的函数、写声明。核心不知道任何运算符的意思，std 的都是模块 `num` 写的函数，声明是 `(infix left 1 ||)`、`(infix left 2 &&)`、`(prefix 3 !)`、`(infix none 4 == != < <= > >=)`、`(infix left 5 + -)`、`(infix left 6 * /)`、`(prefix 7 -)`：
  - `==`、`<` 和 `<=`、`+ - * /` 和前缀的 `-` 是 trait `eq`、`ord`、`arith` 的方法（《[trait 和实现](traits.md#builtin-traits)》 第 7 节），两个操作数是同一类型的值，类型由检查给，调用要那个类型的实现；类型不同报 `"x" < 3 has operands of two types: text and num`；
  - `!= > >=` 是 `@inline` 定义：`(def @inline (!= x y) !(x == y))`、`(def @inline (> x y) y < x)`、`(def @inline (>= x y) y <= x)`，即 `a != b` 是 `!(a == b)`，`a > b` 是 `b < a`，`a >= b` 是 `b <= a`；操作数仍按写下的先后求值，照写下的样子打印，报错说写下的调用和操作数，不带 `in @inline` 的前缀；
  - `!` 是 `num` 上的普通 `extern`，写在操作数前：`(extern @prefix @rust ... @pure (! a:num) num)`（条件是数）；
  - `&&`、`||` 是 `if` 上的 `@inline` 定义：`(def @inline (&& a b) (if (a == 0) 0 (if b 1 0 a) a))`、`(def @inline (|| a b) (if (a == 0) (if b 1 0 a) 1 a))`，`a` 是数，`b` 是函数参数（下面）；短路来自 `if` 只运行选中的分支，核心没有短路的规则。`a && b && c` 是 `(a && b) && c` 两次调用，`||` 同。

  这些方法和 `extern` 的代码都是 std 登记的有类型宿主函数（`tenon_lang::std::num::add`、`not` 这样，《[语言的模块](std.md#rt)》 第 1.2 节），调用同别的内置函数一样，按项声明的 Rust 路径。核心不知道任何运算：进程里参数和结果都是字的宿主函数经通用的字快路径直接在字上算（《[宿主怎样登记](host.md)》 第 3 节），编译成 Rust 的代码直接调用那个函数。

  操作数的读法照参数的类型（《[函数定义](functions.md#params)》 第 2 节）：值参数的实参在调用处求一次值；`&&`、`||` 后面的操作数是函数参数，读所在这一步的值，不管函数体给它什么（《[求值](evaluation.md#operator-reading)》 第 5 节）。所以表达式里单独写的没写类型的参数是值参数，类型由检查给，只用比较、算术的参数的签名带约束（`(def (lt m n) m < n)` 是 `(lt m:a n:a) num where a: ord`，`(def (add m n) m + n)` 是 `(add m:a n:a) a where a: arith`），字面量定下类型（`(def (f n) n + 1)` 是 `(f n:num) num`），读的时候不定类型。运算符表达式给出它的函数的结果。操作数里没写最后一个参数的调用读什么（上一步的输出、每个元素、函数参数被给的值），见《[求值](evaluation.md#operator-reading)》 第 5 节。
- 运算符表达式写在哪里都是一个值：一步（给出它的值）、值参数的实参、函数类型的位置（读那个函数被给的值的一步，《[求值](evaluation.md#operator-reading)》 第 5 节）、赋值的右边。读法只看位置的类型是不是函数类型，不看要的是不是数（《[函数定义](functions.md#params)》 第 2 节）。
- 值参数（`list.index` 的下标、`else` 的默认值）在调用时、函数运行之前求值（《[函数定义](functions.md#value-params)》 第 2.1 节）。
- **条件**是给出一个字载体（`word`）的值的函数，非 0 为真：`filter`、`any`、`all` 的参数、`if` 的条件、`&&`、`||` 的函数操作数。核心只看载体，不按名字认 `num`：宿主可以登记载体为 `word` 的类型，给出它的函数同样能作条件；宿主函数把这样的参数取成 `Cond`（只看真假）或 `Step`（要那个值），由它的 Rust 签名定（《[宿主怎样登记](host.md)》 第 7 节）。

<a id="arithmetic"></a>
## 2. 运算：算术、比较和逻辑

| 运算 | 规则 |
|---|---|
| `a + b`、`a - b`、`a * b` | 模 2^64 回绕：`0 - 1` 是 `18446744073709551615`，`18446744073709551615 + 1` 是 0 |
| `-a` | 0 减 `a`，回绕：`-1` 是 `18446744073709551615`，`-0` 是 0 |
| `a / b` | 向下取整；`b` 为 0 时得最大的数 `18446744073709551615`（各位全 1，同 RISC-V） |
| `a < b`、`a > b`、`a <= b`、`a >= b` | 两边是同一类型的值，照它的类型的 `ord` 的实现比较（`<`、`<=` 是它的方法，`a > b` 读作 `b < a`，`a >= b` 读作 `b <= a`）：数从小到大，文本逐个字节、前缀在前，元组按位置的字典序，别名照 `@derive ord` 或写出的实现；类型没有 `ord` 报错（《[trait 和实现](traits.md#builtin-traits)》 第 7 节） |
| `a == b`、`a != b` | 两边是同一类型的值，照它的类型的 `eq` 的实现比较（`==` 是 trait `eq` 的方法，`a != b` 读作 `!(a == b)`，《[trait 和实现](traits.md#builtin-traits)》 第 7 节）：数、文本照值，列表、元组逐个比，别名照 `@derive eq` 或写出的实现，外部值照登记它的库写的实现，两边是 `X?` 时都是 none 为相等，none 和任何值不等（`!=` 相反）；两边类型不同报错（`"x" == 3 compares text and num`），同其他 trait 的方法，一边是 `X?`、另一边是 `X` 也是类型不同，提示写出 `X`：`o == 3` 报 `o == 3 compares num? and num: write (else D o)`，类型没有 `eq` 报错（`(a 1) == (a 1): t has no eq: ...`，函数值没有） |
| `!a` | `a` 为 0 时得 1，否则得 0 |
| `a && b`、`a \|\| b` | 得 1 或 0；从左到右，结果确定后不再求后面的操作数 |

上面 `+ - * /` 和前缀 `-` 的规则是 `num` 的 `arith` 的实现；std 的别的整数类型 `u8 u16 u32 i8 i16 i32 i64` 同样回绕，只是模 2^n，`/` 向 0 截断，除以 0 得全 1（有符号的是 -1），最小值除以 -1 得最小值，有符号的按有符号比较；`f64`、`f32` 的照 IEEE 754（除以 0 得 `inf`、`-inf` 或 `nan`，不是错误；前缀的 `-` 只翻转符号，`-0.0` 是负零；和 `nan` 比较时 `== < <= > >=` 得 0，`!=` 得 1；`f32` 每次运算按单精度舍入，《[语言的模块](std.md#num)》 第 5 节）；`! && ||` 只收 `num`。这些函数声明、定义在模块 `num`（`tenon-lang/src/std/num.tn`）。操作数是值参数，不经接点：`[num]` 没有 `ord`、`arith`，给它报错（`l < l` 报 `l holds [num], not a num`，《[求值](evaluation.md#convert)》 第 3.3 节）；两个操作数的类型不同报 `1 + "x" has operands of two types: num and text`。

<a id="numeric-functions"></a>
## 3. 数值函数、else、same、any 和 all

数值函数（给出数的函数）每次调用时现算，什么都不存。数值函数交给它的值经接点（《[求值](evaluation.md#junctions)》 第 3 节）：最后一个参数是 `num` 的数值函数在列表上经 `map`，得 `[num]`（`l |> inc` 是 `[2, 3]`，`l |> big` 是 `[0, 0]`），所以在要 `num` 的地方（条件、运算符的操作数、`num` 参数、存 `num` 的全局变量的右边）给它列表是错误，要写出元素。那组接点不给 `X?` 写接点，`num?`（`list.index` 给出的）不交给要 `num` 的函数：要它带的值写 `else` 或 `case`（`(list.index 1 l) |> (case some inc none 0)` 给出 3）。`num?` 给要 `num` 的地方（运算符的操作数，`==`、`!=` 也是，条件、`num` 参数、存 `num` 的全局变量）是检查错误（《[求值](evaluation.md#convert)》 第 3.3 节）；要数就用 `(else D X)` 写出 none 时用的数（见下）。最后一个参数是列表的数值函数（`any`、`all`）在空列表上照常求值，得 0。要处理空列表的地方显式写：`((else 0xffffffffffffffff (index 0)) < (else 0xffffffffffffffff (index 0 old)))`（列表为空时为假）、`(if (any 1) ...)`。程序顶层开头没有上一步的输出，不是空列表（《[求值](evaluation.md#top-level)》 第 6 节）；要在空列表上求值就从空列表开始：`e = (l |> (filter 0))` 之后 `(print (any 1 e))` 写 0（全局变量的类型要由定义定下，`empty` 给出的 `[a]` 定不下）。

**带参数的函数**：
- `(list.index I R)` 是 `R` 的第 `I` 个（从 0 起）元素，给出 `a?`；`I` 超出时是 none。不写 `R` 时读上一步的输出：`(index 0)` 是上一步输出的第一个元素。
- `(else D X)`（模块 `opt` 的 `@inline` 定义 `(def @inline (else d x) (case (some v) v none d x))`，在调用处展开，照 `(else d:a x:a?) a` 用）：`X` 有值时是它，none 时是 `D`。`D` 是值参数，同所有值参数在每次调用时求值（《[函数定义](functions.md#value-params)》 第 2.1 节）。`X` 是最后一个参数：`(index 0) |> (else 7)` 同 `(else 7 (index 0))`。
- `(same r x)`（模块 `pipe`，`(same r:a? x:a?) num where a: eq`）：`r`、`x` 都有值、两个值相等时为 1（《[值、类型和管线](pipeline.md#equality-printing)》 第 5 节；`(same (index 0 R) (index 0))`，在 `filter` 里 `(same (index 0 R))`，元素经 `@convert some` 当 `some`：`l |> (filter (same (index 0 l)))` 是 `[1]`）；有一个是 none 时为 0，所以两个空列表的第一个元素 `(same (index 0 R) (index 0))` 是 0。
- `(any C)`：有一个元素单独满足 `C`；`(all C)`：列表不空，且每个元素都单独满足（`C` 是 `a->num`）；空列表上都得 0。`(any 1)` 就是"列表不空"：`(print (any (id > 1) l) (all (id > 1) l) (any 1 l))` 写 `1 0 1`。

变量作操作数时读当前绑定的值：`l |> (filter (id <= keep))` 在 `keep = 1` 时是 `[1]`。语言的模块的函数见《[语言的模块](std.md)》，宿主登记的库的函数见各库的文档。

<a id="parenthesized"></a>
## 4. 括号里的管线

**括号里的管线**是普通的序列：给出最后一步给出的值，不管是什么类型（《[求值](evaluation.md#passing)》 第 2 节）。最后一步可以给出数（数值函数、返回数的函数，可以带运算：`l |> (else 0 (index 0)) > 3`），在一个元素上是数，在列表上经 `map` 是 `[num]`（`l |> (inc |> inc)` 是 `[3, 4]`）；也可以给出文本（`(t |> show)`）、列表或别的值。写在哪里由检查看它给出的类型接不接得上：赋值右边 `x = (inc |> inc)`、值参数 `(list.index (inc |> inc) l)`、运算符的操作数 `((inc |> inc) < inc)`、`def` 的值参数、`filter`、`any`、`all` 的条件（`l |> (filter ((inc |> inc) > 3))` 是 `[2]`）。括号里有一个不在更深括号里的 `|>` 时就是这种管线。

- 从上一步的输出开始运行（以值开头的 `(t |> inc |> inc)` 从那个值开始），各步是所在运行的步骤：读写所在运行的局部变量和参数（`((t = inc |> inc) > 0)` 之后 `t` 可读），最后的数在当时的值上算。它是一条普通的序列：前面各步的赋值对最后给出数的一步也起作用；全局变量在里面的绑定到整条管线结束为止，局部变量在里面的绑定留在所在的运行里（《[变量与作用域](variables.md#global-scope)》 第 1、5 节），所以上面的 `t` 之后可读：`3 |> ((t = inc |> inc) > 0) |> (print t)` 写 4。所以 `(print (3 |> big) "B" (3 |> (keep = 5 |> big)))` 写 `1 B 0`，`3 |> n = (keep = 5 |> big) |> (print "B" n)` 写 `B 0`。
- 在 `filter`、`any`、`all` 里对每个元素单独运行。
- 打印程序时照写下的样子写：`(f ((g x) |> h))`、`((g x) |> h |> f)` 各照写下的样子；名字是运算符名的函数的调用写成中缀或前缀，照打印处看得见的声明加括号（《[词法和语法](syntax.md#fixity)》 第 7 节），不看类型。
