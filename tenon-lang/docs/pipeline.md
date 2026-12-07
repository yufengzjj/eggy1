# 值、类型和管线

值有哪些种、类型怎样写和比较：列表、`X?`、外部类型、相等和打印，以及管线和赋值的语义。值怎样在步骤之间传、经接点交给下一步见《[求值](evaluation.md)》；元组、和类型各见《[元组](tuples.md)》、《[和类型、case 和类型别名](sums.md)》。

<a id="values"></a>
## 1. 值和类型

- 值的类型：外部类型（语言的 `num`（数，模块 `num`）、`text`（文本，模块 `io`），和宿主登记的；第 4 节）、列表 `[X]`、`X?`（`X` 的一个值或 none，模块 `opt` 的别名 `(opt X)` 的写法）、元组 `(A, B, ...)`、和类型 `<TAG: A | ...>`（和它的别名，如 `(list num)`，《[和类型、case 和类型别名](sums.md)》）、函数类型 `A->B`。类型可以套：`[[num]]`、`[(num, text)]`、`([text], num)`。
- 每一步拿到一个值，给出另一个值（《[求值](evaluation.md#passing)》 第 2 节）。

<a id="lists"></a>
## 2. 列表 `[X]`

- **列表**（`[X]`）是有序序列，元素可以是任何一种类型，一个列表的元素类型相同；`[X]` 是模块 `list` 的外部类型 `(array X)` 的写法（声明 `(foreign @brackets (array a) seq)`，载体 `seq`，第 4 节），两种写法是同一个类型，读和打印都写 `[X]`；不去重，可以重复，第一个元素在最前。列表可以是空的，空列表是值 `empty`（类型 `[a]`）。空列表照常往下传，各步骤遇到空列表时怎么办，见《[表达式](expressions.md#numeric-functions)》 第 3 节和各函数的说明（《[语言的模块](std.md#list)》 第 3、4 节）。

<a id="opt"></a>
## 3. `X?`：一个值或 none

- **`X?`** 是模块 `opt` 的别名 `(type @postfix @default else (opt a) <none | some: a>)` 的写法：`(opt X)` 和 `X?` 是同一个类型，读和打印都写 `X?`（`X` 是函数类型时加括号，`(num->num)?`），签名、报错里写 `text?`、`num?`、`a?`（《[和类型、case 和类型别名](sums.md#aliases)》 第 2 节的 `@postfix`）。它的值是这个和的值：有值时是带着那个值的标签 `some`，没有时是不带值的标签 `none`；`some`、`none` 是模块 `opt` 的构造子，每个程序都看得见。列表的元素（`(list.index i l)` 给出的）是 `X?`。`X??` 是 `(opt (opt X))`，和 `X?` 不同：它的值 `some none` 不是 none。和类型按结构比较，所以结构相同的别的别名（`(type (maybe a) <none | some: a>)` 的 `(maybe num)`）也是 `num?`，只是照它自己的名字打印；核心和模块 `opt` 不给它写接点（有值才调用、作成 `some` 这类做法由库或程序的 `@junction`、`@convert` 定义给出，《[求值](evaluation.md#junctions)》 第 3 节；第 3.2 节的那组只写 `@convert some`），`case` 照拆和类型的值拆它（《[和类型、case 和类型别名](sums.md#case)》 第 4 节）。

<a id="foreign"></a>
## 4. 外部类型

**外部类型**是语言和宿主登记的源声明的类型（《[语言的模块](std.md#foreign-declarations)》 第 1.1 节）：语言的 `num`（模块 `num`，载体 `word`）、`f64`（模块 `num`，载体 `float`）、`text`（模块 `io`，载体 `str`）、`array`（模块 `list`，载体 `seq`，列表 `[X]`），和宿主登记的（宿主的 Rust 值的载体是 `obj`）。语言按载体存、传、放进列表，不知道值的意思，相等和写法由声明它的源给的实现定（第 5 节）。`num`、`text` 的读法（表达式、文本，《[表达式](expressions.md)》）仍按这两个类型定。

- **字面量的类型**由 `(literal ...)` 项给（《[词法和语法](syntax.md#literals)》 第 8 节），不由外部类型的声明标出：语言的源写 `(literal integer num)`（不带后缀的整数是 `num`，值直接用）、`(literal float f64)`（不带后缀的浮点数是 `f64`，值直接用）和 `(literal string text io.of_literal)`（字符串是 `text`，程序开始时由 `io.of_literal` 转换）。看不见绑定时写这种字面量是检查错误：`no (literal integer ...) is visible: 3 has no type`（字符串同样）。
- **`[X]` 的写法**由外部类型的声明的属性 `@brackets` 标出：`[X]` 读成带 `@brackets` 的类型给参数 `X` 的类型，这个类型打印成 `[X]`。语言的源写 `(foreign @brackets (array a) seq)`（模块 `list`），所以 `[X]` 就是 `(array X)`，两种写法都能读。带 `@brackets` 的类型载体是 `seq`，所以恰好一个参数；所有登记的源里至多一个类型带它（`@brackets is declared on array and on vec: one type has it`、`w: @brackets needs the carrier seq; found obj`）；别的属性报 `unknown attribute @integers; known: @brackets`。
- **`X?` 的写法**由别名的属性 `@postfix` 标出，`@default F` 只用于提示（语言的源写 `(type @postfix @default else (opt a) ...)`），见《[和类型、case 和类型别名](sums.md#aliases)》 第 2、7 节。
- 外部类型可以带**类型参数**：登记成 `(foreign (table k v) obj)` 的 `table` 有两个参数，写类型时给出各个参数，写在括号里，参数之间用空白隔开：`(table num text)`、`[(table num text)]`、`(table num text)?`、`(table (table num text) [num])`。参数是任何类型，函数类型要加括号：`(table (num->num) num)`。不带参数的外部类型照旧写名字（`num`；`(num)` 是分组，同 `num`）。类型名不属于模块，哪个登记的源声明的，每个程序都看得见。
- 参数的个数要和登记的一样，写错时报：`table has 2 type parameters, as in (table k v); found (table num)`；只写名字 `table` 也是这条（`found table`）；`num has no type parameters; found (num text)`。在参数的注解里报成 `type (table num) of parameter t: table has 2 type parameters, ...`。
- **类型相同**要名字相同、各个参数都相同：`(table num num)` 和 `(table num text)` 是不同的类型，参数不变（没有协变、逆变）。推断按名字和各个参数合一（同元组按位置合一，《[元组](tuples.md)》），参数可以是类型变量：核心和宿主的声明可以写 `(extern (put k:a v:b t:(table a b)) (table a b))`，`def` 的签名照常由推断给出并泛化（`(def (twice k v t) t |> (put k v) |> (put k v))` 是 `(twice k:a v:b t:(table a b)) (table a b)`）。参数不同的类型接不上时报的是两边的类型（`... gives (table num num); f takes t:(table num text)`）。
- 在接点上，外部类型的值（带不带参数）同 `num`，由程序读入的接点定义接（《[求值](evaluation.md#junctions)》 第 3 节）：用第 3.2 节的那组定义时给列表参数经 `@convert one` 成为只含它的列表，`[X]` 给它时经 `map` 对每个元素调用。
- **打印**：类型照写法打印，带参数的写成 `(table num text)`，读回来是同一个类型（签名、报错都这样写）；报错里说一个值时，不带参数的写 `a num`，带参数的写类型 `(table num text)`。
- `(foreign ...)` 只能写在语言和宿主登记的源里，写在别处报 `foreign types are only declared by the sources the language and the host register`。

<a id="equality-printing"></a>
## 5. 相等和打印

- **相等**按类型的 `eq` 的实现（《[trait 和实现](traits.md#builtin-traits)》 第 7 节）：`num`、`text` 按值，列表、元组、`X?` 逐个位置比较（none 只等于 none），别名的值照 `@derive eq`（按标签和带的值）或写出的实现，外部值由登记它的库给实现（宿主的外部类型可以没有）；函数值没有相等。实现标了 `@structural` 的（std 的 `num`、`text`、列表、`X?` 的 `eq`，宿主的外部类型的按 `Foreign::same` 比的）、derive 的、元组的，所带的也是时，运行时直接比较值的载体，不运行方法；别的照实现的方法（《[trait 和实现](traits.md#builtin-traits)》 第 2、7 节）。`distinct`、`first`、`same` 要元素相等，它们的声明带 `where a: eq`（《[语言的模块](std.md#declarations)》 第 1 节），用在没有 `eq` 的类型上是检查错误。
- **打印**（`print`、程序的值）：列表写成 `[a, b, ...]`，空列表 `[]`，`X?` 的值有值时写那个值、没有时写 `none`（`show a?` 的实现，不照构造的写法），外部值由登记它的库写，元组写成 `(v1, v2)`，别名的值照它的 `show`（`@derive show` 照构造的写法：`nothing`、`(just 3)`）；`X?` 的结构的别名用 `show a?` 的实现，同 `X?`。写出同样只有标了 `@structural` 的实现（`text` 的，宿主的按 `Foreign::show` 写的）、derive 的、元组的按载体直接写，`num`（`inf`）、列表、`X?` 的照它们的方法写。函数值不能打印，也不能作程序的值，含函数值的值也一样（检查报错，《[trait 和实现](traits.md#builtin-traits)》 第 7 节）。

<a id="pipeline"></a>
## 6. 管线和赋值

**管线**是一串步骤（`a |> b |> c`），`|>` 和 `|>` 之间可以是任何表达式。最后一个参数怎样填入、值怎样在步骤之间传、一个值怎样交给一个函数，见《[求值](evaluation.md)》 第 1 至 3 节。

赋值（`x = e`）求 `e`（`e` 里没写最后一个参数的调用由上一步的输出填入），在**这一步之后的部分**里绑定 `x`；赋值自己没有值，同 `let x = e in rest` 的绑定（后面的管线是它的作用域），把收到的值原样传下去（《[求值](evaluation.md#passing)》 第 2 节）；`x` 是全局变量时 `e` 是这个变量的类型的值参数（存数的变量就是给出数的表达式），局部变量时 `e` 是一步，`x` 存它给出的值，类型是检查时 `e` 的类型；全局变量的类型由它的定义定（《[变量与作用域](variables.md#locals)》 第 5、6 节）。开关也是这样赋值的变量（`use_cache = 0`，《[变量与作用域](variables.md#switches)》 第 4 节）。语义：

```
f |> rest       ≡  先 f，再 rest                  （复合）
x = e |> rest   ≡  在 x = e 之下运行 rest          （绑定）
```

同 Haskell 的 do 块：`do { f; let x = e; rest }` 里的 `let` 不是函数，作用到块尾。由此得出：序列是作用域（《[变量与作用域](variables.md#global-scope)》 第 1 节）；赋值作最后一步时绑定没人读（《[检查与警告](errors.md)》的警告"绑定了却从不读"）。

检查时每一步给出一个类型：调用给出它的签名经这个接点的结果（《[求值](evaluation.md#junctions)》 第 3 节），原样传下收到的值的步骤（`print`、`assert`、赋值、没有结果的函数）给出那个值的类型。核心函数的签名带类型变量（`id` 是 `(id x:a) a`），每个调用处各自实例化，所以一个元素流过 `id` 还是那个元素。`def` 的函数体按它的参数检查，没写类型的参数和结果的类型由函数体推出（《[函数定义](functions.md#params)》 第 2 节）。运行前每个值的类型和每个接点用的定义都已定下。
