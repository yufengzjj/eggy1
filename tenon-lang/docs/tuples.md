# 元组

**元组**是固定个数（至少两个）的值放在一起，每个位置有自己的类型，同 Haskell 的元组。它和列表是两种值：列表是一种类型的元素的有序序列，可以重复；元组按位置存值，各位置可以是任何类型（数、文本、列表、外部值、`X?`、函数值或别的元组）。

本文件的例子都先写《[求值](evaluation.md#choosing)》 第 3.2 节的那组接点定义，和 `(def (inc n:num) n + 1)`、`(def (dbl n:num) n * 2)`。

<a id="syntax"></a>
## 1. 元组的写法和类型

- `(a, b, c)`：圆括号里用逗号隔开的值。靠逗号和调用 `(f x)`、加括号 `(a)` 区分：`(a)` 仍是加括号。
- 每个位置读作一个值，规则同赋值的右边（《[变量与作用域](variables.md#assignment-rhs)》 第 6 节）；位置的类型是检查给那个值的类型，不看写在那里的函数返回什么：
  - 字面量是它声明的类型（数是 `num`，字符串是 `text`）；
  - 元组、元组类型的参数照它们的类型；
  - 单独一个函数变量或函数参数是函数值；
  - 单独写的函数（内置函数、`def`，最多只缺最后一个参数）照《[求值](evaluation.md#bare-names)》 第 4 节读，各位置由同一个值填入（第 7 节），给出数、文本、列表、元组都一样：`3 |> (inc, dbl)` 给出 `(4, 6)`，程序顶层开头的 `(inc, 1)` 是 `(num->num, num)`（`(print (inc, 1))` 是检查错误：函数类型没有 `show`）；上一步给出列表时经接点（`map`）对每个元素运行，同单独一步（`[1, 2]` 上的 `(inc, dbl)` 给出 `([2, 3], [2, 4])`）。没有要求的类型时（单独一步、赋值的右边）同 `print` 的参数。函数的调用也一样，是一步，给出的类型由检查定，内置函数、之前定义的 `def` 和同一组的 `def` 都一样（`(def (k n:num) (w n))` 和 `w` 同组时，`(3 |> (k, 1))` 的位置 0 照 `k` 推出的结果类型）。嵌套的元组也一样；
  - 单独一个值变量或值参数是它的值（还不是任何名字的名字在这一项里有赋值绑定它时读作局部变量，否则是未知的名字，《[函数定义](functions.md#calls-closures)》 第 3 节）；
  - 运算符表达式是运算符声明的结果类型（`num`）；
  - 没写类型的参数单独写在一个位置上时，位置的类型就是参数的类型，由参数的用法推出（《[函数定义](functions.md)》）：`(def (twin n) (n, n + 1))` 的 `n` 是 `num`，`(def (sw2 u) (u, (swap u)))` 的 `u` 是 `swap` 要的 `(num, num)`，`(swap (u, 3))` 让 `u` 取 `swap` 的参数在那个位置上的类型。别处都推不出时是类型变量（`(def (wrap u) (u, 1))` 是 `(wrap u:a) (a, num)`，《[函数定义](functions.md#params)》 第 2 节）。
  - 别的是一步，从上一步的输出开始运行，给出它的值：`((inc |> dbl), 3)`。含 `|>` 的管线要加括号，`(a |> b, 1)` 报错。
- **交给参数的元组**：写出的元组交给元组类型的参数时，位置在参数的类型里是函数类型的，那里写的（除了单独的函数变量、函数参数、文本和元组）照参数的读法读（《[函数定义](functions.md#function-params)》 第 2.2 节）：位置的类型只有一个参数、结果不是函数时是读那个函数被给的值的一步（`(score ((inc * 2), 3) 5)` 里 `fs:(num->num, num)` 的位置 0 是 `inc * 2` 这个函数），别的函数类型是函数值；位置的类型是类型变量或不是函数类型时，照上面读成一个值。被调函数的签名在读的时候已知时立刻照这条读；被调的 `def` 和写调用的函数体在同一组里、那个参数在头里没写类型时，各位置照写法读成这几种，由整组的检查按参数推出的类型在那个位置上选一种，同第 2.2 节末的实参：`(def (score fs n g) g |> (h:num->num, k) = fs |> ...)` 和调用它的 `(def (again n g) g |> (score (inc, 2) n))` 同组，`fs` 推出 `(num->num, num)`，`inc` 是函数，和 `fs` 写了类型时一样。元组的类型要是参数的类型：`(f ("a", 1))` 在 `f` 取 `t:(num, num)` 时报 `f takes t:(num, num); ("a", 1) gives (text, num)`；函数类型的位置上那一步接不上时报 `a position of the tuple takes num->num; show gives text, not a num`。那一步给出的就要是位置的函数类型给出的类型，元组不记下对它的转换（不作 pure、不转换）：`fs:(num->[num], num)` 的位置 0 写 `id` 报 `a position of the tuple takes num->[num]; id gives num`，写 `(union id)`。
- 类型写成 `(num, [text])`，凡是能写类型的地方都能写：参数 `lims:(num, num, num)`、`u:(num, text)`、函数类型里、`extern` 的参数和结果。位置可以是任何类型。

<a id="reading"></a>
## 2. 读取位置

元组的位置用拆开绑定 `(a, b) = t`（第 3 节）或 `case` 的分支（`(cons (h, t))`，《[和类型、case 和类型别名](sums.md#case)》 第 4 节）读出；没有按下标取位置的写法，`tuple.index` 不是一个名字。`t` 是任何给出值的写法（变量、参数、元组、调用、括号里的管线）。每个名字的类型是元组那个位置的类型：`t` 的类型知道了（写出的类型、调用的签名、别处的用法，和先后无关）就取那个位置；同一组的函数（《[函数定义](functions.md#redefinition-recursion)》 第 6 节）的结果也一样，整组一起检查：`(def (f2 n:num) (if (n > 0) (n, (g2 (n - 1))) (n, 0) n))` 和 `(def (g2 n:num) (a, b) = (f2 n) |> a)` 不管谁先写，`f2` 是 `(f2 n:num) (num, num)`，`g2` 给出数；所以多态函数给出的元组也能读（`(def (wrap u) (u, 1))` 之后 `(a, b) = (wrap 3)` 的 `a` 是数），函数体里拆参数时名字的类型就是参数那个位置的类型（`(def (sw t:(num, text)) (a, b) = t |> b)` 是 `(sw t:(num, text)) text`）。列表的元素用内置函数 `(index i l)`（模块 `list`），下标是任何表达式，给出 `a?`。

<a id="binding"></a>
## 3. 绑定和拆开绑定

- `t = (1, u)` 绑定一个值变量，同别的值变量（《[变量与作用域](variables.md#locals)》 第 5 节）：它存元组，类型由检查定，和右边的写法无关，`t = (wrap 3)`、`t = ((wrap 3) |> id)` 都是元组 `(num, num)` 的变量。一个变量一种类型：`t = (1, 2) |> t = 3` 报 `t holds (num, num), so it cannot be bound to num: 3 gives num`。
- **拆开绑定** `(r, n) = t`：一次给每个位置起一个名字，每个名字是那个位置的类型的值变量。它说 `t` 是位置个数同名字个数的元组：`t` 的类型还没定下时（没写类型的参数），检查把它定成这么多个位置的元组，各位置的类型同别的类型一样由写出的函数类型和名字的用法推出，推不出的是类型变量：`(def (f fs) (h:num->num, k) = fs |> k)` 是 `(f fs:(num->num, a)) a`，`(def (sw fs) (a, b) = fs |> (b, a))` 是 `(sw fs:(a, b)) (b, a)`；位置是函数时要写出类型，绑定成函数变量：`(h:num->num, k) = fs`（没写时报 `position 0 of fs gives num->num, a function value: a variable holds one where its type is written, as in (h:num->num, k) = fs`）。名字个数和位置个数不同时报错（`(a, b) = (1, 2, 3) binds 2 names, but (1, 2, 3) is (num, num, num), which has 3 positions`）；名字已经存别的类型时报错（`g holds text, so it cannot be bound to num: position 1 of (1, 2) gives num`）。左边只写名字（和函数变量的类型），不嵌套；要拆里层的元组，再写一次 `(a, b) = d`。

<a id="functions"></a>
## 4. 元组作参数、结果和在管线里

- 参数可以是元组：写类型 `t:(num, num)`，或由用法推出（把它传给要元组的参数时，类型就是那个参数的类型，`(def (swap2 u) (swap u))` 推出 `u:(num, num)`；拆开绑定它时是那么多个位置的元组，第 3 节）。推断照常（《[函数定义](functions.md#params)》 第 2 节），元组类型按位置合一，没定下的位置是类型变量。元组参数和别的值参数一样（《[函数定义](functions.md#value-params)》 第 2.1 节），`@inline` 函数也可以有。
- 函数体是元组（或以元组结束）时，函数返回元组：`(def (mk n) (n + 1, n))` 的签名是 `(mk n:num) (num, num)`。返回元组的函数不带 `@inline` 时是一次运行，带 `@inline` 时在调用处的运行里给出元组。最后一个参数照常由调用填入：`(def (pair n:num g:[num]) (g, n))` 是 `(pair n:num g:[num]) ([num], num)`（不写 `n:num` 时 `n` 是类型变量），`p |> (pair 3)` 即 `(pair 3 p)`。
- **在步骤之间传递**：元组怎样在步骤之间传、接它的步骤是哪些，见《[求值](evaluation.md#passing)》 第 2、7 节；接它的调用把它直接作为最后一个参数（同函数值，《[求值](evaluation.md#partial)》 第 8 节），少写了别的参数时给出函数值（`(def (mix a:num b:num t:(num, num)) a)` 之后的 `(1, 2) |> (mix 5)` 是 `num->(num, num)->num`）：`p |> (pair 3) |> fst`（`(def (fst t:([num], num)) (g, n) = t |> g)`）、`(mk 2) |> swap |> sum`，`(def (f a) (mk a) |> (print a) |> swap)`。原样传下元组的步骤（`print`、`assert`、赋值）的参数和右边里没写最后一个参数的调用拿到这个元组，照接点的规则接，接不上时是函数值，照常报错（`p |> (pair 3) |> (print inc)` 报 `print writes inc: num->num has no show: function values have no impls`）。
- 管线以给出元组的一步结束（或之后只有原样传下它的步骤）时，整条管线给出这个元组（顶层语句、函数体、`t = (... |> (mk 3))`）；要列表的地方经 `@convert one` 成为只含它的列表（《[求值](evaluation.md#convert)》 第 3.3 节）。括号不特殊：括号里给出元组的管线也是元组，写在哪里都一样：`(a, b) = ((mk 8) |> (print "x"))`、`t = ((mk 1) |> k = 7)`、`((1, 2) |> (print "a"))`。
- 打印照写下的样子：`(mk a) |> (print a) |> swap`。

<a id="printing"></a>
## 5. 打印

`print` 把元组写成 `(v1, v2, ...)`，每个值照 `print` 的写法（列表写成 `[a, b, ...]`；带函数值的元组不能写出，《[trait 和实现](traits.md#builtin-traits)》 第 7 节）：`(print (1, (list.one 2), "a"))` 打印 `(1, [2], a)`。程序的结果可以是元组。
