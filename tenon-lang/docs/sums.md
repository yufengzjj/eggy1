# 和类型、case 和类型别名

**和类型**的值是几个选项之一：每个选项有一个**标签**，可以带一个值。`case` 按标签把值拆开。**类型别名** `(type NAME STRUCT)` 给一个和类型起名字：标签的构造子由它给出，打印用它的名字，递归的类型也只能由它写出。

本文件的例子都先写《[求值](evaluation.md#choosing)》 第 3.2 节的那组接点定义，和 `(def (inc n:num) n + 1)`。

```
(type (list a) <nil | cons: (a, (list a))>)
(type result <ok: num | err: text>)

(def (unwrap d x) x |> (case (some v) v none d))            # (unwrap d:a x:a?) a
(def (sum l) l |> (case nil 0 (cons (h, t)) h + (sum t)))   # (sum l:(list num)) num

(sum (cons (1, (cons (2, nil)))))                          # 3
(some 3) |> (unwrap 0)                                      # 3
3 |> some |> (case some inc none 0)                          # 4
```

`X?` 是模块 `opt` 的别名 `(type @postfix @default else (opt a) <none | some: a>)` 的写法（第 2 节的 `@postfix`），每个程序打开 `opt`，所以上面的 `some`、`none` 是它的标签：`(opt num)` 和 `num?` 是同一个类型，`case` 拆 `(list.index 0 l)` 给出的值，`(some 3)` 能给要 `num?` 的地方。结构相同的别的别名（`(type (maybe a) <none | some: a>)`）也是这个类型：`eq` 和 `show` 的实现（`3`、`none`）都按结构对它成立，只是打印照它的名字写 `(maybe num)`。这一节的例子在 `tests/lang/eval-sum.tn`、`infer-sum.tn`、`parse-sum.tn`、`eval-opt.tn` 里运行。

<a id="sum-types"></a>
## 1. 和类型的写法和比较

- 写法：`<TAG | TAG: TYPE | ...>`，写在任何能写类型的地方（参数的注解、函数变量的类型、`extern` 的参数和结果、别名的右边）。`TAG` 是一个名字（不带 `.`，不是 `_`），`: TYPE` 是这个选项带的值的类型；带几个值时写元组（`cons: (a, (list a))`），不带值的选项只写标签。`:` 后面的类型读到下一个 `|>` 或 `>`：`->` 比 `|>` 紧，`<f: num->num | off>` 的 `f` 带一个函数。和可以嵌套（`<x: <y | z>>`），后面可以接 `?`（`<a | b>?`，`X?` 的一种）。
- 至少一个标签（`<>` 报 `a sum has one or more tags: <>`），一个和里标签不重复（`tag a appears twice in <a | a>`）。
- `>` 后面紧接 `=` 时两个字符读成一个记号 `>=`：`y:<a | b>= 3` 报 `write a space between > and =`。表达式里的 `<`、`>` 仍是比较，只有类型的位置把 `<` 读成和。
- **按结构**：两个和是同一个类型，当且仅当标签相同、每个标签带不带值和带的值的类型都相同。**标签的顺序无关**：`<some: a | none>` 和 `<none | some: a>` 是同一个类型。所以两个模块各自定义的结构相同的别名是同一个类型，值可以互相传递。
- 打印：从别名来的类型照别名写（`(list num)`、`(list text?)`、`result`），带 `@postfix` 的别名写成 `X?`（`num?`、`(num->num)?`），别名名照《[名字和模块](modules.md#printing-names)》 第 6 节写最短的读得回的写法；直接写出的和照标签名的顺序写：`<err: text | ok: num>`。

<a id="aliases"></a>
## 2. 类型别名：@derive、@postfix、递归类型

```
(type NAME STRUCT)                 # 不带参数
(type (NAME a b ...) STRUCT)       # 带参数：不同的单个小写字母
(type @derive eq @derive show (NAME a ...) STRUCT)   # 带生成的 eq、show 的实现
(type @postfix (NAME a) <TAG | TAG: a>)             # X? 的写法（语言的 opt）
(type @default F (NAME a) STRUCT)                   # 要带的值的地方给它时提示写 (F D X)，第 7 节
```

- 写法照外部类型的 `(foreign (table k v) obj)`。`STRUCT` 是一个和类型（这一步里别名只给和起名字：`(type pair (num, num))` 报 `a type alias names a sum <...>; (num, num) is no sum`）。参数是这一项右边的类型变量，这是程序唯一能写类型变量的地方；右边其他的单个字母是未知的类型（`unknown type b in (type (t a) <x: b>)`）。
- **`@derive`** 写在 `(type` 之后，给别名生成写出的 trait 的实现，能写的是 `eq`、`ord`、`show`（《[trait 和实现](traits.md#derive)》 第 8 节）；不写的别名的值不能比较、不能写出。
- **`@postfix`** 写在 `(type` 之后，标出 `X?` 写的别名：`X?` 读成这个别名给参数 `X`，它的类型打印成 `X?`（签名、报错里照写 `num?`、`a?`）。读入的所有模块里至多一个别名带它，同外部类型的 `@integers`（《[值、类型和管线](pipeline.md#foreign)》 第 4 节）：语言的模块 `opt` 写 `(type @postfix @default else (opt a) <none | some: a>)`，读任何签名之前读好；别的再写报 `@postfix is declared on opt and on maybe: one type has it`，写两次报 `a type has @postfix once`。它有一个参数，名字是两个标签的和，一个带这个参数、一个不带值。它只管写法：`X?` 的值怎样在步骤之间交给下一步，由程序和库的 `@junction`、`@convert` 定义给出（《[求值](evaluation.md#junctions)》 第 3 节），核心不按名字认。**`@default F`** 见第 7 节。别的属性报 `unknown attribute @derived of a type; known: @derive @postfix @default`。
- **用别名**照外部类型的写法：带参数的写在括号里，`(opt num)`（就是 `num?`）、`[(list text)]`、`(list (num, text))`；不带参数的只写名字 `result`。参数个数不对报 `opt has 1 type parameter, as in (opt a); found (opt num text)`（只写 `opt` 时 `found opt`），`result has no type parameters; found (result num)`。
- 别名是顶层的一项，任何源都可以写（也包括语言和宿主登记的源）。它属于所在的模块：名字是**类型名**，和函数、变量、模块名分开（`(type cons ...)` 和标签 `cons` 不冲突），查找同函数名：不带模块的 `list` 在本模块和打开的模块里找，几个模块都有时报歧义，写 `m.list`；程序可以定义自己的 `opt`，之后不带模块写 `opt` 报 `opt is ambiguous: program.opt and opt.opt are both visible; write one of them`。别名不能和外部类型（`num`、`text` ……）同名（`type num is a foreign type`），一个模块里不能定义两次（`type maybe is defined twice in module program`），不能重新定义。
- **用在后面**：一个别名的右边只能用它前面的项定义的别名（`(type t <x: u>)` 在 `(type u ...)` 之前报 `unknown type u in (type t <x: u>)`），所以别名之间不能互相递归。别的项（`def`、语句、变量的定义）用的别名和标签也要在它前面定义：`(type ...)` 之后的每一项都排在它后面读（《[程序](program.md#program)》 第 1 节）。
- **递归**：别名的右边可以引用它自己，这时它是一个**递归类型**（同构递归）。引用要写成它自己的参数原样（`(list a)`，不能是 `(tree (a, a))`：`tree refers to itself as (tree (a, a)); a recursive type refers to itself with its parameters as written: (tree a)`），要在和里面（`(type t t)` 报 `t refers to itself outside a sum: (type t t)`），而且至少一个标签不经过自己就有值（`(type s <a: s>)` 报 `s has no finite value: some tag must carry no s`；函数、`num`、`text`、外部类型、列表、`X?` 都算有值，元组要每个位置有值，和要有一个标签有值）。递归类型和它展开一层的样子不是同一个类型，但程序写不出展开的样子，也看不出折叠和展开：构造子的参数是展开一层的类型、结果是递归类型，`case` 给分支的也是展开一层的类型。另一个别名可以带着它（`(type (rose a) <rose: (a, (list (rose a)))>)`）。
- 打印程序时，程序定义的别名照写下的样子写在 `def` 之前。

<a id="tags"></a>
## 3. 标签和构造子

- 别名的每个标签是所在模块的一个**函数**（构造子），全名是 `模块.标签`：`(type (maybe a) <nothing | just: a>)` 写在模块 `m` 里就定义了 `m.nothing`、`m.just`；语言的 `(type @postfix (opt a) <none | some: a>)` 定义了 `opt.none`、`opt.some`，每个程序都看得见。查找、全名、打开、歧义同别的函数（《[名字和模块](modules.md#lookup)》 第 4 节）：两个看得见的模块都有 `just` 时报 `just is ambiguous: program.just and opt2.just are both visible; write one of them`，写 `opt2.just`；程序自己的别名有标签 `some` 时，不带模块写 `some` 同样有歧义（`program.some and opt.some`）。一个模块里名字不重复：两个别名不能有同名的标签，标签不能和函数、变量、`def` 同名（`just is defined in module program as a tag of other and as a tag of maybe`、`... as a tag of maybe and as a def`），也不能重新定义。局部变量和参数不能用标签的名字。
- 构造子的签名由别名给出：带值的标签取一个参数 `v`，不带值的标签没有参数，同 `empty`：

  ```
  (some v:a) a?
  (none) a?
  (cons v:(a, (list a))) (list a)
  (ok v:num) result
  ```

  所以构造全按调用的规则（《[求值](evaluation.md#missing-args)》 第 1、4、8 节）：`(some 3)` 写全；`x |> some`、`x |> (some)` 由上一步的输出填入；单独的 `some` 没有上一步的输出时是函数值 `a->a?`，可以存进函数变量（`f:num->(opt num) = some`，类型写作 `num->num?`）、传给函数类型的参数；`none` 是一个值，写在哪里都一样。带元组的写 `(cons (1, nil))` 或 `(1, nil) |> cons`。
- 接点照常（《[求值](evaluation.md#junctions)》 第 3 节）：`ok` 的参数是 `num`，`[num] |> ok` 经 `map` 对每个元素调用，给出 `[result]`；`some` 的参数是类型变量，`[num] |> some` 在 `apply`、`map`、`keep_some` 之间分不出，报 `some gets [num] by @junction apply and @junction keep_some and @junction map alike: write the type it takes`，写 `(some l)`。没有接点接得上时（`"a" |> ok`）是构造子的函数值；写出的参数类型不对时同一般的调用报错：`ok takes v:num; here it gets a text: (ok v:num) result`。
- 标签要由别名声明：直接写出的和（`r:<ok: num | err: text>`）没有自己的构造子，它的值由结构相同的别名的构造子造出。
- 这一步里标签不能带函数（`<f: num->num | off>` 报 `tag f carries a function, which a tag does not carry yet: ...`）。

<a id="case"></a>
## 4. case

```
(case PAT BODY PAT BODY ... [_ BODY] [X])
```

`case` 是语言的形式（同 `def`、`import`；`case`、`type` 是保留字），不属于模块。

- **被拆的值**是它的最后一个参数：`case` 后面的项每两个一个分支，项数是奇数时最后一项是 `X`（写出的值），偶数时 `X` 由上一步的输出填入。这只看项数，不看名字。`X` 和别的参数一样是一项（《[函数定义](functions.md#value-params)》 第 2.1 节）。没有写出 `X`、也没有上一步的输出时（程序开头、`def` 的函数体开头），`case` 是函数值 `S->R`（`S` 是它拆的类型，`R` 是它给出的），同少写最后一个参数的调用：`f:num?->num = (case (some v) v none 7)`。
- **PAT** 是三种之一：
  - `TAG`：这个标签的分支，不绑定它带的值；
  - `(TAG NAME)`：把带的值绑定到局部变量 `NAME`；
  - `(TAG (a, b, ...))`：带的值是元组时拆开，每个位置绑定一个名字（规则同 `(a, b) = t`，《[元组](tuples.md#binding)》 第 3 节）。

  名字同别的局部变量分两种，由写没写类型定（《[变量与作用域](variables.md#locals)》 第 5 节）：只写名字是值变量；名字后面写函数类型（`(some f:num->num)`、`(some (f:num->num, k))`）是函数变量，存带的函数值，在分支里照函数变量读（`(f 3)`、`3 |> f`）。名字后面写的不是函数类型时报 `n:num in (some n:num): a name there takes a type where it holds a function value, as in (some f:num->num)`；带的值是函数而名字没写类型时报 `f holds num->num, a function value: a branch of case binds one where its type is written, as in (TAG f:num->num)`；写的类型和带的值的类型不同时报 `f holds num->num; the value it is bound to is num`。

  模式只有这一层，`(some (some v))` 报 `expected a branch of case: TAG, (TAG NAME) or _; found (some (some v))`。`TAG` 只在标签里查找，写法同函数名（可以写 `m.some`），同名的函数（如 `@convert some`）不遮住标签；不是标签的名字报 `inc is no tag: ...`，未知的报 `unknown name somee; did you mean some?`；不带值的标签写了绑定报 `none carries no value: write none, not (none v)`。分支写成元组报 `(a, b) is no branch of case: a case reads a sum; read a tuple by (a, b) = X`（元组用 `(a, b) = X` 拆开，《[元组](tuples.md#binding)》 第 3 节）。`_` 是**默认分支**，管没写出的标签，只能写在最后（`the branch _ of case comes last`）。
- 第一个带标签的 `PAT` 的别名定下 `case` 拆的类型：别的 `PAT` 的标签要是这个和的标签（结构相同的别名的标签也可以），否则报 `case takes a?; ok is not one of its tags: none some`；同一个标签不能有两个分支（`case has two branches for some`）；只有 `_` 时没有类型可定（`case needs a branch for a tag, which tells the type it takes apart`）。
- **写全**：每个标签恰有一个分支，或者有 `_`，否则报 `case on a? has no branch for none: write none BODY, or _ BODY`。`_` 一个标签也不管时警告 `the branch _ of case covers no tag: ...`（在 `def` 里前面写出函数名）。
- **BODY** 是一项，同参数：名字、调用、表达式（`v + 1` 是一项）、字符串、元组、括号里的管线；含 `|>` 的管线要加括号：`(some v) (v |> inc)`。
  - 带值的标签的分支在函数类型的位置上，同 `if` 的分支读 `x`：它读这个标签带的值，没写最后一个参数的调用由带的值填入（`x |> (case some show none "none")`）；`(TAG NAME)` 另外把它绑定成 `NAME`。
  - 不带值的标签的分支同一个值参数的参数，开头没有上一步的输出：`none d` 的 `d` 是参数 `d` 的值，单独的 `inc` 是函数值。
  - `_` 的分支读被拆的整个值。
- **只运行选中的分支**，别的分支不求值。分支不是作用域，也不是一次运行；分支里的赋值和绑定只在那个分支里算数（同写在调用的参数里的绑定，《[检查与警告](errors.md)》），所以 `case` 后面读不到它们（`(case (some v) v none 0) |> v` 报 `unknown name v`）。每个分支绑定的名字是它自己的，几个分支可以用同一个名字存不同类型的值（`(ok v) v (err v) (v == "e")`）；`@inline` 函数体里的 `case` 在每个调用处各展开一份，各自绑定，所以 `else` 在一个函数体里用几次、拆的类型各不相同也可以。绑定了却没读时照常警告（`variable v is bound and never read`）。打印程序、函数体和报错时，分支绑定的名字照写下的样子写，不写区分各分支、各次展开的改名（`(case (some v) (k v 1) none 0)`，`v holds num, not a text`）。
- **`case` 给出的值**：各分支给出同一个类型 `R`（不同时报 `the branches of case give num and text`），`case` 给出 `R`。各分支都不给出值时（`print`、`assert`、没有结果的函数），`case` 是没有值的步骤，原样传下收到的值；一部分给出、一部分不给出报 `the branch none of case gives no value, where the others give one`。
- **接点**：没写出 `X` 时，被拆的值经接点交给 `case`，同交给一个最后参数是这个和的函数（《[求值](evaluation.md#junctions)》 第 3 节）：一个值时拆它，列表时经 `map` 对每个元素拆，和类型的值经 `apply` 直接拆（`(list.index 0 l) |> (case (some v) v none 0)`）；拆 `X?` 的 `case` 收到 `X` 时经 `@convert some` 拆它的 `some`（`3 |> (case (some v) v none 0)` 给出 3）。没有接点接得上时 `case` 是函数值；写出的 `X` 原样或经一个 `@convert` 交给它，接不上时报 `case takes x:result; here it gets a num: (case ok:num->a err:text->a x:result) a`（签名里分支写成以标签为名的参数）。分支都不给出值时只拆一个值。
- 它是一个调用，写在哪里都一样：步骤、参数、表达式（`((some 3) |> (case (some v) v none 0)) + 1`）、函数类型的位置（`(filter (case (some v) (v > 2) none 0))` 对每个元素拆）。

<a id="checking"></a>
## 5. 类型检查、相等和写出

- 构造子的签名带类型变量，每个调用照常实例化；`case` 的分支各自读那个标签带的值的类型；`def` 的签名照常推出、推广：`(def (head l) l |> (case nil none (cons (h, t)) (some h)))` 是 `(head l:(list a)) a?`。类型由别名带来，推断不需要开放的和。
- 写了和类型（直接写出的或别名）的参数接受结构相同的类型的值：`(def (f r:<err: text | ok: num>) ...)` 可以给 `(ok 3)`。
- 递归类型按结构比较：两个结构相同的递归别名是同一个类型；推断的变量从不代表递归类型的一部分，所以 `(list twice)` 不能给要 `(list num)` 的地方（报两边的类型）。
- **相等和写出**：别名照它的 `eq`、`show` 的实现比较和写出，通常由 `@derive` 生成（`(type @derive eq @derive show (maybe a) <nothing | just: a>)`，《[trait 和实现](traits.md#derive)》 第 8 节）：`==`、`!=`、`distinct`、`same`、`first` 要 `eq`，`print` 和程序的值要 `show`。没有实现的报 `(a 1) == (a 1): t has no eq: write (impl (eq t) ...)`；带的值没有实现时也没有（`(some inc) == (some inc)` 报 `num->num has no eq: function values have no impls`）。两边的类型不同时照常报 `compares num?? and num?`。`X?` 的 `eq`、`show` 是语言写出的实现（`num`、`io` 两个模块里的 `(impl (eq a?) ...)`、`(impl (show a?) ...)`，《[trait 和实现](traits.md#builtin-traits)》 第 7 节），对结构相同的别名也成立，所以这样的别名不能再 `@derive eq`（`eq (maybe a) is implemented in num and by @derive in program: one impl for a type`）。

<a id="values"></a>
## 6. 值

- 和类型的值是一个标签和它带的值（`eval::Value::Sum`）。按标签名比较：结构相同的两个别名的值相同当且仅当标签相同、带的值相同。
- `@derive show` 生成的实现照构造的写法写：`nothing`、`(just 3)`、`(cons (1, (cons (2, nil))))`、`(rect (2, 5))`；标签写名字，不写模块。`@derive eq` 生成的实现在标签相同、带的值相等时为 1。
- 这一步没有宿主函数取或给出和类型的值。

<a id="default"></a>
## 7. `@default`

```
(type @postfix @default else (opt a) <none | some: a>)     # 模块 opt
```

`@default F` 写在 `(type` 之后，只用于提示：这个别名的值用在要它带的类型的地方（参数，写出的最后一个参数也是；运算符的操作数、全局变量的右边，《[求值](evaluation.md#convert)》 第 3.3 节）时，报错写出 `write (F D X)`：`o gives num?, where a num is needed: write (else D o)`。核心不认 `else` 这个名字；没写 `@default` 的别名不提示。

- `F` 要是读完整个程序后的一个函数，两个参数，先是默认值、后是这个别名的值，给出它带的值：`(F d:a x:(T a)) a` 是它的签名的特例（`T` 是这个别名；`@inline` 的 `def` 没有签名，只查两个参数）。不是函数报 `maybe: @default nope names no function; @default names a function (nope D X) of a default and a value of maybe, giving what X holds, else D`，形状不对报 `maybe: @default pick is (pick d:num x:num) num; ...`。
- 只写在一个参数的别名上：`(type @default else (two a b) ...)` 报 `two: @default else is on a type of one parameter, whose value the function gives with a default, as in (type @default else (two a) ...)`。
- 一个别名写一次：`a type has @default once`。
- `X` 是函数类型时 `else` 也照常用（`(else inc o)`，`o:(num->num)?`，给出 `num->num`）：`else` 的 `d` 是类型变量的值参数，单独写的函数名照《[求值](evaluation.md#bare-names)》 第 4 节规则 2 读，没有上一步的输出时是它的函数值；有上一步的输出、又有接点接得上时由它填入（`1 |> (else inc o)` 里 `inc` 由 `1` 填入，报 `the branches of case give num->num and num`）。要在那里给函数，先存进函数变量，或用 `case` 的函数变量拆它。
- 核心不带 `X?` 的接点和转换：值有 `some` 时才调用下一步、把 `X` 作成 `X?` 这类做法，由程序或库写成 `@junction`、`@convert` 定义（《[函数定义](functions.md#junction-defs)》 第 10 节）。
