# 和类型、case 和类型别名

**和类型**的值是几个选项之一：每个选项有一个**标签**，可以带一个值。`case` 按标签把值拆开。**类型别名** `(type NAME STRUCT)` 给一个和类型起名字：标签的构造子由它给出，打印用它的名字，递归的类型也只能由它写出。

```
(type (list a) <nil | cons: (a, (list a))>)
(type result <ok: term | err: text>)

(def (unwrap d x) x | (case (some v) v none d))            # (unwrap d:a x:a?) a
(def (sum l) l | (case nil 0 (cons (h, t)) h + (sum t)))   # (sum l:(list num)) num

(sum (cons (1, (cons (2, nil)))))                          # 3
(some 3) | (unwrap 0)                                      # 3
(parse "u8" "x + y") | some | (case some size none 0)      # 3
```

`X?` 是模块 `opt` 的别名 `(type @postfix (opt a) <none | some: a>)` 的写法（第 2 节的 `@postfix`），每个程序打开 `opt`，所以上面的 `some`、`none` 是它的标签：`(opt num)` 和 `num?` 是同一个类型，`case` 拆 `(list.index 0 l)` 给出的值，`(some 3)` 能给要 `num?` 的地方。结构相同的别的别名（`(type (maybe a) <none | some: a>)`）也是这个类型：模块 `opt` 的接点声明（第 7 节：有值才调用、作成 `some`，《[求值](evaluation.md)》 第 3 节）、`eq` 和 `show` 的实现（`3`、`none`）都按结构对它成立，只是打印照它的名字写 `(maybe num)`。这一节的例子在 `tests/lang/eval-sum.pipe`、`infer-sum.pipe`、`parse-sum.pipe`、`eval-opt.pipe` 里运行。

## 1. 和类型

- 写法：`<TAG | TAG: TYPE | ...>`，写在任何能写类型的地方（参数的注解、函数变量的类型、`extern` 的参数和结果、别名的右边）。`TAG` 是一个名字（不带 `.`，不是 `_`），`: TYPE` 是这个选项带的值的类型；带几个值时写元组（`cons: (a, (list a))`），不带值的选项只写标签。`:` 后面的类型读到下一个 `|` 或 `>`：`->` 比 `|` 紧，`<f: term->num | off>` 的 `f` 带一个函数。和可以嵌套（`<x: <y | z>>`），后面可以接 `?`（`<a | b>?`，`X?` 的一种）。
- 至少一个标签（`<>` 报 `a sum has one or more tags: <>`），一个和里标签不重复（`tag a appears twice in <a | a>`）。
- `>` 后面紧接 `=` 时两个字符读成一个记号 `>=`：`y:<a | b>= 3` 报 `write a space between > and =`。表达式里的 `<`、`>` 仍是比较，只有类型的位置把 `<` 读成和。
- **按结构**：两个和是同一个类型，当且仅当标签相同、每个标签带不带值和带的值的类型都相同。**标签的顺序无关**：`<some: a | none>` 和 `<none | some: a>` 是同一个类型。所以两个模块各自定义的结构相同的别名是同一个类型，值可以互相传递。
- 打印：从别名来的类型照别名写（`(list num)`、`(list term?)`、`result`），带 `@postfix` 的别名写成 `X?`（`num?`、`(term->num)?`），别名名照《[词法和语法](syntax.md)》 第 3.2 节写最短的读得回的写法；直接写出的和照标签名的顺序写：`<err: text | ok: term>`。

## 2. 类型别名

```
(type NAME STRUCT)                 # 不带参数
(type (NAME a b ...) STRUCT)       # 带参数：不同的单个小写字母
(type @derive eq @derive show (NAME a ...) STRUCT)   # 带生成的 eq、show 的实现
(type @postfix (NAME a) <TAG | TAG: a>)             # X? 的写法（语言的 opt）
```

- 写法照外部类型的 `(foreign (table k v) obj)`。`STRUCT` 是一个和类型（这一步里别名只给和起名字：`(type pair (num, num))` 报 `a type alias names a sum <...>; (num, num) is no sum`）。参数是这一项右边的类型变量，这是程序唯一能写类型变量的地方；右边其他的单个字母是未知的类型（`unknown type b in (type (t a) <x: b>)`）。
- **`@derive`** 写在 `(type` 之后，给别名生成 `eq`、`show` 的实现（《[trait 和实现](traits.md)》 第 8 节）；不写的别名的值不能比较、不能写出。
- **`@postfix`** 写在 `(type` 之后，标出 `X?` 写的别名：`X?` 读成这个别名给参数 `X`，它的类型打印成 `X?`（签名、报错里照写 `term?`、`a?`）。读入的所有模块里至多一个别名带它，同外部类型的 `@integers`（《[词法和语法](syntax.md)》 第 3.3 节）：语言的模块 `opt` 写 `(type @postfix (opt a) <none | some: a>)`，读任何签名之前读好；别的再写报 `@postfix is declared on opt and on maybe: one type has it`，写两次报 `a type has @postfix once`。它有一个参数，名字是两个标签的和，一个带这个参数、一个不带值。它只管写法：接点上哪个标签有值、怎样作成 `X?`，由第 7 节的 `junction` 声明，核心不按名字认。别的属性报 `unknown attribute @derived of a type; known: @derive @postfix`。
- **用别名**照外部类型的写法：带参数的写在括号里，`(opt num)`（就是 `num?`）、`[(list term)]`、`(list (num, text))`；不带参数的只写名字 `result`。参数个数不对报 `opt has 1 type parameter, as in (opt a); found (opt num text)`（只写 `opt` 时 `found opt`），`result has no type parameters; found (result num)`。
- 别名是顶层的一项，任何源都可以写（也包括语言和宿主登记的源）。它属于所在的模块：名字是**类型名**，和函数、变量、模块名分开（`(type cons ...)` 和标签 `cons` 不冲突），查找同函数名：不带模块的 `list` 在本模块和打开的模块里找，几个模块都有时报歧义，写 `m.list`；程序可以定义自己的 `opt`，之后不带模块写 `opt` 报 `opt is ambiguous: program.opt and opt.opt are both visible; write one of them`。别名不能和外部类型（`num`、`text`、`term` ……）同名（`type term is a foreign type`、`type num is a foreign type`），一个模块里不能定义两次（`type maybe is defined twice in module program`），不能重新定义。
- **用在后面**：一个别名的右边只能用它前面的项定义的别名（`(type t <x: u>)` 在 `(type u ...)` 之前报 `unknown type u in (type t <x: u>)`），所以别名之间不能互相递归。别的项（`def`、语句、变量的定义）用的别名和标签也要在它前面定义：`(type ...)` 之后的每一项都排在它后面读（《[管线语言](README.md)》 第 1 节）。
- **递归**：别名的右边可以引用它自己，这时它是一个**递归类型**（同构递归）。引用要写成它自己的参数原样（`(list a)`，不能是 `(tree (a, a))`：`tree refers to itself as (tree (a, a)); a recursive type refers to itself with its parameters as written: (tree a)`），要在和里面（`(type t t)` 报 `t refers to itself outside a sum: (type t t)`），而且至少一个标签不经过自己就有值（`(type s <a: s>)` 报 `s has no finite value: some tag must carry no s`；函数、`num`、`text`、外部类型、列表、`X?` 都算有值，元组要每个位置有值，和要有一个标签有值）。递归类型和它展开一层的样子不是同一个类型，但程序写不出展开的样子，也看不出折叠和展开：构造子的参数是展开一层的类型、结果是递归类型，`case` 给分支的也是展开一层的类型。另一个别名可以带着它（`(type (rose a) <rose: (a, (list (rose a)))>)`）。
- `--show-passes` 把程序定义的别名照写下的样子写在 `def` 之前。

## 3. 标签和构造

- 别名的每个标签是所在模块的一个**函数**（构造子），全名是 `模块.标签`：`(type (maybe a) <nothing | just: a>)` 写在模块 `m` 里就定义了 `m.nothing`、`m.just`；语言的 `(type @postfix (opt a) <none | some: a>)` 定义了 `opt.none`、`opt.some`，每个程序都看得见。查找、全名、打开、歧义同别的函数（《[词法和语法](syntax.md)》 第 3.2 节）：两个看得见的模块都有 `just` 时报 `just is ambiguous: program.just and opt2.just are both visible; write one of them`，写 `opt2.just`；程序自己的别名有标签 `some` 时，不带模块写 `some` 同样有歧义（`program.some and opt.some`）。一个模块里名字不重复：两个别名不能有同名的标签，标签不能和函数、变量、`def` 同名（`just is defined in module program as a tag of other and as a tag of maybe`、`... as a tag of maybe and as a def`），也不能重新定义。局部变量和参数不能用标签的名字。
- 构造子的签名由别名给出：带值的标签取一个参数 `v`，不带值的标签没有参数，同 `empty`：

  ```
  (some v:a) a?
  (none) a?
  (cons v:(a, (list a))) (list a)
  (ok v:term) result
  ```

  所以构造全按调用的规则（《[求值](evaluation.md)》 第 1、4、8 节）：`(some 3)` 写全；`x | some`、`x | (some)` 由上一步的输出填入；单独的 `some` 没有上一步的输出时是函数值 `a->a?`，可以存进函数变量（`f:num->(opt num) = some`，类型写作 `num->num?`）、传给函数类型的参数；`none` 是一个值，写在哪里都一样。带元组的写 `(cons (1, nil))` 或 `(1, nil) | cons`。
- 接点照常（《[求值](evaluation.md)》 第 3 节）：`some` 的参数是类型变量，一个列表原样交给它，`[num] | some` 给出 `[num]?`；`ok` 的参数是 `num` 时，`[num] | ok` 对每个元素调用，给出 `[result]`。带的值的类型不对时同一般的调用报错：`ok takes v:num; here it gets a text: (ok v:num) result`。
- 标签要由别名声明：直接写出的和（`r:<ok: num | err: text>`）没有自己的构造子，它的值由结构相同的别名的构造子造出。
- 这一步里标签不能带函数（`<f: term->num | off>` 报 `tag f carries a function, which a tag does not carry yet: ...`）。

## 4. case

```
(case PAT BODY PAT BODY ... [_ BODY] [X])
```

`case` 是语言的形式（同 `def`、`import`；`case`、`type`、`junction` 是保留字），不属于模块。

- **被拆的值**是它的最后一个参数：`case` 后面的项每两个一个分支，项数是奇数时最后一项是 `X`（写出的值），偶数时 `X` 由上一步的输出填入。这只看项数，不看名字。`X` 和别的参数一样是一项（《[函数定义](functions.md)》 第 2.1 节）。没有写出 `X`、也没有上一步的输出时（程序开头、`def` 的函数体开头），`case` 是函数值 `S->R`（`S` 是它拆的类型，`R` 是它给出的），同少写最后一个参数的调用：`f:num?->num = (case (some v) v none 7)`。
- **PAT** 是三种之一：
  - `TAG`：这个标签的分支，不绑定它带的值；
  - `(TAG NAME)`：把带的值绑定到局部变量 `NAME`；
  - `(TAG (a, b, ...))`：带的值是元组时拆开，每个位置绑定一个名字（规则同 `(a, b) = t`，《[元组](tuples.md)》 第 3 节）。

  模式只有这一层，`(some (some v))` 报 `expected a branch of case: TAG, (TAG NAME) or _; found (some (some v))`。`TAG` 只在标签里查找，写法同函数名（可以写 `m.some`），同名的函数（如 `@convert some`）不遮住标签；不是标签的名字报 `size is no tag: ...`，未知的报 `unknown name somee; did you mean some?`；不带值的标签写了绑定报 `none carries no value: write none, not (none v)`。`_` 是**默认分支**，管没写出的标签，只能写在最后（`the branch _ of case comes last`）。
- 第一个带标签的 `PAT` 的别名定下 `case` 拆的类型：别的 `PAT` 的标签要是这个和的标签（结构相同的别名的标签也可以），否则报 `case takes a?; ok is not one of its tags: none some`；同一个标签不能有两个分支（`case has two branches for some`）；只有 `_` 时没有类型可定（`case needs a branch for a tag, which tells the type it takes apart`）。
- **写全**：每个标签恰有一个分支，或者有 `_`，否则报 `case on a? has no branch for none: write none BODY, or _ BODY`。`_` 一个标签也不管时警告 `the branch _ of case covers no tag: ...`（在 `def` 里前面写出函数名）。
- **BODY** 是一项，同参数：名字、调用、表达式（`v + 1` 是一项）、字符串、元组、括号里的管线；含 `|` 的管线要加括号：`(some v) (v | size)`。
  - 带值的标签的分支在函数类型的位置上，同 `if` 的分支读 `x`：它读这个标签带的值，没写最后一个参数的调用由带的值填入（`x | (case some show none "none")`）；`(TAG NAME)` 另外把它绑定成 `NAME`。
  - 不带值的标签的分支同一个值参数的参数，开头没有上一步的输出：`none d` 的 `d` 是参数 `d` 的值，单独的 `size` 是函数值。
  - `_` 的分支读被拆的整个值。
- **只运行选中的分支**，别的分支不求值。分支不是作用域，也不是一次运行；分支里的赋值和绑定只在那个分支里算数（同写在调用的参数里的绑定，《[检查与警告](errors.md)》），所以 `case` 后面读不到它们（`(case (some v) v none 0) | v` 报 `unknown name v`）。每个分支绑定的名字是它自己的，几个分支可以用同一个名字存不同类型的值（`(ok v) v (err v) (v == "e")`）；`@inline` 函数体里的 `case` 在每个调用处各展开一份，各自绑定，所以 `else` 在一个函数体里用几次、拆的类型各不相同也可以。绑定了却没读时照常警告（`variable v is bound and never read`）。
- **`case` 给出的值**：各分支给出同一个类型 `R`（不同时报 `the branches of case give num and text`），`case` 给出 `R`。各分支都不给出值时（`print`、`assert`、没有结果的函数），`case` 是没有值的步骤，原样传下收到的值；一部分给出、一部分不给出报 `the branch none of case gives no value, where the others give one`。
- **接点**：被拆的值交给 `case` 同交给一个最后参数是这个和的函数（《[求值](evaluation.md)》 第 3 节）：一个值时拆它，列表时对每个元素拆（结果照第 4 条），`X?` 有值时才拆（第 7 节的声明），拆的就是 `X?`（结构是 `<none | some: a>`）时直接拆它（`(list.index 0 l) | (case (some v) v none 0)`），拆 `X?` 的 `case` 收到 `X` 时拆它的 `some`（`3 | (case (some v) v none 0)` 给出 3）；拆的类型接不上时报 `case takes x:result; here it gets a num: (case ok:num->a err:text->a x:result) a`（签名里分支写成以标签为名的参数）。分支都不给出值时只拆一个值。
- 它是一个调用，写在哪里都一样：步骤、参数、表达式（`((some 3) | (case (some v) v none 0)) + 1`）、函数类型的位置（`(filter (case (some v) (v > 2) none 0))` 对每个元素拆）。

## 5. 类型检查

- 构造子的签名带类型变量，每个调用照常实例化；`case` 的分支各自读那个标签带的值的类型；`def` 的签名照常推出、推广：`(def (head l) l | (case nil none (cons (h, t)) (some h)))` 是 `(head l:(list a)) a?`。类型由别名带来，推断不需要开放的和。
- 写了和类型（直接写出的或别名）的参数接受结构相同的类型的值：`(def (f r:<err: text | ok: num>) ...)` 可以给 `(ok 3)`。
- 递归类型按结构比较：两个结构相同的递归别名是同一个类型；推断的变量从不代表递归类型的一部分，所以 `(list twice)` 不能给要 `(list num)` 的地方（报两边的类型）。
- **相等和写出**：别名照它的 `eq`、`show` 的实现比较和写出，通常由 `@derive` 生成（`(type @derive eq @derive show (maybe a) <nothing | just: a>)`，《[trait 和实现](traits.md)》 第 8 节）：`==`、`!=`、`distinct`、`same`、`first` 要 `eq`，`print` 和程序的值要 `show`。没有实现的报 `(a 1) == (a 1): t has no eq: write (impl (eq t) ...)`；带的值没有实现时也没有（`(some size) == (some size)` 报 `term->num has no eq: function values have no impls`）。两边的类型不同时照常报 `compares num?? and num?`。`X?` 的 `eq`、`show` 是语言写出的实现（`num`、`io` 两个模块里的 `(impl (eq a?) ...)`、`(impl (show a?) ...)`，《[trait 和实现](traits.md)》 第 7 节），对结构相同的别名也成立，所以这样的别名不能再 `@derive eq`（`eq (maybe a) is implemented in num and by @derive in program: one impl for a type`）。

## 6. 值

- 和类型的值是一个标签和它带的值（`eval::Value::Sum`）。按标签名比较：结构相同的两个别名的值相同当且仅当标签相同、带的值相同。
- `@derive show` 生成的实现照构造的写法写：`nothing`、`(just 3)`、`(cons (1, (cons (2, nil))))`、`(rect (2, 5))`；标签写名字，不写模块。`@derive eq` 生成的实现在标签相同、带的值相等时为 1。
- 这一步没有宿主函数取或给出和类型的值。

## 7. 接点的声明 `junction`

```
(junction (opt a) (bind some) (to [a]) (default else))     # 模块 opt
(junction (array a) (bind seq))                            # 模块 list
```

一个值交给函数时怎样相接（《[求值](evaluation.md)》 第 3 节）看两边类型的**外层构造子**，每个构造子的那一套都由 `junction` 项声明，写在和类型的别名上或载体是 `seq` 的外部类型上。写在和类型的别名上时，这一项说它作外层时的三件事：

- **`(bind TAG)`**：bind。值是带 `TAG` 的时，对它带的值调用函数；是别的标签时不调用，结果就是这个值（结果的类型外层也是这个别名时；否则见《[求值](evaluation.md)》 第 3 节第 4 条）。由它也得到 **pure**：把一个值作成这个别名的值，就是 `(TAG v)`。`TAG` 带的类型恰好是头里的参数，别的标签都不带值，所以核心不调用函数，直接拆、造这个值。
- **`(to [a])`**：可选。值给要列表的地方时转换成列表：`TAG` 带的值是唯一的元素，别的标签是空列表。目标照签名里的类型读，只能是带 `(bind seq)` 声明的类型给头的参数：`[a]`，写 `(to (array a))` 也一样。
- **`(default F)`**：可选。只用于提示：这个别名的值用在要它带的类型的地方（不在接点上）时，报错写出 `write (F D X)`。`F` 是两个参数的函数 `(F d:a x:(NAME a)) a`：内置函数和 `def` 按签名查，`@inline` 的 `def` 按函数体在这两个参数的类型上查出的类型查。

写在载体是 `seq` 的外部类型上时只有一个子句 **`(bind seq)`**：bind 是对序列的每个元素各调用一次，结果接起来（《[求值](evaluation.md)》 第 3 节第 4 条）；pure 是只含这个值的序列。同 `(bind TAG)`，核心按载体直接拆、造，不调用函数。这样的类型没有 `to`、`default`。

规则：

- 头是 `(NAME a)`：一个参数的别名，参数照它的别名写，或一个参数、载体是 `seq` 的外部类型，参数照它的 `foreign` 项写；声明写在别名所在的模块（`junction (opt a): opt is a type of module opt, where its junction is declared`）。
- `seq` 不是标签：`(bind seq)` 只写在外部类型上，`(bind TAG)` 只写在和类型上。
- **挂在结构上**：和类型按结构比较（第 1 节），所以声明对结构相同的所有别名成立，它们共用这一个声明；所有读入的模块里同一个结构只能声明一次：`junction (maybe a) is declared in opt and in program: a structure has one junction`。
- **只写在语言和宿主登记的源里**，同 `extern`、`@postfix`：接点的做法对所有程序一样、在运行前定下，每个进程读一次。程序写的 `junction` 项照样检查，然后报 `junction (box a): a junction is declared only in the sources the language and the host register`。登记的源里至多一个和带声明（它的 pure 不用记下是哪个和），也至多一个载体是 `seq` 的类型带声明；两种分开数。`to` 的目标在读完所有登记的源的 `junction` 项之后再查，所以 `opt` 的项可以写在 `list` 的项之前。
- 语言的模块 `opt` 声明 `(junction (opt a) (bind some) (to [a]) (default else))`：`X?` 有值才调用、`X` 作成 `X?` 是 `some`、给列表参数时是零个或一个元素，提示写 `(else D X)`（`else` 是同一模块的 `@inline` 定义，`(def @inline (else d x) x | (case (some v) v none d))`）。核心不认 `opt`、`none`、`some`、`else` 这些名字，都从这个声明来；`@postfix`（第 2 节）只是 `X?` 的写法。
- 语言的模块 `list` 声明 `(junction (array a) (bind seq))`：列表给要元素的地方时对每个元素调用、结果接起来，一个值给要列表的地方时是只含它的列表。核心不认 `array` 这个名字，从这个声明来；`@brackets` 只是 `[X]` 的写法。
- `--show-builtins` 在模块的一节里照写下的样子写出它的 `junction` 项。

报错（`tests/lang/parse-junction.pipe`）：

| 情形 | 报错 |
|---|---|
| 外部类型的载体不是 `seq` | `junction num: num is carried as word; a foreign type has a junction where it is carried as seq` |
| 外部类型不在本模块 | `junction (array a): array is a type of module list, where its junction is declared` |
| 外部类型的参数和声明写的不同 | `junction (array b): write the type with its parameter as its declaration does, (array a)` |
| 外部类型没写 `bind`、写的不是 `seq` | `junction (array a): write its bind, (bind seq)`、`junction (array a): bind some: array is carried as seq, whose bind is written (bind seq)` |
| 外部类型写了 `to`、`default` | `junction (array a): a type carried as seq has no (to ...)`、`junction (array a): a type carried as seq has no (default ...)` |
| 和类型写 `bind seq` | `junction (box a): bind seq: seq is the carrier of a foreign type; (box a) is a sum, whose bind takes apart one of its tags` |
| 没有这个别名 | `junction (pair a): unknown type pair` |
| 别名不是一个参数 | `junction (two a b): a junction is declared on a type of one parameter, as in (junction (opt a) ...)` |
| 参数和别名写的不同 | `junction (box b): write the type with its parameter as its alias does, (box a)` |
| 没写 `bind` | `junction (box a): write the tag its bind takes apart, (bind TAG)` |
| 不是它的标签 | `junction (box a): bind some: some is not a tag of box; its tags: full nothing` |
| 标签带的不是参数 | `junction (box a): bind count: the tag of the bind carries a, the parameter; count carries num`（不带值时 `nothing carries no value`） |
| 别的标签带值 | `junction (box a): bind full: the other tags of (box a) carry no value; count carries num` |
| 转换的目标不对 | `junction (box a): to [num]: a junction converts to [a], the list of its parameter`（`[b]` 同样）；目标是载体 `seq` 的类型、却没有 `(bind seq)` 的声明时 `to [a]: [a] has no junction (bind seq)` |
| `default` 的签名不对 | `junction (box a): default pick: the default is a function (F d:a x:(box a)) a` |
| `default` 不是函数 | `junction (box a): default unbox: unknown function unbox` |
| 一个子句写两次、未知的子句 | `junction (box a): (bind ...) is written twice`、`junction (box a): unknown clause (pure ...); known: bind to default` |
