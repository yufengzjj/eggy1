# 元组

**元组**是固定个数（至少两个）的值放在一起，每个位置有自己的类型，同 Haskell 的元组。它和列表是两种值：列表是一种类型的元素的有序序列，可以重复；元组按位置存值，各位置可以是任何类型（数、文本、列表、外部值、`X?`、函数值或别的元组）。

## 1. 写法和类型

- `(a, b, c)`：圆括号里用逗号隔开的值。靠逗号和调用 `(f x)`、加括号 `(a)` 区分：`(a)` 仍是加括号。
- 每个位置读作一个值，规则同赋值的右边（《[变量与作用域](variables.md)》 第 6 节）：
  - 字符串字面量、`(show ...)` 是文本；
  - 元组、存元组的变量、给出元组的函数调用、元组的 `(tuple.index i t)` 照它们的类型；
  - 单独一个函数变量或函数参数是函数值；
  - 单独写的函数（内置函数、`def`，最多只缺最后一个参数）照《[求值](evaluation.md)》 第 4 节读，各位置由同一个值填入（第 7 节）：`t | main | (size, mul)` 给出 `(3, 0)`，程序顶层开头的 `(print (size, 1))` 打印 `(term->num, 1)`。没有要求的类型时（单独一步、赋值的右边）同 `any` 参数。嵌套的元组也一样；
  - 单独一个值变量或值参数是它的值（还不是任何名字的名字读作局部变量）；
  - 表达式是数；
  - 没写类型的参数单独写在一个位置上时，位置的类型就是参数的类型，由参数的用法推出（《[函数定义](functions.md)》）：`(def (twin n) (n, n + 1))` 的 `n` 是 `num`，`(def (sw2 u) (u, (swap u)))` 的 `u` 是 `swap` 要的 `(num, num)`，`(swap (u, 3))` 让 `u` 取 `swap` 的参数在那个位置上的类型。别处都推不出时是类型变量（`(def (wrap u) (u, 1))` 是 `(wrap u:a) (a, num)`，《[函数定义](functions.md)》 第 2 节）。
  - 别的是一步，从上一步的输出开始运行，给出它的值：`(((lowbits lowbits_lims) | unshift), 3)`。含 `|` 的管线要加括号，`(a | b, 1)` 报错。
- 类型写成 `(num, [term])`，凡是能写类型的地方都能写：参数 `lims:(num, num, num)`、`u:(num, term)`、函数类型里、`extern` 的参数和结果 `(extern (used p:[term]->[term] g:[term]) ([term], num))`。位置可以是任何类型。

## 2. 读取：`tuple.index`

`(tuple.index i t)` 是语言的**形式**（像 `def`、`import` 一样由解析器处理，不是函数）：它给出的类型取决于写出来的下标，写不成一个签名。`i` 必须是写出来的数（不是时解析就报错），`t` 是任何给出值的写法（变量、参数、元组、调用、括号里的管线），写在步骤之后的 `(tuple.index i)` 读上一步的输出。结果的类型是元组那个位置的类型，由检查定：`t` 的类型知道了（写出的类型、调用的签名、别处的用法，和先后无关）就取那个位置，所以多态函数给出的元组也能读（`(def (wrap u) (u, 1))` 之后 `(tuple.index 0 (wrap 3))` 是数），函数体里读参数时位置的类型就是参数那个位置的类型（`(def (sw t:(num, term)) (tuple.index 1 t))` 是 `(sw t:(num, term)) term`）。它给出那个位置的值，写在哪里都一样，同读值变量：写在表达式里要它是数，写在步骤位置给出它的值；位置是函数时给出函数值（不调用），要调用就绑定到写了类型的函数变量（第 3 节）。超出范围报 `(tuple.index 2 t) is out of range: (num, num) has positions 0 to 1`，`t` 给出的不是元组时报 `tuple.index takes a tuple: (tuple.index i t); t is num`，查完还不知道 `t` 有几个位置时报 `(tuple.index 1 t) reads a tuple whose positions nothing tells: write t:TYPE, as in t:(num, num)`。列表的元素用另一个名字的内置函数 `(list.index i l)`，下标是任何表达式，给出 `a?`。两个都叫 `index`，各在自己的模块里，所以不带模块写 `index` 总是报 `index is ambiguous: list.index and tuple.index are both visible; write one of them`（《[词法和语法](syntax.md)》 第 3.2 节）。

## 3. 绑定

- `t = (1, u)` 绑定一个值变量，同别的值变量（《[变量与作用域](variables.md)》 第 5 节）：它存元组，类型由检查定，和右边的写法无关，`t = (wrap 3)`、`t = ((wrap 3) | id)` 都是元组 `(num, num)` 的变量。一个变量一种类型：`t = (1, 2) | t = 3` 报 `t holds (num, num), so it cannot be bound to num: 3 gives num`。
- **拆开绑定** `(r, n) = t`：一次给每个位置起一个名字，每个名字是那个位置的类型的值变量；位置是函数时要写出类型，绑定成函数变量：`(h:term->num, k) = fs`（没写时报 `position 0 of fs gives term->num, a function value: a variable holds one where its type is written, as in (h:term->num, k) = fs`）。名字个数和位置个数不同时报错（`(a, b) = (1, 2, 3) binds 2 names, but (1, 2, 3) is (num, num, num), which has 3 positions`）；名字已经存别的类型时报错（`g holds term, so it cannot be bound to num: position 1 of (1, 2) gives num`）。左边只写名字（和函数变量的类型），不嵌套；要拆里层的元组，再写一次 `(a, b) = d`。

## 4. 函数和管线

- 参数可以是元组：写类型 `t:(num, num)`，或由用法推出（把它传给要元组的参数时，类型就是那个参数的类型，`(def (swap2 u) (swap u))` 推出 `u:(num, num)`）。推断照常（《[函数定义](functions.md)》 第 2 节），元组类型按位置合一，没定下的位置是类型变量。元组参数和别的值参数一样（《[函数定义](functions.md)》 第 2.1 节），`@inline` 函数也可以有。
- 函数体是元组（或以元组结束）时，函数返回元组：`(def (mk n) (n + 1, n))` 的签名是 `(mk n:num) (num, num)`。返回元组的函数不带 `@inline` 时是一次运行，带 `@inline` 时在调用处的运行里给出元组。函数体的位置有没写最后一个参数的调用时，函数照常多一个最后一个参数：`(def (pair n:num g:[term]) (g, n))` 是 `(pair n:num g:[term]) ([term], num)`（不写 `n:num` 时 `n` 是类型变量），`p | (pair 3)` 即 `(pair 3 p)`。
- **在步骤之间传递**：元组怎样在步骤之间传、接它的步骤是哪些，见《[求值](evaluation.md)》 第 2、7 节；接它的调用把它直接作为最后一个参数（同函数值，《[求值](evaluation.md)》 第 8 节），少写了别的参数时给出函数值（`(1, 2) | (mix 5)`）：`p | (pair 3) | (tuple.index 0)`、`(mk 2) | swap | sum`，`(def (f a) (mk a) | (print a) | swap)`。原样传下元组的步骤（`print`、`assert`、赋值）的参数和右边里没写最后一个参数的调用拿到这个元组，照常报类型错误（`size takes t:term; here it gets ([term], num): (size t:term) num`）。
- 管线以给出元组的一步结束（或之后只有原样传下它的步骤）时，整条管线给出这个元组（顶层语句、函数体、`t = (... | (mk 3))`）；要列表的地方照接点的规则作成只含它的列表（《[求值](evaluation.md)》 第 3 节）。括号不特殊：括号里给出元组的管线也是元组，写在哪里都一样：`(tuple.index 1 ((mk 8) | (print "x")))`、`t = ((mk 1) | keep = 7)`、`((1, 2) | (print "a"))`。
- 打印照写下的样子：`(mk a) | (print a) | (tuple.index 1)`。
- **`@timed`**：过了截止时刻跳过的调用给出它的最后一个参数的值（《[变量与作用域](variables.md)》 第 3 节），所以函数给出的要能由它取的得到：最后一个参数的值不经 map 就能转成结果的函数（`a->a`、`a->a?`、`a->[a]`、`[a]->[a]`），或最后一个参数取的元组类型和返回的元组类型相同的函数（`(def @timed (bump t:(num, num)) ((tuple.index 0 t) + 1, (tuple.index 1 t)))`，跳过时给出 `t`）。返回元组而最后一个参数是列表的函数，同返回数的函数一样，不能带 `@timed`（`@timed is for a function that gives what it takes, which a call past the time limit gives instead: a list, or the tuple its last parameter takes`）。

## 5. 打印

`print` 把元组写成 `(v1, v2, ...)`，每个值照 `print` 的写法（列表写成 `[a, b, ...]`，元素是中缀；函数值写它的类型）：`(print (1, (parse "x + y"), "a"))` 打印 `(1, (x + y), a)`。程序的结果可以是元组。
