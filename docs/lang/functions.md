# 函数定义

`def` 定义带参数的函数，调用起来和内置函数一样；签名由函数体推出，不用写。

## 1. 写法

```
(def (NAME PARAM ...) BODY)                    # 调用是一次运行（第 4 节）
(def (NAME PARAM ... g:[term]) g | BODY)        # 最后一个参数 g 是输入：少写时由这一步的输入填入
(def @inline (NAME PARAM ...) BODY)            # 不开运行，在调用处的运行里执行（第 4 节）
(def @timed (NAME PARAM ...) BODY)             # 过了截止时刻整个跳过（《[变量与作用域](variables.md)》 第 3 节）
pipeline=P、prepass=P、polish=P、rewrite=P、simba=P   # 即 (def (NAME) P)，NAME 见《[化简库的内置函数](../lang-lib/builtins.md)》 第 1 节
```

- `def` 和 `NAME=P` 一样是 `--passes` 的一项，也是源文件（`mba.pipe`、`file=PATH`）的顶层项（《[命令行和 --passes](../cli.md)》 第 3 节），不是管线里的步骤；之后的项里能用它定义的名字。属性写在 `(NAME ...)` 前，顺序随意；别的属性报 `unknown attribute`。
- `BODY` 是三种之一，它的类型就是函数的返回类型（第 5 节）：
  - 管线：返回一个列表（`@inline` 函数的函数体只给出一个项或 none 时，返回 `term?`，第 4 节）。
  - 以数或文本结束的管线（`lowbits | main | size`、`g | lowbits | main | size > 3`、`main | show`，《[表达式](expressions.md)》 第 3 节）：返回数或文本。
  - 表达式（以数、`!`、存数的变量、数值函数、返回数的函数或数值参数开头）：返回数；一个文本（字符串、文本变量或参数、`(show (main t))`、返回文本的函数）：返回文本。返回数或文本的函数一样：是自己的一次运行（不能 `@inline`、`@timed`），调用给出一个值，写在要这种值的地方（`(def (q) "x + 1")` 之后 `(parse q)`、`q | parse`、`(tag q p)`），不读输入的不带输入（`(q) text`）。
- 每个函数的最后一个参数是它的**输入**：
  - **简写**：函数体是不以值开头的管线时，输入是隐含的：`(def (NAME P ...) BODY)` 就是 `(def (NAME P ... g:[term]) g | BODY)`。`mba.pipe` 里的定义、`prepass=P` 这样的项都是这种。
  - 最后一个参数单独写在函数体开头（没写类型，或写成 `g:[term]`、`g:term`）时，它是输入：调用少写它时绑定这一步的值（`(f x)` 在 `a | (f x)` 里即 `(f x a)`），写全时就是写出的值。没写类型时，它的类型是接收它的那一步要的输入类型，和值在步骤之间流动时的规则一样：`(def (f p:[term]->[term] g) g | p | rewrite)` 的 `p` 要列表，所以是 `(f p:[term]->[term] g:[term]) [term]`，`t | (f lowbits)` 就是 `t | lowbits | rewrite`；`(def (h g) g | size)` 的 `size` 要项，所以是 `(h g:term) num`。只把输入往下传的步骤（赋值、`print`、`assert`）不算接收它，看再下一步。输入是项的函数拿到一个列表时，照《[求值](evaluation.md)》 第 3 节对每个元素运行。
  - 最后一个参数是列表（写成 `g:[term]`，或由用法推出，如 `(main g)`、`(list.index 0 g)`、`(p g)`），而函数体是读它的表达式时，它也是输入。`(def (twice p g) (p (p g)))` 的 `g` 由 `(p g)` 推成列表，签名是 `(twice p:[term]->[term] g:[term]) [term]`。
  - 函数体以值开头（值也包括数、文本、数值参数和文本参数：`(def (p s:text) s | parse)`）、最后一个参数不是列表时，最后一个参数照常是输入：`(def (double n:num) n * 2)` 写全是 `(double 3)`，写在 `|` 后面时取前一步给出的数（`main | size | double`，《[求值](evaluation.md)》 第 1、2 节）。
  - 函数体是读隐含输入的表达式时，函数像内置的数值函数那样取输入：`(def (under k) size <= k)` 是 `(under k:num t:term) num`（第 8 节）。
- 函数体里的名字在读到定义时解析。`@inline` 函数只能用在定义之后，用的是那时的定义（重新定义 `gates` 这样的 `@inline` 函数，不会改变已经读好的 `prepass_steps`）。不带 `@inline` 的 `def` 在定义之前也能调用，调用在运行时取这个名字最后的定义（第 6 节）：`mba.pipe` 里 `rewrite` 和 `simba_steps` 互相调用。
- `--show-passes` 和 `Display` 把 `def` 写在各条管线之前，每个前一行注释是它的签名（`# (twice g:[term]) [term]`），照写下的样子打印（除了数和文本，参数都带类型，如 `p:[term]->[term]`、`r:[term]`、`t:term`，这样读回来不变；`@inline` 函数也一样，`(def @inline (lim n p:[term]->[term]) split_runs = n | p)`）。`--show-builtins` 在最后单列 `def` 的签名，`src/mba.pipe` 的（`cand`）和 `--passes` 的各一组。`def` 调用里唯一的、也是最后一个的管线参数照内置函数的写法打印，不加括号（它读到 `)` 为止）。

## 2. 参数

参数有七种，和内置函数的参数类型一样：

| 种类 | 类型 | 推出它的用法 | 调用时 |
|---|---|---|---|
| 管线参数 | `[term]->[term]` | 写在步骤位置；当函数值调用（`(p g)`、`g \| p`） | 不求值，原样传进去，是闭包（第 3 节），函数体里每用一次就运行一次 |
| 数值参数 | `num` | 写在表达式里（赋值右边、`(repeat N p)`、`(best K ...)`、`(if C ...)`、`filter`、`any`、`all` 的条件……） | 在调用处、对调用时的输入求一次值（同赋值右边） |
| 文本参数 | `text` | 写在要文本的位置（`(tag n p)`、`(origin n p)`、`(smaller n p)`、`(egglog n)`、`(memo n p)`）；写注解 `n:text` | 在调用处求一次值：字符串字面量、文本参数，或 `(show ...)` 这样给出文本的调用 |
| 函数参数 | `term->num`、`[term]->num`、`term->term`…… | 单独一个名字写在函数类型的参数位置（`(filter pred)`、`(if c p id)`）；被调用（表达式里的 `(pred t)`、`t \| pred`）；写注解 | 不求值，是闭包，每次用到时用在给它的输入上（第 8 节） |
| 列表参数 | `[term]` | 写在列表变量位置（`(label R)`、`(main R)`、`(size (main R))`）；作函数值或函数的显式输入（`(p r)` 的 `r`）；写注解 `r:[term]` | 按值：调用处那个列表变量的列表；最后一个参数是输入时由这一步的列表填入 |
| 项参数 | `term` | 只能写注解 `t:term`，或是输入（上面第 1 节）；在函数体里是一个项，写在要项的地方（`(size t)`、`(show t)`），单独作一步时给出它 | 调用处写一步（`(main r)`、`main`），取它给出的第一个元素；返回数或文本、只差这个参数的函数单独写在有输入的地方时，取这一步的输入（`main \| h`，《[求值](evaluation.md)》 第 4 节） |
| 元组参数 | `(num, [term])`…… | 传给要元组的参数（《[元组](tuples.md)》）；写注解 | 在调用处对调用时的输入求一次值；不能用在 `@inline` 函数里 |

- **类型推断**：没写类型的参数只有一个类型，只从函数体推出（不看调用处，没有默认类型）。函数体里所有用法一起解：
  - 作为参数传给另一个函数时，就是那个参数的类型（`(best 1 p)` 的 `p` 是 `[term]->[term]`，`(filter c)` 的 `c` 是 `term->num`，`(tag n p)` 的 `n` 是 `text`）；这种位置先定。
  - 写在步骤位置时是一个函数：它的输入是前一步给出的值的类型，它的结果是下一步要的输入类型；两边的类型都还不知道时，它们相同，等别处定下；到函数体的末尾还没定下时，赋给列表变量（`t = p`）的是列表。
  - 输入参数的类型是接收它的那一步要的输入类型（第 1 节）。
  - 这样推不出来时报 `cannot infer the type of p in f: write p:TYPE`：函数体的结尾不要求任何类型，所以 `(def (f n p) rewrites = n | p)`、`(def (f p q) p | q)`、`(def (k g) g)` 都要写类型（`p:[term]->[term]`、`g:[term]`）。`(def (f p g) g | lowbits | p | (best 1 p))` 推得出：`best` 定下 `p:[term]->[term]`，`lowbits` 给出的项可以交给它，`g` 是项。
  - 用法互相矛盾时报错，写出两种用法：`parameter p is used as term->num and as [term]->[term]`、`parameter p is used as a list or an element and as a step`、`parameter p is used as a pipeline and as an expression`；写了注解的 `parameter c:term->term is used where term->num is wanted`。函数体里没用到也报错（`parameter q is never used in the body`，写了注解的没用到不报）。
- 可以写类型：`p:[term]->[term]`、`r:[term]`、`t:term`、`n:num`、`s:text`，以及别的函数类型（`pred:term->num`、`c:[term]->num`、`f:term->term`、结果是函数的 `f:num->(([term]->[term])->[term])`，第 8 节）。写了的类型就是它的类型，用法照样要和它接得上。
- 参数只在函数体里看得见（词法绑定），不参与存数变量的查找，不能赋值（`a = id`、`n = 3` 都报 `parameter a cannot be assigned`）；不能和变量、函数、`def` 名、`inf`、`def`、`extern` 或函数自己同名，也不能重复。
- 读参数的规则和内置函数一样（《[化简库的内置函数](../lang-lib/builtins.md)》 第 2 节）：数值参数是一项，运算符表达式也是一项（`(f size / 2)` 是 `(f (size / 2))`，《[词法和语法](syntax.md)》 第 3 节），管线参数各是一项（含 `|` 的写在括号里），列表参数是一个名字。多写了参数、种类不对时按个数报错附上签名：`f takes 3 arguments; | gives the last: (f r:[term] p:[term]->[term] g:[term]) [term]`；参数本身出错时只报那个参数的错误（`(f id id)` 的 `n` 处写了管线：`id gives a list, not a number: ...`），内置函数和 `def` 的调用一样。少写了参数的调用、单独写出的有参数的函数是剩下参数的函数值（《[求值](evaluation.md)》 第 8 节）；没有参数的写了参数报 `f takes 1 argument; | gives the last: (f g:[term]) [term]`。

**数值参数和文本参数**是值，不是变量：函数体里读到的是调用时算出的值，函数体先改了输入也不变（`(def (f n p) p | (filter (n == 7)))` 调用成 `(f (size main) rewrite)` 时 `n` 是调用时输入的大小）；被调用的函数看不到它（写了就是未知的名字）；对缓存没有影响（缓存只记读过的全局变量；参数经过赋值影响 pass 时，记下的是被赋值的变量）。赋给有上限的变量时不检查（《[变量与作用域](variables.md)》 第 2 节）；要检查就在赋值后写 `check_limits`（`(def (f n) max_leaves = n | check_limits | rewrite)` 调用成 `(f 8)` 时这次运行报 `max_leaves is at most 6`）。文本不能拼成变量名：`(cand pre_unified "unified" p)` 把开关和来源名分开传（《[化简库的内置函数](../lang-lib/builtins.md)》 第 3 节）。

**列表参数**在函数体里是一个只读的列表变量（`(size (main r))`、单独写 `r`）；**项参数**是一个项，和内置函数的项输入一样：写在要项的地方（`(size t)`），写在要列表的地方报错（`(main t)` 报 `main takes g:[term]; t is an element, not a list`），单独作一步时给出这个项（`t | rewrite`）。调用时把调用处那个列表（项参数是它的第一个元素）交给函数，所以读写检查在调用处做：`(def (f r:[term]) r)` 调用成 `(f t)` 而 `t` 不一定绑定过时报 `prepass_steps reads variable t where it may be unbound: ...`。`@inline` 函数也按值传：调用时把列表复制到调用处列表变量表里它自己的名字下（第 4 节）。

## 3. 值、调用和闭包

值有这几种：数、列表、文本、函数值、元组。

- **列表值**：列表变量（在文字里前面已经绑定过，`t = ...`）、列表参数、函数的列表输入，单独写成一个名字时是一个值，给出它的列表，不看当前输入；`empty` 是空列表。名字不满足这些条件时读成 pass 名（所以写错的名字报 `unknown pass`）。
- **以值开头的管线** `g | a | b` 是这个值依次经过各步的结果，即 `(b (a g))`；不以值开头的管线 `a | b` 是一个函数值。值怎样在步骤之间传见《[求值](evaluation.md)》 第 2 节。
- **函数值**：管线参数是 `[term] -> [term]` 的函数值；`(p g)` 或 `g | p` 调用它，`(p (p g))` 调用两次。

**调用**：

- 少写输入和写全的调用见《[求值](evaluation.md)》 第 1 节。显式写出的输入可以是列表变量名、列表参数，或括号里的一步（`(f x (lowbits | unshift))`：以值开头时是那个值经过各步，否则是这一步的输入经过各步，即 `lowbits | unshift | (f x)`）：`a | (twice rewrite t) | lowbits`、`u = (twice rewrite t)`。
- 内置函数也可以显式给输入：`(lowbits t)`、`(minimal t)`、`(mixed (main t))`（输入是项时写项，《[化简库的内置函数](../lang-lib/builtins.md)》 第 2 节）；只在写满了参数、后面又是一个值时才这样读（`(if c a u)` 的 `u` 是参数 `b`）。单独的 `main` 写在要项的地方是这一步输入的第一个元素：`(size main)`、`(prepass p main)`。
- 写了参数的函数后面跟一个不是变量、函数或定义的名字时，也读成列表变量（在外层绑定的、或写错的），由读写检查判断（`(f x u)` 前面没有绑定 `u` 时报 `reads variable u where it may be unbound: ...`，不报参数个数）；没有参数的函数后面跟这样的名字仍按个数报错（`(lowbits x)`）。
- **隐式输入**：一步的参数里少写了输入的函数取这一步的输入（《[求值](evaluation.md)》 第 5 节）；函数体是表达式而读了隐含的输入时（`(def (under k) size <= k)`），见第 8 节。

**管线参数是闭包**：传进去的管线带着它写下时所在的运行，即调用处的输入、列表变量和参数。它在被调用的函数里每用一次就运行一次，但：

- 读写的是调用处的列表变量，条件 `input` 指调用处的输入；
- 里面的参数（管线参数和数值参数）指写下它的那个函数的参数，参数再往下传时层层回到写下它的地方：`(def (f n) (g (if ((size main) <= n) x id)))` 里的条件在 `g` 里面运行，读的仍是 `f` 的 `n`。

没有名字的运行状态只有 `scope` 的缓存，它跟着管线参数实际运行的位置走，和内置的 `best` 拿到管线参数时一样。存数的变量沿调用链动态查找（《[变量与作用域](variables.md)》 第 1 节），读的是它运行时的绑定。

列表变量的读写检查对管线参数在调用处做：它可能在调用里的任何时候运行，也可能运行多次或不运行（同 `repeat` 的 `p`）。`mba.pipe` 的 `pipeline` 就这样把更新列表变量 `low` 的一步 `low = (newest = id | low | (best 1 id newest))` 作为参数 `seen` 传给 `first_round`、`later`，它们每做完一次预处理、一次提取就运行它（《[化简库的内置函数](../lang-lib/builtins.md)》 第 3 节）。

## 4. 运行与 `@inline`

**不带 `@inline` 的调用是一次运行**（《[化简库的内置函数](../lang-lib/builtins.md)》 第 1 节的函数也是），不管函数体是管线、以数结束的管线还是表达式：

- 它是作用域：函数体里的赋值在返回时撤销；函数体读得到调用处的绑定（动态作用域）。
- 它有自己的列表变量：调用处的列表变量看不到（列表参数除外），函数体里绑定的在返回后也看不到。
- 在 `scope` 里调用时，单项 pass 仍共用那个 `scope` 的缓存。

**`@inline` 函数**不开新的运行，函数体在调用处的运行里执行，共享调用处的作用域和列表变量：

- 函数体的各步接在调用处的序列里（调用写成 `NAME` 或 `(NAME ARG ...)` 都是；函数体写成 `a | b` 还是 `(a | b)` 都一样），里面的赋值作用到那条序列的末尾，里面绑定的列表变量调用之后也能读。
- 参数照第 2 节传：数值参数和文本参数在调用时求一次值，放进这次调用自己的帧里；管线参数和函数参数是闭包；列表参数、项参数和输入按值传，调用时复制到调用处列表变量表里它们各自的名字下（`g#N`，用户写不出），函数体里的 `g` 读它，所以嵌套的调用互不覆盖。
- 列表变量和赋值的检查、警告按写出的样子在调用处做。
- 函数体只给出一个项或 none 时（如 `list` 里的 `(def @inline (main g) (list.index 0 g))`），函数返回 `term?`：`(main r)` 是 `r` 的第一个元素，单独写在要项的地方是这一步输入的第一个元素；签名是 `(main g:[term]) term?`，照写下的样子打印（`(main r)`、`main`）。
- 给出数、元组或函数值的函数是自己的一次运行，不能带 `@inline`（`a function that gives a number is a run of its own, so it cannot be @inline`，给出元组、函数值的同样报）。

要让赋值影响后面的步骤、共用列表变量，用 `@inline`；要隔离，用不带属性的 `def`。

## 5. 返回类型

返回类型就是函数体的类型，推出的签名的最后写着它：`(try_without p:[term]->[term] g:[term]) [term]`、`(big k:num g:[term]) num`、`(main g:[term]) term?`。

- 返回列表的函数写在步骤位置；没有参数时写名字，有参数时写 `(NAME ARG ...)`。
- 返回数的函数只能写在要数的地方：`(if (big 3) p id)`、`(filter (big 3))`、`keep = (big 3)`、表达式里；也可以作管线的最后一步（《[求值](evaluation.md)》 第 2 节）。输入没写时取这一步的输入，写了时是那个列表：`(big 3 t)`、`(big 3 (lowbits | unshift))`。没有参数的返回数的函数写在括号里时，`(f)`、`(f t)`、`(f (a | b))` 是调用，`(f < 3)` 是表达式。
- 返回数的函数（函数体是表达式或以数结束的管线）的调用也是一次运行，不能带 `@inline`：`(def @inline (f) lowbits | main | size)` 报错。
- 函数体里的数值函数在空列表和 none 上报错（《[求值](evaluation.md)》 第 3 节），所以返回数的函数要处理空列表时自己写，如 `(def (small k) (any 1) && (size main) < k)`。
- 相邻步骤的类型按《[求值](evaluation.md)》 第 2、3 节相接。

## 6. 名字和递归

- 函数名和同一个模块里的变量、函数（内置的和已定义的 `def`）不能重复（报 `the name of a pass or form`、`the name of a variable or function`）；不同模块可以有同名的函数，不带模块的 `(def (f) ...)` 定义本模块的 `f`，`(def (mba.rewrite) ...)` 重新定义 `mba` 的 `rewrite`（《[词法和语法](syntax.md)》 第 3.2 节）。`def @inline` 可以重新定义已有的 `@inline` 函数，之后的项用新的定义，已经读好的调用不变；带不带 `@inline` 的定义不能互相替换（`f is already defined as a function that runs on its own; a later definition replaces it only with the same attributes`，反过来是 `... as a function @inline; ...`）。
- **不带 `@inline` 的 `def` 按全名是全局的，调用时才取定义**：程序先整个读完、检查，再执行；`def` 的调用在运行时取这个全名**最后的**定义。后面的 `def` 重新定义同一个名字时（同一个或之后的源文本、`import` 的文件、`--passes` 的项），替换它的所有调用，也包括在它之前读好的调用（别的函数的函数体、`mba.pipe` 里的、传给 pass 的函数参数）。新的定义要和原来的签名相同：参数的个数和类型、输入、返回类型（参数名和 `@timed` 可以不同），否则报两个签名（`f is defined before as (f g:[term]) [term]; a later definition replaces it only with the same signature, not (f n:num g:[term]) [term]`）。原来的函数给出列表时，新的函数体按给出列表的管线读（以数结束报 `gives a number, not a list`）。《[化简库的内置函数](../lang-lib/builtins.md)》 第 1 节的 `pipeline`、`prepass_steps`、`polish_steps`、`rewrite`、`simba_steps` 就这样被替换。
- **先调用后定义**：同一个源文本里，前面的项和函数自己的函数体可以调用后面才定义的 `def`。调用按定义的签名读：先按定义的头读整个源文本（参数都写了类型的，当作给出列表的函数），某个定义推出的签名和头给的不同，或因为头不够（有参数没写类型）读不下去时，用第一遍得到的签名再读一遍。两遍都读不下去时（参数没写类型的函数调用自己；互相调用的返回数的函数，头只能当作给出列表的函数）报错并说明（`f is called before its definition, where a call reads it by its head: ...`）。
- **递归**：任何 `def` 都可以调用自己，直接、经过别的函数或经过函数参数（`rewrite` 经过 `(again rewrite p)`、`(regions rewrite p)`、`(poly_mba rewrite cofactor_steps)` 回到自己，`simba_steps` 经过 `peel` 回到自己；`mba.pipe` 的 `repeat_then`、`repeat_smaller` 是递归写的循环）。解析时不检查会不会停；运行时嵌套的调用（`def` 的调用、函数值的调用、pass 运行它的函数参数）多于 2000 层时，运行以错误 `recursion deeper than 2000 calls in f` 结束，`f` 是超出的那一层调用的函数（函数值写出它的项），所以 `prepass=lowbits | prepass_steps`、`rewrite=(again rewrite rewrite)` 在运行时报错。正常的程序嵌套的层数和它重建的项的深度相当（deep、Tigress、LLVM 数据上最多 128 层）。剩下的栈不到 1 MB 时，调用在新分配的 8 MB 栈段上继续，所以到 2000 层也不会栈溢出（Windows 主线程的栈只有 1 MB）。

## 7. 错误和警告

解析时报错（《[检查与警告](errors.md)》有全部的检查）：参数名冲突、重复、用法矛盾、没用到、被赋值；未知的类型、属性；推不出参数的类型（`cannot infer the type of p in f: write p:TYPE`）；带 `@timed` 的函数给出的不是它取的（返回数，或返回的元组不是最后一个参数的类型，《[元组](tuples.md)》 第 4 节）；给出数、元组或函数值的函数带 `@inline`；`@inline` 函数有元组参数；调用处参数的个数和种类不对（按个数报，附上签名）；返回数的函数写在步骤位置（`f gives a number, not a list`）、返回列表的函数写在表达式里（`f gives a list, not a number`）或 `=` 左边（`f is a function and cannot be assigned`）；项上返回数的函数取到列表（《[求值](evaluation.md)》 第 3 节）；重新定义 `def` 时签名或属性不同；读没绑定的列表变量（每个 `def` 的函数体单独检查，列表参数和输入算已绑定）。

只给警告：定义了却没用到的函数（`(def (f p n) ...) is never used: it runs only where a later item calls it`）；丢掉前一步的值的、不用输入的一步（《[求值](evaluation.md)》 第 2 节）；以及《[检查与警告](errors.md)》对每条管线做的那些检查，对每个 `def` 的函数体也单独做。

## 8. 函数类型和函数值

函数值的类型是 `A->B`：参数可以有多个，`A->B->C` 取 `A` 和 `B`，给出 `C`；每个参数是 `num`、`term`、`[term]`、`text`、元组或函数类型，结果是这些或 `term?`，也可以是函数，写在括号里：`A->(B->C)` 只取 `A`，给出 `B->C` 的函数值，和 `A->B->C` 是不同的类型。参数本身是函数类型时也写在括号里：`([term]->[term])->[term]` 取一个管线。只有一个项或列表参数、结果不是函数的函数类型（`term->num`、`[term]->[term]`）的参数照下面读成对输入的函数；别的（`num->num`、`num->([term]->[term])->[term]`、`text->[term]`、`[term]->(([term]->[term])->[term])`）写的就是函数值本身，它从部分应用或给出函数值的 `def` 来（《[求值](evaluation.md)》 第 8 节）。

**函数值从哪里来**：

- **少写了输入的调用**：写在函数类型的位置时是函数值，类型是"输入 -> 返回"：`size` 是 `term->num`，`(rewrite_top rewrite)` 是 `term->term`，`rewrite`、`(best 1 a b)` 是 `[term]->[term]`，`(big 20)` 是 `[term]->num`，`(with_budget 8 rewrite)` 是 `[term]->[term]`。顶层开头没有输入时，写在步骤位置、只差输入的调用也是这样的函数值（《[求值](evaluation.md)》 第 4 节）。
- **部分应用**：写出的参数加上输入填不满参数的调用给出剩下参数的函数值：`(parse "x") | (repeat 2)` 是 `([term]->[term])->[term]`，`f1` 写在取 `num->([term]->[term])->[term]->[term]` 的参数位置时是它整个的函数值（《[求值](evaluation.md)》 第 8 节）。
- **写在函数类型位置的表达式或管线**：以隐式输入为参数的函数（《[求值](evaluation.md)》 第 5 节）：`(keep_if (size <= 20))`。
- **函数参数**（第 2 节）和**函数变量**：函数变量是存函数值的局部变量（《[变量与作用域](variables.md)》 第 5 节），要写类型：`f:term->num = size`、`small:term->num = (size <= 20)`、`f:term->num = (under 20)`、`g:term->term = (relate rewrite)`（右边是表达式或一步，类型要接得上）。不写类型时是值变量，类型是右边给出的值的类型（`f = (size main)` 是 `num?`，`t = rewrite` 是 `[term]`；右边给出函数值时报错）。同一个名字只能存一种（`f is a function variable, so it cannot hold the value 3 gives`、`t is a value variable, so it cannot hold a function value`）。
- **单独写的函数名**（内置函数和 `def` 一样）：什么时候是函数值、什么时候求值，见《[求值](evaluation.md)》 第 4 节。
- **给出函数值的 `def`**：函数体给出函数值（`(def (h x) (f1 x))`）时，这个函数值就是结果，签名是 `(h x:num g:[term]) ([term]->[term])->[term]`，`h` 的类型是 `num->[term]->(([term]->[term])->[term])`（《[求值](evaluation.md)》 第 8 节）。
- **读隐含输入的 `def`**：函数体是表达式而读了隐含的输入时（`(def (under k) size <= k)`），签名是 `(under k:num t:term) num`：输入只读一个项时是 `t:term`，读整个列表时是 `g:[term]`。写在要数的地方时取这一步的输入（一个项，`main | (if (under 9) p id)`），得一个数；写在函数类型的位置时是 `term->num` 的函数值（`(filter (under 20))`、`(keep_if (under 20))`）。函数体不读隐含输入（`(def (f) keep + 1)`、`(def (big k g:[term]) (size (main g)) > k)`，后者的输入是 `g`）时返回数。

**调用**：`(pred t)` 或 `t | pred`（表达式里写在括号里，`((pred t) > 5)`、`(t | pred)`），和 `(p g)` 一样；单独写在要数的地方时用在这一步的输入上（`(filter (f < 5))`）。没写注解的参数被这样调用时推成 `[term]->num`。参数不止一个的函数值照调用函数的规则调用：`(h 3 drop_identities)` 从左填参数，少写时这一步的输入填最后一个，还剩参数时给出新的函数值；没写注解的参数带着参数调用时，写出的就是它的全部参数（`(def (k h) (h 3 drop_identities))` 的 `h` 是 `num->([term]->[term])->[term]`）。函数变量的值是闭包：绑定时抓下它读到的局部变量当时的值和调用的参数，在哪里用都一样，之后再给那些变量赋值也不影响它；`(def (f n) small:term->num = (size <= n) | (keep_if small))` 里的 `small` 在 `keep_if` 里面求值时读的仍是 `f` 的 `n`。函数参数传进去的是参数和写下它的运行（第 3 节）。`scope` 的缓存这种没有名字的状态，按它实际运行的位置算（第 3 节）。

**转换**：传参、存进变量和相邻步骤用同一套规则（《[求值](evaluation.md)》 第 3 节），给的类型能接到要的类型时隐式转换：

| 要的 | 能给的 | 怎么用 |
|---|---|---|
| `[term]->[term]` | `term->term`、`term->term?`、`term->[term]` | 对每个元素；没有结果时去掉；结果列表接起来 |
| `term->num` | `[term]->num` | 用在只有这一个元素的列表上 |
| `term->term?` | `term->term` | 原样 |
| `num` | `term->num`、`[term]->num` | 用在这一步的输入上（`term->num` 只在输入是一个项时） |

转换只在要的类型外层已知时做；要的是类型变量时原样：`if` 的两个分支给同一个 `b`，`main | (if c rewrite id)` 报错（`rewrite` 给 `[term]`，`id` 给 `term?`），写 `(if c rewrite (union id))`。

`term->num` 不能给要 `[term]->num` 的地方（`(when size rewrite)` 报 `size takes t:term and gives num; its input here is a list ...`；写 `(when (size main) rewrite)`）。参数本身不转换：列表不会隐式当作项，要项的参数写 `(main g)`、`(list.index i g)`、`main`（《[化简库的内置函数](../lang-lib/builtins.md)》 第 2 节）。

接不上时报错写出两边的类型：`each takes f:term->term: (each f:term->term g:[term]) [term]; (best 1 rewrite) is [term]->[term]`、`keep_if takes pred:term->num: ...; f is term->term`、`f holds term->term; (best 1 rewrite) is [term]->[term]`。给数的函数值写在步骤位置报 `f gives a number, not a list: it holds term->num`。

**不做的**：多态（每个参数只有一个类型，`(def (f p) p)` 报 `cannot infer the type of p in f`）；在语言里遍历列表的元素。

例子（各段都能读进来）：

```
(def (keep_if pred g:[term]) g | (filter pred))    # (keep_if pred:term->num g:[term]) [term]
prepass=(union id rewrite) | (keep_if (size <= 20))

(def (under k) size <= k)                        # 读隐含输入：(under k:num t:term) num
prepass=(union id rewrite) | (filter (under 20)) | main | (if (under 9) (relate rewrite) id)

(def (each f:term->term g:[term]) g | f)
prepass=(each (rewrite_top rewrite)) | f:term->num = (size <= 20) | (filter f) | g:term->term = (relate rewrite) | (each g)

(def (pick pred) (t = id) | (if ((pred t) > 5) rewrite id))   # pred 推成 [term]->num
prepass=(pick (size main))                                # 对 t 求值：t 的第一个元素的大小

(def (with_budget n p:[term]->[term]) rewrites = n | p)
(def (app p:[term]->[term] g:[term]) g | p)
prepass=(app (with_budget 8 rewrite))                     # def 少写最后一个参数

(def (keep_if pred g:[term]) g | (filter pred))
(def (small_only n) small:term->num = (size <= n) | (union id rewrite) | (keep_if small))
prepass=(small_only 20)                                   # small 在 keep_if 里读 small_only 的 n
```

## 9. 例子

每段是一个独立的例子：

```
(def (twice) rewrite | rewrite)
(def @inline (lb) lowbits | (relate rewrite))
prepass=lb | twice | (finish rewrite)        # 即 lowbits | (relate rewrite) | twice | (finish rewrite)

(def (try_without p) (best 1 p (use_relate = 0 | p)))
prepass=(try_without rewrite)                # 即 (best 1 rewrite (use_relate = 0 | rewrite))，在 try_without 的运行里

(def (hold r:[term] p) p | (union id r))      # (hold r:[term] p:[term]->[term] g:[term]) [term]
prepass=(t = id) | (hold t (lowbits | rewrite))

(def (f p:[term]->[term]) (t = id) | p | t)
prepass=(t = id) | (f (t | rewrite))         # 参数里的 t 读调用处的 t，f 最后的 t 读 f 自己的 t

(def (with_budget n p:[term]->[term]) rewrites = n | p)
(def (if_small k p) (if ((size main) <= k) p id))
(def (f n) (if_small (n * 2) (rewrite | (filter (size <= n)))))
prepass=(f ((size main) / 2)) | (with_budget 8 (relate rewrite))   # n 是调用时输入大小的一半；filter 在 if_small 里运行，读 f 的 n

(def @inline (lim n p:[term]->[term]) split_runs = n | p)
prepass=(lim ((size main) - 1) rewrite) | (relate rewrite)    # split_runs 的赋值作用到序列末尾，relate 也读到

(def (tagged n p:[term]->[term]) (tag n p))   # (tagged n:text p:[term]->[term] g:[term]) [term]
prepass=(tagged "first" rewrite)

(def (f p:[term]->[term] g:[term]) g | p)                   # 输入 g：(f rewrite) 在管线里即 (f rewrite <这一步的列表>)
(def (twice p g) (p (p g)))                  # (twice p:[term]->[term] g:[term]) [term]
(def (big k g:[term]) (size (main g)) > k)    # (big k:num g:[term]) num
prepass=(f rewrite) | t = id | u = (twice (relate rewrite) t) | (if (big 3) u id)

(def (size_after) rewrite | main | size)     # 以数结束的管线：(size_after g:[term]) num
(def (h g:[term]) g | lowbits | main | size > 3)
(def @inline (k p g:[term]) g | p | (union id g))
prepass=(if ((t = rewrite | main | size) < size_after) (k rewrite t) id) | (filter (h (lowbits | unshift)))
```
