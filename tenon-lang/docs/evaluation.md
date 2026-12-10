# 求值

这里是 Tenon 怎样求值的唯一说明：求值的模型，缺的参数怎样填，值怎样在步骤之间传，一个值怎样经接点交给下一步（接点的规则），单独写的函数名是什么，运算符表达式读什么，顶层、元组和部分应用。别的文档讲各自的主题，用到这些规则时链到这里。

一步的值交给下一步只经程序读入的 `@junction`、`@convert` 定义（第 3 节）。第 0–8 节的例子都先写第 3.2 节的那组接点定义（`tenon-lang/tests/lang/imports/flow.tn` 是同样一组）和下面几行，这里略去；第 9 节用它自己的一组定义。例子在 `tenon-lang/tests/lang/evaluation.tn`、`eval-partial.tn`、`eval-sequence-examples.tn` 里运行，列表照打印写成 `[1, 2]`。

```
(def (inc n:num) n + 1)
(def (add k n:num) n + k)
(def (dup n:num) (list.concat (list.one n) (list.one n)))
(def (times n:num p:num->num x:num) (p x) * n)
xs = (list.concat (list.one 1) (list.one 2))
```

<a id="model"></a>
## 0. 求值的模型

函数只有参数。管线只管两件事：一步的输出，和它经接点填入下一步缺的参数。

1. 执行一步就是对它求值。
2. 已经是值的东西求值得到它自己，不做事：常量（数和字符串的字面量，带后缀的数和字符串取程序开始时转换好的值；`inf`、`empty` 这样没有参数的函数，没有要填的参数）；绑定了的变量（读它得到它存的值，右边不再求值）；函数值（闭包、部分应用都是值，求值是把它传下去，不调用它）。
3. 函数类型的参数拿到的是函数值，调用时不求值，每次被调用时才求值。
4. 一个调用在它的参数都有了值时求值：写出的参数，以及由上一步的输出经接点填入的缺的参数（第 3 节）。副作用（`print`）只在这时发生。
5. 函数的名字（`def`、内置函数、函数变量、函数参数）不论带不带括号都是调用；括号只为写出参数，`f` 和 `(f)` 是同一个调用，`(f x)` 是写出了 `x` 的调用。调用的值：缺的参数由接点填入（第 3 节），没有填入的留下，得到这些参数的函数值（第 8 节）；一个也没填时就是这个函数本身，参数都有了值时是它的结果。所以函数值不是另一种写法，是参数没填完的调用的值。顶层的各项和管线的各步一样照这条读。

纯的参数（只读全局变量和它自己绑定的变量、不读上一步的输出、只用纯的函数，《[语言的模块](std.md#declarations)》 第 1 节 `@pure`）同一个调用再次求值时，只要没有全局变量变过，核心可以用上次的值而不再求值：纯的参数在同样的变量的值上给出同样的值，此外不做任何事，所以程序分不出来。参数的类型带存在 `Rc` 里的库的值（《[宿主怎样登记](host.md#rust)》 第 10.6 节）时不用：收它的函数只在没有别人持有时取得到它。

求值不出错：一个值交给一个地方，只要类型接得上就有结果。类型和每个接点在运行前定下，要的类型和给的类型接不上（也包括 `X?` 给要 `X` 的地方，第 3.3 节）、接点分不出（第 3.2 节）都是检查错误。位置、写法和参数个数没有特例：单独写的函数名（第 4 节）、没写实参的 `TYPE...`（第 8 节）都照填入的规则和类型读。运行时结束一次运行的只有语言之外的失败：`assert` 不成立、递归超过运行设定的层数（默认 2000）、库函数自己失败（如宿主的函数读不了给它的文本），见《[检查与警告](errors.md)》。

<a id="missing-args"></a>
## 1. 缺的参数：由上一步的输出填入

调用少写最后几个参数时，上一步的输出经接点填入它们（第 3 节）。有 `apply`（`(def @junction (apply step x) (step x))`）时，`a |> (f x)` 即 `(f x a)`，`a |> f` 即 `(f a)`。缺 `k` 个参数的调用要**一个**值，`k ≥ 2` 时是这些参数的元组，各位置依次填入（第 3.1 节）：`(3, 4) |> add` 即 `(add 3 4)`。没有接点接得上时，上一步的输出不交给这个调用，它是缺的参数的函数值（第 8 节），这本身不报错。写出了最后一个参数的调用不取上一步的输出。

```
(print (add 1 2))      # 3
2 |> (add 1)            # 3
(3, 4) |> add           # 7
3 |> add                # 函数值 num->num->num：add 缺 k、n，要 (num, num)，3 接不上
```

```
t = 3
(inc t) |> show    # 4，同 t |> inc |> show
```

写出的最后一个参数和别的值参数一样是一项，任何给出它的类型的写法都可以（《[函数定义](functions.md#value-params)》 第 2.1 节）：一个变量、参数、数、字符串、元组、表达式或括号里的一步（`(list.one 3)`、`(double 3)`、`(id 1)`）。它不经接点：值原样交给参数，类型合不上时至多经一个 `@convert`（第 3.3 节），所以列表 `xs` 写给 `n:num` 不逐个调用，`(inc xs)` 报 `inc takes n:num; here it gets a list: (inc n:num) num`。

一步里不管有几个调用、嵌在哪一层，凡是没写最后一个参数的（函数类型的位置上的除外，第 0 节），每个都是一个接点处，各自经接点由上一步的输出填入；写出的最后一个参数从不是别的参数读的值。所以 `a |> (f (g y) z)` 里 `f` 的最后一个参数是 `z`，不由 `a` 填；`g` 的没写，由 `a` 填。`(f x g)` 和 `g |> (f x)` 可以不同：后者里 `x` 读 `g`。对所有类型、内置函数和 `def` 都一样：

```
r = (list.concat (list.one 1) (list.concat (list.one 2) (list.one 3)))
5 |> (list.index (id - 4) r)    # 2：id 读 5
```

最后一个参数由上一步的输出填入、又经接点逐个调用时（`map`），别的参数里由上一步的输出填的调用读的是每个元素：`(def (g3 n:num m:num) m * 10 + n)` 之后，`r |> (g3 inc)` 给出 `[12, 23, 34]`。读值的调用读的都是接点交给这一步的那个值（`step` 收到的值）：填进去的参数经 `@convert` 时读转换前的值，类型合不上时各自再经至多一个 `@convert`（第 3.3 节）；缺几个参数的调用读它们的元组，函数值的调用（`k:num->[num]->num` 之后的 `3 |> (k hd)`）也一样，表达式见第 3.4 节。没有接点接得上、这一步是函数值时，它以后被调用，读值的调用读它的最后一个参数（`"a" |> (g3 inc)` 是 `num->num` 的函数值，调用时 `inc` 读给它的数）。函数类型的位置上没写最后一个参数的调用是函数值（第 0 节第 3 条），它读的是那个函数被给的值：`(filter (id > 1) r)` 里的 `id` 读每个元素，给出 `[2, 3]`。一步里没有没写最后一个参数的调用时，它给出自己的值（`1 |> 2` 给出 2，第 2 节）。

缺的参数由上一步的输出一起填，不填一部分：接不上时这一步是缺的参数的函数值（部分应用，第 8 节），参数照原来的顺序：

```
"a" |> (times 3)     # 函数值 (num->num)->num->num：(times 3) 缺 p、x，要 (num->num, num)，文本接不上
```

<a id="passing"></a>
## 2. 步骤和值的传递

管线 `a |> b |> c` 的每一步依次求值。步骤之间传的是一个**值**，任何类型都可以：数、文本、列表、外部值、none、元组或函数值（第 8 节）。一步给不给出值、读不读上一步的输出，在运行前定下，由被调函数的签名和接点定；调用的是同一组的函数（互相调用，签名和函数体一起推出）时由整组的检查定（《[函数定义](functions.md#redefinition-recursion)》 第 6 节）。一个调用在哪里都一样读，不看被调函数返回什么：它给出数、文本、列表还是元组，由检查看接不接得上下一步或所在的位置（《[函数定义](functions.md#result-type)》 第 5 节）。管线给出它最后一步给出的值，函数体里也一样：`(def (incs g:[num]) g |> inc)` 经 `map` 对每个元素运行 `inc`，给出 `[num]`。

- **给出值的一步**把它的值传给下一步，不管它读没读上一步的输出：

  ```
  "x" |> 1 |> (add 1) |> (add 1)       # 3
  ```

  ```
  3 |> show |> (id == "3")            # 1：show 给出文本 3
  ```

- **没有值的步骤**：`print`、`assert`、赋值（也包括 `(a, b) = ...`，《[值、类型和管线](pipeline.md#pipeline)》 第 6 节）、调用没有结果的函数（《[函数定义](functions.md#def)》 第 1 节），以及顶层的 `(import ...)`（被导入的模块的语句自成一条序列，第 6 节）。它们照常执行，由核心把收到的值原样传给下一步，不经接点；它们自己缺的参数照常经接点由收到的值填入（`(def (say n:num) (print n))` 之后 `3 |> say` 写 3，传下 3）。这只是管线的规则，函数并不因此多一个参数：

  ```
  2 |> (print "a") |> k = 5 |> (assert (k > 0) "positive") |> (add k)   # 写 a，给出 7
  ```

- **括号不特殊**：括号里的管线是一步，给出它最后一步给出或传下的值，写在哪里都一样。以值开头的括号管线不读外面上一步的输出：

  ```
  1 |> (2 |> (print "a")) |> show          # 写 a，给出 2
  ```

  ```
  (def (sum t:(num, num)) (a, b) = t |> a + b)
  "x" |> ((1, 2) |> (print "a")) |> sum    # 写 a，给出 3
  ```

- **管线可以从任何值开始**：变量、数、字符串、元组、写全了的调用；括号里的管线也是。

  ```
  "ab" |> (id < "b")    # 1
  ```

  ```
  x = (1 |> (add 1))
  (print x ((1) |> (add 1)) (1 |> (add 1)))   # 2 2 2
  (1 |> (add 1)) |> (add 1)                   # 3
  ```

  ```
  (def (sum t:(num, num)) (a, b) = t |> a + b)
  (print ((1, 2) |> sum))           # 3
  t = 7
  t |> show                         # 7
  ```

- **读上一步的输出**：一步里某处有一个没写最后一个参数的调用（最外层的，或嵌在参数里、括号里的步骤里的；函数类型的位置上的除外，第 0 节），如 `(print "n" inc)` 里的 `inc`。不读的一步（变量 `t`、写全的调用、`(inc 4)`、数、文本、元组、不读它的表达式、以值开头的括号管线）写在 `|>` 后面时，它的值往下传，前一步的值不再用；对所有的值都一样：`1 |> 2` 给出 2，`"a" |> (inc 4)` 给出 5，`(1, 2) |> 3` 给出 3。前一步给出的值没人读过就这样被丢掉时，警告 `... does not read the previous step's output, which is dropped`：

  ```
  (def (f g) g |> inc |> (inc 4))
  3 |> f      # 警告 f: (inc 4) does not read the previous step's output, ...，给出 5
  ```

  管线开头、读了这个值的赋值（`R = id`）或 `print` 之后（`g |> (print inc) |> (inc 4)`）不警告。程序顶层的语句是一条序列（第 6 节），同样检查：`(inc 1)` 下一行的 `(inc 2)` 警告 `(inc 2) does not read the previous step's output, which is dropped`。

- **没有接点接得上时**，下一步不取这个值：缺参数的调用是它的函数值（第 3 节原则 3），之后照普通的类型错误报，如作程序的值：`"x" |> (add 1)` 报 `the program writes its value (add 1) (no @junction here hands it the value it reads): num->num has no show: function values have no impls`。写出的参数接不上时报类型错误，写出两边（第 1 节）。

  管线最后一步的值是整条管线的值。

<a id="junctions"></a>
## 3. 接点的规则：@junction 和 @convert 怎样选

一步的值怎样交给下一步，核心不带任何做法，只由 `@junction` 和 `@convert` 定义给出（《[函数定义](functions.md#junction-defs)》 第 10 节）。三条原则：

1. **没有内置或预置的接点**：核心和语言的模块（`opt`、`list`、`pipe`……）都不定义接点和转换；要用的库或程序自己写。本文的例子用第 3.2 节的那一组。
2. **每个接点在检查时唯一定下**：用哪个定义、经不经转换都在运行前定；分不出（几个一样具体、取决于还没定的类型）就是检查错误，运行时从不选。
3. **没有接点定义时，管线只是分步求值**：每一步单独求值，管线的值是最后一步的值；前一步的值不交给后一步，缺参数的调用是函数值，什么都不因此报错。它的值以后用错了（作程序的值、交给要数的地方）照普通的类型错误报：没有定义时 `5 |> inc` 的值是函数值 `inc`。

<a id="junction-site"></a>
### 3.1 接点处

**接点处**是上一步的输出交给一个调用的地方：

- 一步里没写最后一个参数的调用（最外层的，或嵌在参数里、括号里的步骤里的；函数类型的位置上的除外），每个调用各是一个接点处；
- 一步是读值的表达式时，整个表达式（第 3.4 节）；
- 没有结果的调用（`print` 不写实参、没有结果的 `def`）、没写被拆值的 `case`：值经接点交给它，之后核心把收到的值传下去（第 2 节）。

赋值、`print`、`assert` 和没有结果的调用把收到的值传下去，是核心按序列做的，不是接点。`@inline` 调用先展开（《[函数定义](functions.md#inline)》 第 4 节）：它的最后一个参数原样或经一个 `@convert` 收上一步的输出，接点在展开后的函数体里选。函数类型的位置上单写的函数名是函数值，不是接点处（第 4 节）。

在一个接点处，设流过来的值的类型是 `G`，调用缺最后 `k` 个参数 `P1 … Pk`，结果是 `R`。缺的参数合成**一个**参数：`k = 1` 时是 `P1`，`k ≥ 2` 时是元组 `(P1, …, Pk)`，记作 `P`；这一步就是 `P->R` 的函数 `step`（调用和它写出的参数）。所以一步总是只收一个值，"填几个参数"就是"类型接不接得上"：流是 `(s, e)` 而下一步缺 `s`、`e` 两个参数时 `apply` 就接上；缺一个元组参数和缺两个参数要的是同一个元组类型，同一个元组都接得上，得到的值一样。

<a id="choosing"></a>
### 3.2 选哪个接点：最具体的定义

接点处只看它所在的模块里起作用的定义：那个模块自己的、每个程序都打开的模块的和它读入的模块的，不看读入它的模块的（《[名字和模块](modules.md#import)》 第 3 节）。一个 `@junction` 定义 `(j step x)` 推出的签名是 `(j step:S->T x:F) U`（《[函数定义](functions.md#junction-defs)》 第 10 节）。它在接点处**匹配**，是 `G` 套得进 `F`、`P->R` 套得进 `S->T`。套是**单向**的：接点处的类型当成固定的，只给定义的类型变量找值，所以声明的结果是 `b` 的定义能接 `R = [num]`，`[b]` 的接不上 `R = c`；`P` 里不出现在 `G` 里的类型变量（多态的步，如 `id` 的 `a`）由匹配定下，别的固定。

1. **先不转换**：先只看 `step` 收的类型和 `P` 直接合得上的定义；
2. 一个都没有时，再看经一个 `@convert`（第 3.3 节）把 `step` 收的值转成 `P` 才合得上的定义：`3` 给要 `num?` 的步，`apply` 填的 `3` 经 `some` 成为 `some 3`；`[1, 2]` 给要 `num?` 的步，`map` 填的每个元素各经 `some`。转换在接点之后，作用在填进去的每个值上，不转换流过来的值；
3. 每一层里取**最具体**的：它的 `(F, S->T)` 是别的每一个的特例。没有唯一最具体的就报错，列出它们：`id gets [num] by @junction apply and @junction map alike: write the type it takes`；
4. 两层都没有：这里没有数据流动，这一步照原则 3 是缺的参数的函数值。

一个接点处只用一个定义，不自动串两个；`each` 之类的函数体里可以显式调用别的函数。

本文的例子用下面这一组定义（`tenon-lang/tests/lang/imports/flow.tn` 是同样一组）：值原样交给这一步，列表逐个交给这一步、结果收成列表、接起来或去掉 none；要 `X?` 的地方把值作成 `some`，要 `[X]` 的地方作成只含它的列表。

```
(def @junction (apply step x) (step x))                       # (apply step:a->b x:a) b
(def @junction (map step l) (list.map step l))                # (map step:a->b l:[a]) [b]
(def @junction (each step l) (list.flat_map step l))          # (each step:a->[b] l:[a]) [b]
(def @junction (keep_some step l) (list.filter_map step l))   # (keep_some step:a->b? l:[a]) [b]
(def @convert (some x) (opt.some x))                          # (some x:a) a?
(def @convert (one x) (list.one x))                           # (one x:a) [a]
```

由此（`inc` 取 `num`，`dup` 取 `num` 给出 `[num]`，`takes_list` 取 `[num]`，`takes_opt` 取 `num?`）：

| 值 | 下一步 | 接点 | 结果 |
|---|---|---|---|
| `5` | `inc` | `apply` | `6` |
| `[1, 2]` | `inc` | `map`（`apply` 的 `a` 是 `[num]`，接不上 `num`） | `[2, 3]` |
| `[1, 2]` | `dup` | `each`（比 `map` 具体） | `[1, 1, 2, 2]` |
| `[1, 2]` | `takes_list` | `apply` | 整个列表 |
| `[1, 2]` | `id`、`(if c p q)` | `apply` 和 `map` 一样具体 | 检查错误：写出类型 |
| `3` | `takes_list` | `apply`，经 `one` | `takes_list [3]` |
| `3`、`[1, 2]` | `takes_opt` | `apply`、`map`，经 `some` | 一个值、一个列表 |
| `[1, 2]` | `big`（给出 `num?`） | `keep_some`（比 `map` 具体） | `[2]`：去掉 none |
| `o`（`(list.index 0 xs)` 给出的 `num?`） | `inc` | 没有（这组定义不给 `X?` 写接点） | `inc` 的函数值 |

（`big` 是 `(def (big n:num) (list.index 0 (filter (id > 1) (list.one n))))`：大于 1 时是 `some n`。）

`X?` 在这组定义里没有接点：要它带的值时写出 `case`（`o |> (case some inc none 0)`）或 `(else D X)`（第 3.3 节）。写 `X?` 的接点的程序可以写 `(def @junction (when step o) (case (some v) (opt.some (step v)) none none o))` 和 `(def @junction (bind step o) (case (some v) (step v) none none o))`（`tenon-lang/tests/lang/eval-junction-bodies.tn`）。

```
1 |> (union id (list.one 1) (list.one 2)) |> inc              # [2, 2, 3]
1 |> (union id (list.one 1) (list.one 2)) |> inc |> distinct   # [2, 3]
0 |> (union id (list.one 2)) |> big                           # [2]：0 没有结果（none）
1 |> (union id (list.one 2)) |> dup                           # [1, 1, 2, 2]：dup 给出列表，接起来
3 |> inc                                                     # 4
3 |> (union id (list.one 1)) |> inc                           # [4, 2]
```

没有隐式的"取第一个元素"：要第一个元素写 `(list.index 0 r)`，它给出 `X?`。

<a id="convert"></a>
### 3.3 `@convert`：至多一个转换，`X?` 不转换

值放进类型已知的位置时，类型合不上就可以经**至多一个** `@convert`：接点填进去的值、写出的参数（最后一个参数也是）、运算符的操作数、全局变量的赋值、函数类型的位置上一步给出的值（元组的位置也是；单独写的函数名原样给，不算，第 4 节）、`def` 函数体的结果。只在类型合不上时才找转换，这是"要不要转换"的条件，不是先后。从 `G` 到 `P` 的转换按同样的单向匹配找，取最具体的；几个一样具体报 `@convert A, B all make G P: keep one`。转换不串：`num` 到 `[num?]` 不经两个。流过来的值本身不转换：管线开头要别的类型时写出转换（`(start 0 empty) |> ...`）。

`X?` 给要 `X` 的地方没有转换，是检查错误；类型别名带 `@default F`（《[和类型、case 和类型别名](sums.md#aliases)》 第 2 节）时，作参数（写出的最后一个参数也是）、操作数、全局变量的右边时提示写出 `F`：`o gives num?, where a num is needed: write (else D o)`（`X?` 的别名写 `(type @postfix @default else (opt a) <none | some: a>)`）。要的是一个 `num` 时由 `(else D X)`（模块 `opt`，照 `(else d:a x:a?) a` 用，《[表达式](expressions.md#numeric-functions)》 第 3 节）给出：`((else 0 o) < 3)`。

<a id="reading-expressions"></a>
### 3.4 读值的表达式

管线里一步是表达式（`id * 2`、`inc <= k`）而不是缺参数的调用时，表达式里没写最后一个参数、不在函数类型位置上的调用（`id`、`inc`）读这一步的参数，各自不作接点处；整个表达式是一个参数的 `step`，括号里的运算符表达式也属于它（`(hd + 1) * 2` 里的 `hd` 读同一个值）。这一步的参数 `p` 就是接点交给它的值：外层的接点不经 `@convert`（第 3.2 节只看第 1 层），每个读值的调用照第 3.3 节各自填入（合不上才转换）。`p` 照先后取：读值的调用都原样要的那个类型，有接点交得出它时；否则"每个读值的调用要的类型或是 `p`、或由 `p` 经一个 `@convert` 得到"、又有接点交得出的那个类型，有几个报 `in E: ...; A, B all go to them: write the type`；都没有接点交得出时这一步是函数值（原则 3）。没有一个类型合得上所有读值的调用报 `in E: f takes X, g takes Y; no one type goes to all of them as it is or by one @convert`。流过来的值的类型还没定时等它（第 3.5 节）。`(def (hd l:[num]) (else 0 (list.index 0 l)))` 之后，`3 |> (hd + 1)` 给出 4：`apply` 交给它 3，`hd` 经 `one` 读 `[3]`；`[5, 7] |> (hd + 1)` 给出 6：`apply` 交给它整个列表。缺几个参数的调用要的是那几个参数的元组（第 3.1 节），所以几个读值的调用可以缺的个数不同，各自经转换。没有读值的调用时（`n + 1`）这一步不读上一步的输出，单独求值。

```
(def (double n:num) n * 2)
3 |> (double + 1)          # 7：表达式是 num->num 的 step，apply 填 3
[1, 2] |> (double + 1)     # [3, 5]：map
```

<a id="pending-types"></a>
### 3.5 等还没定的类型

接点的选法取决于还没定的类型时（流过来的值或下一步要的参数是还没定下的类型变量），这个接点处等其他的用法定下它。每一轮先定下一步的参数类型已知的接点处；参数类型是还没定的变量的最后定，只剩它们时由定义唯一定下，否则照原则 2 报错，要写类型（`ll = (list.one (list.one 1))` 之后 `ll |> (union id id)` 报 `union gets [[num]] by @junction apply and @junction each and @junction map alike: write the type it takes`）。流过来的值的类型里没定的变量，选接点时一直当固定的，检查结束也不由选法绑定；要别的类型就写出类型。一个没写类型的参数同时被两个接点用成不同的类型，写出类型能解决时报错：`(def (twice g:[num]) g |> (list.concat g))` 之后，`(def (a3 g) (inc g) + (else 0 (list.index 0 (twice g))))` 报 `parameter g goes where inc takes n:num and where twice takes g:[num]; the types written do not tell which it is: write g:TYPE`。每个接点在运行前定下，和写的先后无关，运行时不按值查类型。

<a id="junction-run"></a>
### 3.6 接点的运行

接点和转换的函数体每个定义只检查一次（推出并推广的签名，《[函数定义](functions.md#junction-defs)》 第 10 节）；每个接点处用实例化的签名和这一处的约束的实现检查，运行时调用函数体，`step` 是这一处的闭包（调用和它写出的参数），每个填进去的值先经选中的 `@convert`。函数体里没有数据流动，所以这和在每一处展开函数体一样。两种函数体不经调用：函数体是 `step` 用在值上（`(step x)`）时直接调用 `step`；函数体是按顺序在自己的参数上调用一个内置函数时（`(list.map step l)`），直接调用那个内置函数。核心不认任何接点、转换或 std 函数的名字。

接点像 monad 的 bind：管线是一串这样的组合，各个接点处的定义可以不同，由类型在运行前定下，不由程序写出。所以 `a |> (b |> c)` 和 `(a |> b) |> c` 不保证一样，各步怎么读按第 2 节。

<a id="bare-names"></a>
## 4. 单独写的函数名：函数值还是调用

不带参数写出的函数名（带不带括号一样，`f` 即 `(f)`，第 0 节；内置函数和 `def` 一样，也包括没有结果的 `print`、`assert`）照填入的规则读，运行前就定（所在位置的类型由同一组的检查推出时，由检查定，《[函数定义](functions.md#params)》 第 2 节）：

1. 位置要只有一个参数的函数类型时（`filter` 的 `c:a->num`、`union` 的 `p:[a]->[b]`、`f:num->num = ...`），单独写的名字（也包括不写参数的 `(f)`）是它的函数值，原样给那个位置，不经接点，函数类型之间也没有转换：类型合得上就是这个函数（`(filter small)`、`(filter inc)`），否则报类型错误，写出缺的参数：`1 |> (union dup)` 报 `dup takes n:num; here it gets a list: (dup n:num) [num]`，`(def (under k:num n:num) n <= k)` 之后 `(filter under xs)` 报 `under takes (k:num, n:num); here it gets a num: (under k:num n:num) num`（缺两个参数要一个元组，第 3.1 节），`1 |> (union times)` 报 `times takes (n:num, p:num->num, x:num); here it gets a list: (times n:num p:num->num x:num) num`。它的结果也不经 `@convert`：`(def (ap f:num->num?) (f 1))` 之后 `(ap inc)` 报 `ap takes f:num->num?; inc gives num`，元组里函数类型的位置也一样（`a position of the tuple takes num->num?; inc gives num`）。写了参数的调用和别的写法（`(filter (under 3))`、`(union (list.map inc))`、`(filter (id > 1))`、`(inc + 0)`）是一步，读那个函数被给的值，经接点（第 5 节），它给出的值照第 3.3 节可以经一个 `@convert`（`(ap (inc + 0))` 经 `some`，给出 2）。没有参数的函数（常量）单独写时不是函数值，是给出它的值的一步，同样可以转换：`(def (two) 2)` 之后，要 `num->[num]` 的位置上的 `two` 经 `one` 给出 `[2]`。位置要别的函数类型（几个参数、结果是函数）时，单独写的名字是它的函数值（元组传给 `fs:(num->num, num)` 的参数也是），在程序顶层也是。
2. 别的位置：有上一步的输出、又有接点接得上时由它填入缺的参数（第 3 节），求值；否则（没有上一步的输出，或者没有接点接得上）是缺的参数的函数值（第 8 节）。

得到的结果或函数值照常交给所在的位置，类型接不上时检查报类型错误，同别的值。

```
(def (small n) n <= 1)
xs |> (filter small)    # 规则 1：[1]
```

```
(def (h n) n * 2)
3 |> (print inc h (inc + 1) dup)         # 规则 2：写 4 6 5 [3, 3]
1 |> (print "a" id) |> (print (1 + id))   # 规则 2：id 由 1 填入，写 a 1，再写 2
```

```
(def (sq n:num) n * n)    # (sq n:num) num：只差最后一个参数 n
xs |> (filter (sq < 3))    # 规则 2：条件里用在每个元素上，给出 [1]
```

```
(def (under k:num n:num) n <= k)
(print inc)               # 规则 2，没有上一步的输出：inc 是函数值，print writes inc: num->num has no show: function values have no impls
3 |> (print under)         # 规则 2，under 还少 k：函数值，print writes under: num->num->num has no show: ...
```

```
inc              # 程序开头：inc 是函数值 num->num，是程序的值：the program writes its value inc (the program starts with no previous output): num->num has no show: function values have no impls
inc + 1          # inc gives num->num here, where + needs a num (the program starts with no previous output)
```

```
1 |> print         # 同 1 |> (print)：写 1，传下 1
1 |> assert        # assert 缺 c、msg，要 (num, text)，1 接不上：函数值，作程序的值报 the program writes its value assert (no @junction here hands it the value it reads): num->text-> has no show: ...
1 |> (id print)    # print 由 1 填入、求值，没有结果：print gives no value, where id takes x:a
```

求值时照常按第 3 节相接：`xs |> (print inc)` 里 `inc` 拿到一个列表，经 `map`，写 `[2, 3]`。

步骤位置上单独写的函数没法求值时（顶层开头没有上一步的输出，或者它还少别的参数）是它的函数值（第 8 节）：顶层开头单独写 `inc`、`show`、`dup` 是函数值，`"a" |> times` 是 `times` 的函数值（缺三个参数，要 `(num, num->num, num)`，文本接不上）。参数都写了、只差最后一个参数的调用也一样：顶层开头的 `(add 1)`、`(times 2 inc)` 是 `num->num` 的函数值。函数值不能存进没写类型的变量：`t = inc` 在顶层开头报 `inc gives num->num, a function value: a variable holds one where its type is written, as in t:num->num = ...`。没有结果的函数也一样：只有一行 `print` 的程序以它的函数值结束，是检查错误（第 6 节、第 8 节）。

**`print` 的参数**（`x:a...`，每个实参各是自己的类型）接有 `show` 的值，不接函数值（《[函数定义](functions.md#function-values)》 第 8 节、《[trait 和实现](traits.md#builtin-traits)》 第 7 节）。单独写的函数由规则 2 定：有上一步的输出时求值，写出结果（`id` 写出上一步的输出）；求不了值时是函数值，函数类型没有 `show`，检查报错（`print writes inc: num->num has no show: function values have no impls`）。括号里的写法按它给出的东西读：调用（也包括写了最后一个参数的调用）、括号里的管线给出它们的值，表达式给出数；给出函数值，或者给出的值含函数值（元组的位置、列表的元素、`X?`、和类型的值）时，同样报错（`print writes (inc, 1): num->num has no show: function values have no impls`）。函数变量是函数值，也报错。实参按写出的顺序全部求值之后，每个值才照检查为它的类型定下的 `show` 的实现写出。

```
t = (list.concat (list.one 1) (list.one 2))
(print (t |> inc) (else 0 (list.index 0 t)) (7 |> (print "inner")))   # 写 inner，再写 [2, 3] 1 7
```

"有上一步的输出"是静态的，见第 6 节。函数类型的参数里总有（那个函数被给的值）；不带 `@inline` 的 `def` 的函数体开头没有，除非函数体从一个参数开始（`(def (f g) g |> ...)`，《[函数定义](functions.md#def)》 第 1 节）；`@inline` 的 `def` 在写它的地方展开，函数体开头读调用处的上一步输出（《[函数定义](functions.md#inline)》 第 4 节）。写了括号的 `(add 1)`、`(h)` 是调用，和单独写的一样经接点由上一步的输出填入缺的参数，没有时是函数值。

<a id="operator-reading"></a>
## 5. 运算符表达式和函数类型的参数读什么

运算符表达式是写成中缀的调用（《[表达式](expressions.md#operators)》 第 1 节），和别的一步一样在执行到它的那一刻求值，操作数是值参数，里面没写最后一个参数的调用读这一步的值（第 3.4 节）。值参数（`add` 的 `k`、`times` 的 `n`，任何类型的值参数）在调用处、进入调用之前求一次值（递归的层数从进入调用算起，《[函数定义](functions.md#redefinition-recursion)》 第 6 节）（《[函数定义](functions.md#value-params)》 第 2.1 节）：`5 |> (add (id * 2))` 的 `k` 是上一步输出的两倍，给出 15。

写在函数类型参数里的一步（运算符表达式、调用、括号里的管线）是一个函数值（第 0 节），不管它给出什么类型，里面没写最后一个参数的调用读的是接它的函数给它的值：

- `filter`、`any`、`all` 的条件 `c:a->num`：给每个元素，各自求值。
- `if` 的条件 `c:a->num`：给 `if` 的最后一个参数 `x` 的值，一个列表就是整个列表。
- **名字是运算符的函数**（没有最后一个参数，如 `&&`、`||`）的函数参数：读**所在这一步的值**，即这一步收到的、由上一步的输出给它的值，不管函数体给它什么。实参照它的位置是函数类型读成一步，检查把它在这一步的值上查（没有上一步的输出时它不读值，读就报错，同别处）；运行时实参是在这一步的值上求值的闭包，函数体调用它时给的值它不读。只有 `@inline` 定义的运算符有函数参数（`extern` 的运算符的操作数都是值，《[语言的模块](std.md#operators)》 第 1 节）：`(def @inline (&& a b) (if (a == 0) 0 (if b 1 0 a) a))` 把 `b` 交给 `if` 的条件、在 `a` 上调用，`b` 在 `x |> (if (1 && id > 2) ...)` 里读的仍是外面的 `if` 的条件收到的值。`&&`、`||` 从左到右，`b` 只在 `if` 选中的分支里求值，所以结果定下后不再求后面的操作数（`(0 && ((print "b") |> 1))` 不写 `b`）。

```
(print (xs |> (filter (id <= 1))))                          # [1]
(print (xs |> (if (any (id <= 1)) (filter (id > 1)) id)))   # [2]
```

```
xs |> (if (inc > 1) empty id)    # > takes y:a and gives num; here it gets a list: write (> X), X one element of it
```

`def` 的函数体开头没有上一步的输出，`(def (under k) inc <= k)` 是类型错误，见《[函数定义](functions.md#def)》 第 1 节。

<a id="top-level"></a>
## 6. 顶层：一条序列和程序的值

程序的顶层语句连成**一条序列**，依次是它的步骤。被导入的模块的顶层语句不接进来，是那个模块自己的一条序列，照下面同样的规则：在 `import` 的位置执行一次，开头没有上一步的输出，给出的值不出这条序列（《[名字和模块](modules.md#module-statements)》 第 3.1 节）。对导入它的程序，`(import ...)` 在序列里当作没有值的一步，收到的值原样传下（第 2 节）；它本身不是函数，是读入程序时处理的项（《[名字和模块](modules.md#import)》 第 3 节）：

```
7
(import "m.tn")     # m.tn 的语句在这里执行，它们给出的值不往下传
inc                   # 得到 7，给出 8
```

- **开头没有上一步的输出**（不是空列表）。这本身不是错误：没写最后一个参数的调用和单独写的函数名在这里是函数值（第 4 节），写在接它的地方（步骤位置、函数类型的位置）照常，`print` 不接它（第 4 节）；写在要别的类型的地方时，检查报类型错误，提示程序开头没有上一步的输出：`(print (inc (add 1)))` 报 `add gives num->num here, where inc takes n:num (the program starts with no previous output)`；导入的模块的语句里提示那个模块（`(module m starts with no previous output)`）。

  ```
  (print "hello")                  # 写 hello，程序没有值
  ```

  ```
  (add 1)                          # 参数都写了、只差最后一个参数：num->num 的函数值，作程序的值是错误
  ```

  单独写的函数名和函数变量在这里是函数值（第 8 节）：`inc`、`dup` 单独作最后一条语句时程序的值是函数值，检查报错（见下）；`(print inc)` 报 `print writes inc: num->num has no show: function values have no impls`；`(def (double n:num) n * 2)` 之后 `inc |> double` 报 `inc gives num->num here, where double takes n:num (the program starts with no previous output)`。

  ```
  m = (inc (add 1)) * 3     # m = (inc (add 1)) * 3: add gives num->num here, where inc takes n:num (the program starts with no previous output)
  ```

- **每条语句接着前一条给出的值走**：前面的某一步给出了值，后面的语句就有上一步的输出；以值开头的语句（`(inc 3)`、变量）从那个值开始。赋值把收到的值原样传下，所以只有赋值的语句之后仍然没有：`u = 3 |> (print inc)` 里 `inc` 是函数值，检查报错。定义全局变量的项（`keep = 3`，《[变量与作用域](variables.md#top-level-definitions)》 第 7 节）不是语句，不在这条序列里。

  ```
  3
  (print inc)         # 4
  show                # 程序的值：3
  ```

- **程序的值**是最后一步给出或传下的值：最后一步是没有值的步骤（`print`、`assert`、赋值、没有结果的函数、`import`）时是它传下的值；从没有一步给出过值时，程序没有值（只有 `(import "m.tn")` 的程序也没有值，不论 `m.tn` 的语句给出什么）。程序的值照它的类型的 `show` 写出（运行程序时写到 stdout），同 `print`，所以它的类型要有 `show`，不能是函数值，也不能含函数值：检查报 `the program writes its value dup (the program starts with no previous output): num->[num] has no show: function values have no impls`、`the program writes its value (inc, 1): num->num has no show: function values have no impls`。函数的签名和类型由宿主打印程序、列出声明的工具看。

  ```
  7 |> (print "a")     # 写 a，程序的值是 7
  ```

  ```
  7 |> k = 5           # 程序的值是 7
  ```

<a id="tuples"></a>
## 7. 元组在步骤之间

- 元组的各位置按第 4 节读，不看写在那里的函数返回什么，位置的类型由检查定：位置要函数类型时（元组交给元组类型的参数）照那个类型读，同参数（《[函数定义](functions.md#function-params)》 第 2.2 节，《[元组](tuples.md#syntax)》 第 1 节）；别处有上一步的输出时经接点由它填入，几个位置用的是同一个值，是列表时经 `map` 对每个元素运行；没有时是函数值。
- 元组和数、文本一样在步骤之间传：没有值的步骤把它原样传下；`|>` 后面不读上一步输出的一步丢掉前一步的值，同第 2 节。
- 给出元组的一步后面，最后一个参数取同一种元组的函数由元组填入它（位置用拆开绑定 `(a, b) = t` 读出，《[元组](tuples.md#reading)》 第 2 节），缺几个参数、它们合成同一种元组的调用也一样（第 3.1 节：`(3, 4) |> add`）；别的照接点的规则取它，没有接点接得上时是函数值。

```
(def (mk n) (n + 1, n))
(def (swap t:(num, num)) (a, b) = t |> (b, a))
(def (sum t:(num, num)) (a, b) = t |> a + b)
(def (pair n:num g:[num]) (g, n))
(def (fst t:([num], num)) (g, n) = t |> g)
(print (3 |> (inc, dup)))                              # (4, [3, 3])
(print ((mk 2) |> (print "a") |> swap) ((3, 4) |> sum))  # 写 a，再写 (2, 3) 7
(list.one 5) |> (pair 4) |> fst                         # [5]
```

```
(def (pair n:num g:[num]) (g, n))
(list.one 5) |> (pair 3) |> inc               # 没有接点接得上：inc 的函数值
(list.one 5) |> (pair 3) |> (list.index 0)    # ([5], 3)：index 取 l:[a]，元组经 @convert one 成为只含它的列表（第 3.3 节）
```

顶层开头的 `(inc, 1)` 是含函数值的元组 `(num->num, num)`：能存进变量、交给元组类型的参数，不能写出（第 6 节）。

元组的写法、类型、`index`、拆开绑定和取元组的函数见《[元组](tuples.md)》。

<a id="partial"></a>
## 8. 部分应用

**规则**：每一步都求值。写出的参数从左往右填参数；缺的参数由上一步的输出经接点一起填（第 3.1 节）。没有上一步的输出、或者没有接点接得上时，这一步的值是缺的参数组成的**函数值**，参数保持原来的顺序。这个值照常往下传，只有用错了才报错。

- `(def (f1 x:num p:[num]->[num] g:[num]) g |> p |> (print x))`：`(f1 3)` 缺 `p`、`g`，要 `([num]->[num], [num])`；`a |> (f1 3)` 里列表 `a` 接不上，给出 `([num]->[num])->[num]->[num]`（两个参数 `[num]->[num]` 和 `[num]`，给出 `[num]`），同顶层开头没有上一步的输出时；`a |> f1` 给出 `num->([num]->[num])->[num]->[num]`。
- 内置函数一样：`"x" |> (times 2)` 剩下 `p`、`x`；`(if (id > 1))` 少了 `p`、`q` 和最后一个参数 `x`，给出这三个参数的函数值。
- 最后一个参数是 `TYPE...`、一个实参都没写时，算作最后一个参数没写，由上一步的输出填入一个值：`1 |> (print)`、`1 |> print` 写 `1`，传下 `1`；没有上一步的输出时是函数值。作函数值时 `TYPE...` 是它的最后一个参数，调用时填一个值。没有结果的函数的函数值没有位置接：交给参数是类型错误（程序开头的 `(id print)` 报 `print has no result, and a function without a result is no value, where id takes x:a`），`print` 不接（`(print print)` 报 `print writes print: a function without a result has no show: function values have no impls`），作程序的值也报错（第 6 节）；程序里写不出每个实参各自的类型，所以它也存不进函数变量。没有结果的函数填满了参数、写在要值的地方，也包括 `print` 的参数，报错：`1 |> (id print)` 报 `print gives no value, where id takes x:a`，`(print (say 1))`（《[函数定义](functions.md#def)》 第 1 节的 `say`）报 `say gives no value, ...`。
- 不是最后一个参数的 `TYPE...` 可以一个实参都不写，得到它自然的空的情形：`(union)`、`(first)` 没有分支，也就没有结果，给出空列表。
- 管线可以以函数值结束（顶层语句、括号里的管线、`def` 的函数体），程序的值不能（第 6 节）；函数值只能存进写了类型的局部变量（`k:([num]->[num])->[num]->[num] = (f1 2)`）。

**函数类型**的写法和参数个数（`A->B->C` 和 `A->(B->C)` 不同，函数类型之间没有转换）见《[函数定义](functions.md#function-values)》 第 8 节。

**给出函数值的 `def`**：函数体给出函数值时，这个值就是函数的结果，签名的结果写成那个函数类型。`(def (h x) (f1 x))`：函数体开头没有上一步的输出，`(f1 x)` 是函数值，签名是 `(h x:num) ([num]->[num])->[num]->[num]`，类型是 `num->(([num]->[num])->[num]->[num])`。函数体从参数开始时，参数照缺的参数推出：`(def (h x g) g |> (f1 x))` 的 `g` 是 `([num]->[num], [num])`（第 3.1 节），`h` 不给出函数值。

- 得到的函数值照同样的规则再用：`(h 5)` 给出 `([num]->[num])->[num]->[num]`，存进写了类型的变量（`k:([num]->[num])->[num]->[num] = (h 5)`）或交给函数类型的参数再调用。
- 这样的 `def` 带 `@inline` 时在调用处的运行里给出那个函数值。
- 写类型时照样加括号：`k:num->(([num]->[num])->[num]->[num]) = h`；签名和报错里写出的类型也带着括号，读回来是同一个类型。

**怎样用函数值**，规则和调用函数一样：

- 带参数调用存函数值的参数或变量：`(k twice)`（`(def (twice g:[num]) g |> (list.concat g))`）；参数从左填，少写时上一步的输出经接点填缺的，还剩的就是新的函数值：`k:([num]->[num])->[num]->[num] = (f1 2)` 之后 `(list.one 5) |> (k twice)` 填 `p`，上一步的输出填 `g`，这才调用 `f1`。
- 传给函数类型的参数：`(call2 f1)`、`(call2 (f1))`，`call2` 取 `h:num->([num]->[num])->[num]->[num]`。这种参数位置（参数不止一个，或者结果是函数）写的就是那个函数值；只有一个参数、结果不是函数的函数类型（`[num]->[num]`、`num->text`、`a->b`、`num->num`），不管参数是什么类型，照第 5 节读：写在那里的一步是函数值，没写最后一个参数的调用读的是那个函数被给的值。
- 单独写在步骤位置时，上一步的输出经接点填缺的参数：`x |> h`。

**接不上时**：函数值交给下一步，下一步没有接点接得上时也是函数值，用错时照普通的类型错误报；写出的参数接不上时报错写明类型：

```
(def (f2 g:[num]) g)
(list.one 1) |> (f1 3) |> f2     # f2 的函数值：the program writes its value f2 (no @junction here hands it the value it reads): [num]->[num] has no show: function values have no impls
w:num->([num]->[num])->[num]->[num] = h   # w holds num->([num]->[num])->[num]->[num]; h is num->(([num]->[num])->[num]->[num])
```

`(def (mix n:num h:num->num t:(num, num)) (a, b) = t |> (print n (h a) b))` 之后，`inc |> (mix 1 (2, 3))`（`mix` 的最后一个参数是元组）报 `inc gives num->num here, where mix takes t:(num, num) (the program starts with no previous output)`；`(3, 4) |> (mix 1 inc)` 写 `1 4 4`。

**推断**：没写类型的参数带着参数调用时（`(def (k h) (h 3 twice))`），写出的参数就是它的全部参数，类型按写法定（字面量是声明的字面量类型，运算符表达式是声明的结果类型；元组、变量、别的表达式的类型由检查定；步骤是只有一个参数的函数，参数和结果的类型也由检查定），结果由这一步所在的位置定，位置也不定时是类型变量，没有默认的类型：`h` 是 `num->([num]->[num])->a`，`(def (ap f) (f 1))` 是 `(ap f:num->a) a`，`(def (f p n g) (p n g))` 是 `(f p:(a->b)->(c->d)->e n:a->b g:c->d) e`；传给函数类型的参数时取那个参数的类型（`(def (k2 h) (call3 h))`）。

**运行时**：参数都填上的应用直接把值交给那个函数，不经过任何变量；一个元组或函数值作为下一步调用的最后一个参数时也这样直接传。没填满的给出一个函数值：原来的函数值加上已经填了的参数（进程里是 `exec::FnValue::Partial`），它被调用时把给它的值填进缺的参数（缺几个时是那个元组的各个位置），再调用原来的函数值。

这一节的例子在 `tenon-lang/tests/lang/eval-partial.tn` 里运行。

<a id="examples"></a>
## 9. 完整例子

这一节用一组定义把第 0–8 节的规则各走一遍，例子在 `tenon-lang/tests/lang/eval-sequence-examples.tn` 里运行：前面是这组定义，后面一行（或几行）是要看的程序，`#` 后是它的值或错误。

```
(type @derive show (res a) <err: text | ok: a>)
(def @junction (apply step x) (step x))                                       # 原样交给这一步
(def @junction (map step l) (list.map step l))                                # 列表：每个元素调用一次
(def @junction (each step l) (list.flat_map step l))                          # 每个元素给出列表：接起来
(def @junction (then step r) (case (ok v) (step v) (err m) (err m) r))        # Result：给出 Result 的步
(def @junction (lift step r) (case (ok v) (ok (step v)) (err m) (err m) r))   # Result：别的步
(def @convert (one x) (list.one x))                                           # a -> [a]
(def @convert (second t) (a, b) = t |> b)                                      # (a, b) -> b
(def (inc n:num) n + 1)
(def (add k:num n:num) n + k)
(def (pair a:num b:num) a * 10 + b)
(def (dup n:num) (list.concat (list.one n) (list.one n)))
(def (twice l:[num]) (list.concat l l))
(def (head l:[num]) (else 0 (list.index 0 l)))
(def (okp n:num) (ok n))
(def (bad n:num) (err "not positive"))
(def (pos n:num) (if (id > 0) okp bad n))
(def (ap f:num->[num]) (f 2))
(def (two) 2)
(def (inc2 n) n + 1)
l = (list.concat (list.one 1) (list.one 2))
```

**没有接点定义**（原则 3，只有 `inc`、`add` 两个定义）：管线只是分步求值，不报错；没填的调用是函数值，作程序的值时才报错。

```
5 |> (inc 1) |> (inc 2)    # 3，两条警告：(inc 1)、(inc 2) 不读上一步的输出
(inc (inc 5))            # 7
5 |> inc                  # inc 的函数值：the program writes its value inc (no @junction here hands it the value it reads): num->num has no show: ...
```

**名字就是调用**（第 0 节）：`f` 和 `(f)` 是同一个调用。

```
5 |> inc |> inc            # 7：两次 apply
5 |> (inc)                # 6
5 |> (add 2)              # 7：缺 1 个参数
```

**选接点**（第 3.2 节）：最具体的那个；分不出报错。

```
l |> inc                  # [2, 3]：apply 要 inc 收 [num]，接不上，只有 map
l |> dup                  # [1, 1, 2, 2]：map 和 each 都接得上，each 更具体
l |> id                   # 错误：id gets [num] by @junction apply and @junction map alike: write the type it takes
```

**先不转换，合不上才转换**（第 3.2、3.3 节）：

```
l |> twice                # [1, 2, 1, 2]：apply 原样就接得上，不看 map 加 one
3 |> twice                # [3, 3]：原样接不上，apply 交出的 3 经 one 成 [3]
```

**缺几个参数要一个元组**（第 3.1 节）：

```
(3, 4) |> add             # 7：缺 2 个参数，元组依次填入
(3, 4) |> pair            # 34
3 |> pair                 # pair 的函数值：要 (num, num)，没有接点接得上，3 不交给它
```

**不读值的步把值传下去**（第 2 节）：赋值、`print` 照做，下一步拿到的仍是它们收到的值。

```
5 |> x = inc |> (print x) |> inc     # 打印 6，值 6：x = inc 读 5，print 之后传下去的仍是 5
```

**读值的调用读接点交出的值，各自转换**（第 1、3.4 节）：

```
3 |> (add (inc))          # 7：add 收 3，参数里的 inc 读同一个 3
3 |> (add (head))         # 6：head 要 [num]，自己经 one 把 3 成 [3]
l |> (add (inc))          # [3, 5]：map 交出每个元素 x，算 (add (inc x) x)
```

**表达式是一步**（第 3.4 节）：参数 `p` 是每个读值调用都能原样或经一个 `@convert` 收的唯一类型。

```
3 |> inc * 2              # 8
3 |> (inc) + (head)       # 7：inc 收 3，head 经 one 收 [3]
(3, 4) |> (pair) + (inc)  # 39：pair 收 (3, 4)，inc 经 second 收 4；没有 second 时报 no one type goes to all of them
```

**写全了参数的调用不是接点处**（第 1 节）：参数里缺参数的调用各自是接点处。

```
3 |> (add inc 10)         # 14：inc 经 apply 收 3
l |> (add inc 10)         # 错误：inc takes n:num and gives num; here it gets a list: write (inc X), X one element of it
```

**元组的各位置各自求值**（第 7 节）：每个缺参数的调用各是一个接点处，各自选接点；值的位置不读上一步的输出。

```
5 |> (1, inc, (add 10), inc * 2)    # (1, 6, 15, 12)
l |> (1, inc)                       # (1, [2, 3])：inc 这个位置自己选 map
```

**接点的函数体由库写**（第 3.6 节）：Result 的错误往下传，后面的步不调用。

```
5 |> pos |> inc            # (ok 6)：pos 给 Result 走 then（更具体），inc 走 lift
5 |> pos |> pos            # (ok 5)
0 |> pos |> inc            # (err not positive)
5 |> pos |> (id * 3)       # (ok 15)：表达式整体经 lift
```

**函数类型的位置**（第 4 节）：单独写的名字原样给，写出的步可以转换结果，常量是给出它的值的一步。

```
(ap inc)                 # 错误：ap takes f:num->[num]; inc gives num
(ap (inc |> id))          # [3]：结果经 one
(ap two)                 # [2]
```

**没写类型的参数等别的约束**（第 3.5 节）：`inc2` 的 `n` 由 `+` 定成 `num`，之后再选接点。

```
l |> inc2                 # [2, 3]
```

**`X?` 给要 `X` 的地方**（第 3.3 节）：按别名上的 `@default` 提示。

```
(inc (list.index 0 l))   # 错误：(index 0 l) gives num?, where a num is needed: write (else D (index 0 l))
```

**顶层**（第 6 节）：各项和管线的各步一样。

```
5
inc
x = (add 10)
x                        # 16：inc 读 5 得 6，(add 10) 读 6
```
