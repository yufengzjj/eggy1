# 求值

这里是管线语言怎样求值的唯一说明：求值的模型，最后一个参数怎样填，值怎样在步骤之间传，一个值怎样交给一个函数（接点的规则），单独写的函数名是什么，运算符表达式读什么，顶层、元组和部分应用。别的文档讲各自的主题，用到这些规则时链到这里。

下面的例子大多在 `tests/lang/evaluation.pipe` 里运行；用到化简库的函数和变量（`rewrite`、`lowbits`、`parse` 的参数 `num_type`……）的例子在那里以 `(import "mba")` 开头，这里略去。例子里的列表写成 `[x, y]`，元素写成中缀，同 `eggy1 run` 的打印。

## 0. 模型

函数只有参数。管线只管两件事：一步的输出，和最后一个参数的填入。

1. 执行一步就是对它求值。
2. 已经是值的东西求值得到它自己，不做事：常量（数和字符串的字面量；`inf`、`empty` 这样没有参数的函数，没有要填的最后一个参数）；绑定了的变量（读它得到它存的值，右边不再求值）；函数值（闭包、部分应用都是值，求值是把它传下去，不调用它）。
3. 函数类型的参数拿到的是函数值，调用时不求值，每次被调用时才求值。
4. 一个调用在它的参数都有了值时求值：写出的参数，以及这一步里每个没写最后一个参数的调用，由上一步的输出填入最后一个参数。副作用（`print`）只在这时发生。

纯的参数（只读全局变量、不读上一步的输出、只用纯的函数，《[化简库的内置函数](../lang-lib/builtins.md)》 第 2 节 `@pure`）同一个调用再次求值时，只要没有全局变量变过，核心可以用上次的值而不再求值：纯的参数在同样的变量的值上给出同样的值，此外不做任何事，所以程序分不出来。

求值不出错：一个值交给一个地方，只要类型接得上就有结果。类型在运行前定下，要的类型和给的类型接不上（也包括 `X?` 给要 `X` 的地方，第 3 节第 4 条）都是检查错误。位置、写法和参数个数没有特例：单独写的函数名（第 4 节）、没写实参的 `TYPE...`（第 8 节）都照填入的规则和类型读。运行时结束一次运行的只有语言之外的失败：`assert` 不成立、递归超过 2000 层、库函数自己失败（`(parse num_type "x +")`），见《[检查与警告](errors.md)》。

## 1. 最后一个参数

调用时少写最后一个参数，就由上一步的输出填入：`a | (f x)` 即 `(f x a)`，`a | f` 即 `(f a)`。写出了最后一个参数的调用不取上一步的输出。

```
(def (add k n:num) n + k)
(print (add 1 2))      # 3
2 | (add 1)            # 3
```

```
t = (parse num_type "x + 0")
(drop_identities t) | show    # x，同 t | drop_identities | show
```

写出的最后一个参数和别的值参数一样是一项，任何给出它的类型的写法都可以（《[函数定义](functions.md)》 第 2.1 节）：一个变量、参数、数、字符串、元组、表达式或括号里的一步（`(new_counter inf)`、`(double 3)`、`(id 1)`）。一步里不管有几个调用、嵌在哪一层，凡是没写最后一个参数的，都由上一步的输出填入；写出的最后一个参数从不是别的参数读的值。所以 `a | (f (size main) g)` 里 `f` 的最后一个参数是 `g`，不由 `a` 填；`main` 的没写，由 `a` 填，`(size main)` 读的是 `a`。`(f x g)` 和 `g | (f x)` 可以不同：后者里 `x` 读 `g`。对所有类型、内置函数和 `def` 都一样：

```
r = ((parse num_type "x") | (union id (parse num_type "y + z") (parse num_type "u")))
(parse num_type "a + b") | (list.index ((else 0 (size main)) - 2) r)    # y + z：main 是 a + b
(parse num_type "a + b") | (r | (list.index ((else 0 (size main)) - 2)))   # x：main 是 r 的第一个元素
```

（`(size main)` 给出 `num?`，要数的地方由 `else` 给出数，第 3 节第 4 条。）`(parse num_type "x + 0") | (g2 (else (parse num_type "0") main) 1)`（`(def (g2 t:term n:num) (size t) + n)`）的 `main` 是上一步输出的第一个元素；`(g3 (else 0 (size main)) r)`（`(def (g3 n:num t:term) (size t) + n)`，`r` 是列表）照接点的规则（第 3 节）对 `r` 的每个元素调用一次，`(size main)` 读的是上一步的输出。最后一个参数由上一步的输出填入、又照接点的规则 map 时，别的参数读的是每个元素（第 3 节）。函数类型的位置上没写最后一个参数的调用是函数值（第 0 节第 3 条），它读的是那个函数被给的值：`(filter ((else 0 (size main)) > 1) r)` 里的 `main` 是每个元素。一步里没有没写最后一个参数的调用时，它给出自己的值（`1 | 2` 给出 2，第 2 节）。

写出的参数加上上一步的输出填不满参数时，这一步的值是剩下参数的函数值（部分应用，第 8 节）：

```
(parse num_type "x") | (repeat 3)     # 函数值：3 填 n，上一步的输出填 g（作成只含它的列表，第 3 节），剩下 p
```

```
(def (add k n:num) n + k)
3 | add                   # 函数值 num->num：3 填 n，剩下 k
```

## 2. 步骤和值的传递

管线 `a | b | c` 的每一步依次求值。步骤之间传的是一个**值**，任何类型都可以：数、文本、列表、外部值（如一个 `term`）、none、元组或函数值（第 8 节）。一步给不给出值、读不读上一步的输出，在运行前定下，由被调函数的签名定；调用的是同一组的函数（互相调用，签名和函数体一起推出）时由整组的检查定（《[函数定义](functions.md)》 第 6 节）。一个调用在哪里都一样读，不看被调函数返回什么：它给出数、文本、列表还是元组，由检查看接不接得上下一步或所在的位置（《[函数定义](functions.md)》 第 5 节）。管线给出它最后一步给出的值，函数体里也一样：`(def (sizes g:[term]) g | size)` 对每个元素运行 `size`，给出 `[num]`。

- **给出值的一步**把它的值传给下一步，不管它读没读上一步的输出：

  ```
  (def (add k n:num) n + k)
  (parse num_type "x") | 1 | (add 1) | (add 1)                   # 3
  ```

  ```
  (parse num_type "x + y") | show | (parse num_type) | show      # (x + y)
  ```

- **没有值的步骤**：`print`、`assert`、赋值（也包括 `(a, b) = ...`，《[列表、元素和管线](pipeline.md)》 第 2 节）、调用没有结果的函数（《[函数定义](functions.md)》 第 1 节）。它们照常执行，把收到的值原样传给下一步。这只是管线的规则，函数并不因此多一个参数：

  ```
  (def (add k n:num) n + k)
  2 | (print "a") | k = 5 | (assert (k > 0) "positive") | (add k)   # 写 a，给出 7
  ```

- **括号不特殊**：括号里的管线是一步，给出它最后一步给出或传下的值，写在哪里都一样。以值开头的括号管线不读外面上一步的输出：

  ```
  (parse num_type "x") | ((parse num_type "y") | (print "a")) | show   # 写 a，给出 y
  ```

  ```
  (def (sum t:(num, num)) (tuple.index 0 t) + (tuple.index 1 t))
  (parse num_type "x") | ((1, 2) | (print "a")) | sum         # 写 a，给出 3
  ```

- **管线可以从任何值开始**：变量、`(parse ...)`、数、字符串、元组、写全了的调用；括号里的管线也是。

  ```
  "x + y" | (parse num_type) | show    # (x + y)
  ```

  ```
  (def (add k n:num) n + k)
  x = (1 | (add 1))
  (print x ((1) | (add 1)) (1 | (add 1)))   # 2 2 2
  (1 | (add 1)) | (add 1)                   # 3
  ```

  ```
  (def (sum t:(num, num)) (tuple.index 0 t) + (tuple.index 1 t))
  (print ((1, 2) | sum))           # 3
  t = (parse num_type "x")
  t | show                         # x
  ```

- **读上一步的输出**：一步里某处有一个没写最后一个参数的调用（最外层的，或嵌在参数里、括号里的步骤里的；函数类型的位置上的除外，第 0 节），如 `(print "size" (size main))` 里的 `main`。不读的一步（变量 `t`、写全的调用、`(parse num_type "x")`、数、文本、元组、不读它的表达式、以值开头的括号管线）写在 `|` 后面时，它的值往下传，前一步的值不再用；对所有的值都一样：`1 | 2` 给出 2，`"a" | (parse num_type "x")` 给出 `x`，`(1, 2) | 3` 给出 3。前一步给出的值没人读过就这样被丢掉时，警告 `... does not read the previous step's output, which is dropped`：

  ```
  (def (f g) g | main | (parse num_type "y"))
  (parse num_type "x") | (union id) | f      # 警告 f: (parse num_type "y") does not read the previous step's output, ...，给出 y
  ```

  管线开头、读了这个值的赋值（`R = id`）或 `print` 之后（`main | (print size) | (parse num_type "y")`）不警告。程序顶层的语句是一条序列（第 6 节），同样检查：`(parse num_type "x")` 下一行的 `(parse num_type "y")` 警告 `(parse num_type "y") does not read the previous step's output, which is dropped`。

- **接不上时报类型错误**，写出两边：下一步里由它填最后一个参数的调用按接点的规则（第 3 节）接不上这个值。数、文本、元组之后也一样：

  ```
  (parse num_type "x") | 1 | lowbits     # lowbits takes t:term; here it gets a num: (lowbits t:term) term
  ```

  管线最后一步的值是整条管线的值。

## 3. 接点的规则

一个值交给一个函数的**最后一个参数**的地方是一个**接点**：上一步的输出填入最后一个参数、写出的最后一个参数（也包括函数类型的参数里由那个函数被给的值填入的最后一个参数）。设值的类型是 `G`，函数声明的最后一个参数类型是 `P`，结果是 `R`。规则只看它们的**外层构造子**，而且只看有**接点声明**的：声明都由 `junction` 项给出，写在和类型或载体是 `seq` 的外部类型上（《[和类型、case 和类型别名](sums.md)》 第 7 节；语言的模块 `list` 给列表 `[X]` 声明了一个，模块 `opt` 给 `X?` 声明了一个）。别的类型（数、文本、没有声明的外部类型、没有声明的和类型、元组、函数）的外层算作"其它"。和类型的构造子是函数，`case` 拆的值同一个最后参数是那个和的函数的接点（《[和类型、case 和类型别名](sums.md)》 第 3、4 节）。

一个构造子 `M` 的声明说三件事（3.1 节的 monad）；列表的由 `(bind seq)` 按载体给出，`X?` 的由 `(bind some)` 按标签给出：

- **bind**：`M E` 的值交给要 `E` 的函数时怎样调用。列表：对每个元素各调用一次，结果按原来的顺序（第一个元素的结果在前），不去重（要去重写 `distinct`）。`X?`：值带 `some` 时对它带的值调用，none 时不调用。
- **pure**：一个值作成 `M` 的值。列表：只含它的列表；`X?`：它的 `some`。
- **转换**：`M` 的值作成另一个构造子的值。只有 `X?` 有，转换成列表（声明的 `(to [a])`）：`some v` 是 `[v]`，none 是 `[]`。

下面 `G` 的外层是 `M`（`G` 是 `M E`），`P` 的外层是 `N`（`P` 是 `N X`）。按下面的先后，第一条成立的定下这个接点：

1. **原样**：`P` 是类型变量（核心声明里的 `a`，如 `id`、`if` 的 `x:a`；没写类型的参数；正在检查的 `def` 自己的最后一个参数），`G` 就是 `P`，所以一个列表交给 `id` 是整个列表；或 `M`、`N` 相同（都没有外层构造子时两个类型要相同）：`[[term]]` 给要 `[term]` 的地方是错误。
2. **转换**：`M` 能转换成 `N`（`E?` 给列表参数）：转换后交给函数，`E` 要接 `X`，所以 `E?` 给 `[E]` 是零个或一个元素的列表（none 得 `[]`）。只有在接点上、`E` 本身是 `N` 的值（`E` 是列表）时改用第 4 条的 bind：有值就用那个列表，none 得 `[]`。
3. **pure**：`N` 有 pure，`G` 没有外层构造子，或者 `X` 是类型变量、`X` 的外层就是 `M`：`G` 作成 `N` 的值，`G` 要接 `X`。`term` 给 `[term]` 是只含它的列表，`3` 给 `num?` 是 `(some 3)`，`[num]` 给 `a?` 是 `[num]` 的 `some`。
4. **bind**（只在接点上）：`M` 有 bind，`E` 接 `P`：用 `M` 的 bind 调用。结果按声明的 `R` 的外层：
   - `R` 的外层是 `M`：调用给出的就是结果。列表时各个结果接起来；`X?` 时 none 得 none。
   - `R` 的外层是 `M` 能转换成的构造子：先转换再用它的 bind。`X?` 上调用给出列表的函数，none 得 `[]`。
   - `R` 的外层是能转换成 `M` 的构造子：每个结果先转换成 `M`。列表上调用给出 `S?` 的函数，去掉 none，得 `[S]`。
   - 其它（也包括类型变量）：每个结果作成 `M` 的 pure。列表得 `[R]`；`X?` 得 `R?`，有值时是调用给出的值的 `some`，none 得 none。
   
   只看声明的 `R`：声明是类型变量时按"其它"，后来定成 `S?` 也得 `S??`。`E` 的外层还不知道、又会影响选哪一条时（`E?` 给列表参数、`[E]` 给 `X?` 参数），等它定下。
5. 都不成立时是错误。

**套一层 pure**：上面每一条交给函数的值是 `S`、而函数要的是和类型的构造子 `N` 的 `N S`（`S` 给要 `S?` 的地方）时，按要 `S` 定，交给函数的值作成 `N` 的 pure：原样时是这个值的 `some`，map 时是每个元素的 `some`，作成列表时是列表里那个元素的 `some`。只套这一层：`X?` 给要 `X??` 的地方是类型不同。值本身是有声明的和时不套（`X?` 原样交给 `X?`）。列表的 pure 不这样套在别的做法里。

别的参数、运算符的操作数和函数参数的结果是带类型的值，只按第 1、2、3 条和套一层 pure 相接，不在接点上也照用：别的参数、函数参数的结果、存 `X?` 的全局变量的赋值、函数变量的结果。第 4 条（map、有值才调用）只在接点上，所以 `[E]`、`E?` 给要 `E` 的地方是检查错误：`(size main) < 3`、`(repeat (size main) p)` 报 `(size main) gives num?, where a num is needed: write (else D (size main))`。提示里的函数是值的外层的声明写的 `default`（`X?` 的是 `else`）。要的是一个 `num`，就由 `X` 有值时给出它、none 时给出 `D` 的 `(else D X)`（模块 `opt`，照 `(else d:a x:a?) a` 用，《[表达式](expressions.md)》 第 3 节）给出：`((else inf (size main)) < 3)`。

`X?` 是模块 `opt` 带 `@postfix` 的别名 `(opt X)`，它的值是和类型 `<none | some: X>` 的值（《[列表、元素和管线](pipeline.md)》 第 1.1 节）。接点声明挂在结构上，结构相同的别的别名也一样，不看名字。拆开、包上、转换都由检查在运行前记下，核心直接拆、造这些值，不调用函数，运行时不按值决定。

**做法**：上面的规则用在"一个 `seq` 的声明（列表）、一个和的声明（`X?`，能转换成列表）"上，一共 15 种做法（`ast::Feed`），这是固定的词表：登记的源里至多一个载体是 `seq` 的类型、至多一个和带接点声明（《[和类型、case 和类型别名](sums.md)》 第 7 节），所以不会有别的。每种做法由三部分定（`ast::Parts`）：拆什么（不拆；列表的每个元素；和的 bind 标签带的值；先把和转换成列表再拆），拆开时每个结果怎样作成（原样，结果已是拆的那个构造子的值；作成它的 pure；转换成它），交给函数前对值做什么（原样；作成只含它的列表；把和转换成列表）；另有一个标记：交出去的每个值先作成和的 pure（"套一层 pure"）。名字照这个顺序说：

| 做法 | 拆 | 每个结果 | 交出前 | 规则 |
|---|---|---|---|---|
| `Whole` | 不拆 | — | 原样 | 第 1 条 |
| `SeqJoin` | 列表 | 原样（接起来） | 原样 | 第 4 条，`R` 是列表 |
| `SeqMap` | 列表 | 作成列表的 pure（`[R]`） | 原样 | 第 4 条，其它 |
| `SeqConv` | 列表 | 和转换成列表（去掉 none） | 原样 | 第 4 条，`R` 是 `S?` |
| `SumJoin` | 和 | 原样（none 得 none） | 原样 | 第 4 条，`R` 是 `S?` |
| `SumMap` | 和 | 作成和的 pure（`some`） | 原样 | 第 4 条，其它 |
| `SumSeqJoin` | 和先转换成列表 | 原样（none 得 `[]`） | 原样 | 第 2 条在接点上、第 4 条，`R` 是列表 |
| `ToSeq` | 不拆 | — | 只含它的列表 | 第 3 条，列表 |
| `SumToSeq` | 不拆 | — | 和转换成列表 | 第 2 条 |
| 上面拆列表或不拆的 6 种加 `Pure`（`WholePure`、`SeqJoinPure`、`SeqMapPure`、`SeqConvPure`、`ToSeqPure`、`SumToSeqPure`） | 同 | 同 | 交出去的每个值先作成和的 pure | 套一层 pure |

拆和的做法没有 `Pure`：交出去的是和带的值，和的值本身原样交给要和的地方。有的地方只收其中几种，按部分判断：全局变量的赋值只收不拆、交出前原样的（`Whole`、`WholePure`），单独写在函数类型位置上的函数变量不收拆列表或作成列表的。

`G` 的外层还不知道时（一个还没定下的参数、变量的类型），等后面的用法定下它；函数体或顶层查完还在等的接点，把所等的类型当成函数在那里要的类型，再按上面定。两个接点把同一个类型当成不同的类型是错误：`parameter g goes where rewrite takes g:[term] and where size takes t:term; the types written do not tell which it is: write g:TYPE`。这条只在其中一种类型能让所有这些接点都定下时报（写出类型就解决）；哪一种都不行时是用法冲突，报第一种类型下接不上的那个接点的错误：`(def (f p g) g | (filter p) | (best 1 p))` 报 `best takes p:[term]->[term]...; p gives num`，`(def (f r) r | (tag r trace id))` 报 `tag takes n:text; parameter r is [term]`。每个接点的做法在运行前定下，和写的先后无关，运行时不按值查类型。

```
(parse num_type "x + 0") | (union id (parse num_type "x") (parse num_type "y * 1")) | drop_identities              # [x, x, y]
(parse num_type "x + 0") | (union id (parse num_type "x") (parse num_type "y * 1")) | drop_identities | distinct   # [x, y]
```

```
(parse num_type "x * y") | (union id (parse num_type "(x | y) - (x & y)")) | (small_blocks block_lims)      # [x ^ y]：x * y 没有结果（none）
```

```
(parse num_type "x") | (union id (parse num_type "y")) | reprint                                # [x, y]：reprint 给出列表，接起来
```

```
(parse num_type "x + y") | size                                  # 3
(parse num_type "x + y") | (union id (parse num_type "x")) | size         # [3, 1]
```

要 `num` 的地方（运算符的操作数、`num` 参数、`a->num` 的条件）给一个列表是错误（不在接点上，不 map）；那个列表是一个调用对每个元素运行给出的时，提示写出元素：`(parse num_type "x") | (union id (parse num_type "y")) | (if (size > 1) rewrite id)` 报 `size takes t:term and gives num; here it gets a list: write (size X), X one element of it`。

没有隐式的"取第一个元素"：要第一个元素写 `main`（或 `(list.index i r)`），它给出 `X?`。

```
(parse num_type "x") | (union id (parse num_type "y")) | main | (union id (parse num_type "z"))   # [x, z]
```

```
(parse num_type "x") | empty | main | (print (any 1)) | (union id (parse num_type "z"))  # 写 0，给出 [z]
```

```
(parse num_type "x") | empty | main | (lowbits lowbits_lims)                                  # none
```

要处理空列表的地方显式写，如 `(if (any 1) ...)`、`((else inf (size main)) < k)`。

### 3.1 用 monad 的说法

上面的规则不是新的东西，用 monad 的说法就是：每个接点在检查时按 `G` 和 `P` 的外层选一个 monad，用它的 bind 把相邻两步接起来，一条管线就是这样一串 bind 的组合（同 Kleisli 组合，只是各个接点的 monad 可以不同）。接点声明就是给一个构造子写出它的 monad：bind、pure 和到别的 monad 的转换（自然变换）；核心对每个声明用同一套规则，现在有列表（模块 `list` 声明）和 `X?`（模块 `opt` 声明）两个：

| `G` | `P` | 等于 | 做法（第 3 节） |
|---|---|---|---|
| 外层相同或 `P` 是类型变量（第 1 条） | | 恒等 monad：直接调用 | `Whole` |
| `E?` | 列表（第 2 条） | 从 opt 到列表的转换：零个或一个元素 | `SumToSeq` |
| 其它 | 列表、`X?`（第 3 条） | 列表、opt 的 `pure`：成为一个元素的列表、`some` | `ToSeq`、`WholePure` |
| `[E]` | 不是列表（第 4 条） | 列表的 bind（`concatMap`）；结果是 `S?` 时 none 去掉，即把 opt 的结果转成列表再接起来 | `SeqJoin`、`SeqMap`、`SeqConv` |
| `E?` | 不是列表（第 4 条） | opt 的 bind：有值才调用；结果是列表时先转成列表再用列表的 bind | `SumJoin`、`SumMap`、`SumSeqJoin` |

所有步骤还共用一层效果：全局变量的读写和作用域、`print`，没有值的步骤（`print`、`assert`、赋值、没有结果的函数）原样传下收到的值（同 Haskell 的 `x <$ effect`）。

和程序写出的 `>>=` 不同的有两点：用哪个 bind 由类型定，不由程序写（同一个 `|` 在不同的地方可以是不同的 bind），在运行前唯一定下；中间的类型决定用哪个 bind，所以 `a | (b | c)` 和 `(a | b) | c` 不保证一样，各步怎么读按第 2 节。

## 4. 单独写的函数

不带括号、不带参数写出的函数名（内置函数和 `def` 一样，也包括没有结果的 `print`、`assert`）照填入的规则读，运行前就定（所在位置的类型由同一组的检查推出时，由检查定，《[函数定义](functions.md)》 第 2 节）：

1. 位置要只有一个参数的函数类型时（`filter` 的 `c:a->num`、`best` 的 `p:[term]->[term]`、`f:term->num = ...`），写在那里的一步读那个函数被给的值：没写的最后一个参数由它填入，得到的值接得上要的类型就是这个函数（`(filter small)`、`(filter size)`、`(filter (under 3))`），否则报类型错误，写出还少什么：`(filter under)` 报 `under got 1 of its 2 arguments, so it gives num->num; filter takes c:a->num`，`(best 1 repeat)` 同样（第 8 节）。位置要别的函数类型（几个参数、结果是函数）时，单独写的名字是它的函数值（元组传给 `fs:(term->num, num)` 的参数也是），在程序顶层也是。
2. 别的位置：有上一步的输出时由它填入最后一个参数（最后一个参数是类型变量时也一样，如 `id`）；参数都有了就求值，否则（没有上一步的输出，或者它还少别的参数）是剩下参数的函数值（第 8 节）。

得到的结果或函数值照常交给所在的位置，类型接不上时检查报类型错误，同别的值。

```
(def (small t) (size t) <= 1)
(parse num_type "x + y") | (union id (parse num_type "x")) | (filter small)    # 规则 1：[x]
```

```
(def (h t) (size t) + 1)
(parse num_type "x + y") | (print size h (size + 1) rewrite)   # 规则 2：写 3 4 4 [(x + y)]
1 | (print "a" id) | (print (1 + id))                 # 规则 2：id 由 1 填入，写 a 1，再写 2
```

```
(def (sz t:term) (size t))                    # (sz t:term) num：只差最后一个参数 t
(parse num_type "x + y") | (union id (parse num_type "x")) | (filter (sz < 5)) | main | sz    # 规则 2：条件里用在每个元素上，最后一步给出 3
```

```
(def (under k t) (size t) <= k)
(print size)                           # 规则 2，没有上一步的输出：size 是函数值，print writes size: term->num has no show: function values have no impls
(parse num_type "x") | (print under)   # 规则 2，under 还少 k：函数值，同样报错
```

```
(def (add k n:num) n + k)
(def (two k:num) k * 2)
1 | (two add)     # add 由 1 填入 n，还少 k：add got 1 of its 2 arguments, so it gives num->num; two takes k:num
```

```
size              # 程序开头：size 是函数值 term->num，是程序的值：the program writes its value size: term->num has no show: function values have no impls
size + 1          # size gives term->num here, where + needs a num (the program starts with no previous output)
```

```
1 | print         # 同 1 | (print)：写 1，传下 1
1 | assert        # 1 填入最后一个参数 msg：assert takes msg:text; here it gets a num: (assert c:num msg:text)
1 | (id print)    # print 由 1 填入、求值，没有结果：print gives no value, where id takes x:a
```

求值时照常按第 3 节相接：`(parse num_type "x") | (union id (parse num_type "y")) | (print size)` 里 `size` 拿到一个列表，map，写 `[1, 1]`。

步骤位置上单独写的函数没法求值时（顶层开头没有上一步的输出，或者它还少别的参数）是它的函数值（第 8 节）：顶层开头单独写 `rewrite`、`show`、`size` 是函数值，`(parse num_type "x") | repeat` 是剩下 `n`、`p` 的函数值。参数都写了、只差最后一个参数的调用也一样：顶层开头的 `(rewrite_top rewrite)` 是 `term->term` 的函数值，`(repeat 2 rewrite)`、`(h 4)`（`(def (h n g:[term]) ...)`）是 `[term]->[term]` 的函数值。函数值不能存进没写类型的变量：`t = rewrite` 在顶层开头报 `rewrite gives [term]->[term], a function value: a variable holds one where its type is written, as in t:[term]->[term] = ...`。没有结果的函数也一样：只有一行 `print` 的程序以它的函数值结束，是检查错误（第 6 节、第 8 节）。

**`print` 的参数**（`x:a...`，每个实参各是自己的类型）接有 `show` 的值，不接函数值（《[函数定义](functions.md)》 第 8 节、《[trait 和实现](traits.md)》 第 7 节）。单独写的函数由规则 2 定：有上一步的输出时求值，写出结果（`id` 写出上一步的输出）；求不了值时是函数值，函数类型没有 `show`，检查报错（`print writes size: term->num has no show: function values have no impls`）。括号里的写法按它给出的东西读：调用（也包括写了最后一个参数的调用）、括号里的管线给出它们的值，表达式给出数；给出函数值，或者给出的值含函数值（元组的位置、列表的元素、`X?`、和类型的值）时，同样报错（`print writes (size, 1): term->num has no show: function values have no impls`）。函数变量是函数值，也报错。每个值照检查为它的类型定下的 `show` 的实现写出。

```
t = ((parse num_type "x + 0") | (union id (parse num_type "y")))
(print (drop_identities t) (t | drop_identities) (t | main | size) ((parse num_type "z") | (print "inner")))   # 写 inner，再写 [x, y] [x, y] 3 z
```

"有上一步的输出"是静态的，见第 6 节。函数类型的参数里总有（那个函数被给的值）；不带 `@inline` 的 `def` 的函数体开头没有，除非函数体从一个参数开始（`(def (f g) g | ...)`，《[函数定义](functions.md)》 第 1 节）；`@inline` 的 `def` 在写它的地方展开，函数体开头读调用处的上一步输出（《[函数定义](functions.md)》 第 4 节）。写了括号的 `(minimal minimal_lims)`、`(h)` 是调用，和单独写的一样由上一步的输出填入最后一个参数，没有时是函数值。

## 5. 运算符表达式读什么

运算符表达式是写成中缀的调用（《[表达式](expressions.md)》 第 1 节），和别的一步一样在执行到它的那一刻求值，操作数是值参数，里面没写最后一个参数的调用由上一步的输出填入。值参数（`best` 的个数，`repeat`、`repeat_smaller` 的次数，任何类型的值参数）在调用处求一次值（《[函数定义](functions.md)》 第 2.1 节）：`(repeat (else 1 (size main)) p)` 里的 `main` 是上一步输出的第一个元素（`n:num` 要数，`num?` 的 `(size main)` 由 `else` 给出数，第 3 节第 4 条）。

写在函数类型参数里的一步（运算符表达式、调用、括号里的管线）是一个函数值（第 0 节），不管它给出什么类型，里面没写最后一个参数的调用读的是接它的函数给它的值：

- `filter`、`any`、`all` 的条件 `c:a->num`：给每个元素，各自求值。
- `if` 的条件 `c:a->num`：给 `if` 的最后一个参数 `x` 的值，一个列表就是整个列表，在 `main |` 之后是一个元素；`retry` 的条件 `c:[term]->num` 给 `a` 的结果。
- **没有最后一个参数的函数**（声明的函数，如 `&&`、`||`）：它的读一个值的函数参数读**所在这一步的值**，即这一步收到的、由上一步的输出给它的值。检查把那个参数的输入类型和这一步的输入合一，运行时实现把这一步的值交给它。这是一般的规则，不只对运算符：`(&& a:num b:a->num...)` 的 `b` 在 `x | (if (1 && size > 2) ...)` 里读 `if` 的条件收到的值；没写类型的参数写在这样的位置是函数参数（照它的类型读，《[函数定义](functions.md)》 第 2 节）。`&&`、`||` 从左到右，结果定下后不再求后面的操作数，所以后面的操作数可以不运行（`(0 && ((print "b") | 1))` 不写 `b`）。

```
t = ((parse num_type "x + y") | (union id (parse num_type "x")))
(print (t | (filter (size <= 1)) | main | size))                      # 1
(print (t | (if (any (size <= 1)) (filter (size > 1)) id) | main | size))  # 3
t | main | (if (size > 1) (print "one term after main") id)               # 写 one term after main
```

```
t = ((parse num_type "x + y") | (union id (parse num_type "x")))
t | (if (size > 1) empty id)    # size takes t:term and gives num; here it gets a list ...
```

`def` 的函数体开头没有上一步的输出，`(def (under k) size <= k)` 是类型错误，见《[函数定义](functions.md)》 第 1 节。

## 6. 顶层

程序的顶层语句连成**一条序列**，依次是它的步骤。

- **开头没有上一步的输出**（不是空列表）。这本身不是错误：没写最后一个参数的调用和单独写的函数名在这里是函数值（第 4 节），写在接它的地方（步骤位置、函数类型的位置）照常，`print` 不接它（第 4 节）；写在要别的类型的地方时，检查报类型错误，提示程序开头没有上一步的输出：`(print (size main))` 报 `main gives [a]->a? here, where size takes t:term (the program starts with no previous output)`。

  ```
  (print "hello")                  # 写 hello，程序没有值
  ```

  ```
  (rewrite_top rewrite)            # 参数都写了、只差最后一个参数：term->term 的函数值，作程序的值是错误
  ```

  单独写的函数名和函数变量在这里是函数值（第 8 节）：`rewrite`、`size` 单独作最后一条语句时程序的值是函数值，检查报错（见下）；`(print size)` 报 `print writes size: term->num has no show: function values have no impls`；`size | double` 报 `size gives term->num here, where double takes n:num (the program starts with no previous output)`。

  ```
  mba.split_runs = (else 0 (vars main)) * 3     # main gives [a]->a? here, where vars takes t:term (the program starts with no previous output)
  ```

- **每条语句接着前一条给出的值走**：前面的某一步给出了值，后面的语句就有上一步的输出；以值开头的语句（`(parse num_type s)`、变量）从那个值开始。赋值把收到的值原样传下，所以只有赋值的语句之后仍然没有：`u = (parse num_type "x") | (print size)` 里 `size` 是函数值，检查报错。定义全局变量的项（`mba.keep = 3`，《[管线语言](README.md)》 第 1.1 节）不是语句，不在这条序列里。

  ```
  (parse num_type "x + y")
  (print size)        # 3
  show                # 程序的值：(x + y)
  ```

- **程序的值**是最后一步给出或传下的值：最后一步是没有值的步骤（`print`、`assert`、赋值、没有结果的函数）时是它传下的值；从没有一步给出过值时，程序没有值。程序的值照它的类型的 `show` 写出（`eggy1 run` 写到 stdout），同 `print`，所以它的类型要有 `show`，不能是函数值，也不能含函数值：检查报 `the program writes its value rewrite: [term]->[term] has no show: function values have no impls`、`the program writes its value (size, 1): term->num has no show: function values have no impls`。函数的签名和类型由工具看：`--show-passes`、`--show-builtins`。

  ```
  (parse num_type "x") | (print "a")     # 写 a，程序的值是 x
  ```

  ```
  (parse num_type "x") | k = 5           # 程序的值是 x
  ```

## 7. 元组

- 元组的各位置按第 4 节读，不看写在那里的函数返回什么，位置的类型由检查定：位置要函数类型时（元组交给元组类型的参数）照那个类型读，同参数（《[函数定义](functions.md)》 第 2.2 节，《[元组](tuples.md)》 第 1 节）；别处有上一步的输出时由它填入，几个位置用的是同一个值，是列表时照接点的规则对每个元素运行；没有时是函数值。
- 元组和数、文本一样在步骤之间传：没有值的步骤把它原样传下；`|` 后面不读上一步输出的一步丢掉前一步的值，同第 2 节。
- 给出元组的一步后面，`(tuple.index i)`（`i` 是写出来的数）取那个位置，最后一个参数取同一种元组的函数由元组填入它；别的由它填最后一个参数的调用照接点的规则取它，接不上时报错，写出两边。

```
(def (mk n) (n + 1, n))
(def (swap t:(num, num)) ((tuple.index 1 t), (tuple.index 0 t)))
(def (sum t:(num, num)) (tuple.index 0 t) + (tuple.index 1 t))
(def (pair n:num g:[term]) (g, n))
(print ((parse num_type "x + y") | (size, mul)))             # (3, 0)
(print ((mk 2) | (print "a") | swap) ((3, 4) | sum)) # 写 a，再写 (2, 3) 7
(parse num_type "x + y") | (pair 4) | (tuple.index 0) | main | show # (x + y)
```

```
(def (pair n:num g:[term]) (g, n))
(parse num_type "x") | (pair 3) | size     # size takes t:term; here it gets ([term], num): (size t:term) num
(parse num_type "x") | (pair 3) | main     # ([x], 3)：main 取 l:[a]，元组作成只含它的列表（第 3 节第 3 条）
```

顶层开头的 `(size, 1)` 是含函数值的元组 `(term->num, num)`：能存进变量、交给元组类型的参数，不能写出（第 6 节）。

元组的写法、类型、`index`、拆开绑定和取元组的函数见《[元组](tuples.md)》。

## 8. 部分应用

**规则**：每一步都求值。写出的参数从左往右填参数，上一步的输出填最后一个参数；填不满时，这一步的值是剩下的参数组成的**函数值**，剩下的参数保持原来的顺序。这个值照常往下传，只有下一步接不上时才报错。

- `(def (f1 x:num p:[term]->[term] g:[term]) g | p | (print x))`：`a | (f1 3)` 里 3 填 `x`，`a` 填 `g`，给出 `([term]->[term])->[term]`；`a | f1` 给出 `num->([term]->[term])->[term]`；顶层开头没有上一步的输出时 `(f1 3)` 给出 `([term]->[term])->[term]->[term]`（两个参数 `[term]->[term]` 和 `[term]`，给出 `[term]`）。
- 内置函数一样：`(parse num_type "x") | (repeat 2)` 剩下 `p`；`(if mixed)` 少了 `p`、`q` 和最后一个参数 `x`，给出这三个参数的函数值。
- 最后一个参数是 `TYPE...`、一个实参都没写时，算作最后一个参数没写，由上一步的输出填入一个值：`1 | (print)`、`1 | print` 写 `1`，传下 `1`；没有上一步的输出时是函数值。作函数值时 `TYPE...` 是它的最后一个参数，调用时填一个值。没有结果的函数的函数值没有位置接：交给参数是类型错误（程序开头的 `(id print)` 报 `print has no result, and a function without a result is no value, where id takes x:a`），`print` 不接（`(print print)` 报 `print writes print: a function without a result has no show: function values have no impls`），作程序的值也报错（第 6 节）；程序里写不出每个实参各自的类型，所以它也存不进函数变量。没有结果的函数填满了参数、写在要值的地方，也包括 `print` 的参数，报错：`1 | (id print)` 报 `print gives no value, where id takes x:a`，`(print (say 1))`（《[函数定义](functions.md)》 第 1 节的 `say`）报 `say gives no value, ...`。
- 不是最后一个参数的 `TYPE...` 可以一个实参都不写，得到它自然的空的情形：`(union)`、`(best K)`、`(first)` 没有分支，也就没有结果，给出空列表。
- 管线可以以函数值结束（顶层语句、括号里的管线、`def` 的函数体），程序的值不能（第 6 节）；函数值只能存进写了类型的局部变量（`k:([term]->[term])->[term] = ((parse num_type "x") | (repeat 2))`）。

**函数类型**有任意个参数，参数和结果可以是任何类型：`num->([term]->[term])->[term]`、`text->term`、`(num, num)->num`、`term->term?`、`(text->[term])->[term]`。参数的个数是类型的一部分：`A->B->C` 取 `A` 和 `B` 两个参数，给出 `C`；结果是函数时写在括号里，`A->(B->C)` 只取 `A`，给出 `B->C` 的函数值。两者是不同的类型，不能互相给。

**给出函数值的 `def`**：函数体给出函数值时，这个值就是函数的结果，签名的结果写成那个函数类型。`(def (f1 x:num p:[term]->[term] g:[term]) g | p | (print x))` 之后：

- `(def (h x g) g | (f1 x))` 的签名是 `(h x:num g:[term]) ([term]->[term])->[term]`，类型是 `num->[term]->(([term]->[term])->[term])`；`a | (h 5)` 给出 `([term]->[term])->[term]`。
- `(def (h2 g:[term]) g | (f1 3))` 的类型是 `[term]->(([term]->[term])->[term])`；`a | h2` 填 `h2` 自己的最后一个参数 `g`，给出 `([term]->[term])->[term]`；`a | h` 填 `h` 的 `g`，给出 `num->(([term]->[term])->[term])`。
- 得到的函数值照同样的规则再用：`(def (use3 f:num->(([term]->[term])->[term])) (f 9) | use)` 里 `(f 9)` 填满 `f` 的参数，给出 `([term]->[term])->[term]`，交给 `use`。
- 这样的 `def` 带 `@inline` 时在调用处的运行里给出那个函数值。
- 写类型时照样加括号：`k:num->[term]->(([term]->[term])->[term]) = h`、`(def (use6 f:[term]->(([term]->[term])->[term]) g:[term]) ...)`；签名和报错里写出的类型也带着括号，读回来是同一个类型。

**怎样用函数值**，规则和调用函数一样：

- 下一步由它填最后一个参数：`(parse num_type "x + 0") | (f1 3) | f2`，`f2` 的最后一个参数是 `h:([term]->[term])->[term]`。
- 带参数调用存函数值的参数或变量：`(h drop_identities)`；参数从左填，少写时上一步的输出填最后一个，还剩的就是新的函数值：`k:([term]->[term])->[term]->[term] = (h 2)` 给 `h:num->([term]->[term])->[term]->[term]` 填了 `num`，`(parse num_type "x + 0") | (k drop_identities)` 再填 `[term]->[term]`，上一步的输出填最后的 `[term]`，这才调用 `f1`。
- 传给函数类型的参数：`(call2 f1)`、`(call2 (f1))`，`call2` 取 `h:num->([term]->[term])->[term]->[term]`。这种参数位置（参数不止一个，或者结果是函数）写的就是那个函数值；只有一个参数、结果不是函数的函数类型（`[term]->[term]`、`term->num`、`a->b`、`num->num`），不管参数是什么类型，照第 5 节读：写在那里的一步是函数值，没写最后一个参数的调用读的是那个函数被给的值。
- 单独写在步骤位置时，上一步的输出填最后一个参数：`x | h`。

**接不上时**报错写明那次调用给了几个参数：

```
(def (f1 x:num p:[term]->[term] g:[term]) g | p | (print x))
(def (f2 g:[term]) g)
(parse num_type "x") | (f1 3) | f2     # f1 got 2 of its 3 arguments, so it gives ([term]->[term])->[term]; f2 takes g:[term]
```

`def` 给出的函数值接不上时，报的类型带着括号；参数个数不同的函数类型也接不上：

```
(def (h x g) g | (f1 x))
(parse num_type "x") | h | f2          # h got 1 of its 2 arguments, so it gives num->(([term]->[term])->[term]); f2 takes g:[term]
(parse num_type "x") | (h 1) | f2      # (h 1) gives ([term]->[term])->[term]; f2 takes g:[term]
w:num->[term]->([term]->[term])->[term] = h   # w holds num->[term]->([term]->[term])->[term]; h is num->[term]->(([term]->[term])->[term])
```

```
(parse num_type "x") | (best 1 repeat)    # repeat got 1 of its 3 arguments, so it gives num->([a]->[a])->[a]; best takes p:[term]->[term]...
```

上一步的输出填的是最后一个参数，类型不对也报错：`(parse num_type) | (mix 1 (2, 3))`（`mix` 的最后一个参数是元组）报 `parse gives text->term here, where mix takes t:(num, num) (the program starts with no previous output)`。

**推断**：没写类型的参数带着参数调用时（`(def (k h) (h 3 rewrite))`），写出的参数就是它的全部参数，类型按写法定（字面量是声明的字面量类型，运算符表达式是声明的结果类型；元组、变量、别的表达式的类型由检查定；步骤是只有一个参数的函数，参数和结果的类型也由检查定），结果由这一步所在的位置定，位置也不定时是类型变量，没有默认的类型：`h` 是 `num->([term]->[term])->a`，`(def (ap f) (f 1))` 是 `(ap f:num->a) a`，`(def (f p n g) (p n g))` 是 `(f p:(a->b)->(c->d)->e n:a->b g:c->d) e`；传给函数类型的参数时取那个参数的类型（`(def (k2 h) (call3 h))`，结果是函数的类型也一样：`(def (k6 f g:[term]) g | (use6 f))` 的 `f` 是 `[term]->(([term]->[term])->[term])`）。

**运行时**：函数值是"一次调用加上已经填了的参数"（`eval::Closure`，填了的参数在它的 `Lex::given` 里）。参数都填上时，调用读 `Slot::Given(k)` 取第 `k` 个参数，直接传值，不经过任何变量。一个元组或函数值作为下一步调用的最后一个参数时也这样直接传。

这一节的例子在 `tests/lang/eval-partial.pipe` 里运行。
