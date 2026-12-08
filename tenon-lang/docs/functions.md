# 函数定义

`def` 定义带参数的函数，调用起来和内置函数一样；签名由函数体推出，不用写，可以是多态的（第 2 节）。

本文件的例子都先写《[求值](evaluation.md#choosing)》 第 3.2 节的那组接点定义，再写下面这几行；签名写在 `#` 后，同打印程序时 `def` 前的注释：

```
(def (sq n:num) n * n)                        # (sq n:num) num
(def (add k:num n:num) n + k)                 # (add k:num n:num) num
(def (grow g:[num]) g |> (union id id))        # (grow g:[num]) [num]：列表接上它自己
(def (head l:[num]) (else 0 (index 0 l)))     # (head l:[num]) num：第一个元素，列表为空时 0
xs = (list.concat (list.one 3) (list.one 5))  # [3, 5]
```

<a id="def"></a>
## 1. def 的写法、函数体和没有结果的函数

```
(def (NAME PARAM ...) BODY)                    # 调用是一次运行（第 4 节）
(def (NAME PARAM ...))                         # 没有函数体：没有结果的函数
(def (NAME PARAM ... g) g |> BODY)              # 最后一个参数 g：少写时由上一步的输出填入
(def @inline (NAME PARAM ...) BODY)            # 不开运行，在调用处的运行里执行（第 4 节）
(def @junction (NAME step x) BODY)             # 接点定义：下一步 step 和流过来的值 x（第 10 节）
(def @convert (NAME x) BODY)                   # 转换定义：把 x 转成另一种类型（第 10 节）
(def (OP a b) BODY)                            # 运算符名的函数：写成中缀 a OP b
(def @prefix (OP a) BODY)                      # 写在操作数前：OP a
```

- `def` 是源文本的顶层项（《[程序](program.md#program)》 第 1 节），不是管线里的步骤；之后的项里能用它定义的名字。属性写在 `(NAME ...)` 前，顺序随意；别的属性报 `unknown attribute`。
- **运算符名的函数**（《[词法和语法](syntax.md#lexical)》 第 1 节）：名字是运算符名的 `def` 写成中缀（`a OP b`），恰好两个参数；写 `@prefix` 的写在操作数前（`OP a`），恰好一个参数（`def (^^ a): an infix operator takes two operands; one written before its operand is @prefix`、`a prefix operator takes one operand`）。同一个模块可以有同名的一个中缀函数和一个 `@prefix` 函数，它们是两个函数（`(def (~~ a b) a - b)` 和 `(def @prefix (~~ a) a + 100)`）。`@prefix` 只写在运算符名的 `def` 上（`def @prefix (neg ...): only an operator's name is written before its operand`），可以和 `@inline` 同写，不和 `@junction`、`@convert` 同写；`extern` 和 trait 的方法同样写 `@prefix`。写出来要有看得见的声明（《[词法和语法](syntax.md#fixity)》 第 7 节），签名照写的样子带 `@prefix`（`@prefix (~~ a:num) num`）。
- **没有结果的函数**：头后面什么也不写（`(def (f x))`），或者函数体的各步都不给出值（`(def (say x:num) (print "v" x))`、`(def (check n:num) (assert (n > 0) "n is 0"))`），函数没有结果，同 `(extern (print x:a...) where a: show)`：头后面什么也没有，`extern` 在那里写结果类型，`def` 在那里写函数体。它不因此多一个参数，签名只写头（`(say x:num)`），不加最后一个参数，也没有结果类型。调用照没有值的步骤（《[求值](evaluation.md#passing)》 第 2 节）：`1 |> (say 5)` 写 `v 5`，传下 `1`；顶层的 `(say 5)` 写 `v 5`，没有值；写在要值的地方报 `say gives no value, where id takes x:a`。函数体前面的一步给出了值、最后是 `print` 时，函数体给出那个值：`(def (f g) g |> grow |> (print "a"))` 给出 `[num]`。
- `BODY` 只有一种：一条管线，它最后一步给出的类型就是函数的返回类型（第 5 节），由检查推出，不看写法：列表、一个元素、`X?`、数、文本……（`(def (k3 g) g |> sq)` 是 `(k3 g:num) num`，`(def (f g) (index 0 g))` 是 `(f g:[a]) a?`）。`g |> grow |> head` 给出数，`g |> sq` 在 `g` 是列表时经 `map` 对每个元素运行，给出 `[num]`（同顶层，《[求值](evaluation.md#junctions)》 第 3 节）。只有一步的管线也一样：运算符表达式（`(def (f n) n + 1)` 是 `(f n:num) num`）、字面量（`(def (q) "x + 1")` 是 `(q) text`）、调用（`(def (fv) (list.one 3))` 是 `(fv) [num]`）。不带 `@inline` 的调用都是自己的一次运行，不管返回什么，调用给出一个值，写在要这种值的地方（`(def (q) "x + 1")` 之后 `(assert 1 q)`、`q |> (assert 1)`、`(print q)`）；参数就是头里写的。
- **参数就是头里写的**：函数体不向调用者和管线露出，不由函数体缺什么推出参数。函数体开头没有上一步的输出，除非函数体从一个参数开始；从上一步的输出开始的函数把它写成最后一个参数：`(def (twice g) g |> grow |> grow)`。函数体开头少写最后一个参数的调用是函数值（《[求值](evaluation.md#bare-names)》 第 4 节），接不上所在的位置就是类型错误：`(def (under k) sq <= k)` 报 `def (under k): sq gives num->num here, where <= needs a value (the body starts with no previous output)`，写 `(def (under k t) (sq t) <= k)` 或 `(def (under k t) t |> sq <= k)`。这条说的是函数（不带 `@inline` 的 `def`）；`@inline` 的 `def` 是宏，在写它的地方展开，是函数体露出来的唯一地方（第 4 节）。
- **最后一个参数**（少写时由上一步的输出填入，《[求值](evaluation.md#missing-args)》 第 1 节）：
  - 最后一个参数单独写在函数体开头（没写类型，或写了类型）时，函数体从它开始：调用少写它时绑定上一步的输出（`(f x)` 在 `a |> (f x)` 里即 `(f x a)`），写全时就是写出的值。没写类型时，它的类型由接收它的那一步按接点的规则（《[求值](evaluation.md#junctions)》 第 3 节）推出：`(def (f p:[num]->[num] g) g |> p |> grow)` 是 `(f p:[num]->[num] g:[num]) [num]`，`(def (h g) g |> sq)` 是 `(h g:num) num`；接收它的函数的最后一个参数是类型变量时，它也是类型变量：`(def (kk g) g)` 是 `(kk g:a) a`。只把收到的值往下传的步骤（赋值、`print`、`assert`、没有结果的函数）不算接收它，看再下一步。最后一个参数是 `num` 的函数拿到一个列表时，经 `map` 对每个元素运行（`xs |> h` 给出 `[9, 25]`）。
  - 最后一个参数由用法推出（`(list.index 0 g)`、`(p g)`）、函数体是读它的表达式时，也是这样。`(def (twice p g) (p (p g)))` 是 `(twice p:a->a g:a) a`。
  - 函数体不以最后一个参数单独开头时（以值、表达式或别的调用开头；值也包括数、文本和值参数），不管最后一个参数是什么类型，它照常由调用填入，函数体开头没有上一步的输出：`(def (double n:num) n * 2)` 写全是 `(double 3)`，写在 `|>` 后面时取前一步给出的数（`xs |> head |> double` 给出 6，《[求值](evaluation.md#missing-args)》 第 1、2 节）。
- 函数体里的名字在读到定义时解析。`@inline` 函数只能用在定义之后，用的是那时的定义（之后重新定义它，不会改变已经读好的、用到它的函数体）。不带 `@inline` 的 `def` 在定义之前也能调用，调用在运行时取这个名字最后的定义（第 6 节），所以 `def` 可以互相调用。
- 打印程序时 `def` 照写下的样子写出，前一行注释是它的签名（`# (twice p:a->a g:a) a`）：参数的类型里没有类型变量时带类型（`n:num`、`s:text`、`p:[num]->[num]`、`r:[num]`），有类型变量的不写（程序里写不出类型变量，读回来再推一遍得同一个签名），所以读回来不变。`@inline` 的 `def` 是宏，没有自己推出的签名，注释照头写下的样子打印，不加类型（`# @inline (lim n p:[num]->[num])`）。`def` 调用里唯一的、也是最后一个的函数参数照内置函数的写法打印，不加括号（它读到 `)` 为止）。

<a id="params"></a>
## 2. 参数：值参数和函数参数

参数按类型分两种，内置函数和 `def` 一样：

| 种类 | 类型 | 实参 | 调用时 |
|---|---|---|---|
| **值参数** | 不是函数类型的任何类型：`num`、`text`、宿主登记的外部类型、列表 `[X]`、`X?`、元组、类型变量 | 任何给出这个类型的值的写法（2.1） | 在调用处求一次值，按值传 |
| **函数参数** | 函数类型 `A->B`、`A->B->C`…… | 函数值，或写在那里的一步（2.2） | 不求值；是闭包，每次被调用时才运行（第 3 节） |

种类只由类型定：一个参数是不是函数类型。值参数之间没有区别：数、文本、列表、外部值、元组的写法、求值的时刻、在函数体里的读法、能不能写在 `@inline` 函数里，都一样；函数参数之间也没有区别，不按结果是不是数或文本分。

<a id="value-params"></a>
### 2.1 值参数

- **写法**：实参是一项，读法同赋值的右边（《[变量与作用域](variables.md#assignment-rhs)》 第 6 节）：数、字符串、名字（变量、值参数、全局变量、没有参数的函数如 `inf`、`empty`）、元组 `(a, b)`、括号里的调用、管线或表达式；运算符表达式是一项（`(f sq / 2)` 即 `(f (sq / 2))`）。单独写的函数名照《[求值](evaluation.md#bare-names)》 第 4 节：只差最后一个参数时由上一步的输出填入、求值（`(hold grow)` 的 `r` 是上一步的输出经过 `grow` 的结果）。不是变量、函数或定义的名字照第 3 节：这一项里有赋值绑定它时是局部变量，否则是未知的名字。赋值不是一个值（`(index n = 3 xs)` 报 `an assignment is a step; compare with ==`）。
- **求值**：在调用处、函数体运行之前求一次，按写出的顺序从左到右；里面没写最后一个参数的调用由这一步的上一步的输出填入（《[求值](evaluation.md#missing-args)》 第 1 节）。调用经 `map` 之类的接点对每个元素调用时，每个元素是一次调用，参数各求一次，读的是那个元素。实参是一个作用域，同赋值的右边：全局变量在里面的绑定到实参结束为止（局部变量照常属于所在的运行，《[变量与作用域](variables.md#locals)》 第 5 节）。
- **转换**：写出的实参不经接点，值原样交给参数，类型合不上时至多经一个 `@convert`（《[求值](evaluation.md#convert)》 第 3.3 节；`one` 把一个值作成只含它的列表）；不逐个元素调用，给列表要元素的地方报错。类型接不上时报错写出两边：`(def (f r:[text]) r)` 之后 `(f 3)` 报 `f takes r:[text]; here it gets a num: (f r:[text]) [text]`。
- **函数体里**：值参数是一个只读的值，读法同值变量（《[变量与作用域](variables.md#locals)》 第 5 节）：`(sq t)`、`n + 1`、单独写 `r` 给出它的值；交给函数时同写出的实参。被调用的函数看不到它，它不能被赋值。文本不能拼成变量名：要哪个变量就把它的值作参数传。
- 函数体里后面的步骤改了什么，值参数也不变：`(def (f n g:[num]) g |> sq |> (any (id == n)))` 调用成 `xs |> (f head)` 时 `n` 是调用时上一步输出的第一个元素 3，给出 0（`sq` 之后的第一个元素是 9）。

<a id="function-params"></a>
### 2.2 函数参数

- **写法**：实参是一项：
  - 单独的函数名（内置函数、`def`）、函数变量、函数参数：那个函数值；函数参数就是它的实参本身，号相同，传下去不另算层（递归里一层层原样往下传也一样）；
  - 少写了参数的调用：剩下参数的函数值（《[求值](evaluation.md#partial)》 第 8 节）；
  - 别的写法（调用、括号里的管线、表达式、元组、常量）：类型只有一个参数 `A->R`（`R` 不是函数）时是一个函数值，里面没写最后一个参数的调用读这个函数被给的 `A` 的值，不管 `A` 是什么类型（`(filter (sq <= 20))`、`(ap (add 1))`；`(ap 4)` 是常量函数）；类型有几个参数时，这一步要给出这个类型的函数值。
- **调用**：`(f x)`、`x |> f`，写在表达式里、步骤里都一样；写出的参数原样或经一个 `@convert` 交给 `f` 的参数类型（`(def (ap f:num->num t:num) (f t) + 0)`）。
- 是闭包：见第 3 节。

一个位置是值还是函数，由被调函数在那里的参数类型定，在运行前定下，对每个被调函数（内置函数、之前定义的 `def`、同一组的 `def`）规则都一样：不是函数类型时是值（2.1），只有一个参数、结果不是函数的函数类型是读那个函数被给的值的一步（不管结果是什么类型），别的函数类型是函数值（2.2）；类型变量不是函数类型。读那个值的一步不管结果是数、文本、列表还是别的类型，都同样按一步读（运算符表达式也是一步）。函数值接不接得上那个函数类型由检查看（`(def (use4 f:num->[num]->([num]->[num])->[num] g:[num]) (f 1 g grow))` 之后 `(use4 h xs)` 报 `use4 takes f:num->[num]->([num]->[num])->[num]: (use4 f:num->[num]->([num]->[num])->[num] g:[num]) [num]; h is num->[num]->(([num]->[num])->[num])`）。被调函数的签名在读的时候已知时（内置函数按声明，之前的组的 `def` 按推出的签名）立刻照这条读；被调的 `def` 和写调用的函数体在同一组里（互相调用，第 6 节）、那个参数在头里没写类型时，它的类型和函数体一起推出：实参照写法读成上面三种，由整组的检查按参数推出的类型选一种。写出的元组交给元组类型的参数时，它的各位置照参数的类型在那个位置上的类型同样读，已知时立刻读，同一组时由检查选（《[元组](tuples.md#syntax)》 第 1 节）。参数的类型查完整组还是类型变量时，它是值参数（第 2.3 节），实参照值读，同被调函数不在这一组时一样：`(def (a n g) g |> (if (n > 0) (b grow (n - 1)) id))` 和 `(def (b p n g) g |> p |> (a n))` 不管谁先写，`b` 的函数体把 `p` 推成 `[num]->[num]`，`grow` 是函数值（`xs |> (a 2)` 给出 8 个元素）；`p` 只交给组里别的函数、哪里都不定它的种类时，`grow` 在调用处由上一步的输出填入，求一次值。

<a id="untyped-params"></a>
### 2.3 没写类型的参数：种类和类型的推断

- **种类由用法定**：写在步骤位置读上一步的输出（`g |> p`）、带参数调用（`(p x)`）、交给别的函数的函数参数时是函数参数（那个函数和它在同一组、那个参数没写类型时，随那个参数推出的类型，第 2.2 节末）；别的用法（运算符的操作数、交给值参数、单独作一个值、单独写在赋值的右边、全局变量赋值的右边、作元组的位置）是值参数（`(def (f g) x = g |> x)` 是 `(f g:a) a`），类型由检查给，读的时候不定类型。两种用法都有时报错，写出先查到的用法：`parameter g is used as a value and as a function, the step g`、`parameter p is used as a function, a->b, and as a value`。
- **类型由检查定**，只从函数体推出（不看调用处，没有默认类型）。函数体里所有用法一起解：
  - 值参数同值变量，类型由接点定：交给 `assert` 的 `msg` 是 `text`，交给 `sq` 是 `num`；交给运算符 `+`、`<` 这些方法时同另一个操作数的类型（`(def (f n) n + 1)` 是 `(f n:num) num`），没有什么定下时签名带约束（`(def (add m n) m + n)` 是 `(add m:a n:a) a where a: arith`）。
  - 作为参数传给另一个函数的函数参数时，就是那个参数的类型（`(list.map f l)` 的 `f` 是 `a->b`，`(filter c)` 的 `c` 是 `a->num`，`(use4 h xs)` 的 `h` 是 `num->[num]->([num]->[num])->[num]`）。
  - 写在步骤位置时是一个函数：它的最后一个参数是前一步给出的值的类型，它的结果是下一步要的类型。
  - 最后一个参数的类型是接收它的那一步按接点的规则要的类型（第 1 节）。
  - **推广**：函数体查完后还没定下的类型成为签名的类型变量，按出现的先后写成 `a b c ...`，函数是多态的，每个调用处各自实例化：`(def (f3 p r g) g |> p |> r)` 是 `(f3 p:a->b r:b->c g:a) c`，`(def (kk g) g)` 是 `(kk g:a) a`，有全局变量 `cap = 0` 时 `(def (f2 n p g) g |> cap = n |> p)` 是 `(f2 n:num p:a->b g:a) b`，带参数调用的参数的结果、它的参数也一样（`(def (ap f) (f 1))` 是 `(ap f:num->a) a`，第 8 节）。在签名的类型变量上调用 trait 的方法（直接或经过别的带约束的函数）时，签名带上约束：`(def (show_it x) (pretty x))` 是 `(show_it x:a) text where a: pretty`（《[trait 和实现](traits.md#constraints)》 第 3 节）；比较、算术、写出值也一样，`==`、`same`、`distinct`、`first` 要 `eq`，`< > <= >=` 要 `ord`（`(def (lt m n) m < n)` 是 `(lt m:a n:a) num where a: ord`），`+ - * /` 要 `arith`，`print` 要 `show`：`(def (has x l) l |> (any (id == x)))` 是 `(has x:a l:[a]) num where a: eq`，`(def (say x) (print "say" x))` 是 `(say x:a) where a: show`（《[trait 和实现](traits.md#builtin-traits)》 第 7 节）。函数体里调用自己用推广前的类型。程序里不写类型变量（注解里写 `a` 报 `unknown type`）。
  - 用法互相矛盾时报错，写出两边的类型：`(def (f n:num g) (n g))` 报 `parameter n is used as num and as a function`；写了注解的（`(def (f c:num->text g:[num]) g |> (filter c))`）报 `parameter c:num->text is used where a->num is wanted`；一个值交给两个要不同类型的接点：`(def (a3 g) (sq g) + (head (grow g)))` 报 `parameter g goes where grow takes g:[num] and where sq takes n:num; the types written do not tell which it is: write g:TYPE`（只在写出类型能解决时；哪种类型都接不上时报接不上的那一处，《[求值](evaluation.md#junctions)》 第 3 节）。函数体里没用到时给警告（`parameter q is never used in the body`），每个函数都一样，没有函数体的也是。
  - 接点的选法取决于还没定的参数类型时，等别的用法定下它，最后由定义唯一定下，否则报错要写类型（《[求值](evaluation.md#pending-types)》 第 3.5 节）。
- 可以写类型：`p:[num]->[num]`、`r:[num]`、`ns:[text]`、`n:num`、`s:text`、`x:text?`、`k:num?`、`u:(num, text)`、和类型 `x:(list num)`、`x:(opt num)`（即 `x:num?`）、`r:<ok: num | err: text>`（《[和类型、case 和类型别名](sums.md)》），以及别的函数类型（`pred:text->num`、`c:[num]->num`、`f:num->num?`、`f:num->num`、结果是函数的 `f:num->(([num]->[num])->[num])`，第 8 节）；类型的写法见《[词法和语法](syntax.md#types)》 第 4 节。写了的类型就是它的类型，用法照样要和它接得上。
- 参数只在函数体里看得见（词法绑定），不参与全局变量的查找，不能赋值（`a = id`、`n = 3` 都报 `parameter a cannot be assigned`）；不能和变量、函数（包括 `inf`）、`def` 名、`def`、`extern` 或函数自己同名，也不能重复。
- 参数个数的检查和内置函数一样：多写了参数时按个数报错附上签名：`(add 1 2 3)` 报 `add takes 2 arguments; |> gives the last: (add k:num n:num) num`；参数本身出错时只报那个参数的错误（`(def (f n:num g:[num]) g)` 之后 `xs |> (f grow)` 的 `n:num` 处：`grow gives [num], not a num`），内置函数和 `def` 的调用一样。少写了参数的调用、单独写出的有参数的函数是剩下参数的函数值（《[求值](evaluation.md#partial)》 第 8 节）；没有参数的写了参数报 `clock takes 0 arguments: (clock) num`。

<a id="calls-closures"></a>
## 3. 值、调用和闭包

值有这几种：数、文本、列表、外部值、none、元组、函数值（《[值、类型和管线](pipeline.md#values)》 第 1 节）。

- **变量和参数的值**：值变量（在文字里前面已经绑定过，`t = ...`）、值参数、函数的最后一个参数，单独写成一个名字时是一个值，给出它存的值，不读上一步的输出；`empty` 是空列表。名字不满足这些条件时读成函数名（所以写错的名字报 `unknown name foo`）。
- **以值开头的管线** `g |> a |> b` 是这个值依次经过各步的结果，即 `(b (a g))`；不以值开头的管线 `a |> b` 是一个函数值。值怎样在步骤之间传见《[求值](evaluation.md#passing)》 第 2 节。
- **函数值**：函数参数是函数值（如 `[num]->[num]`）；`(p g)` 或 `g |> p` 调用它，`(p (p g))` 调用两次。函数的名字带不带括号都是调用（`f` 即 `(f)`），参数没填完时调用的值就是剩下参数的函数值，一个也没填时是这个函数本身（《[求值](evaluation.md#model)》 第 0 节）。

**调用**：

- 少写最后一个参数和写全的调用见《[求值](evaluation.md#missing-args)》 第 1 节。写出的最后一个参数和别的值参数一样是一项（2.1：变量名、参数、常量、数、字符串、元组，或括号里的一步，`(f x (sq |> grow))`：以值开头时是那个值经过各步，否则是上一步的输出经过各步；`x` 读的仍是上一步的输出，所以和 `sq |> grow |> (f x)` 只在 `x` 不读它时相同：`(def (f x:num g:[num]) g |> (add x))` 之后 `xs |> (f head (sq |> grow))` 给出 `[12, 28, 12, 28]`）：`a |> (twice grow t) |> sq`、`u = (twice grow t)`。
- 内置函数也可以写出最后一个参数，任何类型都一样：`(index 0 xs)`、`(distinct xs)`、`(filter (id > 3) xs)`、`(assert 1 "a")`、`(id 1)`（写出的最后一个参数不经接点，列表写给 `msg:text` 的 `(assert 1 xs)` 报 `xs holds [num], not a text`）；只在写满了参数、后面又是一项时才这样读（`(if c a u)` 的 `u` 是参数 `b`）。`(index 0 xs)` 给出 `X?`，那组接点不给 `X?` 写接点：要它带的值写 `(else D X)` 或 `case`。
- 一个名字在它写的地方不是变量、参数、函数或定义时，只在这一项（`def` 的函数体，或顶层的一项）里有赋值绑定它（写在它前面或后面、分支里都算）时是局部变量，由读写检查判断（`(f x u) |> u = 3` 报 `reads variable u where it may be unbound: ...`）；否则是未知的名字，写在哪个位置都一样（步骤、调用的参数、赋值的右边）：`(size nope)`、`(f x nope)` 报 `unknown name nope`，和已知的名字只差一两个字母时加上 `; did you mean ...?`，运算符的操作数里写 `unknown name nope`。没有参数的函数后面多写的名字按个数报错（`(clock x)` 报 `clock takes 0 arguments: (clock) num`）。
- 一步的参数里少写了最后一个参数的调用由上一步的输出填入（《[求值](evaluation.md#missing-args)》 第 1、5 节）；`def` 的函数体开头没有上一步的输出（第 1 节）。

**函数参数是闭包**：传进去的函数带着它写下时所在的运行，即调用处的局部变量和参数。它在被调用的函数里每用一次就运行一次，但：

- 读写的是调用处的局部变量（条件里的 `input` 是调用处的那个变量）；
- 里面的参数指写下它的那个函数的参数，参数再往下传时层层回到写下它的地方：`(def (k p:[num]->[num] g:[num]) g |> p)`、`(def (f n g) g |> (k (if (head <= n) grow id)))` 里的条件在 `k` 里面运行，读的仍是 `f` 的 `n`（`xs |> (f 3)` 给出 `[3, 5, 3, 5]`）。

全局变量沿调用链动态查找（《[变量与作用域](variables.md#global-scope)》 第 1 节），读的是它运行时的绑定。

局部变量的读写检查对函数参数在调用处做：它可能在调用里的任何时候运行，也可能运行多次或不运行（同递归的 `def` 反复调用的函数参数）。所以要让被调函数每做完一件事就更新调用处的变量，把更新它的一步作为函数参数传进去。

<a id="inline"></a>
## 4. 一次运行和 `@inline`（宏）

**不带 `@inline` 的调用是一次运行**，不管函数体给出什么类型：

- 它是作用域：函数体里的赋值在返回时撤销；函数体读得到调用处的绑定（动态作用域）。
- 它有自己的局部变量：调用处的局部变量看不到（值参数除外），函数体里绑定的在返回后也看不到。

**`@inline` 的 `def` 是宏，不是函数**：在写它的地方展开，不开新的运行，共享调用处的作用域，局部变量各是各的：

- 函数体的各步接在调用处的序列里（调用写成 `NAME` 或 `(NAME ARG ...)` 都是；函数体写成 `a |> b` 还是 `(a |> b)` 都一样），里面给全局变量的赋值作用到那条序列的末尾（有全局变量 `cap = 0` 时，`(def @inline (lim n p:[num]->[num]) cap = n |> p)` 之后 `xs |> (lim 2 grow) |> (print cap)` 写 2）。函数体绑定的局部变量（值变量、函数变量、拆开绑定 `(a, b) = t` 的名字，《[元组](tuples.md#binding)》 第 3 节）同 `case` 分支绑定的名字（《[和类型、case 和类型别名](sums.md#case)》 第 4 节）：每个调用处各自改名，只在这次展开的函数体里读得到，调用之后读不到（`(f 1) |> x` 报 `unknown name x`），不和调用处同名的变量冲突，同一条序列里的几次调用可以绑定不同类型的值（`(def @inline (f t) t |> x = id |> x)` 之后 `(f 1)` 和 `(f "x")` 可以写在一起）。函数体开头少写最后一个参数的一步读调用处的上一步输出：`(def @inline (lb) sq |> (add 1))` 在 `a |> lb` 里就是 `a |> sq |> (add 1)`（`3 |> lb` 给出 10）。这是函数体露出来的唯一地方，它的参数仍只是头里写的，签名照头写，不加参数。
- 函数体按展开后的样子在调用处检查（类型、局部变量和赋值的检查、警告）。函数体是按类型变量写的：它的值参数和它绑定的值变量存调用给它们的值，调用给的是函数值时也一样（`else` 在 `o:(num->num)?` 上给出函数值，《[和类型、case 和类型别名](sums.md#default)》 第 7 节），同不带 `@inline` 的多态 `def`；"值变量不存函数值"只查调用处自己写的变量。打印定义和展开处的错误照函数体写的名字写，不写每次展开的改名。定义时只读名字和语法（未知的名字在定义处报错），类型在每个调用处各查一次，各用那个调用的类型（`(def @inline (pair_of x) (x, x))` 在 `(pair_of 1)` 里给出 `(num, num)`，在 `(pair_of "a")` 里给出 `(text, text)`），每个调用的接点各自决定；没有调用的宏不查类型。展开处的错误写在调用所在的项里，前面写出这个调用：`(def @inline (inc n) n + 1)` 之后 `(inc "a")` 报 `in @inline (inc "a"): n + 1 has operands of two types: text and num`。名字是运算符的 `@inline` 定义（模块 `num` 的 `!= > >= && ||`）的调用写成中缀，报错不带这个前缀，说写下的调用和操作数（`x` 是文本时 `x > 3 has operands of two types: text and num`、`o gives num?, where a num is needed: write (else D o)`）：检查把操作数当作参数的实参在调用处查，值参数的是值，函数参数的是读所在这一步的值的一步，不管函数体给它什么（《[求值](evaluation.md#operator-reading)》 第 5 节）；函数体里的参数照操作数写下的样子命名。
- 它不是函数值：单独写的名字（要参数或要上一步输出的宏；不写参数的 `(h)` 同 `h`，《[求值](evaluation.md#model)》 第 0 节）不能传给函数类型的参数，不能存进函数变量，也不能打印（`(list.map h xs)` 报 `h is @inline, a macro put in place where it is written, which is no function value: ...`）。写在函数类型位置里的调用 `(h ...)`、含它的管线 `(h |> id)` 是在那里展开，可以写：`xs |> (union id (lim 2 grow))`。不带参数、只给出一个值的宏（`(def @inline (two) 2)`）就是那个值。
- 读到时就展开：之后重新定义它，已经读好的地方不变（没有晚绑定，第 6 节）；它不能调用自己（直接或经过别的 `@inline`）。
- 参数照第 2 节传：值参数（也包括最后一个参数）在调用时求一次值，按值传，放在调用处变量表里这次调用自己的名字下（`g#N`，用户写不出），函数体里的 `g` 读它，所以嵌套的调用互不覆盖；函数参数是闭包。任何类型的参数都可以。参数的种类按函数体里的用法定（2.3），调用处按种类读实参：函数参数照 2.2，没写类型的值参数的实参照写出的样子读（2.1），它的类型在展开处检查。
- 函数体以最后一个参数单独开头时（没写类型或写的不是函数类型，同第 2 节），调用少写它时它是调用处上一步的输出，写出时是写出的值；以值、表达式或别的调用开头时，最后一个参数和别的参数一样，不管类型。开头的赋值的右边是值时（`x = t`、`(a, b) = (t, t)`），看它后面的第一步：`(def @inline (f t) x = t |> x)` 以值开头，`(f 1)` 写在没有上一步的输出的地方给出 1，同写在那里的 `x = 1 |> x`。所以 `(def @inline (first_of l) l |> (index 0))` 之后，`(first_of r)` 是 `r` 的第一个元素，单独写在要元素的地方是上一步输出的第一个元素（`xs |> first_of` 是 3），照写下的样子打印（`(first_of r)`、`first_of`）；展开后的那一步给出函数体给出的类型。
- 给出数、文本、元组或函数值的函数也可以带 `@inline`：函数体在调用处的运行里求值，给出那个值（`(def @inline (cube n:num) n * n * n)`、`(def @inline (mk n) (n + 1, n))`）。

要让全局变量的赋值影响调用处后面的步骤，用 `@inline`；要隔离，用不带属性的 `def`。局部变量两种都不和调用处共用。

<a id="result-type"></a>
## 5. 返回类型

返回类型就是函数体的类型，推出的签名的最后写着它：`(try_without p:[num]->[num] g:[num]) [num]`、`(def (big k g:[num]) (head g) > k)` 的 `(big k:num g:[num]) num`。

- 函数的调用写在哪里都一样读：没有参数时写名字，有参数时写 `(NAME ARG ...)`，写在步骤位置、表达式里、要文本的地方、赋值右边、`print` 的参数里都是同一个调用；它给出的类型接不接得上所在的位置由检查看，不看它返回什么来读，内置函数、之前定义的 `def` 和同一组的 `def` 都一样（`(def (z1 x:num) x + 1)` 之后 `(if 1 (z1 2) id 0)` 给出 3：`if` 的 `p:a->b` 那一步给出数；`(def (l1 t:num) (list.one t))` 之后 `((l1 3) + 1)` 报 `(l1 3) gives [num], not a num`）。
- 返回数的函数写在要 `num` 的地方：`(if (big 3) p id)`、`(filter (big 3))`、`n = (big 3)`、运算符的操作数；也可以作管线的一步（《[求值](evaluation.md#passing)》 第 2 节）。最后一个参数没写时由上一步的输出填入，写了时是那个值：`(big 3 t)`、`(big 3 (grow |> grow))`。没有参数的函数写在括号里时，`(f)`、`(f t)`、`(f (a |> b))` 是调用，`(f < 3)` 是括号里的管线（一步运算符表达式）。
- 返回数的函数的调用和别的一样是一次运行，带 `@inline` 时在调用处的运行里求值。
- `X?` 给要数的地方是检查错误（《[求值](evaluation.md#convert)》 第 3.3 节），所以返回数的函数要写出空列表时用的数，如 `(def (small k g:[num]) (else 0xffffffffffffffff (index 0 g)) < k)`。
- 相邻步骤的类型按《[求值](evaluation.md#passing)》 第 2、3 节相接。

<a id="redefinition-recursion"></a>
## 6. 名字、重新定义、先调用后定义和递归

- 函数名和同一个模块里的变量、函数（内置的和已定义的 `def`）不能重复（报 `the name of a function or form`、`the name of a variable`）；不同模块可以有同名的函数，不带模块的 `(def (f) ...)` 定义本模块的 `f`，`(def (m.f g) ...)` 重新定义模块 `m` 的 `f`（《[名字和模块](modules.md#define-in-module)》 第 5 节）。`def @inline` 可以重新定义已有的 `@inline` 函数，之后的项用新的定义，已经读好的调用不变；带不带 `@inline` 的定义不能互相替换（`f is already defined as a function that runs on its own; a later definition replaces it only with the same attributes`，反过来是 `... as a function @inline; ...`）。
- **不带 `@inline` 的 `def` 按全名是全局的，调用时才取定义**：程序先整个读完、检查，再执行；`def` 的调用在运行时取这个全名**最后的**定义。后面的 `def` 重新定义同一个名字时（同一个或之后的源文本、`import` 的文件），替换它的所有调用，也包括在它之前读好的调用（别的函数的函数体、导入的模块里的、传给内置函数的函数参数）。新的定义按原来的签名检查：参数和结果先定成原来的类型再推函数体，新的函数体可以更一般（`(def (f g) g)` 替换 `(f g:[num]) [num]` 时签名仍是原来的），参数的个数和种类对不上时报两个签名（参数名可以不同）（`f is defined before as (f g:[num]) [num]; a later definition replaces it only with the same signature, not (f n:num g:[num]) [num]`）。新的函数体照常读，给出的类型不是原来的结果类型时由检查报错（原来给出列表、新的给出文本，`(def (f g) (show g))`：`the body gives text, where its definition before gives [num]`）。宿主的库给程序留的管线就这样被程序替换。
- **先调用后定义**：定义的先后不影响类型，不用为此写类型。同一个源文本里，前面的项和函数体可以调用后面才定义的 `def`。检查前先把源文本的所有项读成语法树，不带 `@inline` 的 `def` 按函数体里调用的 `def` 分组：互相调用（直接或经过别的 `def`）的在同一组。被调用的组先推出签名并泛化；同一组的 `def` 一起推断，组内的调用用同一个还没泛化的类型，整组推完再泛化（同 Haskell 顶层定义的依赖分析）。组里的函数体只读一次，读的时候组里的函数只知道头：参数的个数、写了的类型，以及最后一个参数是不是调用少写时由上一步的输出填入的、函数体开始的值（函数体以它单独开头，它没写类型或写的不是函数类型；这条只看头和函数体的写法，每个不带 `@inline` 的 `def` 都按它定，所以组里组外一样）。取决于它们的类型的读法不在读的时候定，由整组的检查定（同 Haskell 先推断类型、再按类型展开）：头里没写类型的参数那里的实参见第 2 节末；组里的函数给出什么（列表或别的值、数、文本、没有值）是它的结果类型，由检查推出；它的调用和任何函数的调用一样，写在步骤、表达式、要文本的地方都读成一个调用，由检查看接不接得上（第 5 节）；函数体开头没有上一步的输出、第一个调用的是组里的函数时，后面的步骤按有和没有上一步的输出各读一遍，由检查按那个函数给不给出值选一种（`(def (f n:num) (g n) |> sq)` 里 `g` 没有结果时 `sq` 是函数值，第 4 节）。检查先定下已知的类型定得下的，用法不约束的照最一般的读（同组外：`(def (kk g) g)` 的 `g` 是任意类型的值参数）：没有用法说它是函数的参数是值参数，没有用法说它没有结果的函数给出一个值；整组一起这样定下后再接着定，所以和函数体检查的先后无关。函数体给出数或文本的（检查推出的，如 `(def (f n:num) (g n))` 和 `(def (g n:num) (n == 0) || (f (n - 1)))` 都给出数），是返回数或文本的函数（第 5 节）。只给出互相给出的结果时，结果是类型变量：`(def (f n:num) (g n))` 和 `(def (g n:num) (f n))` 是 `(f n:num) a`、`(g n:num) a`。推不出唯一的类型时是类型错误，提示写出参数的类型，不按默认猜。函数体（`@inline` 的也是）也可以读同一个源文本里后面才赋值的全局变量，类型取自定义它的赋值；全局变量的定义调用了读它的函数时是环，报错（`this item uses the item at line N, which uses it: only functions (def without @inline) may use each other`）。
- **递归**：任何不带 `@inline` 的 `def` 都可以调用自己，直接、经过别的函数或经过函数参数（交给内置函数的函数参数也是）；循环就是递归写的 `def`。解析时不检查会不会停；运行时嵌套的调用（`def` 的调用、函数值的调用、内置函数运行它的函数参数）多于这次运行设定的层数时，运行以错误 `recursion deeper than 2000 calls in f, the run's limit` 结束（层数是运行入口的设定 `max_depth`，核心的默认值 2000，见《[宿主怎样登记](host.md)》 第 6 节），`f` 是超出的那一层调用的函数：`def` 是它的名字，函数值、闭包是它在源文本里写的那一段，原样照抄（括号、空白、注释和换行都在内，`(id + 1)`；`@inline` 定义的函数体里写的取定义所在的源文本，比如 std 的 `num.tn`），单写的名字和语言做出、源文本里没有的项写出它的项：`(def (loop n:num) (loop n) + 1)` 之后 `(loop 1)` 报 `recursion deeper than 2000 calls in loop, the run's limit`。一个调用的值参数在进入这个调用、算它这一层之前求值（不管最后一个参数写没写出），所以实参里的调用和这个调用在同一层：`(def (deep n:num x:num) x |> (if (n == 0) id (deep (pred n))) |> (id + 1))` 里每个 `pred` 和它的结果交给的 `deep` 一样深，`(deep 1999 0)` 最深的调用正好是第 2000 层，不超。剩下的栈不到 1 MB 时，调用在新分配的 8 MB 栈段上继续，所以到默认的 2000 层也不会栈溢出（Windows 主线程的栈只有 1 MB）。
- **自尾调用**：不带 `@inline` 的 `def` 在函数体的尾位置调用它自己（运行时这个全名的最后的定义就是正在运行的这一个）时，这次调用不另算一层，栈也不随次数增长：它在原地接着运行函数体，所以递归写的循环没有次数的限制（`(def (count n:num acc:num) (if (n == 0) id (count (n - 1) (acc + 1)) acc))` 之后 `(count 1000000 0)` 给出 1000000）。尾位置是：函数体的序列的最后一步；尾位置上的 `case` 的分支；尾位置上的内置函数调用里 `@tail` 参数的实参（`if` 的两个分支，《[语言的模块](std.md#declarations)》 第 1 节）；尾位置上的 `@inline` 调用展开后它的函数体里的尾位置，包括写在那里的函数参数的实参（第 4 节）。一步要原样交给它所在的位置才是尾位置：经接点交给它的（一个列表经 `map` 的每个元素）、它的结果还要经 `@convert` 的不算。别处的调用照常算层：运算符的操作数、值参数的实参（调用时就求值）、赋值的右边、后面还有一步的（`((down (n - 1)) |> id)`）。互相在尾位置调用的 `def`（`even` 调 `odd`、`odd` 调 `even`）每次仍算一层，函数值的调用、不带 `@inline` 的 `def` 运行它的函数参数也是。自尾调用照它代替的递归看全局变量：每次调用是一个作用域（第 4 节），一轮里的赋值在下一轮看得见，都到最初那次调用返回时撤销。

<a id="errors"></a>
## 7. 错误和警告

解析时报错（《[检查与警告](errors.md)》有全部的检查）：参数名冲突、重复、用法矛盾、被赋值；未知的类型、属性；一个值交给两个要不同类型的接点（`parameter g goes where ... write g:TYPE`）；调用处参数的个数不对（按个数报，附上签名）；函数写在 `=` 左边（`f is a function and cannot be assigned`）；函数给出的类型接不上所在的位置（返回列表的函数写在表达式里：`(l1 3) gives [num], not a num`）；要数的地方给了列表（《[求值](evaluation.md#junctions)》 第 3 节）；重新定义 `def` 时签名或属性不同；读没绑定的局部变量（每个 `def` 的函数体单独检查，参数算已绑定）。

只给警告：函数体里没用到的参数；定义了却没用到的函数（`(def (f p n) ...) is never used: it runs only where a later item calls it`）；丢掉前一步的值的、不读上一步输出的一步（《[求值](evaluation.md#passing)》 第 2 节）；以及《[检查与警告](errors.md)》对每条管线做的那些检查，对每个 `def` 的函数体也单独做。

<a id="function-values"></a>
## 8. 函数类型和函数值

函数值的类型是 `A->B`：参数可以有多个，`A->B->C` 取 `A` 和 `B`，给出 `C`，参数的个数是类型的一部分；参数和结果可以是任何类型（`num->([num]->[num])->[num]`、`text->num`、`(num, num)->num`、`num->num?`、`(text->[num])->[num]`），结果是函数时写在括号里：`A->(B->C)` 只取 `A`，给出 `B->C` 的函数值，和 `A->B->C` 是不同的类型。参数本身是函数类型时也写在括号里：`([num]->[num])->[num]` 取一个管线。只有一个参数、结果不是函数的函数类型（`text->num`、`[num]->[num]`、`a->b`、`num->num`、`(num, num)->num`）的参数照第 2.2 节读：写在那里的一步是函数值，没写最后一个参数的调用读的是那个函数被给的值，不管参数是什么类型；别的（`num->([num]->[num])->[num]`、`[num]->(([num]->[num])->[num])`）写的就是函数值本身，它从部分应用或给出函数值的 `def` 来（《[求值](evaluation.md#partial)》 第 8 节）。

**函数值从哪里来**：

- **少写了最后一个参数的调用**：写在函数类型的位置时是函数值，类型是"最后一个参数 -> 返回"：`sq`、`(add 1)` 是 `num->num`，`grow`、`(union id grow)` 是 `[num]->[num]`，`(big 20)` 是 `[num]->num`。顶层开头没有上一步的输出时，只差最后一个参数的调用写在哪里都是这样的函数值（《[求值](evaluation.md#bare-names)》 第 4 节）。
- **部分应用**：缺的参数没有由上一步的输出填入的调用给出缺的参数的函数值：`xs |> (if (head > 1))` 是剩下 `p`、`q`、`x` 的函数值 `([num]->a)->([num]->a)->[num]->a`（缺的参数要一起填，列表接不上），《[求值](evaluation.md#partial)》 第 8 节的 `f1` 写在取它整个类型的参数位置时是它整个的函数值（《[求值](evaluation.md#partial)》 第 8 节）。
- **写在函数类型位置的表达式或管线**：函数值，里面没写最后一个参数的调用读这个函数被给的值（《[求值](evaluation.md#operator-reading)》 第 5 节）：`(keep_if (sq <= 20))`。
- **函数参数**（第 2 节）和**函数变量**：函数变量是存函数值的局部变量（《[变量与作用域](variables.md#locals)》 第 5 节），要写类型：`f:num->num = sq`、`small:num->num = (sq <= 20)`、`f:num->num = (under 20)`、`g:[num]->[num] = (union id grow)`（类型只有一个参数、结果不是函数时，右边是读那个函数被给的值的一步，运算符表达式也是一步，它给出的值要接得上结果的类型：`(def (f n:num) sq)` 之后 `h:num->num = (f 2)` 报 `(f 2) gives num->num; it is bound to num->num`；别的函数类型时右边是那个类型的函数值）。不写类型时是值变量，类型是右边给出的值的类型（上一步给出 `[num]` 时，`f = (index 0)` 是 `num?`，`t = grow` 是 `[num]`；右边给出函数值时报错）。同一个名字只能存一种（`f is a function variable, so it cannot hold the value 3 gives`、`t is a value variable, so it cannot hold a function value`）。
- **单独写的函数名**（内置函数和 `def` 一样）：什么时候是函数值、什么时候求值，见《[求值](evaluation.md#bare-names)》 第 4 节。
- **给出函数值的 `def`**：函数体给出函数值（`(def (h x) (f1 x))`）时，这个函数值就是结果，签名是 `(h x:num) ([num]->[num])->[num]->[num]`，`h` 的类型是 `num->(([num]->[num])->[num]->[num])`（《[求值](evaluation.md#partial)》 第 8 节）。
- **返回数、最后一个参数没写的调用**：`(def (under k t) (sq t) <= k)` 是 `(under k:num t:num) num`。写在要数的地方时由上一步的输出填入（一个元素，`xs |> head |> (if (under 9) sq id)` 给出 9），得一个数；写在只有一个参数的函数类型的位置时，那个函数被给的值填入 `t`（`(filter (under 20))`、`(keep_if (under 20))`，《[求值](evaluation.md#bare-names)》 第 4 节）。`(def (f) x + 1)`（`x` 是存数的全局变量）没有参数，返回数。

**调用**：`(pred t)` 或 `t |> pred`（作运算符的操作数时写在括号里，`((pred t) > 5)`、`(t |> pred)`），和 `(p g)` 一样，写出的参数原样或经一个 `@convert` 交给 `pred` 的参数（`(def (ap f:num->num t:num) (f t) + 0)`）；单独写在要数的地方时由上一步的输出（或函数类型位置上那个函数被给的值）填入（`(filter (f < 5))`）。没写注解的参数被这样调用时，参数类型由检查定（`(def (ap f t:text) (f t) > 1)` 是 `(ap f:text->num t:text) num`）。参数不止一个的函数值照调用函数的规则调用：`(h 3 grow)` 从左填参数，少写时上一步的输出经接点填缺的，接不上时给出新的函数值；没写注解的参数带着参数调用时，写出的就是它的全部参数（`(def (k h) (h 3 grow))` 的 `h` 是 `num->([num]->[num])->a`）。函数变量的值是闭包：绑定时抓下它读到的局部变量当时的值和调用的参数，在哪里用都一样，之后再给那些变量赋值也不影响它；`(def (f n g) g |> small:num->num = (sq <= n) |> (keep_if small))` 里的 `small` 在 `keep_if` 里面求值时读的仍是 `f` 的 `n`。所以函数变量的值里不能给它绑定所在的运行的局部变量赋值（`(def (f g:[num]) g |> c = g |> k:[num]->[num] = (c = (grow c) |> grow) |> k |> c)` 报 `f binds k to a function value that assigns c, a variable of the run where k is bound: ...`，赋值只会落在副本上），要更新调用处的变量就把管线作为函数参数传（第 3 节）；只在函数值里面绑定的局部变量照常。函数值在造出时复制它读到的变量，函数参数做成的函数值也一样（`h:num->num = q` 复制 `q` 的实参这时读到的调用处的变量）；它的函数体给这些副本赋值时，这个赋值只在这一次调用里看得见：每次调用都从造出时复制的值开始，函数值没有可变的状态。`(def (twice q:num->num) h:num->num = q |> (h 0) + (h 0))` 之后，`(def (t n:num) c = n |> (print (twice (c = c + 1 |> c))) |> c)` 的 `(t 10)` 打印 22（两次调用都从 `c` 为 10 开始），给出 10；函数参数本身被调用时（`(q 0)`、`0 |> q`，写在哪里都一样，`if` 的分支里也是）照第 3 节在调用处的运行里运行，给调用处的 `c` 赋值，`(q 0) + (q 0)` 是 23，`c` 成为 12。实参里先赋值、后读的变量（`(newest = id |> low + newest)` 的 `newest`）函数值不复制：在函数值里它是每次调用自己的变量，赋值不落到写下实参的运行里。函数参数传进去的是参数和写下它的运行（第 3 节）。

**函数类型之间没有转换**：函数值只交给同一个函数类型的位置（类型变量照常合一），`num->num` 不当 `[num]->[num]` 用，`[num]->num` 不当 `num->num` 用；单独写的函数名、函数变量、函数参数都一样（《[求值](evaluation.md#bare-names)》 第 4 节）。要逐个元素用一个函数时写成一步，由接点逐个调用：`xs |> (union id (add 1))` 给出 `[3, 5, 4, 6]`，`(filter (big 4))` 里 `big` 的最后一个参数是 `g:[num]`，元素经 `@convert one` 成为只含它的列表。要数的位置给 `a->num` 的函数时由上一步的输出填入（第 5 节）。

接不上时报错写出两边的类型：`f:num->num = sq` 之后 `xs |> (union f)` 报 `union takes p:[a]->[b]...: (union p:[a]->[b]... l:[a]) [b]; f is num->num`，`xs |> f:num->num = (union grow)` 报 `f holds num->num; (union grow) is [a]->[b]`。函数变量的调用和别的调用一样读：`f:num->num` 单独写在步骤位置拿到列表时经 `map` 对每个元素调用，给出 `[num]`（同 `sq`，不看结果是不是数）。

**函数值不能写出**：函数类型没有 `show`，所以 `print` 和程序的值不收函数值和含函数值的值，检查报 `... has no show: function values have no impls`，见《[trait 和实现](traits.md#builtin-traits)》 第 7 节。要看函数的签名和类型用宿主的工具（打印程序时写出各 `def` 的签名，列出内置函数的声明）；语言的测试用 `# expect signature NAME: SIGNATURE` 查推出的签名。

核心函数和推出的 `def` 是多态的（第 2 节），用户不写类型变量。语言里没有遍历列表元素的循环：对每个元素做的事由库或程序的接点（《[求值](evaluation.md#choosing)》 第 3.2 节那组的 `map`、`each`）或 `list.map` 这类函数做（《[求值](evaluation.md#junctions)》 第 3 节）。

例子（各段都能读进来，`#` 后是签名或程序的值）：

```
(def (keep_if pred g:[num]) g |> (filter pred))    # (keep_if pred:num->num g:[num]) [num]
xs |> grow |> (keep_if (sq <= 20))                   # [3, 3]

(def (under k t) (sq t) <= k)                     # (under k:num t:num) num
xs |> grow |> (filter (under 20)) |> (if (head |> (under 9)) grow id)   # [3, 3, 3, 3]

(def (each_of f:num->num g:[num]) g |> f)
xs |> (each_of (add 1)) |> f:num->num = (sq <= 20) |> (filter f) |> h:num->num = (add 10) |> (each_of h)   # [14]

(def (pick pred t) t |> (if ((pred t) > 5) grow id))   # pred 推成 [num]->num
xs |> (pick (head * 2))                                # 对 t 求值：t 的第一个元素的两倍是 6，给出 [3, 5, 3, 5]

cap = 0
(def (with_cap n p:[num]->[num] g) g |> cap = n |> p |> (print cap))
(def (app p:[num]->[num] g:[num]) g |> p)
xs |> (app (with_cap 8 grow))                          # def 少写最后一个参数：写 8，给出 [3, 5, 3, 5]

(def (keep_if pred g:[num]) g |> (filter pred))
(def (small_only n g) g |> small:num->num = (sq <= n) |> (union id grow) |> (keep_if small))
xs |> (small_only 20)                                  # small 在 keep_if 里读 small_only 的 n：[3, 3, 3]
```

<a id="examples"></a>
## 9. 例子

每段是一个独立的例子：

```
(def (twice g) g |> grow |> grow)
(def @inline (lb) sq |> (add 1))
xs |> lb |> twice                       # 即 xs |> sq |> (add 1) |> twice：[10, 26, 10, 26, 10, 26, 10, 26]

cap = 1
(def (scaled g:[num]) g |> (add cap))
(def (try_without p g) g |> (union p (cap = 0 |> p)))
xs |> (try_without scaled)             # 即 (union scaled (cap = 0 |> scaled))，在 try_without 的运行里：[4, 6, 3, 5]

(def (hold r:[num] p g) g |> p |> (union id r))   # (hold r:[num] p:a->[num] g:a) [num]
xs |> t = (union id) |> (hold t grow)             # [3, 5, 3, 5, 3, 5]

(def (f p:[num]->[num] g) g |> t = (union id) |> p |> t)
xs |> t = (union id) |> (f (t |> grow))   # 参数里的 t 读调用处的 t，f 最后的 t 读 f 自己的 t（警告：f: t does not read the previous step's output, which is dropped）：[3, 5]

(def (if_small k p g) g |> (if (head <= k) p id))
(def (f n g) g |> (if_small (n * 2) (grow |> (filter (id <= n)))))
xs |> (f head)                          # n 是调用时上一步输出的第一个元素 3；filter 在 if_small 里运行，读 f 的 n：[3, 3]

cap = 0
(def @inline (lim n p:[num]->[num]) cap = n |> p)
xs |> (lim (head - 1) grow) |> (print cap)    # cap 的赋值作用到序列末尾，print 也读到：写 2，给出 [3, 5, 3, 5]

(def (tagged n p:[num]->[num] g) g |> (assert 1 n) |> p)   # (tagged n:text p:[num]->[num] g:[num]) [num]
xs |> (tagged "first" grow)

(def (f p:[num]->[num] g:[num]) g |> p)          # 最后一个参数 g：(f grow) 在管线里即 (f grow <上一步的列表>)
(def (twice p g) (p (p g)))                     # (twice p:a->a g:a) a
(def (big k g:[num]) (head g) > k)              # (big k:num g:[num]) num
xs |> (f grow) |> t = (union id) |> u = (twice grow t) |> (if (big 2) u id)   # u：16 个元素

(def (first_after g:[num]) g |> grow |> (else 0 (index 0)))       # 最后一步给出数：(first_after g:[num]) num
(def (h g:[num]) g |> sq |> head > 3)
(def @inline (k p g:[num]) g |> p |> (union id g))
xs |> t = grow |> (if ((head t) < first_after) (k grow t) id) |> (filter (h (sq |> grow)))   # [3, 5]
```

<a id="junction-defs"></a>
## 10. `@junction` 和 `@convert` 的定义

`@junction` 定义一个**接点**：管线里一步的值怎样交给下一步；`@convert` 定义一个**转换**：把一个值转成另一种类型。一步的值怎样交给下一步只由这两种定义给出，核心和语言的模块不带任何接点（《[求值](evaluation.md#junctions)》 第 3 节）。两者都是 `@inline` 的 `def`（第 4 节），多带一个角色。

**名字是自己取的**：接点和转换的名字（下面的 `apply`、`each`、`when`、`machine`、`wrap`）和参数名（`step`、`x`、`l`、`o`、`t`）都是写定义的人取的，不是语言的标识，换成别的名字行为不变：`(def @junction (apply next v) (next v))` 和下面的 `apply` 一样。核心只认三样：

1. 属性 `@junction` 或 `@convert`；
2. 参数的位置：`@junction` 恰好两个参数，**第一个是下一步**（函数），**第二个是流过来的值**；`@convert` 恰好一个参数，是要转换的值；
3. 由函数体推出的签名：流过来的值和下一步的类型套得上这个签名，这个接点才用得上（几个都套得上取最具体的，《[求值](evaluation.md#choosing)》 第 3.2 节）。

接点不按名字调用，两个参数由核心在每个接点处给：第一个是那一处的下一步做成的闭包（缺参数的调用，`5 |> (add 2)` 里是还缺最后一个参数的 `(add 2)`），第二个是上一步的值，原样交进来。所以 `5 |> inc` 选中 `apply` 时就是 `(apply inc 5)`：`step` 是 `inc`，`x` 是 5，函数体 `(step x)` 即 `(inc 5)`。下一步要的类型和交给它的值合不上、接点是带一个 `@convert` 选中的时，转换发生在值填进 `step` 的参数时（下一步 `twice` 要 `[num]` 时，`3 |> twice` 里 `step` 收到 3，经 `@convert one` 成 `[3]` 再调用 `twice`），接点的函数体照样原样交出它的值。

```
(def @junction (apply step x) (step x))                  # @junction (apply step:a->b x:a) b
(def @junction (each step l) (list.flat_map step l))     # @junction (each step:a->[b] l:[a]) [b]
(def @junction (when step o) (case (some v) (opt.some (step v)) none none o))   # @junction (when step:a->b o:a?) b?
(def (fold_from f st es i) (case (some e) (fold_from f (f (st, e)) es (i + 1)) none st (index i es)))
(def @junction (machine step t) (st, es) = t |> (fold_from step st es 0))       # @junction (machine step:(a, b)->a t:(a, [b])) a
(def @convert (wrap x) (opt.some x))                     # @convert (wrap x:a) a?
```

| 定义 | 函数体做什么 | 什么时候用上它 |
|---|---|---|
| `apply` | 把值原样交给下一步，调用一次 | 下一步收得下这个值 |
| `each` | 对列表的每个元素调用下一步，给出的列表接起来 | 流过来的是列表，下一步收一个元素、给出列表 |
| `when` | 有值才调用下一步，结果包成 `X?`；none 时给 none | 流过来的是 `X?`，下一步收 `X` |
| `machine` | 流过来的是状态和一串事件，逐个事件调用下一步得新状态（循环在普通的递归 `def` `fold_from` 里） | 流过来的是 `(状态, [事件])`，下一步收 `(状态, 事件)`、给出状态 |
| `wrap`（`@convert`） | 把值包成 `X?` | 要 `X?` 的地方给的是 `X` |

在接点处怎样选（流过来的值和下一步的类型套进签名，取最具体的，填进去的值合不上时至多一个 `@convert`）见《[求值](evaluation.md#choosing)》 第 3.2、3.3 节。Result、状态机、解析器的例子在 `tenon-lang/tests/lang/eval-junction-bodies.tn`。

- **写法**：`@junction` 和 `@convert` 本身就是 `@inline`，不再写 `@inline`（`def @junction: a @junction def is @inline already; write @junction alone, without @inline`），两个也不同时写（`a def is @junction or @convert, not both`）。`@junction` 恰好两个参数，先是下一步、后是流过来的值；`@convert` 恰好一个参数；个数不对报 `a @junction def takes two parameters, the step, a function, and then the value that flows to it: (NAME step x)`、`a @convert def takes one parameter, the value it converts: (NAME x)`。都要有函数体（`a @junction def has a body, the value it gives`）。之后再定义同一个名字要带同样的属性（第 6 节，`j is already defined as a function @junction; a later definition replaces it only with the same attributes`），后面的替换前面的。
- **名字不在普通的名字空间里**：只在选接点和打印时用，不能按名字调用（`(apply inc 4)`、在函数体里调用自己都报 `unknown name apply`），也不和别的 `def`、标签撞名：`@convert some` 和标签 `some` 并存，`(def (apply n) ...)` 和 `@junction apply` 并存。它们仍属于所在的模块：别的模块的接点按全名重新定义（模块 `m` 的：`(def @junction (m.apply step x) (step x))`），在看得到 `m` 的接点的模块里代替原来的定义，`m` 自己的接点读入 `m` 时已经选定，不变（《[名字和模块](modules.md#import)》 第 3 节）；不带模块的同名定义是本模块的新定义，和原来的一起参加重叠的检查。
- **签名**：头里不写类型变量（程序写不出），签名由函数体推出并泛化，同不带 `@inline` 的 `def`（第 2、5 节）：函数体照"一次运行的函数体"检查一次，推出的签名是定义的签名，所以这两种 `@inline` 定义有签名，普通的 `@inline` 仍然没有。函数体里的调用要实现时，签名带上约束（`(def @convert (self_eq x) x == x)` 是 `@convert (self_eq x:a) num where a: eq`）。`@junction` 的第一个参数必须推出函数类型（`its first parameter n is the step, a function; here a`）。接点处的下一步总是一个参数（缺几个参数就是它们的元组，《[求值](evaluation.md#junction-site)》 第 3.1 节），所以要填几个值时函数体交给 `step` 一个元组（`(step (st, e))`）；`step` 推出两个参数的定义在接点处套不上。打印程序时在注释里写出属性和推出的签名（`# @junction (apply step:a->b x:a) b`），定义照写的样子写出。
- **函数体里没有数据流动**：函数体里不选接点，`|>` 只分开各步，前一步给出的值不交给后一步；函数体用写出参数的调用（`(step x)`、`(list.map step l)`）、`(a, b) = t`、右边写出的赋值、写出被拆值的 `case`。`(step x)` 是写出参数的调用，不是接点。没写参数的调用照第 8 节是函数值：`x |> step` 的值是 `step`，`(step x) |> id * 2` 报 `id gives a->a here, where * needs a num (the body starts with no previous output)`。函数类型的位置上的 `(add 1)` 是部分应用的函数值。
- **不能递归**（同 `@inline`，它的名字也不能调用）：要循环就调用普通的递归 `def`（上面的 `fold_from`）。
- **运行**：每个接点处调用函数体，`step` 是那一处的闭包（《[求值](evaluation.md#junction-run)》 第 3.6 节）；函数体是 `(step x)` 时直接调用 `step`，函数体是按顺序在自己的参数上调用一个内置函数时直接调用那个内置函数。
- **重叠**：读完整个程序（包括导入的所有模块，不看打开了哪些）后，同一种角色的定义两两比较，按它们匹配的类型：`@junction` 是（流过来的值，下一步）的类型，`@convert` 是（转换前，转换后）的类型。一个定义**比另一个具体**，是它的类型是另一个的特例（单向匹配：另一个的类型变量换掉就得到它的）。两个定义的类型能合一时，合一的结果（两者的交）要被盖住：其中一个比另一个具体（`each` 的下一步给列表，比 `map` 的 `step:a->b` 具体），或者有第三个定义的类型正好是这个交。否则报 `@junction left and right both take a step (num, text)->a on (num, text), and neither is more specific: define a @junction for that`（`@convert` 写 `both convert num to (num, num)`）。类型一样（只差类型变量的名字）的两个定义报 `@junction apply and call both take a step a->b on a; keep one`，导入了有 `@junction apply` 的模块、程序再写自己的 `@junction apply` 也是（`@junction apply and apply both ...`）。后面的定义替换同名的前一个，只比较最后的那个。这个检查只看定义之间；步的签名是多态的、在接点处才分不出的（`apply` 和 `map` 不重叠，`id` 却两个都匹配），在接点处报（《[求值](evaluation.md#choosing)》 第 3.2 节）。
