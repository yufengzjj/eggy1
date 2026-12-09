# 检查与警告

全部的检查错误、运行时失败和警告的目录：每一类列出报错的写法和管它的规则所在的地方。规则本身写在各主题的文档里。

本文件的例子都先写《[求值](evaluation.md#choosing)》 第 3.2 节的那组接点定义，再写下面几行：

```
(def (inc n:num) n + 1)
l = (list.concat (list.one 1) (list.one 2))     # [1, 2]
keep = 2
s = "y"
o = (list.index 5 l)                            # num?，none
(type t <a: num>)                               # 没有 eq、ord、show 的别名
(def (add k:num n:num) n + k)
(def (two k:num) k)
(def (under k:num n:num) n <= k)
(def (lbl n:text x:num) x)
(def (say x:num) (print "v" x))
(def (ap f:(num->num)->num) 0)
(def (f1 x:num p:[num]->[num] g:[num]) g |> p)
(def (f2 g:[num]) g)
```

<a id="check-errors"></a>
## 1. 检查错误

读完程序后检查，出错时拒绝整个程序，只报第一个错误（一个源里按读的次序；它后面的项仍读完，好定下签名的约束，但它们的错误不报，《[trait 和实现](traits.md#constraints)》 第 3 节）：

<a id="top-level"></a>
### 1.1 顶层和定义次序

- 顶层：读了顶层不一定绑定过的局部变量（`the program reads variable t where it may be unbound: ...`）；`import` 写在顶层以外、找不到文件、成环；同一个变量再定义时存的是另一种值（全局变量和顶层的函数变量互换：`NAME is defined before as A; a later definition replaces it only with the same kind of value, not B`；全局变量换了类型：`s = 3: s holds text, so it cannot be bound to num: 3 gives num`，《[变量与作用域](variables.md#top-level-definitions)》 第 7 节）；全局变量的定义定不下类型（`e = empty: empty gives [a]: a variable holds a value of one type, which its definition decides`）；一行写了几项（`;` 报 `unexpected character ';' in pipeline`，《[词法和语法](syntax.md#lines)》 第 2 节）。
- 顶层的定义次序（《[变量与作用域](variables.md#top-level-definitions)》 第 7 节）：一步读它自己定义的名字（`n = n * 2 reads n, the name it defines`），或读一个定义在它之后执行的变量（替换的定义在被替换的位置执行，`a = b * 2 reads b before it is defined`），直接读或在它调用的函数体里读，都在检查时报错。没有定义过的变量是未知的名字（`(print keep2)` 报 `unknown name keep2; did you mean keep?`）。

<a id="names"></a>
### 1.2 名字和模块

- 名字：未知的变量、函数，写在任何位置（步骤、调用的参数、赋值的右边）都按一般的未知名字报（`unknown name nope`；`print` 的参数也一样），和某个已知名字只差一两个字母时加上 `; did you mean any?`。名字里没有符号字符，`keep-whole` 是表达式 `keep - whole`，报 `unknown name whole`，`keep/half` 报 `unknown name half`；名字和符号连写不是一个名字（`a name is letters, digits and _, an operator name only symbols: add+`）。
- 运算符（《[词法和语法](syntax.md#precedence)》 第 5、7 节）：中缀写的运算符名没有看得见的中缀声明（`+. is no infix operator here: no visible (infix ...) declares it`），前缀的同理；空白只在一边（`write a - b: an infix operator has space on both sides or neither`）、前缀的运算符后面有空白（`write -1: a prefix operator stands right before its operand`）、`a -b` 而 `-` 也有看得见的中缀声明（`a -b: write a - b or a (-b)`）；`none` 级别的运算符连写（`1 < 2 < 3: < does not chain; write parentheses`）；同一个符号同一种看得见两个声明，在第二个变得看得见的声明项或 `import` 上报（`+ is declared infix twice here: num (infix left 5) and program (infix left 5)`）；声明项写错（`expected (infix left|right|none N SYM ...) or (prefix N SYM ...), N a digit 0-9, found up`）、一项里同一个符号写两次、带模块。
- 名字：有歧义（几个看得见的模块都有它）、全名的模块没读入或没有这个名字、给别的模块新建名字、局部名字带 `.`、文件名不能作模块名、两个文件给出同一个模块名（《[名字和模块](modules.md#import)》 第 3、4、5 节）。

<a id="wording"></a>
### 1.3 报错怎样说值

- 报错按类型的名字说值：外部类型写 `a NAME`（`a num`、`a text`，`inc takes n:num; here it gets a text`），列表写 `a list`，函数写 `a function`，别的写类型（`num?`、`(list num)`）；没有给某个类型另起的名词。值是 `X?` 或列表、而位置要的类型或实现在 `X` 上成立时，提示写出 `X`：`write (else D X)`、`write (F X), X one element of it`（不写函数的名字：哪个函数取出元素由程序定，`(index 0)`、`(list.index i r)` 都是）。前一个提示里的函数名是值的类型的别名写的 `@default else`（《[和类型、case 和类型别名](sums.md#default)》 第 7 节），核心不认 `else` 这个名字；别名没写 `@default` 的不提示。

<a id="types"></a>
### 1.4 类型

- 类型，照签名（内置函数的 `extern` 声明；`def` 的签名见《[函数定义](functions.md#result-type)》 第 5 节）检查，报错时附上签名：函数的调用不按它返回什么来读，给出的类型接不上所在的位置时报错（表达式里写了给出列表的调用：`(if (list.one 1) id id 3)` 报 `if takes c:a->num; (one 1) gives [num], not a num`）；参数多写了（`inc takes 1 argument; |> gives the last: (inc n:num) num`）；参数的类型接不上（`f takes r:[text]; 3 gives num`、最后一个参数 `inc takes n:num; here it gets a text: (inc n:num) num`、元组：`f takes t:(num, num); ("a", 1) gives (text, num)`，函数类型的位置上那一步接不上：`a position of the tuple takes num->num; show gives text, not a num`，给出的要作转换才接得上时也是（`a position of the tuple takes num->[num]; id gives num`），《[元组](tuples.md#syntax)》 第 1 节；函数值交给取函数值的参数时接不上那个函数类型：`ap takes f:(num->num)->num; inc is num->num`，《[函数定义](functions.md#function-values)》 第 8 节；少写的参数不是错误，这一步给出函数值，《[求值](evaluation.md#partial)》 第 8 节；参数本身的错误只报那个错误，内置函数和 `def` 的调用一样）；拆开绑定的值不是元组、名字个数和位置个数不同（《[元组](tuples.md#reading)》 第 2、3 节）；接不上的函数值（`l |> (f2 (f1 3))` 报 `f1 got 1 of its 3 arguments, so it gives ([num]->[num])->[num]->[num]; f2 takes g:[num]`）；接点处选不出唯一的定义（`id gets [num] by @junction apply and @junction map alike: write the type it takes`，《[求值](evaluation.md#choosing)》 第 3.2 节），几个 `@convert` 一样具体（`@convert A, B all make G P: keep one`），读值的表达式里的调用要的类型没有一个能都给（`in E: ...; no one type goes to all of them as it is or by one @convert`，《[求值](evaluation.md#reading-expressions)》 第 3.4 节）；没有接点接得上不是错误，那一步是函数值（《[求值](evaluation.md#junctions)》 第 3 节原则 3），用错时照这里的别的条报，那一步没有接点交给它值时，它的说明后写出 `(no @junction here hands it the value it reads)`（没有接点定义时 `(list.filter (id == 2) xs)` 报 `filter takes c:a->num; id == 2 gives num->num, not a num (no @junction here hands it the value it reads)`），它是没有上一步输出的调用时写出为什么没有（`(the program starts with no previous output)`、`(the body starts with no previous output)`）；作程序的值、递归或重定义的 `def` 的函数体的结果时同样写出（`the program writes its value inc (the program starts with no previous output): num->num has no show: ...`）；要数的地方给了列表（`(l |> inc) + 1` 报 `inc takes n:num and gives num; here it gets a list: write (inc X), X one element of it`）；`X?` 给了要 `X` 的地方（运算符的操作数、条件、别的参数，《[求值](evaluation.md#convert)》 第 3.3 节）：`o gives num?, where a num is needed: write (else D o)`，全局变量的右边报 `keep holds num, so it cannot be bound to num?: o gives num?; write (else D o)`；单独写的函数名填入后还少参数、给出的函数值接不上所在的位置（`3 |> (two add)` 报 `add got 0 of its 2 arguments, so it gives num->num->num; two takes k:num`，《[求值](evaluation.md#bare-names)》 第 4 节）；程序开头没有上一步的输出、函数值写在要别的类型的地方（`inc + 1` 报 `inc gives num->num here, where + needs a num (the program starts with no previous output)`；导入的模块的语句里写 `(module m starts with no previous output)`，《[求值](evaluation.md#top-level)》 第 6 节）；没有结果的函数的完整调用写在要值的地方，`print` 的参数也算（`print gives no value, where id takes x:a`、`(print (say 1))` 报 `say gives no value, where print takes x:a...`，变量的右边报 `print gives no value, where y is bound`）；没有结果的函数的函数值交给参数（`print has no result, and a function without a result is no value, where id takes x:a`）；函数类型的位置上那一步填入后接不上（`l |> (filter under)`，`under` 取两个数，报 `under takes (k:num, n:num); here it gets a num: (under k:num n:num) num`）；一个值交给两个要不同类型的地方（写出类型能解决时 `parameter g goes where ... write g:TYPE`，不能时报接不上的那一处：`(def (f r) (lbl r (inc r)))`，`lbl` 的第一个参数是文本，报 `lbl takes n:text; parameter r is num`）；`==`、`!=` 两边的类型不同（`"x" == 3 compares text and num`；一边是 `X?`、另一边是 `X` 时提示写出 `X`：`o == 3 compares num? and num: write (else D o)`），别的运算符的两个操作数类型不同（`1 + "x" has operands of two types: num and text`）；管线给出的类型接不上所在的位置（值参数 `i:num` 的实参：`(list.index (l |> (union id)) l)` 报 `(union id l) gives [num], not a num`；重新定义的函数体以数结束而原来的给出文本：`the body gives num, where its definition before gives text`）。
- 外部类型的类型参数个数和登记的不同（`(def (f x:(array num num)) x)` 报 `type (array num num) of parameter x: array has 1 type parameter, as in (array a); found (array num num)`，`num has no type parameters; found (num num)`，《[值、类型和管线](pipeline.md#foreign)》 第 4 节）。

<a id="assignment"></a>
### 1.5 赋值

- 赋值（《[变量与作用域](variables.md#assignment-rhs)》 第 6 节）：给函数、参数赋值；全局变量的右边不是它的类型（`keep = (l |> inc)` 报 `keep holds num, so it cannot be bound to [num]: (l |> inc) gives [num]`，`s = 8` 报 `s holds text, so it cannot be bound to num: 8 gives num`，`keep = ns` 报 `keep holds num, so it cannot be bound to [num]: ns gives [num]`）；局部变量再绑定时右边的类型和前面的不同（`n holds num?, so it cannot be bound to [num]: (union id) gives [num]`）（前一个绑定的类型在那里还不知道时也是这条，《[变量与作用域](variables.md#locals)》 第 5 节），或者值变量和函数变量互换（`f is a function variable, so it cannot hold the value 3 gives`）；函数变量的值给它所在的运行的局部变量赋值（`g:[num]->[num] = (c = (union c id) |> id)` 报 `the program binds g to a function value that assigns c, a variable of the run where g is bound: ...`，《[函数定义](functions.md#function-values)》 第 8 节）；值变量存的是函数值（`(h, k) = (f, 2)` 报 `position 0 of (f, 2) gives num->num, a function value: a variable holds one where its type is written, as in (h:num->num, k) = (f, 2)`）。条件里写了 `=`（`(if (id = 3) ...)`）报 `an assignment is a step; compare with ==`。

<a id="definitions"></a>
### 1.6 定义：def、@junction、@convert、extern、foreign

- 定义（《[函数定义](functions.md)》）：`def` 名和变量、函数同名，重新定义 `def` 时签名不同，带不带 `@inline` 的定义互相替换（《[函数定义](functions.md#redefinition-recursion)》 第 6 节）；未知的属性、类型；运算符名的 `def` 不是恰好两个参数（写 `@prefix` 的不是恰好一个），`@prefix` 写在不是运算符名的 `def` 上或和 `@junction`、`@convert` 同写（《[函数定义](functions.md#def)》 第 1 节）；`def` 的参数和已有的名字同名或重复、用法矛盾（一个参数既作值又作函数、或作两种类型）。`@inline` 函数的定义只查名字和语法，它的类型在每个调用处按展开后的样子查，错误前面写出那个调用（`in @inline (inc "a"): ...`，《[函数定义](functions.md#inline)》 第 4 节）。
- `@junction`、`@convert` 定义（《[函数定义](functions.md#junction-defs)》 第 10 节）：参数个数不对、没有函数体、和 `@inline` 或彼此同写、下一步推出的不是函数、按名字调用（也包括调用自己：`unknown name j`）；读完程序后，两个定义的类型相交而谁也不比谁具体、也没有第三个定义正好是交，或两个的类型一样。
- `extern`、`foreign` 写在语言和宿主登记的源以外；名字是运算符名的 `extern` 没写 `@rust PATH`（`install` 报，《[名字和模块](modules.md#registered-only)》 第 7 节）；类型的 `@default` 写在不是一个参数的别名上、写两次（《[和类型、case 和类型别名](sums.md#default)》 第 7 节）。

<a id="traits"></a>
### 1.7 trait 和实现

- trait 和实现（《[trait 和实现](traits.md#errors)》 第 6 节）：trait 的头不是一个字母、方法签名里有别的字母或未知的类型、方法的属性不是 `@pure`、方法名重复；trait 名和别名同名、定义两次；方法和本模块的函数、变量、`def`、标签同名，重新定义方法；未知的 trait；`impl` 的类型不是构造子带不同的字母、写在 trait 和类型以外的模块、一个类型两个实现、缺方法、多方法、方法写两次、方法的 `def` 带属性或参数个数不对、函数体把类型的字母定成具体的类型、`@pure` 的方法的实现不纯；调用处没有实现（也包括函数类型）、要的实现落在定不下的类型上（歧义，没有例外）；重新定义的 `def` 多要约束；程序里写 `where`；程序的 trait 用运算符作方法名。语言的 `eq`、`ord`、`arith`、`show`（《[trait 和实现](traits.md#builtin-traits)》 第 7 节）：比较的值（`==`、`!=`、`distinct`、`same`、`first`）的类型没有 `eq`、`< > <= >=` 的操作数没有 `ord`（`(a 1) < (a 1): t has no ord: write (impl (ord t) ...)`，`(a 1) > (a 1)` 同样报 `(a 1) > (a 1)`，不带 `in @inline` 的前缀）、`+ - * /` 的没有 `arith`、`print` 的参数或程序的值的类型没有 `show`，函数值和含函数值的值都是（`print writes inc: num->num has no show: function values have no impls`、`the program writes its value inc (the program starts with no previous output): num->num has no show: function values have no impls`、`(a 1) == (a 1): t has no eq: write (impl (eq t) ...)`、`(list.one (a 1)) |> distinct` 报 `distinct: t has no eq: write (impl (eq t) ...)`，经过类型变量的 `(f inc)` 也报，《[函数定义](functions.md#function-values)》 第 8 节），类型定不下（`empty |> distinct`、`(print none)`）；`@derive` 的 trait 不是 `eq`、`ord`、`show`，写两次，带的类型没有实现（《[trait 和实现](traits.md#derive)》 第 8 节）。

<a id="sums"></a>
### 1.8 和类型、类型别名和 case

- 和类型、类型别名和 `case`（《[和类型、case 和类型别名](sums.md)》）：和里没有标签、标签重复、`>=` 连写；别名不是和、参数不是不同的字母、右边有未知的类型或字母、参数个数不对、和外部类型同名、一个模块里定义两次、递归不在和里、递归的参数不是它自己的参数、递归类型没有有限的值、标签带函数；标签和本模块的函数、变量、`def` 或别的标签同名，重新定义标签；`case` 的分支写法不对、标签不是这个和的、同一个标签两个分支、没写全也没有 `_`、`_` 不在最后、只有 `_`、不带值的标签写了绑定、分支给出的类型不同、一部分分支不给出值、拆的值接不上。

<a id="definite-assignment"></a>
### 1.9 局部变量的明确赋值

- 读局部变量（值变量和函数变量，写在哪里都一样）前面没有**一定**先执行的、绑定它的赋值（明确赋值，规则只按结构定，见《[变量与作用域](variables.md#locals)》 第 5 节）：`reads variable t where it may be unbound: bind it (t = ...) before the read, not in an argument of a call`；这只报这一项里有赋值绑定的名字，这一项里哪里也不绑定、也不是任何名字的名字写在任何位置都报 `unknown name foo`（《[函数定义](functions.md#calls-closures)》 第 3 节）。

<a id="runtime"></a>
## 2. 运行时失败

检查通过的程序求值不出错（《[求值](evaluation.md#model)》 第 0 节）。运行时结束一次运行的只有语言之外的失败：`assert` 不成立（错误是它的 `msg`）；递归超过运行设定的层数（默认 2000，`recursion deeper than 2000 calls in f, the run's limit`）；库函数自己失败（如读不了的文本）。

- 递归不检查：运行时嵌套的调用多于这次运行设定的层数（默认 2000）时报 `recursion deeper than 2000 calls in f, the run's limit`；`def` 在尾位置调用自己不算层（《[函数定义](functions.md#redefinition-recursion)》 第 6 节）。

<a id="warnings"></a>
## 3. 警告

以下只给警告，程序照常执行；警告怎样写出由运行程序的宿主定。

<a id="library-warnings"></a>
### 3.1 程序自己的模块里的定义

- 程序自己的模块里定义了却没用到的 `def`（`(def (f p n) ...) is never used: it runs only where a later item calls it`，头照写下的样子写出全部参数，最后一个参数也写）。
- 程序自己的模块定义的、宿主的代码和任何管线、语句都不读的全局变量（`NAME is defined and never read`，和某个已有的变量只差一两个字母时加上 `; did you mean keep?`）：写错的名字（`kep = 3`）由它发现。

导入的模块（程序的库，和别处导入的文件）里的定义不做这两条：它们是给导入它的程序用的，用没用到不看导入它的程序写在哪里（《[名字和模块](modules.md#module-statements)》 第 3.1 节）。

<a id="pipeline-warnings"></a>
### 3.2 每条管线和每个 def 的函数体

以下几条对每条管线和每个 `def` 的函数体单独检查：

- 新的局部变量名和某个全局变量只差一两个字母（3、4 个字母的名字差 1 个，更长的差 1 或 2 个；编辑距离）：`f: variable kep is a new local variable; did you mean keep?`，和"绑定了却从不读"的警告一起给出，用来发现写错的全局变量名。
- 函数体里没用到的参数（`parameter q is never used in the body`），每个函数都一样，没有函数体的 `def` 也是。
- 绑定了却从不读的局部变量（`variable t is bound and never read`，也包括作所在序列最后一步的赋值）；同一层又绑定了一次、中间没读的死存储。调用的参数只按签名算：值参数的实参算执行一次，里面的绑定和外面的比较；函数参数的实参可能不运行、也可能运行几次，里面的绑定不和外面的比较，所以 `t = id |> (if c (t = id) id)` 这种先存默认值再覆盖的写法不算，`if` 的两支都绑定了 `t`、后面又绑定 `t` 也不算。
- 同一条序列里同一个变量连赋两次，中间只有赋值，也没有读它。
- `case` 的 `_` 一个标签也不管（`the branch _ of case covers no tag: ...`，顶层的也报）。
- 不读上一步输出的一步（`a |> t`、`a |> empty`、`a |> (inc n)`、`a |> (else 0 (index 0 t))`、`a |> (t |> ...)`）丢掉了前一步给出、没人读过的值：`t does not read the previous step's output, which is dropped`（《[求值](evaluation.md#passing)》 第 2 节，那里有不警告的情况）；`@inline` 调用生成的绑定（`g#N`）也不警告。警告写出的那一步里，自己另有这条警告的嵌套的一步写成 `(...)`：`1 |> (2 |> (3 |> 4))` 报 `2 |> (...) does not read ...`、`3 |> (...) does not read ...` 和 `4 does not read ...`，所以警告的总长和程序一样是线性的。

程序顶层的项除了丢掉值的那条（顶层的语句连成一条序列，同别处的序列）不做这几条警告检查。导入的模块的语句是它自己的一条序列，同样只做丢掉值的那条，另外它的值不出这条序列，所以最后给出、之后没有一步读的值也警告（`5 gives a value nobody reads`；没有值的步骤不报）；这些警告前写 `module M: `（`module m: 2 does not read the previous step's output, which is dropped`），不看导入它的程序写了什么（《[名字和模块](modules.md#module-statements)》 第 3.1 节）。
