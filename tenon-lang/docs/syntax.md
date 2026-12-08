# 词法和语法

源文本怎样分成记号和项：词法、一行一项、文法、类型的写法、三层和运算符表达式、调用还是分组、运算符的声明、字面量的绑定。名字怎样查找见《[名字和模块](modules.md)》，外部类型和字面量的类型见《[值、类型和管线](pipeline.md#foreign)》 第 4 节。

<a id="lexical"></a>
## 1. 词法：名字、符号串、数、浮点数、字符串和记号

- 空白只用来分隔；`#` 到行尾是注释。换行分开顶层的项（第 2 节）。
- **名字**以字母或 `_` 开头，只含字母、数字和 `_`：`max_size`、`use_cache`、`x2`。名字里没有符号字符，所以 `a-b` 是 `a`、`-`、`b` 三个词（`a - b`），`x/2` 是 `x / 2`。名字可以带上它的模块，写成**全名** `MODULE.NAME`（《[名字和模块](modules.md#modules)》 第 2 节）：两段都照上面的规则，中间一个 `.`，两边不能有空白。只有一层模块：`a.b.c` 报 `a name has one '.' at most: MODULE.NAME`，`x.2` 报 `a name part starts with a letter or _: x.2`。名字后面紧接 `::NAME ...` 是一个 **Rust 路径**（`tenon_lang::std::num::add`），一个记号，只写在登记的源的 `@rust PATH` 和 `(rust MODULE)` 里（《[语言的模块](std.md#rust-paths)》）。
- **符号字符**是 `! $ % & * + , - . / : < = > ? @ ^ | ~`。连续的符号字符按一整串读成一个记号，不拆开。一串恰好是 `|>` `=` `:` `,` `.` `@` `->` `...` 之一时是语法记号：`|>` 分开管线的步骤，`=` 是定义和赋值，`:` 写类型，`,` 隔开元组的位置，`@` 写属性，`->` 写函数类型，`...` 写取多个实参的参数；`.` 单独没有用处。别的串都是**运算符名**：`+`、`==`、`||`、`|`、`+.`、`<=>`、`=-` 各是一个运算符名。所以 `a+b` 是三个词，`!!3` 是运算符名 `!!` 和 `3`（报 `!! is no prefix operator here: ...`，写 `!(!3)`），`!-a` 同样是 `!-` 和 `a`（写 `!(-a)`），`x=-1` 是 `x`、`=-`、`1`（写 `x = -1`），`(a,-b)` 里的 `,-` 是一个运算符名（写 `(a, -b)`）。运算符名可以带模块，`num.+` 是一个记号（名字、`.`、紧接着的符号串），用法同短名（第 7 节）。名字和符号连写不是一个名字：`(def (add+ x) ...)` 报 `a name is letters, digits and _, an operator name only symbols: add+`。`(`、`)`、`[`、`]`、`"`、`#` 不是符号字符。
- **类型位置**按类型文法读（第 4 节）：类型从符号串里按需要切出 `:`、`<`、`>`、`|`、`?`、`->`、`,`、`...`，所以 `g:<none | some: a>` 的 `:<`、`X??` 的 `??`、`a?)`、`<a | b>= 3` 的 `>=` 都照类型读。表达式里不切。
- **数**（整数字面量）是十进制的数字，或 `0x` 之后的十六进制数字（`0x1f`、`0x1F`），按进制尽量多读。紧接着数字的字母或 `_` 开头的部分是**后缀**：`3u8`、`0xff_b8`（`0xff` 带后缀 `b8`）；`_` 可以把后缀隔开，去掉它之后后缀是一个不带模块的名字。后缀以 `a`–`f`（大小写）开头又没有 `_` 时报错：`12f32` 报 `write 12_f32: a suffix that starts with a-f is separated by _`，所以一个后缀在十进制和十六进制后面写法一样。数字之间不能用 `_` 分组：`1_000` 报 `1_000: a suffix is a name after the digits, and _ does not group digits`；`0x` 后面没有十六进制数字报 `0x: 0x is followed by hex digits`。不带后缀的数是 `u64` 里的值，`0` 到 `18446744073709551615`（`0xffffffffffffffff`）都能写，再大是读入错误：`number too large: 18446744073709551616; a number past 18446744073709551615 has the suffix of a wider type`。数的类型由看得见的 `(literal ...)` 项给（第 8 节）：不带后缀的是 `(literal integer TYPE)` 的类型（std 的 `num`），带后缀的是绑定这个后缀的项给的类型。打印时照写的样子写回（`0x1f`、`3u8`）。
- **浮点数**（浮点字面量）是十进制的数字、`.`、十进制的数字，小数点两边都要有数字：`1.5`、`0.5`、`3.0`、`007.25`；后面可以接指数：`e` 或 `E`，可带 `+`、`-`，再接十进制的数字（`1.5e3`、`2.0e-3`、`1.0E+5`）。`1.` 是数 `1` 后接 `.`（报 `unexpected . after the pipeline`），`.5` 报 `expected a name or (, found .`；没有小数点的 `1e3` 不是浮点数，是 `1` 带后缀 `e3`（报 `write 1_e3: a suffix that starts with a-f is separated by _`）；`e` 后面没有数字时 `e` 是后缀的开头（`1.5e` 报 `write 1.5_e: ...`）；`0x` 之后不读小数点（`0x1.5` 是 `0x1` 后接 `.5`）。所以浮点数和全名 `MODULE.NAME` 不冲突：模块名不以数字开头。后缀的规则同整数：`1.5_f32`，以 `a`–`f` 开头要 `_`（`1.5f32` 报 `write 1.5_f32: ...`）。不带后缀的浮点数的值是 Rust 按 IEEE 754 正确舍入读出的 `f64`（比最小的正数还小的读成 `0.0`），大过最大的有限值是读入错误：`number too large: 1.0e309; a float without a suffix is at most 1.7976931348623157e308`。它的类型是 `(literal float TYPE)` 的类型（std 的 `f64`，第 8 节），带后缀的是 `(literal float SUFFIX MODULE.FN)` 给的类型。打印时照写的样子写回（`1.50`、`2.0e-3`）。没有负的字面量：`-1.5` 是前缀的 `-`（`arith` 的方法，《[表达式](expressions.md#arithmetic)》 第 2 节）作用在 `1.5` 上，`-1` 同样（第 5 节）。
- **字符串**写在双引号里：`"n is at most 6"`。只认两种转义：`\"` 是引号，`\\` 是反斜杠；别的 `\` 报 `unknown escape`。字符串不跨行（行尾还没收尾报 `unclosed string`），里面的 `#`、括号、空白、`;` 和符号都是字符串的一部分。打印时照读入时的写法写回。字符串字面量的类型由看得见的 `(literal string TYPE MODULE.FN)` 给（第 8 节），std 的是模块 `io` 的 `text`；它和数一样是一项，凡是取一个值的地方都可以写，和参数的类型怎样写无关：要文本的参数（`assert` 的消息、`print` 的值、`def` 的 `s:text`）、类型是类型变量或没写类型的参数（`(id "x")`、`(same "a" "b")`、`(def (f s) s)` 之后的 `(f "y")`）、列表参数（照接点的规则作成只含它的列表：`(distinct "a")` 给出 `[a]`）、元组的位置、表达式的操作数，或一步、单独一条顶层语句（它的值是这段文本）。接不上所在的位置是检查时的类型错误：`(1 + "x")` 报 `1 + "x" has operands of two types: num and text`，函数类型的位置上 `(filter "x" l)` 报 `filter takes c:a->num; "x" gives text, not a num`。
- `inf`、`nan` 不是字面量，是模块 `num` 的没有参数的 `extern`，给出 `f64` 的 +∞ 和 NaN（`-inf` 是前缀的 `-` 作用在 `inf` 上，《[语言的模块](std.md#num)》 第 5 节）；名字照一般的规则查找（《[名字和模块](modules.md#lookup)》 第 4 节）：可以写全名 `num.inf`，参数不能叫 `inf`（看得见的全局名字），程序在自己的模块里定义 `inf` 之后，不带模块写 `inf` 有歧义（`inf is ambiguous: program.inf and num.inf are both visible; write one of them`）。打印照写的样子写 `inf`。空列表同样是模块 `list` 的没有参数的函数 `empty` 给出的值（《[值、类型和管线](pipeline.md#lists)》 第 2 节）。
- 其他记号：`( ) [ ]`。`[` `]` 和 `?` 只写在类型里（列表 `[X]`、`X?`；没有列表的字面量，空列表是 `empty`；`X?` 是带 `@postfix` 的别名的写法，《[值、类型和管线](pipeline.md#opt)》 第 3 节）。类型的位置上 `<` `>` 括起和类型，`|` 隔开它的选项，`:` 写选项带的值的类型（`<none | some: num>`，《[和类型、case 和类型别名](sums.md#sum-types)》 第 1 节）；别处它们是运算符名。别的字符（如 `;`）报 `unexpected character ';' in pipeline`。

<a id="lines"></a>
## 2. 一行一项

程序按行读：顶层的一项写到行尾为止，项和项之间靠换行分开。一项要跨行只有两种办法：

- 括号还没收尾：`(def ...)` 写成多行，读到和开头的 `(` 配对的 `)` 为止；
- 用 `|>` 接：行尾是 `|>`，或下一行（它的代码，不算空行和注释）以 `|>` 开头，都接着读下一行。

```
3
  |> (print "a")
  |> show
```

是一项（写 `a`，给出文本 `3`；用《[求值](evaluation.md#choosing)》 第 3.2 节的接点）。`;` 不分项（是错误）。

<a id="grammar"></a>
## 3. 文法

```
source  := item*                           # 程序（《[程序](program.md#program)》 第 1 节），每项到行尾为止（第 2 节）
item    := def | NAME '=' VALUE | '(' 'import' '@qualified'? STRING ')' | alias | trait | impl | fixity | statement   # NAME 可以是全名 M.n（《[名字和模块](modules.md#modules)》 第 2 节）
fixity  := '(' 'infix' ('left' | 'right' | 'none') DIGIT OP+ ')' | '(' 'prefix' DIGIT OP+ ')'   # 运算符的声明（第 7 节）
alias   := '(' 'type' ('@derive' NAME | '@postfix' | '@default' NAME)* (NAME | '(' NAME LETTER+ ')') SUM ')'   # 类型别名（《[和类型、case 和类型别名](sums.md#aliases)》 第 2 节）
trait   := '(' 'trait' '(' NAME LETTER ')' method+ ')'          # trait（《[trait 和实现](traits.md#trait)》 第 1 节）
method  := ('@pure' | '@prefix')* '(' (NAME | OP) (NAME ':' TYPE)* ')' TYPE   # 方法的签名，类型里可以写 trait 的字母
impl    := '(' 'impl' '(' NAME HEAD ')' def+ ')'               # 实现（《[trait 和实现](traits.md#impl)》 第 2 节）；登记的源里也可以写 extern
HEAD    := FOREIGN | ALIAS | '(' (FOREIGN | ALIAS) LETTER+ ')' | '[' LETTER ']' | LETTER '?'   # 字母各不相同
statement := program
program := step ('|>' step)*               # 一条序列，给出最后一步给出的值，不管是什么类型
step    := NAME                            # 不带参数的函数（包括 def 定义的），或变量、参数的值（《[函数定义](functions.md#calls-closures)》 第 3 节）
         | expr                            # 写出的值：字面量或运算符表达式（《[表达式](expressions.md#operators)》 第 1 节）
         | NAME '=' item                   # 给全局变量赋值：右边是那个变量的类型的值参数的实参；绑定局部变量：右边是一步（《[变量与作用域](variables.md#assignment-rhs)》 第 6 节）
         | NAME ':' TYPE '=' item          # 绑定函数变量（《[函数定义](functions.md#function-values)》 第 8 节）
         | '(' FUNC arg* last? ')'         # 函数调用（《[函数定义](functions.md#calls-closures)》 第 3 节）
         | '(' program ')'                 # 分组：一条嵌套的序列
         | '(' 'case' (PAT BODY)+ X? ')'   # 按标签拆一个和类型的值（《[和类型、case 和类型别名](sums.md#case)》 第 4 节）；PAT := TAG | '(' TAG BIND ')' | '(' TAG '(' BIND (',' BIND)+ ')' ')' | '_'，BIND := NAME | NAME ':' TYPE（函数变量），BODY 和 X 各是一项
last    := NAME | '(' program ')'          # 写出的最后一个参数（《[函数定义](functions.md#calls-closures)》 第 3 节）
expr    := operand (OP operand)*          # 运算符表达式：写成中缀和前缀的调用（《[表达式](expressions.md#operators)》 第 1 节）；先只按字面读成一串，结构由看得见的声明给（第 5、7 节）
operand := OP* atom                        # 紧挨着操作数的运算符是前缀的
atom    := NUM | STRING                    # 字面量
         | item                            # 操作数：值参数的实参，类型由检查给
item    := NAME | NUM | STRING | TUPLE     # 一项：名字、字面量、元组（《[元组](tuples.md)》）
         | '(' FUNC arg* last? ')'         # 调用
         | '(' program ')'                 # 括号里的管线：一条序列，给出最后一步的值
OP      := 运算符名，可带模块 M.SYM          # 不是保留的符号串的符号串（第 1 节）
def     := '(' 'def' ATTR* '(' (NAME | OP) param* ')' body? ')'    # 定义函数（《[函数定义](functions.md)》）；没有 body 时没有结果
ATTR    := '@inline' | '@prefix' | '@junction' | '@convert'   # @inline、@junction、@convert 只写一个（《[函数定义](functions.md#junction-defs)》 第 10 节），@prefix 只写在名字是运算符名的 def 上，可以和 @inline 同写（《[函数定义](functions.md#def)》 第 1 节）；extern 的属性是 @pure、@prefix 和 @rust PATH（名字是运算符名时必须写 @rust PATH；foreign 也可以写 @rust PATH），参数前可以写 @tail，登记的源还可以写一项 (rust MODULE)（《[语言的模块](std.md#declarations)》 第 1 节，《[语言的模块](std.md#rust-paths)》）；type 的是 @derive TRAIT（《[trait 和实现](traits.md#derive)》 第 8 节）、@postfix、@default F（《[和类型、case 和类型别名](sums.md#aliases)》 第 2、7 节）
param   := NAME | NAME ':' TYPE            # TYPE 见下面的类型（《[函数定义](functions.md#function-values)》 第 8 节）
body    := program                         # 函数体只有一种，结果类型由检查给
TYPE    := FOREIGN | '(' FOREIGN ATYPE+ ')' | ALIAS | '(' ALIAS ATYPE+ ')' | SUM | '[' TYPE ']' | TYPE '?' | '(' TYPE (',' TYPE)+ ')' | TYPE '->' TYPE | '(' TYPE ')'
SUM     := '<' TAG (':' TYPE)? ('|' TAG (':' TYPE)?)* '>'   # 和类型（《[和类型、case 和类型别名](sums.md#sum-types)》 第 1 节）
ATYPE   := TYPE                            # 外部类型的类型参数（《[值、类型和管线](pipeline.md#foreign)》 第 4 节）：不是 A->B 的类型，函数类型写在括号里
```

程序文本的嵌套深度没有限制：括号、运算符、调用、管线、元组和类型写得套多少层，读、检查、编译和运行它都不会因此栈溢出（栈剩得不多时在新分配的栈段上继续）；有上限的只是运行时嵌套的调用的层数（《[函数定义](functions.md#redefinition-recursion)》 第 6 节）。运行时造出的值也一样：递归的和类型一层层造出的值（列表、元组、树）套得多深，写出、比较、拆开、丢掉和转成 Python 的值都不会因此栈溢出，编译成 Rust 的程序也是。

<a id="types"></a>
## 4. 类型的写法

类型：`ALIAS` 是类型别名（`(type (maybe a) <nothing | just: a>)` 定义的 `maybe`），带参数的同外部类型写成 `(maybe num)`；`SUM` 是和类型。`FOREIGN` 是登记的外部类型（语言的 `num`、`text`，和宿主登记的），带类型参数的写成 `(FOREIGN A ...)`（`(table num text)`，《[值、类型和管线](pipeline.md#foreign)》 第 4 节）；`[X]` 是列表（模块 `list` 的外部类型 `array` 的写法，`(array X)` 也能写，《[值、类型和管线](pipeline.md#foreign)》 第 4 节），`X?` 是 `X` 或 none（模块 `opt` 的别名 `(opt X)`，《[值、类型和管线](pipeline.md#opt)》 第 3 节），`A->B->C` 取两个参数，结果是函数时加括号 `A->(B->C)`。类型变量（一个小写字母，`a`、`b`）、`@pure` 和 `where` 只写在登记的源的 `extern` 声明里（《[语言的模块](std.md#declarations)》 第 1 节）；程序里的字母只写在别名的头、trait 的头和方法的签名、`impl` 的头里，只在那一项里有意义（《[和类型、case 和类型别名](sums.md#aliases)》 第 2 节、《[trait 和实现](traits.md)》）；别处不写类型变量，多态的签名和它的约束由推断给出（《[函数定义](functions.md#params)》 第 2 节）。参数的注解可以是任何程序能写的类型（`x:text?`、`k:num?`、`f:num->num?`）；写错的类型报 `unknown type bogus of parameter x; known: num text, [X], X?, (A, B) and A->B`（外部类型照登记的写法列出，`num text` 之后是宿主登记的，带参数的写成 `(table k v)`）。

<a id="precedence"></a>
## 5. 三层、步骤和表达式

- 从松到紧有三层，只看字面，固定在语言里：
  1. `|>`：分开它所在括号里的步骤；
  2. 并排写的项：一个函数和它的参数（`(index 0 l)`、`(union a b)`）；
  3. 运算符表达式：几个操作数和运算符写成一串（`n * 3/4 + 1`、`!c`）。这一层里谁先结合由看得见的 `(infix ...)`、`(prefix ...)` 声明给出，0–9 级，大的紧（第 7 节）；std 的 `||` 1、`&&` 2、`!` 3、比较 4、`+ -` 5、`* /` 6、前缀的 `-` 7（《[语言的模块](std.md#num)》 第 5 节）。

  声明只能在第三层里定级别，改不了三层的关系，所以一段源分成哪几步、每步是哪个调用不随打开的模块变。`(union a b |> c)` 是 `(union a b) |> c`，`(filter id > 2)` 是 `(filter (id > 2))`，`(index n - 1 l)` 是 `(index (n - 1) l)`。`=` 的右边是一项：`keep = n |> p` 是 `(keep = n) |> p`。和 Haskell 不同：Haskell 里函数应用比运算符紧（`any f > 1` 是 `(any f) > 1`）。
- **中缀还是前缀**只看位置和空白，不看声明：
  - 运算符名在两个操作数之间、两边都有空白或两边都没有：中缀（`a + b`、`a+b`）；
  - 紧挨着后面的操作数、前面是空白、`(`、`,`、`=`、`|>`、开头或另一个运算符：前缀（`-b`、`(-b)`、`a * -b`、`!(x == y)`）；
  - 只一边有空白（`a- b`）报 `write a - b: an infix operator has space on both sides or neither`；前缀的运算符后面有空白（`(- 1)`）报 `write -1: a prefix operator stands right before its operand`；
  - 前面是一个操作数、中间有空白、紧挨着后面（`a -b`、`(f a -b)`）：读作并排的两项 `a` 和 `(-b)`；这个运算符名同时有看得见的中缀声明时是二义的空白，报 `a -b: write a - b or a (-b)`。所以只有前缀声明的 `!` 可以这样写：`(filter !(same (main t)))`、`(print 1 !0)`；负数跟在调用的另一项后面时写在括号里：`(print 1 -1)` 报 `1 -1: write 1 - 1 or 1 (-1)`，写 `(f 2 (-1))`、`(print (-1.5))`（`(print -1)` 也把 `print` 读作操作数）。
- 一串运算符表达式先读成操作数和运算符的一串，细化时按看得见的声明定结构：`(infix left N S)` 左结合，右边的操作数只收级别大于 N 的；`right` 右结合；`none` 两边都只收大于 N 的，同级连写报 `1 < 2 < 3: < does not chain; write parentheses`；`(prefix N S)` 的操作数收级别大于 N 的中缀（`!a < b` 是 `!(a < b)`，`!a && b` 是 `(!a) && b`；std 的前缀 `-` 是 7 级，比所有中缀都紧，`-a * b` 是 `(-a) * b`，`-a < b` 是 `(-a) < b`，`2 - -1` 是 `2 - (-1)`）。
- 序列的每一步可以是任何 `step`：函数调用、赋值、分组都能接在一起。
- 运算符表达式是写成中缀或前缀的调用，条件和数是同一种东西（《[表达式](expressions.md)》）。一项读成什么只看它要交给的位置的类型是不是函数类型（《[函数定义](functions.md#params)》 第 2 节），不看要不要数或文本。
- 调用、参数和步骤怎么分只看字面，不看签名：`|>` 总是分开它所在的括号里的步骤，括号里 `|>` 前面并排写的几项是一个调用，所以 `(union a b |> c)` 是 `(union a b) |> c`。作为参数的管线如果含 `|>`，要加括号：`(union (a |> b) c)`、`(filter (a |> b))`。参数个数就是写了几个，没有可以省略的参数（`(if c p)` 少了 `q`，是函数值）。

<a id="call-or-group"></a>
## 6. 调用还是分组、保留字和参数个数

`(` 后面紧跟函数名时是调用，否则是分组：`(inc t)`、`(index 0 l)` 是调用，`(inc + 1)` 是括号里的管线。括号里只有一个名字时就是这个名字（`(inc)` 即 `inc`，《[求值](evaluation.md#model)》 第 0 节）。内置函数名、`extern`、`def`、`case`、`type`、`trait`、`impl`、`where`、`infix`、`prefix` 和 `literal` 是保留字，不能用作 `def` 名、变量名和参数名（`literal` 留给字面量的绑定）；`left`、`right`、`none` 只在声明项里按位置认，不保留（`none` 照旧是 `opt` 的标签）。函数单独写在步骤位置、或少写了参数时，缺的参数由接点填入，没有接点接得上时是剩下参数的函数值（《[求值](evaluation.md#bare-names)》 第 4 节，第 8 节）；多写了参数时按个数报，最后一个参数可以由 `|>` 给出：`(def (inc n:num) n + 1)` 之后 `(inc 2 x)` 报 `inc takes 1 argument; |> gives the last: (inc n:num) num`（个数写成 `N arguments`、`N or more arguments`；最后一个参数是数、文本或元组时没有后半句）。内置函数和 `def` 的调用一样报；参数本身出错时只报那个参数的错误。运算符名的函数只写成中缀或前缀，不按名字写成调用（`(+ 1 2)` 是错误），也不单独作函数值。

<a id="fixity"></a>
## 7. 运算符的声明

```
(infix left|right|none N SYM ...)    # N 是 0–9 的一个数字；SYM 是本模块的运算符名
(prefix N SYM ...)
```

- 声明项给运算符名定结合和级别（第 5 节），登记的源和程序都能写；一个名字是运算符名的函数（`def`、`extern`、trait 的方法）恰好取两个操作数，写 `@prefix` 的恰好取一个（《[函数定义](functions.md#def)》 第 1 节）。中缀写的运算符要有看得见的中缀声明和看得见的同名中缀函数，前缀同理：没有声明报 `+. is no infix operator here: no visible (infix ...) declares it`（前缀的写 `prefix`），有声明没有函数时照一般的名字查找报 `unknown name +.`。
- 声明作用于写它的模块和打开那个模块的源，**写到之后才生效**：本模块的按项在源文本里的位置，不按读入的次序（一个 `def` 写在声明之前，它的函数体就看不见这个声明，即使依赖分析把它排在后面读）；打开的模块的声明从 `import` 项起看得见（每个程序都打开的模块从开头起）。导入的模块整个读完再打开，所以它自己的声明全都看得见。`@inline` 的体在定义它的模块里读，展开时不再读，所以按定义处的声明。
- `M.SYM` 写的运算符（`a toy.+. b`）按模块 `M` 的声明，`M` 读入就行，不必打开；声明项里的 `SYM` 不带模块（带了报 `num.!: a declaration names the operators of its own module, without one`）。
- 一个源里同一个符号、同一种（中缀或前缀）看得见的声明多于一个是错误，在第二个变得看得见的项（声明项或 `import`）上报：`+ is declared infix twice here: num (infix left 5) and program (infix left 5)`；两个打开的模块各声明一次也算。一项里同一个符号写两次报 `~~ is written twice in one declaration`。
- 打印照打印处看得见的声明加括号（找不到时用函数所在模块的声明），`--show-builtins` 按源的次序列出每个模块的声明项。

<a id="literals"></a>
## 8. 字面量的绑定

```
(literal integer TYPE)               # 不带后缀的整数的类型：TYPE 的载体是 word
(literal integer SUFFIX MODULE.FN)   # 带后缀 SUFFIX 的整数：FN 转换，类型是 FN 的结果类型
(literal float TYPE)                 # 不带后缀的浮点数的类型：TYPE 的载体是 float
(literal float SUFFIX MODULE.FN)     # 带后缀 SUFFIX 的浮点数：FN 转换，类型是 FN 的结果类型
(literal string TYPE MODULE.FN)      # 字符串：FN 转换，FN 的结果类型是 TYPE
```

- 核心只认三种字面量：数和浮点数（第 1 节）和字符串。它们的类型和值由库或程序的 `(literal ...)` 项给；std 写 `(literal integer num)`、`(literal float f64)`、`(literal integer u8 num.u8_literal)` 等七个整数类型的后缀和 `(literal float f32 num.f32_literal)`（模块 `num`，《[标准库](std.md#num)》 第 5 节）和 `(literal string text io.of_literal)`（模块 `io`）。`integer`、`float`、`string` 只在项里按位置认，不是保留字；`literal` 是保留字。别的写法报 `expected (literal integer TYPE), (literal integer SUFFIX MODULE.FN), (literal float TYPE), (literal float SUFFIX MODULE.FN) or (literal string TYPE MODULE.FN), found (literal real f64)`。
- **不带后缀的整数**的值是核心读出的 `u64`，直接用，不转换（编译时的常数）；`TYPE` 的 Rust 类型比 `u64` 窄时（宿主 `Library::word` 登记的，《[宿主怎样登记](host.md)》 第 2.1 节）截到它的位宽，有符号的符号扩展（Rust 的 `as`：`u32` 时 `0x100000005` 是 5），进程里和编译后一样；类型是 `(literal integer TYPE)` 的 `TYPE`，载体必须是 `word`：`(literal integer text)` 报 `(literal integer text): text is not carried by word, as integer literals without a suffix are`。
- **不带后缀的浮点数**同样：值是核心读出的 `f64`，直接用（IR 的 `Atom::Float`，生成的 Rust 里是 `1.5f64` 这样的字面量）；类型是 `(literal float TYPE)` 的 `TYPE`，载体必须是 `float`：`(literal float num)` 报 `(literal float num): num is not carried by float, as float literals without a suffix are`。
- 整数和浮点数的后缀**分开绑定**：`(literal integer t M.FN)` 只绑 `3_t`，`(literal float t M.FN)` 只绑 `1.5_t`；另一种写法报 `unknown literal suffix t in 1.5_t`。
- **带后缀的整数、浮点数和字符串**经 `FN` 转换。`FN` 写全名 `MODULE.FN`（`(literal integer w of_literal)` 报 `of_literal: the function that converts literals is written MODULE.FN`），是登记的源里的 `@pure` 的 `extern`，恰好一个参数，参数标 `@literal`、不写类型：`(extern @pure (of_literal @literal s) text)`。宿主的函数收 `&str`（`Shape::Str`）：数是去掉后缀和 `_` 的数字，照写的样子（`"123"`、`"0xff"`、`"2.0e-3"`，不带后缀的范围限制，`99999999999999999999s` 也读得进来），字符串是去掉转义后的内容。范围由 `FN` 自己查：检查读到带后缀的数时就调用 `FN` 一次（装了它的代码时；`Library::declared` 的库没有代码，不调用），它给出的错误是读入错误，写在字面量处：核心写字面量、`: `，再接 `FN` 的信息（`256u8: number too large; u8 literals are at most 255`），所以 `FN` 的信息只说原因，不再写数字；程序开始时再转换一次，那时（没有代码而读入时没查的）的错误是运行时错误。字符串的 `FN` 读入时不调用。别的函数报 `(literal integer w io.print): io.print converts no literals: a function that does is a @pure extern with one @literal parameter`；字符串的 `FN` 给别的类型报 `(literal string num io.of_literal): io.of_literal gives text, not num`。
- 带 `@literal` 参数的函数程序不能调用，名字查到它就报 `of_literal converts literals; a program does not call it`，所以字面量的文本在程序里写不出来。
- **转换的时刻**：程序开始时，在任何一步之前，把程序（连同它读入的库）的所有带后缀的整数、浮点数和字符串字面量按第一次读到的次序各转换一次（同样的文本和函数只转换一次），存起来，读字面量时取存下的值；一个转换失败，程序在开始时就以这个错误结束，即使那个字面量所在的代码不会运行。`tenon repl` 的每一项开始时同样转换。检查时只核对类型，不跑宿主的代码，所以只声明不带代码的库（`Library::declared`）照样能检查和编译成 Rust。
- 绑定的**作用范围**同运算符的声明（第 7 节）：作用于写它的模块和打开那个模块的源，写到之后才生效（本模块按项在源文本里的位置；打开的模块从 `import` 项起）；`@inline` 的体按定义处。
- 报错写在字面量处，同名字查找"用到时才报"：一个源里看得见的 `(literal integer TYPE)` 多于一个，`3` 报 `3: integer literals are bound twice here: num (literal integer num) and lits2 (literal integer num)`；同一后缀看得见两个绑定报 `12s: the literal suffix s is bound twice here: toy (literal integer s toy.sym_of) and lits (literal integer s toy.sym_of)`；浮点数、字符串绑定多于一个同样（`1.5: float literals are bound twice here: num (literal float f64) and floats2 (literal float f64)`、`string literals are bound twice here`）。后缀没有看得见的绑定报 `unknown literal suffix u7 in 3u7`；没有看得见的 `(literal integer TYPE)` 时写不带后缀的数报 `no (literal integer ...) is visible: 3 has no type`，浮点数、字符串同样（`no (literal float ...) is visible: 1.5 has no type`、`no (literal string ...) is visible: "abc" has no type`）。
- `--show-builtins` 在每个模块的声明项里按源的次序列出它的 `(literal ...)` 项。
