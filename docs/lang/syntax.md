# 词法和语法

## 1. 词法

- 空白只用来分隔；`#` 到行尾是注释。换行分开顶层的项（第 2 节）。
- **名字**以字母或 `_` 开头，只含字母、数字和 `_`：`polish_factor`、`semi_bit_split`、`split_runs`。`-`、`/` 这些有含义的符号都不在名字里，所以 `size-mul` 是 `size - mul`，`x/2` 是 `x / 2`。
- **数**是十进制非负整数，最大 18446744073709551614（2^64 - 2；再大报 `number too large`）。
- **字符串**写在双引号里：`"max_leaves is at most 6"`。只认两种转义：`\"` 是引号，`\\` 是反斜杠；别的 `\` 报 `unknown escape`。字符串不跨行（行尾还没收尾报 `unclosed string`），里面的 `#`、括号、空白和 `;` 都是字符串的一部分。打印时照读入时的写法写回。字符串字面量是一个文本值（类型 `text`），写在要文本的地方：参数（`assert` 的消息、`print` 的值、`(tag "rerun_printed" p)` 这样的统计名）、`parse` 的输入，或单独一条顶层语句（它的值是这段文本）。
- 内置的数值只有 `inf`（+∞，《[表达式](expressions.md)》 第 1 节）；空组是内置函数 `empty` 给出的值（《[化简库的内置函数](../lang-lib/builtins.md)》 第 4.1 节）。`on`、`off` 是宏名（《[变量与作用域](variables.md)》 第 4 节），不是值。
- 其他记号：`( ) | = || && ! + - * / < <= > >= == != @ : ,`。`=` 是定义和赋值，`==` 是比较；`@` 写 `def` 的属性，`:` 写参数的类型（《[函数定义](functions.md)》 第 1、2 节），`,` 隔开元组的位置（《[元组](tuples.md)》）。别的字符（如 `;`）报 `unexpected character ';' in pipeline`。

## 2. 一行一项

程序按行读：顶层的一项写到行尾为止，项和项之间靠换行分开。一项要跨行只有两种办法：

- 括号还没收尾：`(def ...)` 写成多行，读到和开头的 `(` 配对的 `)` 为止；
- 用 `|` 接：行尾是 `|`，或下一行（它的代码，不算空行和注释）以 `|` 开头，都接着读下一行。

```
(parse "x + 0")
  | main
  | show
```

是一项。`;` 不分项（是错误）。`--show-passes` 开头的注释每项一行（《[管线语言](README.md)》 第 1 节），去掉 `# ` 就是这条规则读得回的程序。

## 3. 语法

```
source  := item*                           # 程序（《[管线语言](README.md)》 第 1 节），每项到行尾为止（第 2 节）
item    := def | NAME '=' VALUE | '(' 'import' STRING ')' | statement
statement := program | numpipe | expr | STRING
program := step ('|' step)*                # 一条序列
numpipe := step ('|' step)* '|' expr       # 最后一步给出一个数（《[表达式](expressions.md)》 第 3 节）
step    := NAME                            # 不带参数的函数（包括 def 定义的），或组值（《[函数定义](functions.md)》 第 3 节）
         | expr                            # 用到输入的给出数，接下一步时按它的输入类型（《[求值](evaluation.md)》 第 2 节）
         | STRING                          # 一段文本
         | NAME '=' expr                   # 定义或赋值（《[变量与作用域](variables.md)》）：右边是数，NAME 是存数的变量
         | NAME '=' step                   # 绑定组变量（《[变量与作用域](variables.md)》 第 5 节）：右边给出组
         | NAME ':' TYPE '=' (expr | step) # 绑定函数变量（《[函数定义](functions.md)》 第 8 节）
         | '(' FUNC arg* input? ')'        # 函数调用（《[化简库的内置函数](../lang-lib/builtins.md)》 第 3 节、《[函数定义](functions.md)》 第 3 节），或宏 on/off
         | '(' program ')'                 # 分组：一条嵌套的序列
input   := GROUP | '(' program ')'         # 显式写出的输入（《[函数定义](functions.md)》 第 3 节）
expr    := expr '||' expr | expr '&&' expr | '!' expr
         | sum CMP sum | sum
sum     := sum ('+' | '-') sum | sum ('*' | '/') sum | atom
atom    := NUM | 'inf'
         | NAME                            # 变量，或不带参数、返回数的函数
         | '(' NUMFUNC arg* input? ')'     # 数值函数的调用：(size (main R))、(same (main R))、(any C)、(minimal g)、(big 3)（《[表达式](expressions.md)》 第 3 节）
         | '(' expr ')'
         | '(' numpipe ')'                 # 括号里在最外层有 | 时
CMP     := '<' | '<=' | '>' | '>=' | '==' | '!='
def     := '(' 'def' ATTR* '(' NAME param* ')' body ')'     # 定义函数（《[函数定义](functions.md)》），是 --passes 的一项
ATTR    := '@inline' | '@timed'
param   := NAME | NAME ':' TYPE            # TYPE 是 num、term、group、text、元组 (A, B)，或函数类型 A->B、(A->B)->C（《[函数定义](functions.md)》 第 8 节）
body    := program | numpipe | expr
```

- 优先级从松到紧，只看字面：
  1. `|`：分开它所在括号里的步骤；
  2. 并排写的项：一个函数和它的参数（`(fix 3 a)`、`(best 1 a b)`）；
  3. 表达式的运算符：`||`、`&&`、`!`、比较、`+ -`、`* /`（从松到紧）。同级左结合；比较不能连写（`a < b < c` 报错），`!a < b` 是 `!(a < b)`。
  
  所以 `(fix 3 a | b)` 是 `(fix 3 a) | b`，`(filter size > 2)` 是 `(filter (size > 2))`，`(fix restarts - 1 later)` 是 `(fix (restarts - 1) later)`。`=` 的右边是一项：`rewrites = n | p` 是 `(rewrites = n) | p`。和 Haskell 不同：Haskell 里函数应用比运算符紧（`any mul > 1` 是 `(any mul) > 1`）。
- 序列的每一步可以是任何 `step`：函数调用、赋值、宏、分组都能接在一起。
- 表达式只有一种：条件和数是同一种东西（《[表达式](expressions.md)》）。
- `(` 后面紧跟有参数的函数名（签名里写了参数，《[化简库的内置函数](../lang-lib/builtins.md)》 第 2 节；包括带参数的 `def`）或宏名时是调用，否则是分组。表达式里只有输入参数的数值函数没写参数时也是分组：`(size)`、`(size + 1)` 是表达式，`(size (main r))`、`(minimal t)` 是调用（后面是一个组变量、名字或 `(` 时）。内置函数名、宏名、`extern` 和 `def` 是保留字，不能用作 `def` 名；必须写参数的函数单独写在步骤位置、或少写了参数时，是剩下参数的函数值（《[求值](evaluation.md)》 第 8 节）；多写了参数时按个数报，最后一个参数（输入）可以由 `|` 给出：`(lowbits x)` 报 `lowbits takes 1 argument; | gives the last: (lowbits t:term) term`（个数写成 `N arguments`、`N or more arguments`；输入不是项或组时没有后半句）。内置函数和 `def` 的调用一样报；参数本身出错时只报那个参数的错误。
- 调用、参数和步骤怎么分只看字面，不看签名：`|` 总是分开它所在的括号里的步骤，括号里 `|` 前面并排写的几项是一个调用，所以 `(fix 3 a | b)` 是 `(fix 3 a) | b`。作为参数的管线如果含 `|`，要加括号：`(best 1 (a | b) c)`、`(fix 3 (a | b))`。参数个数就是写了几个，没有可以省略的参数（`(if c a)` 少了 `b`，是函数值）。

### 3.1 名字

语言里的名字只有三类：

- **变量**有绑定，能赋值：存数的变量按作用域查找（《[变量与作用域](variables.md)》 第 1 节），组变量按词法查找（《[变量与作用域](variables.md)》 第 5 节）。
- **函数**没有绑定，最后一个参数是输入，按返回的东西分：
  - **数值函数**返回一个数：`mixed`、`size`、`(size (main R))`、`(any C)`（《[表达式](expressions.md)》 第 3 节）。
  - **组函数**返回一个组：不带参数的 `lowbits`、`rewrite`（《[化简库的内置函数](../lang-lib/builtins.md)》 第 4 节，习惯上叫 pass）；带参数的 `(egglog LABEL)`，以及参数里有管线的**高阶函数** `(best K a b)`、`(fix N p)`、`(if C a b)`（《[化简库的内置函数](../lang-lib/builtins.md)》 第 3 节）；不要输入的 `empty`。
  - **文本函数**返回一段文本：`show`。
  - **没有返回值的函数**：`print`、`assert`，作一步时原样传下收到的值（《[求值](evaluation.md)》 第 2 节）。
  - 内置函数分哪一类、怎么调用、带什么参数，都由 `src/builtins.pipe` 里的签名决定（《[化简库的内置函数](../lang-lib/builtins.md)》 第 2 节）；`def` 定义的函数的签名由函数体推出（《[函数定义](functions.md)》）。
- **宏**在解析时展开：`on`、`off`（《[变量与作用域](variables.md)》 第 4 节）。

名字按位置解释，放错位置是类型错误，解析时报出：

| 位置 | 要的是 |
|---|---|
| 步骤 | 任何函数（包括 `def` 定义的）、宏、组值，或表达式（《[求值](evaluation.md)》 第 2 节） |
| `=` 左边 | 变量（存数的，或组变量） |
| 表达式里 | 存数的变量（全局变量、局部数变量）、数值函数（包括返回数的 `def`）、数值参数、函数变量和函数参数（用在输入上） |

函数不建作用域，只有调用是一次运行的函数例外（不带 `@inline` 的 `def` 和《[化简库的内置函数](../lang-lib/builtins.md)》 第 1 节的那几个，《[函数定义](functions.md)》 第 4 节）。内置函数不绑定任何变量，所以这不影响什么；`on`、`off` 必须是宏，就是因为函数里的绑定会在返回时撤销。

名字不能重复：变量、函数、`def` 名互不同名（《[函数定义](functions.md)》 第 6 节）。只有一个例外：内部 pass 的函数和它的开关变量同名。`relate` 写在步骤位置时调用这个函数，写在表达式里或 `=` 左边时是它的开关变量（赋值右边见《[变量与作用域](variables.md)》 第 6 节）。
