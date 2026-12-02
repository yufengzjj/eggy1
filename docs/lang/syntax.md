# 词法和语法

## 1. 词法

- 空白只用来分隔；`#` 到行尾是注释。换行分开顶层的项（第 2 节）。
- **名字**以字母或 `_` 开头，只含字母、数字和 `_`：`polish_factor`、`semi_bit_split`、`split_runs`。`-`、`/` 这些有含义的符号都不在名字里，所以 `size-mul` 是 `size - mul`，`x/2` 是 `x / 2`。名字可以带上它的模块，写成**全名** `MODULE.NAME`（第 3.2 节）：两段都照上面的规则，中间一个 `.`，两边不能有空白。只有一层模块：`a.b.c` 报 `a name has one '.' at most: MODULE.NAME`，`x.2` 报 `a name part starts with a letter or _: x.2`，`list. index` 报 `unexpected character '.' in pipeline`（数只有整数，`.` 别处没有用处）。
- **数**（整数字面量）是十进制非负整数，最大 18446744073709551614（2^64 - 2；再大报 `number too large`）。它的类型是登记的源声明为 `@integers` 的外部类型，即模块 `num` 的 `num`（第 3.3 节）。
- **字符串**写在双引号里：`"max_leaves is at most 6"`。只认两种转义：`\"` 是引号，`\\` 是反斜杠；别的 `\` 报 `unknown escape`。字符串不跨行（行尾还没收尾报 `unclosed string`），里面的 `#`、括号、空白和 `;` 都是字符串的一部分。打印时照读入时的写法写回。字符串字面量是一个文本值，类型是登记的源声明为 `@strings` 的外部类型，即模块 `io` 的 `text`（第 3.3 节）；它和数一样是一项，凡是取一个值的地方都可以写，和参数的类型怎样写无关：要文本的参数（`assert` 的消息、`print` 的值、`(tag "rerun_printed" trace p)` 这样的统计名、`parse` 的参数）、类型是类型变量或没写类型的参数（`(id "x")`、`(same "a" "b")`、`(def (f s) s)` 之后的 `(f "y")`）、列表参数（照接点的规则作成只含它的列表：`(distinct "a")` 给出 `[a]`）、元组的位置、表达式的操作数，或一步、单独一条顶层语句（它的值是这段文本）。接不上所在的位置是检查时的类型错误：`(1 + "x")` 报 `"x" gives text, not a num`，函数类型的位置上 `(filter "x" l)` 报 `filter takes c:a->num; "x" gives text, not a num`。
- `inf` 不是字面量，是模块 `num` 的没有参数的函数 `(extern @pure (inf) num)`，给出比所有整数都大的数（+∞，《[表达式](expressions.md)》 第 1 节）；名字照一般的规则查找（第 3.2 节）：可以写全名 `num.inf`，参数不能叫 `inf`（看得见的全局名字），程序在自己的模块里定义 `inf` 之后，不带模块写 `inf` 有歧义（`inf is ambiguous: program.inf and num.inf are both visible; write one of them`）。空列表同样是内置函数 `empty` 给出的值（《[化简库的内置函数](../lang-lib/builtins.md)》 第 4.1 节）。
- 其他记号：`( ) [ ] ? | = || && ! + - * / < <= > >= == != @ : ,`。`=` 是定义和赋值，`==` 是比较；`@` 写 `def` 和 `extern` 的属性，`:` 写参数的类型（《[函数定义](functions.md)》 第 1、2 节），`[` `]` 和 `?` 只写在类型里（列表 `[X]`、`X?`；没有列表的字面量，空列表是 `empty`；`X?` 是带 `@postfix` 的别名的写法，第 3.3 节），`,` 隔开元组的位置（《[元组](tuples.md)》）。类型的位置上 `<` `>` 括起和类型，`|` 隔开它的选项，`:` 写选项带的值的类型（`<none | some: num>`，《[和类型、case 和类型别名](sums.md)》 第 1 节）；别处 `<`、`>` 是比较。别的字符（如 `;`）报 `unexpected character ';' in pipeline`。

## 2. 一行一项

程序按行读：顶层的一项写到行尾为止，项和项之间靠换行分开。一项要跨行只有两种办法：

- 括号还没收尾：`(def ...)` 写成多行，读到和开头的 `(` 配对的 `)` 为止；
- 用 `|` 接：行尾是 `|`，或下一行（它的代码，不算空行和注释）以 `|` 开头，都接着读下一行。

```
(parse num_type "x + 0")
  | main
  | show
```

是一项。`;` 不分项（是错误）。`--show-passes` 开头的注释每项一行（《[管线语言](README.md)》 第 1 节），去掉 `# ` 就是这条规则读得回的程序。

## 3. 语法

```
source  := item*                           # 程序（《[管线语言](README.md)》 第 1 节），每项到行尾为止（第 2 节）
item    := def | NAME '=' VALUE | '(' 'import' '@qualified'? STRING ')' | alias | junction | trait | impl | statement   # NAME 可以是全名 M.n（第 3.2 节）
alias   := '(' 'type' (NAME | '(' NAME LETTER+ ')') SUM ')'   # 类型别名（《[和类型、case 和类型别名](sums.md)》 第 2 节）
junction := '(' 'junction' '(' NAME LETTER ')' ('(' 'bind' NAME ')' | '(' 'to' TYPE ')' | '(' 'default' NAME ')')* ')'   # 接点声明，只在登记的源里（《[和类型、case 和类型别名](sums.md)》 第 7 节）；每个子句至多一次；bind 的 NAME 是标签或 seq
trait   := '(' 'trait' '(' NAME LETTER ')' method+ ')'          # trait（《[trait 和实现](traits.md)》 第 1 节）
method  := '@pure'? '(' NAME (NAME ':' TYPE)* ')' TYPE        # 方法的签名，类型里可以写 trait 的字母
impl    := '(' 'impl' '(' NAME HEAD ')' def+ ')'               # 实现（《[trait 和实现](traits.md)》 第 2 节）；登记的源里也可以写 extern
HEAD    := FOREIGN | ALIAS | '(' (FOREIGN | ALIAS) LETTER+ ')' | '[' LETTER ']' | LETTER '?'   # 字母各不相同
statement := program
program := step ('|' step)*                # 一条序列，给出最后一步给出的值，不管是什么类型
step    := NAME                            # 不带参数的函数（包括 def 定义的），或变量、参数的值（《[函数定义](functions.md)》 第 3 节）
         | expr                            # 写出的值：字面量或运算符表达式（《[表达式](expressions.md)》 第 1 节）
         | NAME '=' item                   # 给全局变量赋值：右边是那个变量的类型的值参数的实参；绑定局部变量：右边是一步（《[变量与作用域](variables.md)》 第 6 节）
         | NAME ':' TYPE '=' item          # 绑定函数变量（《[函数定义](functions.md)》 第 8 节）
         | '(' FUNC arg* last? ')'         # 函数调用（《[化简库的内置函数](../lang-lib/builtins.md)》 第 3 节、《[函数定义](functions.md)》 第 3 节）
         | '(' program ')'                 # 分组：一条嵌套的序列
         | '(' 'case' (PAT BODY)+ X? ')'   # 按标签拆一个和类型的值（《[和类型、case 和类型别名](sums.md)》 第 4 节）；PAT := TAG | '(' TAG NAME ')' | '(' TAG '(' NAME (',' NAME)+ ')' ')' | '_'，BODY 和 X 各是一项
last    := NAME | '(' program ')'          # 写出的最后一个参数（《[函数定义](functions.md)》 第 3 节）
expr    := expr '||' expr | expr '&&' expr | '!' expr       # 运算符表达式：写成中缀的调用（《[表达式](expressions.md)》 第 1 节）
         | sum CMP sum | sum
sum     := sum ('+' | '-') sum | sum ('*' | '/') sum | atom
atom    := NUM | STRING                    # 字面量
         | item                            # 操作数：值参数的实参，类型由检查给
item    := NAME | NUM | STRING | TUPLE     # 一项：名字、字面量、元组（《[元组](tuples.md)》）
         | '(' FUNC arg* last? ')'         # 调用
         | '(' program ')'                 # 括号里的管线：一条序列，给出最后一步的值
CMP     := '<' | '<=' | '>' | '>=' | '==' | '!='
def     := '(' 'def' ATTR* '(' NAME param* ')' body? ')'    # 定义函数（《[函数定义](functions.md)》），是 --passes 的一项；没有 body 时没有结果
ATTR    := '@inline' | '@timed'                # extern 的属性是 @pure、@timed（《[化简库的内置函数](../lang-lib/builtins.md)》 第 2 节）；type 的是 @derive TRAIT（《[trait 和实现](traits.md)》 第 8 节）
param   := NAME | NAME ':' TYPE            # TYPE 见下面的类型（《[函数定义](functions.md)》 第 8 节）
body    := program                         # 函数体只有一种，结果类型由检查给
TYPE    := FOREIGN | '(' FOREIGN ATYPE+ ')' | ALIAS | '(' ALIAS ATYPE+ ')' | SUM | '[' TYPE ']' | TYPE '?' | '(' TYPE (',' TYPE)+ ')' | TYPE '->' TYPE | '(' TYPE ')'
SUM     := '<' TAG (':' TYPE)? ('|' TAG (':' TYPE)?)* '>'   # 和类型（《[和类型、case 和类型别名](sums.md)》 第 1 节）
ATYPE   := TYPE                            # 外部类型的类型参数（第 3.3 节）：不是 A->B 的类型，函数类型写在括号里
```

- 类型：`ALIAS` 是类型别名（`(type (maybe a) <nothing | just: a>)` 定义的 `maybe`），带参数的同外部类型写成 `(maybe num)`；`SUM` 是和类型。`FOREIGN` 是登记的外部类型（语言的 `num`、`text`，宿主的 `term`），带类型参数的写成 `(FOREIGN A ...)`（`(table term num)`，第 3.3 节）；`[X]` 是列表（模块 `list` 的外部类型 `array` 的写法，`(array X)` 也能写，第 3.3 节），`X?` 是 `X` 或 none（模块 `opt` 的别名 `(opt X)`，第 3.3 节），`A->B->C` 取两个参数，结果是函数时加括号 `A->(B->C)`。类型变量（一个小写字母，`a`、`b`）、`@pure` 和 `where` 只写在登记的源的 `extern` 声明里（《[化简库的内置函数](../lang-lib/builtins.md)》 第 2 节）；程序里的字母只写在别名的头、trait 的头和方法的签名、`impl` 的头里，只在那一项里有意义（《[和类型、case 和类型别名](sums.md)》 第 2 节、《[trait 和实现](traits.md)》）；别处不写类型变量，多态的签名和它的约束由推断给出（《[函数定义](functions.md)》 第 2 节）。参数的注解可以是任何程序能写的类型（`x:term?`、`k:num?`、`f:term->term?`）；写错的类型报 `unknown type bogus of parameter x; known: num text term counter ..., [X], X?, (A, B) and A->B`（外部类型照登记的写法列出，带参数的写成 `(table k v)`）。

- 优先级从松到紧，只看字面：
  1. `|`：分开它所在括号里的步骤；
  2. 并排写的项：一个函数和它的参数（`(repeat 3 a)`、`(best 1 a b)`）；
  3. 表达式的运算符：`||`、`&&`、`!`、比较、`+ -`、`* /`（从松到紧）。同级左结合；比较不能连写（`a < b < c` 报错），`!a < b` 是 `!(a < b)`。
  
  所以 `(repeat 3 a | b)` 是 `(repeat 3 a) | b`，`(filter size > 2)` 是 `(filter (size > 2))`，`(repeat restarts - 1 later)` 是 `(repeat (restarts - 1) later)`。`=` 的右边是一项：`split_runs = n | p` 是 `(split_runs = n) | p`。和 Haskell 不同：Haskell 里函数应用比运算符紧（`any mul > 1` 是 `(any mul) > 1`）。
- 序列的每一步可以是任何 `step`：函数调用、赋值、分组都能接在一起。
- 表达式只有一种：运算符表达式是写成中缀的调用，条件和数是同一种东西（《[表达式](expressions.md)》）。一项读成什么只看它要交给的位置的类型是不是函数类型（《[函数定义](functions.md)》 第 2 节），不看要不要数或文本。
- `(` 后面紧跟有参数的函数名（签名里写了参数，《[化简库的内置函数](../lang-lib/builtins.md)》 第 2 节；包括带参数的 `def`）时是调用，否则是分组。只有最后一个参数的函数没写参数时也是分组：`(size)`、`(size + 1)` 是括号里的管线，`(size (main r))`、`(minimal minimal_lims t)` 是调用（后面是一个名字或 `(` 时）。内置函数名、`extern`、`def`、`case`、`type`、`junction`、`trait`、`impl` 和 `where` 是保留字，不能用作 `def` 名、变量名和参数名；必须写参数的函数单独写在步骤位置、或少写了参数时，是剩下参数的函数值（《[求值](evaluation.md)》 第 8 节）；多写了参数时按个数报，最后一个参数可以由 `|` 给出：`(lowbits lowbits_lims x)` 报 `lowbits takes 1 argument; | gives the last: (lowbits t:term) term`（个数写成 `N arguments`、`N or more arguments`；最后一个参数是数、文本或元组时没有后半句）。内置函数和 `def` 的调用一样报；参数本身出错时只报那个参数的错误。
- 调用、参数和步骤怎么分只看字面，不看签名：`|` 总是分开它所在的括号里的步骤，括号里 `|` 前面并排写的几项是一个调用，所以 `(repeat 3 a | b)` 是 `(repeat 3 a) | b`。作为参数的管线如果含 `|`，要加括号：`(best 1 (a | b) c)`、`(repeat 3 (a | b))`。参数个数就是写了几个，没有可以省略的参数（`(if c p)` 少了 `q`，是函数值）。

### 3.1 名字

语言里的名字只有三类：

- **变量**有绑定，能赋值：全局变量按作用域查找（《[变量与作用域](variables.md)》 第 1 节），局部变量按词法查找（《[变量与作用域](variables.md)》 第 5 节）。
- **函数**没有绑定，只有参数（少写的最后一个参数由上一步的输出填入），按返回的东西分：
  - 函数给出它的签名写的结果类型的值：数（**数值函数**，`mixed`、`size`、`(any C)`，《[表达式](expressions.md)》 第 3 节）、列表（`rewrite`、`(egglog LABEL iter_limit match_limit ban_length trace)`、参数里有管线的**高阶函数** `(best K a b)`、`(repeat N p)`，没有参数的 `empty`）、一个元素（`lowbits`、`main`）、文本（`show`）、元组（`used`）。化简库的这些函数习惯上叫 pass（《[化简库的内置函数](../lang-lib/builtins.md)》 第 4 节）。
  - **没有返回值的函数**：`print`、`assert`，以及没有函数体或函数体不给出值的 `def`（《[函数定义](functions.md)》 第 1 节），作一步时原样传下收到的值（《[求值](evaluation.md)》 第 2 节）。
  - 内置函数带什么参数、给出什么、一个值怎样交给它，都由它的 `extern` 声明（在各模块登记的源里，第 3.2 节）里的签名和接点的规则（《[求值](evaluation.md)》 第 3 节）决定（《[化简库的内置函数](../lang-lib/builtins.md)》 第 2 节）；`def` 定义的函数的签名由函数体推出（《[函数定义](functions.md)》）。

名字按位置解释，放错位置是类型错误，解析时报出：

| 位置 | 要的是 |
|---|---|
| 步骤 | 任何函数（包括 `def` 定义的）、变量和参数的值，或表达式（《[求值](evaluation.md)》 第 2 节） |
| `=` 左边 | 变量（全局变量，或局部变量） |
| 运算符的操作数 | 照运算符的函数的参数的类型读（《[函数定义](functions.md)》 第 2 节）：值参数的实参是全局变量、值变量和值参数、调用（包括 `def` 的）、括号里的管线、字面量、函数变量和函数参数（由上一步的输出填入最后一个参数）；`&&`、`||` 后面的操作数是函数参数的实参（一步）。类型由检查给（`==`、`<`、`+ - * /` 两边是同一类型的值，要那个类型有 `eq`、`ord`、`arith`，`!`、`&&`、`||` 要 `num`） |

函数不建作用域，只有调用是一次运行的函数例外（不带 `@inline` 的 `def` 和《[化简库的内置函数](../lang-lib/builtins.md)》 第 1 节的那几个，《[函数定义](functions.md)》 第 4 节）。内置函数不绑定任何变量，所以这不影响什么。

名字不能重复：一个模块里变量、函数、`def` 名和标签（和类型的构造子，《[和类型、case 和类型别名](sums.md)》 第 3 节）互不同名（《[函数定义](functions.md)》 第 6 节），没有例外：pass `relate` 的开关是另一个名字的变量 `use_relate`（《[变量与作用域](variables.md)》 第 4 节）。不同的模块可以有同一个名字（第 3.2 节）。

### 3.2 模块和全名

每个函数、每个全局变量属于一个**模块**，全名是 `模块.名字`：`list.index`、`mba.rewrite`、`mba.max_leaves`、`time.time_limit`。只有一层，没有子模块。模块名和函数名、变量名、类型名分开：`term` 既是类型也是模块，`simplify` 是函数 `mba.simplify`。类型别名的名字也属于定义它的模块，按同样的规则查找和打印，但和函数、变量的名字分开（《[和类型、case 和类型别名](sums.md)》 第 2 节）；别名的标签是模块的函数。

| 模块 | 成员 | 由谁登记 |
|---|---|---|
| `opt` | 别名 `(type @postfix (opt a) <none \| some: a>)`（`X?` 是它的写法）和它的标签 `none`、`some`，接点声明 `(junction (opt a) (bind some) (to [a]) (default else))`（《[和类型、case 和类型别名](sums.md)》 第 7 节），`@inline` 定义 `else` | 语言（`src/lang/core/opt.pipe`，语言的源里第一个读） |
| `list` | 外部类型 `array`（`[X]` 是它的写法）和它的接点声明 `(junction (array a) (bind seq))`（《[和类型、case 和类型别名](sums.md)》 第 7 节），`filter`、`any`、`all`、`empty`、`index`、`distinct`，`def` `main` | 语言（`src/lang/core/list.pipe`） |
| `pipe` | `id`、`union`、`first`、`if`、`same`，`def` `repeat_then`、`repeat` | 语言（`src/lang/core/pipe.pipe`） |
| `tuple` | 形式 `index`（《[元组](tuples.md)》 第 2 节） | 语言 |
| `num` | 外部类型 `num`、`inf`，trait `eq`、`ord`、`arith` 和它们的方法 `==`、`<`、`+ - * /`，`@inline` 定义 `!= > <= >=`，`extern` `! && \|\|`（运算符只写成中缀，不按名字写，`num.+` 读不出来） | 语言（`src/lang/core/num.pipe`） |
| `io` | `print`、`assert`，trait `show` 和它的方法 `show` | 语言（`src/lang/core/io.pipe`） |
| `time` | `clock`，变量 `time_limit` | 语言（`src/lang/core/time.pipe`） |
| `term` | `size`、`vars`、`depth`、`mul`、`bitconst`、`arith_in_bit`、`shift`、`div`、`parse`，`term` 的 `eq`、`show` 的实现 | 宿主（`src/term.pipe`，外部类型 `term` 的函数） |
| `mba` | 化简库的全部内置函数、`def` 和变量 | 宿主（`src/mba.pipe`，`(import "mba")` 读入） |

- **一个源就是一个模块**：`import` 的文件的模块名是文件名去掉 `.pipe`（`(import "lib/foo.pipe")` 是模块 `foo`），必须是一个名字（`my-lib.pipe` 报 `the module name of "my-lib.pipe" is my-lib, not a name: rename the file`）；登记的源的模块名是登记名（`"mba"`）。两个不同的文件给出同一个模块名时报 `module foo is read from a/foo.pipe and from b/foo.pipe`。文件里不写模块声明。
- **调用方给的程序**也是一个模块：`eggy1 run FILE` 读的文件是文件名去掉 `.pipe` 的模块（`eggy1 run prog.pipe` 是 `prog`，不是名字时同样报错）；别的程序（`eggy1 run -e`、`eggy1 run -`、命令行写出的程序、`lang::run` 给的文本）是模块 `program`。
- **打开**：每个程序打开 `opt`、`list`、`pipe`、`tuple`、`num`、`io`、`time` 和宿主的 `term`。所以 `none`、`some` 在每个程序里看得见：程序自己定义的 `none`（`(def (none) 3)`）是第二个，不带模块写 `none` 报 `none is ambiguous: program.none and opt.none are both visible; write one of them`。`(import "X")` 读入并打开 `X`，`(import @qualified "X")` 只读入不打开。打开只对写 `import` 的那个源有效：导入的文件打开的模块，导入它的程序看不到（要用就自己导入，同一个文件只读一次）。
- **不带模块的名字**在本模块和打开的模块里找（本模块不优先）：只有一个模块有它就是它；有几个就报错，要写全名：`index is ambiguous: list.index and tuple.index are both visible; write one of them`。所以 `index` 总要写成 `list.index` 或 `tuple.index`。冲突在用到时才报，打开两个有同名成员的模块没有错。参数、局部变量这些局部名字不能和看得见的全局名字同名，所以也不会和它们冲突；局部名字不能带 `.`（`a local name has no '.': a.b`）。
- **全名** `M.n` 只在 `M` 里找，`M` 要已读入，不用打开：`no module lst; did you mean list?`、`list has no indx; did you mean list.index?`。
- 没找到的名字的报错指出它在哪：`lowbits is mba.lowbits, which this program does not import: (import "mba")`；`@qualified` 导入的模块里有的：`drop_identities is not opened: write mba.drop_identities`。
- **定义**：不带模块的 `(def (n) ...)`、`n = VALUE` 总是定义**本模块**的 `n`，即使打开的模块里也有 `n`（那样两个都在，之后不带模块写 `n` 有歧义）。本模块已有 `n` 时是重新定义它（《[函数定义](functions.md)》 第 6 节、《[管线语言](README.md)》 第 1.1 节）。要重新定义别的模块的名字，写全名：`(def (mba.rewrite g) g | P)`、`mba.max_leaves = 5`，规则相同（签名或值的种类不变，原位替换，晚绑定：那个模块里的调用也取新的定义）。别的模块里没有的名字不能这样新建：`list has no foo: a program defines new names only in its own module`。内置函数和形式不能重新定义（`the name of a function or form`）。
- **打印**用读得回同一个东西的最短写法：名字的模块看得见、别的看得见的模块又没有这个名字时写短名，否则写全名（`list.index`、`tuple.index`、`program.rewrite`）。定义的头部（`(def (mba.rewrite g) ...)`）照定义的规则：不是本模块的写全名。
- `extern` 只能写在语言和宿主登记的源里，写在别处报 `extern declarations are only read from the sources the language and the host register`。`junction` 也是（`junction (box a): a junction is declared only in the sources the language and the host register`，《[和类型、case 和类型别名](sums.md)》 第 7 节）。
- **运算符的符号作名字**：只有登记的源能用 `+ - * / < <= > >= == != && || !` 作名字：`extern` 的名字、trait 的方法名、`def` 名（`(def @inline (> x y) y < x)`）。程序的 `def` 用它报 `def (> x y): > is an operator; only the sources the language and the host register define one`，程序的 trait 用它报 `== is an operator of the language; a trait of a program names its methods`。这些函数只写成中缀（第 3 节文法的 `expr`），按一般的名字查找；名字是运算符的函数没有最后一个参数，调用写出全部操作数。
- **`@deadline NAME = VALUE`**：登记的源里定义全局变量的一项可以带属性 `@deadline`，标出语言读的截止时刻（`src/lang/core/time.pipe` 的 `@deadline time_limit = inf`，《[变量与作用域](variables.md)》 第 3 节）；程序里写报 `@deadline is written only in the sources the language and the host register`。

### 3.3 外部类型

**外部类型**是语言和宿主登记的源声明的类型（《[化简库的内置函数](../lang-lib/builtins.md)》 第 2.1 节）：语言的 `num`（模块 `num`，载体 `word`）、`text`（模块 `io`，载体 `str`）、`array`（模块 `list`，载体 `seq`，列表 `[X]`），化简库的 `term`、`counter` 和 14 个 `NAME_lims`（载体 `obj`）。语言按载体存、传、放进列表，不知道值的意思，相等和写法由声明它的源给的实现定（《[列表、元素和管线](pipeline.md)》 第 1.1 节）。`num`、`text` 的读法（表达式、文本，《[表达式](expressions.md)》）仍按这两个类型定。

- **字面量的类型**由外部类型的声明标出：`@integers` 的类型是整数字面量的类型，`@strings` 的是字符串字面量的类型（语言的源写 `(foreign @integers num word)`、`(foreign @strings text str)`）。没有类型这样声明时写这种字面量是检查错误：`an integer literal has no type: no foreign type is declared @integers`（字符串同样）。
- **`[X]` 的写法**由外部类型的声明的属性 `@brackets` 标出：`[X]` 读成带 `@brackets` 的类型给参数 `X` 的类型，这个类型打印成 `[X]`。语言的源写 `(foreign @brackets (array a) seq)`（模块 `list`），所以 `[X]` 就是 `(array X)`，两种写法都能读。带 `@brackets` 的类型载体是 `seq`，所以恰好一个参数；所有登记的源里至多一个类型带它，同 `@integers`（`@brackets is declared on array and on vec: one type has it`、`w: @brackets needs the carrier seq; found obj`）。一个类型至多带 `@integers`、`@strings`、`@brackets` 中的一个（`n: a type has one spelling; found @integers and @strings`）。
- **`X?` 的写法**由别名的属性 `@postfix` 标出：`X?` 读成带 `@postfix` 的别名给参数 `X` 的类型，这个别名的类型（参数是 `X`）打印成 `X?`。语言的源写 `(type @postfix (opt a) <none | some: a>)`（模块 `opt`），所以 `X?` 就是 `(opt X)`。读入的所有模块里至多一个别名带 `@postfix`，同 `@integers`：它在登记的源里，读任何签名之前就读好（签名里写 `X?`）；别的别名再写报 `@postfix is declared on opt and on maybe: one type has it`，一个别名写两次报 `a type has @postfix once`。带它的别名只有一个参数，名字是两个标签的和，一个带这个参数、一个不带值。`@postfix` 只管写法：`X?` 在接点上怎样相接、哪个标签有值，核心从同一模块的 `junction` 声明知道（《[和类型、case 和类型别名](sums.md)》 第 7 节），不认名字。

- 外部类型可以带**类型参数**：登记成 `(foreign (table k v) obj)` 的 `table` 有两个参数，写类型时给出各个参数，写在括号里，参数之间用空白隔开：`(table term num)`、`[(table term num)]`、`(table term num)?`、`(table (table num text) [term])`。参数是任何类型，函数类型要加括号：`(table (term->num) num)`。不带参数的外部类型照旧写名字（`term`；`(term)` 是分组，同 `term`）。类型名不属于模块，哪个登记的源声明的，每个程序都看得见。
- 参数的个数要和登记的一样，写错时报：`table has 2 type parameters, as in (table k v); found (table num)`；只写名字 `table` 也是这条（`found table`）；`term has no type parameters; found (term num)`。在参数的注解里报成 `type (table num) of parameter t: table has 2 type parameters, ...`。
- **类型相同**要名字相同、各个参数都相同：`(table term num)` 和 `(table term text)` 是不同的类型，参数不变（没有协变、逆变）。推断按名字和各个参数合一（同元组按位置合一，《[元组](tuples.md)》），参数可以是类型变量：核心和宿主的声明可以写 `(extern (put k:a v:b t:(table a b)) (table a b))`，`def` 的签名照常由推断给出并泛化（`(def (twice k v t) t | (put k v) | (put k v))` 是 `(twice k:a v:b t:(table a b)) (table a b)`）。参数不同的类型接不上时报的是两边的类型（`... gives (table num num); f takes t:(table num text)`）。
- 在接点上，外部类型的值（带不带参数）都是一个值，同 `term`（《[求值](evaluation.md)》 第 3 节）：给列表参数时成为只含它的列表，`[X]` 给它时对每个元素调用。
- **打印**：类型照写法打印，带参数的写成 `(table term num)`，读回来是同一个类型（签名、报错、`--show-builtins` 都这样写）；报错里说一个值时，不带参数的写 `a term`，带参数的写类型 `(table term num)`。
- `(foreign ...)` 只能写在语言和宿主登记的源里，写在别处报 `foreign types are only declared by the sources the language and the host register`。
