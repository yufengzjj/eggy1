# 名字和模块

语言里的名字分变量和函数；每个函数、全局变量、类型别名和 trait 属于一个模块。这里是名字的种类、模块和全名、`import` 和打开、名字解析（不带模块的名字和全名怎样查找、歧义）、在别的模块里定义名字和名字的打印的唯一说明。名字的词法见《[词法和语法](syntax.md#lexical)》 第 1 节。

<a id="names"></a>
## 1. 名字的种类：变量和函数

语言里的名字只有两类：

- **变量**有绑定，能赋值：全局变量按作用域查找（《[变量与作用域](variables.md#global-scope)》 第 1 节），局部变量按词法查找（《[变量与作用域](variables.md#locals)》 第 5 节）。
- **函数**没有绑定，只有参数（少写的最后一个参数由上一步的输出填入），按返回的东西分：
  - 函数给出它的签名写的结果类型的值：数（**数值函数**，`mixed`、`size`、`(any C)`，《[表达式](expressions.md#numeric-functions)》 第 3 节）、列表（`rewrite`、`(egglog LABEL iter_limit match_limit ban_length trace)`、参数里有管线的**高阶函数** `(best K a b)`、`(repeat N p)`，没有参数的 `empty`）、一个元素（`lowbits`、`main`）、文本（`show`）、元组（`used`）。化简库的这些函数习惯上叫 pass（《[化简库的内置函数](../lang-lib/builtins.md)》 第 4 节）。
  - **没有返回值的函数**：`print`、`assert`，以及没有函数体或函数体不给出值的 `def`（《[函数定义](functions.md#def)》 第 1 节），作一步时原样传下收到的值（《[求值](evaluation.md#passing)》 第 2 节）。
  - 内置函数带什么参数、给出什么、一个值怎样交给它，都由它的 `extern` 声明（在各模块登记的源里，第 2 节）里的签名和接点的规则（《[求值](evaluation.md#junctions)》 第 3 节）决定（《[化简库的内置函数](../lang-lib/builtins.md)》 第 2 节）；`def` 定义的函数的签名由函数体推出（《[函数定义](functions.md)》）。

名字按位置解释，放错位置是类型错误，解析时报出：

| 位置 | 要的是 |
|---|---|
| 步骤 | 任何函数（包括 `def` 定义的）、变量和参数的值，或表达式（《[求值](evaluation.md#passing)》 第 2 节） |
| `=` 左边 | 变量（全局变量，或局部变量） |
| 运算符的操作数 | 照运算符的函数的参数的类型读（《[函数定义](functions.md#params)》 第 2 节）：值参数的实参是全局变量、值变量和值参数、调用（包括 `def` 的）、括号里的管线、字面量、函数变量和函数参数（由上一步的输出填入最后一个参数）；`&&`、`||` 后面的操作数是函数参数的实参（一步）。类型由检查给（`==`、`<`、`+ - * /` 两边是同一类型的值，要那个类型有 `eq`、`ord`、`arith`，`!`、`&&`、`||` 要 `num`） |

函数不建作用域，只有调用是一次运行的函数例外（不带 `@inline` 的 `def` 和《[化简库的内置函数](../lang-lib/builtins.md)》 第 1 节的那几个，《[函数定义](functions.md#inline)》 第 4 节）。内置函数不绑定任何变量，所以这不影响什么。

名字不能重复：一个模块里变量、函数、`def` 名和标签（和类型的构造子，《[和类型、case 和类型别名](sums.md#tags)》 第 3 节）互不同名（《[函数定义](functions.md#redefinition-recursion)》 第 6 节），没有例外：pass `relate` 的开关是另一个名字的变量 `use_relate`（《[变量与作用域](variables.md#switches)》 第 4 节）。不同的模块可以有同一个名字（第 2 节）。

<a id="modules"></a>
## 2. 模块和全名

每个函数、每个全局变量属于一个**模块**，全名是 `模块.名字`：`list.index`、`mba.rewrite`、`mba.max_leaves`、`mba.time_limit`。只有一层，没有子模块。模块名和函数名、变量名、类型名分开：`term` 既是类型也是模块，`simplify` 是函数 `mba.simplify`。类型别名的名字也属于定义它的模块，按同样的规则查找和打印，但和函数、变量的名字分开（《[和类型、case 和类型别名](sums.md#aliases)》 第 2 节）；别名的标签是模块的函数。

| 模块 | 成员 | 由谁登记 |
|---|---|---|
| `opt` | 别名 `(type @postfix @default else (opt a) <none \| some: a>)`（`X?` 是它的写法，`@default` 见《[和类型、case 和类型别名](sums.md#default)》 第 7 节）和它的标签 `none`、`some`，`@inline` 定义 `else` | 语言（`src/lang/core/opt.pipe`，语言的源里第一个读） |
| `list` | 外部类型 `array`（`[X]` 是它的写法），`filter`、`any`、`all`、`empty`、`index`、`distinct`、`map`、`flat_map`、`filter_map`、`one`、`concat` | 语言（`src/lang/core/list.pipe`） |
| `pipe` | `id`、`union`、`first`、`if`、`same` | 语言（`src/lang/core/pipe.pipe`） |
| `num` | 外部类型 `num`、`inf`，trait `eq`、`ord`、`arith` 和它们的方法 `==`、`<`、`+ - * /`，`@inline` 定义 `!= > <= >=`，`extern` `! && \|\|`（运算符只写成中缀，不按名字写，`num.+` 读不出来） | 语言（`src/lang/core/num.pipe`） |
| `io` | `print`、`assert`，trait `show` 和它的方法 `show` | 语言（`src/lang/core/io.pipe`） |
| `time` | `clock` | 语言（`src/lang/core/time.pipe`） |
| `term` | `size`、`vars`、`depth`、`mul`、`bitconst`、`arith_in_bit`、`shift`、`div`、`parse`，`term` 的 `eq`、`show` 的实现 | 宿主（`src/term.pipe`，外部类型 `term` 的函数） |
| `mba` | 化简库的全部内置函数、`def`（包括取第一个元素的 `main`、`on_main`、`all_of`、`repeat`、`repeat_then`）、接点 `apply`、`map`、`each`、`keep_some` 和转换 `some`、`one`（《[求值](evaluation.md#choosing)》 第 3.2 节），和变量 | 宿主（`src/mba.pipe`，`(import "mba")` 读入） |

<a id="import"></a>
## 3. import、源和模块，打开

- `(import "PATH")`：只能写在顶层，解析时处理（不是运行时的函数）。先按导入它的文件所在的目录找（调用方给的文本按当前目录），再找宿主登记的源文件（化简部分把 `src/mba.pipe` 编进程序，登记为 `"mba"`），都没有时报错。被导入文件的各项在导入的位置读入：定义照常登记，顶层语句在那里执行一次，自成一条序列（第 3.1 节）。同一个程序里一个文件只导入一次（再写只是在这里也打开它），成环报错并列出环上的文件（`import cycle: a.pipe -> b.pipe -> a.pipe`）。一个文件是一个模块，`import` 读入并打开它，`(import @qualified "PATH")` 只读入（见下）。语言的模块和宿主的 `term` 不经 `import`，每个程序都打开。
- **一个源就是一个模块**：`import` 的文件的模块名是文件名去掉 `.pipe`（`(import "lib/foo.pipe")` 是模块 `foo`），必须是一个名字（`my-lib.pipe` 报 `the module name of "my-lib.pipe" is my-lib, not a name: rename the file`）；登记的源的模块名是登记名（`"mba"`）。两个不同的文件给出同一个模块名时报 `module foo is read from a/foo.pipe and from b/foo.pipe`。文件里不写模块声明。
- **调用方给的程序**也是一个模块：`eggy1 run FILE` 读的文件是文件名去掉 `.pipe` 的模块（`eggy1 run prog.pipe` 是 `prog`，不是名字时同样报错）；别的程序（`eggy1 run -e`、`eggy1 run -`、命令行写出的程序、`lang::run` 给的文本）是模块 `program`。
- **打开**：每个程序打开 `opt`、`list`、`pipe`、`num`、`io`、`time` 和宿主声明每个程序都打开的模块（化简部分是 `term`）。所以 `none`、`some` 在每个程序里看得见：程序自己定义的 `none`（`(def (none) 3)`）是第二个，不带模块写 `none` 报 `none is ambiguous: program.none and opt.none are both visible; write one of them`。`(import "X")` 读入并打开 `X`，`(import @qualified "X")` 只读入不打开。打开只对写 `import` 的那个源有效：导入的文件打开的模块，导入它的程序看不到（要用就自己导入，同一个文件只读一次）。
- **接点和转换不看打开**：一个模块里的 `@junction`、`@convert` 定义从它读入起就在整个程序里起作用，打开没打开（`@qualified`）都一样（《[求值](evaluation.md#junctions)》 第 3 节）。

<a id="module-statements"></a>
### 3.1 导入的模块里的语句

被导入的模块的顶层语句是**它自己的一条序列**，不接进导入它的程序的序列：

- 在导入的位置、按写下的顺序执行一次（同一个程序里再导入不再执行，`@qualified` 的导入也执行）：`print` 照常写出，`assert` 照常检查，全局变量照常定义和赋值，和别的语句一样在这时发生。嵌套的导入也一样：被导入的模块再导入的模块，在那个 `import` 的位置执行自己的序列。
- 这条序列开头没有上一步的输出，同程序的开头（《[求值](evaluation.md#top-level)》 第 6 节），报错时提示的是这个模块：`add gives num->num->num here, where double takes n:num (module m starts with no previous output)`；它的语句给出的值只在这条序列里往下传，不交给导入它的程序的下一步，也不作程序的值。它的顶层局部变量（`x = 2 | (print "a")` 绑定的 `x`）也只在这条序列里，导入它的程序读不到。
- 对导入它的程序，`(import ...)` 像赋值一样是没有值的一步：收到的值原样传下（《[求值](evaluation.md#passing)》 第 2 节）。所以 `7`、`(import "m.pipe")`、`inc` 三行里 `inc` 得到 7，不管 `m.pipe` 的语句给出什么；只有 `(import "m.pipe")` 的程序没有值。
- 关于这条序列的警告是这个模块的，不看导入它的程序写了什么：丢掉值的一步报 `module m: 2 does not read the previous step's output, which is dropped`；序列最后给出、之后没有一步读的值也没人用，报 `module m: 5 gives a value nobody reads`（之后只有不读它的 `print`、`assert`、赋值时也报；这些没有值的步骤自己不报）（《[检查与警告](errors.md#pipeline-warnings)》 第 3.2 节）。导入的模块定义了却没人读的全局变量和没用到的 `def` 不警告：它们是给导入它的程序用的（《[检查与警告](errors.md#library-warnings)》 第 3.1 节）。

<a id="lookup"></a>
## 4. 名字解析：不带模块的名字和全名

- **不带模块的名字**在本模块和打开的模块里找（本模块不优先）：只有一个模块有它就是它；有几个就报错，要写全名：程序定义了自己的 `index` 时，不带模块写 `index` 报 `index is ambiguous: program.index and list.index are both visible; write one of them`。冲突在用到时才报，打开两个有同名成员的模块没有错。参数、局部变量这些局部名字不能和看得见的全局名字同名，所以也不会和它们冲突；局部名字不能带 `.`（`a local name has no '.': a.b`）。
- **全名** `M.n` 只在 `M` 里找，`M` 要已读入，不用打开：`no module lst; did you mean list?`、`list has no indx; did you mean list.index?`。
- 没找到的名字的报错指出它在哪：`lowbits is mba.lowbits, which this program does not import: (import "mba")`；`@qualified` 导入的模块里有的：`drop_identities is not opened: write mba.drop_identities`。

<a id="define-in-module"></a>
## 5. 定义和重新定义别的模块的名字

**定义**：不带模块的 `(def (n) ...)`、`n = VALUE` 总是定义**本模块**的 `n`，即使打开的模块里也有 `n`（那样两个都在，之后不带模块写 `n` 有歧义）。本模块已有 `n` 时是重新定义它（《[函数定义](functions.md#redefinition-recursion)》 第 6 节、《[变量与作用域](variables.md#top-level-definitions)》 第 7 节）。要重新定义别的模块的名字，写全名：`(def (mba.rewrite g) g | P)`、`mba.max_leaves = 5`，规则相同（签名或值的种类不变，原位替换，晚绑定：那个模块里的调用也取新的定义）。别的模块里没有的名字不能这样新建：`list has no foo: a program defines new names only in its own module`。内置函数和形式不能重新定义（`the name of a function or form`）。

<a id="printing-names"></a>
## 6. 打印名字

**打印**用读得回同一个东西的最短写法：名字的模块看得见、别的看得见的模块又没有这个名字时写短名，否则写全名（`index`，程序定义了自己的 `index` 时 `list.index`、`program.index`）。定义的头部（`(def (mba.rewrite g) ...)`）照定义的规则：不是本模块的写全名。

<a id="registered-only"></a>
## 7. 只有登记的源能写的项：extern 和运算符名

- `extern` 只能写在语言和宿主登记的源里，写在别处报 `extern declarations are only read from the sources the language and the host register`。接点和转换是普通的 `def`（`@junction`、`@convert`），任何源都能写（《[函数定义](functions.md#junction-defs)》 第 10 节）。
- **运算符的符号作名字**：只有登记的源能用 `+ - * / < <= > >= == != && || !` 作名字：`extern` 的名字、trait 的方法名、`def` 名（`(def @inline (> x y) y < x)`）。程序的 `def` 用它报 `def (> x y): > is an operator; only the sources the language and the host register define one`，程序的 trait 用它报 `== is an operator of the language; a trait of a program names its methods`。这些函数只写成中缀（《[词法和语法](syntax.md#grammar)》 第 3 节文法的 `expr`），按一般的名字查找；名字是运算符的函数没有最后一个参数，调用写出全部操作数。
