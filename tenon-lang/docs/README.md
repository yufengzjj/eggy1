# Tenon

Tenon 写的程序是一段源文本，从上到下执行一次。一步拿到一个值，给出一个值，`|>` 把它交给下一步；函数只有参数，少写的最后一个参数由上一步的输出填入。列表、`X?`、数、浮点数、文本、比较和算术、打印由语言的模块 `opt`、`list`、`pipe`、`num`、`io`、`time`、`f64`（std，一个库，宿主同自己的库一起装上）给出，一步的值怎样交给下一步由程序或库写的接点定义给出。用这门语言的宿主登记自己的库（内置函数、外部类型、模块）。本文是这门语言的参考：程序、名字和模块、数据模型、语法、求值、变量与作用域、函数定义、元组、和类型、trait、表达式、静态检查、语言的模块（std）的函数。

这些文档按主题分文件，每条规则只写在一处：主题索引（第 3 节）给出每个主题所在的文件和节，别处用到它时写一行并链过去。宿主一侧（Rust 的登记和运行接口）的文档在《[宿主怎样登记](host.md)》，只写 Tenon 调用 Rust 库在《[用 Rust 库：tenonc](tenonc.md)》，Python 一侧在《[Python 绑定](python.md)》。

<a id="files"></a>
## 1. 文件

| 文件 | 内容 |
|---|---|
| [程序](program.md) | 程序和顶层项；程序的库、序言和宿主；运行和运行的设定 |
| [词法和语法](syntax.md) | 词法（名字、符号串、数、字符串、注释、记号）；一行一项；文法；类型的写法；三层和运算符表达式；调用还是分组、保留字、参数个数；运算符的声明 |
| [名字和模块](modules.md) | 名字的种类（变量和函数）；模块和全名；`import`、`@qualified` 和打开；导入的模块里的语句；名字解析和歧义；重新定义别的模块的名字；名字的打印；只有登记的源能写的项，运算符名和声明 |
| [值、类型和管线](pipeline.md) | 值和类型；列表 `[X]`；`X?`；外部类型（`@brackets`、类型参数）；字面量的类型；相等和打印；管线和赋值的语义 |
| [求值](evaluation.md) | 求值的模型；缺的参数；步骤之间传值；接点的规则（`@junction`、`@convert` 的选法）；单独写的函数名；运算符表达式读什么；顶层；元组的传递；部分应用；完整例子 |
| [变量与作用域](variables.md) | 全局变量的作用域（动态）、值、时间、开关；局部变量（值变量、函数变量、明确赋值）；赋值的右边；顶层定义全局变量 |
| [函数定义](functions.md) | `def`；值参数和函数参数、推断和推广；调用和闭包；一次运行和 `@inline`；返回类型；重新定义、先调用后定义、递归、自尾调用；函数类型和函数值；`@junction`、`@convert` 的定义 |
| [元组](tuples.md) | 元组的写法和类型、读取、拆开绑定、作参数和结果、打印 |
| [和类型、case 和类型别名](sums.md) | 和类型；类型别名（`@derive`、`@postfix`、递归类型）；标签和构造子；`case`；类型检查；值；`@default` |
| [trait 和实现](traits.md) | `trait`、`impl`、约束 `where`、歧义、`@pure` 方法、检查时的错误、语言的 `eq`、`ord`、`arith`、`show`、`@derive` |
| [表达式](expressions.md) | 运算符表达式；算术、比较和逻辑；数值函数（`else`、`same`、`any`、`all`）；括号里的管线 |
| [检查与警告](errors.md) | 全部检查错误的目录、运行时失败、警告 |
| [语言的模块](std.md) | 内置函数的声明和实现、外部类型的声明；std 的模块 `opt`、`list`、`pipe`、`num`、`io`、`time`、`f64` 的函数、trait 和实现 |
| [交互式会话](repl.md) | `tenon repl`：逐项增长的程序、只检查新的项、重新定义、出错回退、警告、值的写法；命令；续行、行编辑、Ctrl-C |
| [用 Rust 库：tenonc](tenonc.md) | 只写 `.tn` 调用不认识 Tenon 的 Rust 库：库的源、`(crate ...)`、`@rust`、方法和泛型函数的路径；Tenon 类型和 Rust 参数、结果的形状；库的类型（存在 `Rc` 里，最后一次用到时取出）；借 `PartialEq`、`Display`、`Debug`；`tenonc build`、`tenonc tenon`；不支持的签名 |
| [宿主怎样登记](host.md) | Rust 一侧：`Library` 的登记、`install`、有类型的宿主函数（`typed!`、`Cx`、`Step`、`Fun`）、外部值、运行入口、命令 `tenon` 的 `shell::main`；编译成 Rust（`tenon-rust`、`tenonc`、`build.rs` 的写法、生成的代码） |
| [Python 绑定](python.md) | crate `tenon-py`：模块 `tenon`、宿主的模块；`run`、`check`、`Program`、`Session`；值和 Python 的值的转换；警告、输出口 |

<a id="overview"></a>
## 2. 名字、值和函数

语言里的名字只有两类：**变量**（《[变量与作用域](variables.md)》）、**函数**（语言的模块的内置函数见《[名字和模块](modules.md#modules)》 第 2 节、《[表达式](expressions.md#numeric-functions)》 第 3 节，用户定义的见《[函数定义](functions.md)》）。值是数、文本、函数值、**列表**（`[X]`：一种类型的值的有序序列，不去重，第一个元素在前；空列表是值 `empty`；模块 `list` 的外部类型 `(array X)` 的写法）、**外部值**（语言或宿主登记的外部类型的值）、`X?`（`X` 的一个值或 none，模块 `opt` 的别名 `(opt X)`），**元组**（固定个数的值，各位置类型可以不同，《[元组](tuples.md)》），或**和类型**的值（几个标签之一，可以带一个值，由类型别名的构造子造出、`case` 拆开，《[和类型、case 和类型别名](sums.md)》）；见《[值、类型和管线](pipeline.md#values)》 第 1 节。函数只有参数；调用少写最后一个参数时由上一步的输出填入（《[求值](evaluation.md#model)》 第 0、1 节）；函数返回它的签名写的类型的一个值，也可以没有返回值（`print`、`assert`）。核心函数的签名带类型变量（`(list.filter c:a->num l:[a]) [a]`），`def` 的签名由函数体推出，可以是多态的（《[函数定义](functions.md#params)》 第 2 节）。

<a id="topics"></a>
## 3. 主题索引

| 主题 | 在哪里 |
|---|---|
| 程序、顶层项、语句 | [program.md #program](program.md#program) |
| 程序的库、序言、宿主 | [program.md #library](program.md#library) |
| 运行、运行的设定、递归层数 | [program.md #run-api](program.md#run-api) |
| 交互式会话 `tenon repl`、逐项增长、出错回退 | [repl.md #session](repl.md#session) |
| 会话的命令 `:t :i :browse :load :reload :show :set :{ :} :q :help` | [repl.md #commands](repl.md#commands) |
| 会话的输入、续行、行编辑、Ctrl-C | [repl.md #input](repl.md#input) |
| Python 绑定：模块 `tenon`、`run`、`Program`、`Session` | [python.md #api](python.md#api) |
| 值和 Python 的值的转换 | [python.md #values](python.md#values) |
| 程序的值、顶层的序列、开头没有上一步的输出 | [evaluation.md #top-level](evaluation.md#top-level) |
| 词法：名字、全名的写法、符号串和运算符名、数、字符串、注释、记号 | [syntax.md #lexical](syntax.md#lexical) |
| 一行一项、跨行、`;` | [syntax.md #lines](syntax.md#lines) |
| 文法 | [syntax.md #grammar](syntax.md#grammar) |
| 类型的写法、类型变量、`unknown type` | [syntax.md #types](syntax.md#types) |
| 三层、中缀和前缀、优先级、结合 | [syntax.md #precedence](syntax.md#precedence) |
| 调用还是分组、保留字、参数个数的报错 | [syntax.md #call-or-group](syntax.md#call-or-group) |
| 名字的种类（变量、函数）、名字不重复 | [modules.md #names](modules.md#names) |
| 模块、全名、各模块的成员 | [modules.md #modules](modules.md#modules) |
| `import`、`@qualified`、打开、模块名 | [modules.md #import](modules.md#import) |
| 导入的模块里的语句 | [modules.md #module-statements](modules.md#module-statements) |
| 名字解析、歧义（`is ambiguous`） | [modules.md #lookup](modules.md#lookup) |
| 重新定义别的模块的名字（`M.NAME`） | [modules.md #define-in-module](modules.md#define-in-module) |
| 名字的打印（最短写法） | [modules.md #printing-names](modules.md#printing-names) |
| `extern`、`foreign` 只在登记的源；运算符名作名字 | [modules.md #registered-only](modules.md#registered-only) |
| 运算符的声明 `(infix ...)`、`(prefix ...)`，写到之后才生效 | [syntax.md #fixity](syntax.md#fixity) |
| 值和类型 | [pipeline.md #values](pipeline.md#values) |
| 列表 `[X]`、`empty` | [pipeline.md #lists](pipeline.md#lists) |
| `X?`、`none`、`some`、`X??` | [pipeline.md #opt](pipeline.md#opt) |
| 外部类型、载体、`@brackets`、类型参数 | [pipeline.md #foreign](pipeline.md#foreign) |
| 数和字符串字面量、后缀、`(literal ...)` 的绑定、`@literal` 参数 | [syntax.md #literals](syntax.md#literals) |
| 相等、打印 | [pipeline.md #equality-printing](pipeline.md#equality-printing) |
| 管线、赋值的语义（`let`） | [pipeline.md #pipeline](pipeline.md#pipeline) |
| 求值的模型、函数名就是调用、纯的表达式 | [evaluation.md #model](evaluation.md#model) |
| 缺的参数、上一步的输出、写出的最后一个参数 | [evaluation.md #missing-args](evaluation.md#missing-args) |
| 步骤之间传值、没有值的步骤、丢掉前一步的值 | [evaluation.md #passing](evaluation.md#passing) |
| 接点、`@junction`、接点的三条原则 | [evaluation.md #junctions](evaluation.md#junctions) |
| 接点处、缺几个参数要一个元组 | [evaluation.md #junction-site](evaluation.md#junction-site) |
| 选接点、最具体、例子用的接点 | [evaluation.md #choosing](evaluation.md#choosing) |
| `@convert`、`X?` 给要 `X` 的地方 | [evaluation.md #convert](evaluation.md#convert) |
| 读值的表达式 | [evaluation.md #reading-expressions](evaluation.md#reading-expressions) |
| 等还没定的类型 | [evaluation.md #pending-types](evaluation.md#pending-types) |
| 单独写的函数名：函数值还是调用、`print` 的参数 | [evaluation.md #bare-names](evaluation.md#bare-names) |
| 函数类型参数里的一步、`&&`、`||` 短路 | [evaluation.md #operator-reading](evaluation.md#operator-reading) |
| 元组在步骤之间 | [evaluation.md #tuples](evaluation.md#tuples) |
| 部分应用、`TYPE...` | [evaluation.md #partial](evaluation.md#partial) |
| 全局变量、作用域、动态作用域 | [variables.md #global-scope](variables.md#global-scope) |
| 数、真假、上限 | [variables.md #global-values](variables.md#global-values) |
| 时间、`clock` | [variables.md #time](variables.md#time) |
| 开关 | [variables.md #switches](variables.md#switches) |
| 局部变量、值变量、函数变量、明确赋值 | [variables.md #locals](variables.md#locals) |
| 赋值的右边 | [variables.md #assignment-rhs](variables.md#assignment-rhs) |
| 顶层定义全局变量、替换、定义次序 | [variables.md #top-level-definitions](variables.md#top-level-definitions) |
| `def`、函数体、没有结果的函数、最后一个参数 | [functions.md #def](functions.md#def) |
| 值参数 | [functions.md #value-params](functions.md#value-params) |
| 函数参数 | [functions.md #function-params](functions.md#function-params) |
| 没写类型的参数、推断、推广、多态 | [functions.md #untyped-params](functions.md#untyped-params) |
| 调用、闭包 | [functions.md #calls-closures](functions.md#calls-closures) |
| `@inline`、宏 | [functions.md #inline](functions.md#inline) |
| 返回类型 | [functions.md #result-type](functions.md#result-type) |
| 重新定义 `def`、先调用后定义、递归、递归层数、自尾调用 | [functions.md #redefinition-recursion](functions.md#redefinition-recursion) |
| 函数类型、函数值、函数变量 | [functions.md #function-values](functions.md#function-values) |
| `@junction`、`@convert` 的定义和重叠 | [functions.md #junction-defs](functions.md#junction-defs) |
| 元组的写法和类型 | [tuples.md #syntax](tuples.md#syntax) |
| 拆开绑定 `(a, b) = t` | [tuples.md #binding](tuples.md#binding) |
| 和类型 `<a | b: T>` | [sums.md #sum-types](sums.md#sum-types) |
| 类型别名 `type`、`@derive`、`@postfix`、递归类型 | [sums.md #aliases](sums.md#aliases) |
| 标签、构造子 | [sums.md #tags](sums.md#tags) |
| `case` | [sums.md #case](sums.md#case) |
| `@default`、`else` | [sums.md #default](sums.md#default) |
| `trait` | [traits.md #trait](traits.md#trait) |
| `impl`、实现的一致性 | [traits.md #impl](traits.md#impl) |
| 约束 `where` | [traits.md #constraints](traits.md#constraints) |
| 实现的歧义 | [traits.md #when](traits.md#when) |
| `@pure` 的方法 | [traits.md #pure](traits.md#pure) |
| `eq`、`ord`、`arith`、`show`、函数值不能写出 | [traits.md #builtin-traits](traits.md#builtin-traits) |
| `@derive` | [traits.md #derive](traits.md#derive) |
| 运算符、运算符表达式 | [expressions.md #operators](expressions.md#operators) |
| 算术（回绕）、比较、逻辑 | [expressions.md #arithmetic](expressions.md#arithmetic) |
| 数值函数、`else`、`same`、`any`、`all`、空列表 | [expressions.md #numeric-functions](expressions.md#numeric-functions) |
| 括号里的管线 | [expressions.md #parenthesized](expressions.md#parenthesized) |
| 检查错误 | [errors.md #check-errors](errors.md#check-errors) |
| 运行时失败 | [errors.md #runtime](errors.md#runtime) |
| 警告 | [errors.md #warnings](errors.md#warnings) |
| `extern` 的写法、`@pure`、运算符的声明、实现的分派 | [std.md #declarations](std.md#declarations) |
| `foreign` 的写法、载体、`@brackets` | [std.md #foreign-declarations](std.md#foreign-declarations) |
| `opt`：`(opt a)`、`else` | [std.md #opt](std.md#opt) |
| `list`：`filter`、`any`、`all`、`empty`、`index`、`distinct`、`map`、`flat_map`、`filter_map`、`one`、`concat` | [std.md #list](std.md#list) |
| `pipe`：`id`、`union`、`first`、`if`、`same` | [std.md #pipe](std.md#pipe) |
| `num`：`inf`、`nan`、`! && \|\|`、`eq`、`ord`、`arith` 和实现 | [std.md #num](std.md#num) |
| `io`：`text`、`print`、`assert`、`show` | [std.md #io](std.md#io) |
| `time`：`clock` | [std.md #time](std.md#time) |
| 调用 Rust 库：库的源、例子 | [tenonc.md #sources](tenonc.md#sources) |
| Tenon 类型接得上的 Rust 参数、结果 | [tenonc.md #types](tenonc.md#types) |
| 库的类型、`Rc`、最后一次用到时取出 | [tenonc.md #library-types](tenonc.md#library-types) |
| `tenonc build`、`tenonc tenon`、`tenonc python` | [tenonc.md #commands](tenonc.md#commands) |
| 不支持的 Rust 签名 | [tenonc.md #unsupported](tenonc.md#unsupported) |
