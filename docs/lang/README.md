# 管线语言

eggy1 执行的是语言写的程序：调用方给出一段源文本，从上到下执行一次。化简的流程由几条管线描述，默认的写在库 `src/mba.pipe` 里，程序用 `(import "mba")` 读入；命令行 `eggy1` 把选项写成这样一段程序再执行它，`--passes` 的项是它的简写，`--show-passes` 打印当前的全部设置。本文是这门语言的参考：程序、名字、数据模型、语法、变量与作用域、函数定义、表达式、内置函数、`--passes` 的写法、静态检查。文中的例子用到化简库的名字（`num_type`、`rewrite`、`main`……）时，程序都先写 `(import "mba")`。

这些文档按主题分文件，每条规则只写在一处：主题索引（第 3 节）给出每个主题所在的文件和节，别处用到它时写一行并链过去。

<a id="files"></a>
## 1. 文件

| 文件 | 内容 |
|---|---|
| [程序](program.md) | 程序和顶层项；程序的库、序言和 `mba.pipe`；执行函数（`lang::run`）；命令行写出的程序、`--show-passes`、`--show-builtins`；`parse`、`show` 和 `num_type` |
| [词法和语法](syntax.md) | 词法（名字、数、字符串、注释、记号）；一行一项；文法；类型的写法；优先级；调用还是分组、保留字、参数个数 |
| [名字和模块](modules.md) | 名字的种类（变量和函数）；模块和全名；`import`、`@qualified` 和打开；导入的模块里的语句；名字解析和歧义；重新定义别的模块的名字；名字的打印；只有登记的源能写的项 |
| [值、类型和管线](pipeline.md) | 值和类型；列表 `[X]`；`X?`；外部类型（`@integers`、`@strings`、`@brackets`、类型参数）；相等和打印；管线和赋值的语义 |
| [求值](evaluation.md) | 求值的模型；缺的参数；步骤之间传值；接点的规则（`@junction`、`@convert` 的选法）；单独写的函数名；运算符表达式读什么；顶层；元组的传递；部分应用；完整例子 |
| [变量与作用域](variables.md) | 全局变量的作用域（动态）、值、时间、开关；局部变量（值变量、函数变量、明确赋值）；赋值的右边；顶层定义全局变量 |
| [函数定义](functions.md) | `def`；值参数和函数参数、推断和推广；调用和闭包；一次运行和 `@inline`；返回类型；重新定义、先调用后定义、递归；函数类型和函数值；`@junction`、`@convert` 的定义 |
| [元组](tuples.md) | 元组的写法和类型、读取、拆开绑定、作参数和结果、打印 |
| [和类型、case 和类型别名](sums.md) | 和类型；类型别名（`@derive`、`@postfix`、递归类型）；标签和构造子；`case`；类型检查；值；`@default` |
| [trait 和实现](traits.md) | `trait`、`impl`、约束 `where`、歧义、`@pure` 方法、检查时的错误、语言的 `eq`、`ord`、`arith`、`show`、`@derive` |
| [表达式](expressions.md) | 运算符表达式；算术、比较和逻辑；数值函数（`main`、`on_main`、`else`、`same`、`any`、`all`）；括号里的管线 |
| [检查与警告](errors.md) | 全部检查错误的目录、运行时失败、警告 |
| [化简库的内置函数](../lang-lib/builtins.md) | 交给 pass 的函数、`extern` 的签名、列表函数、pass |
| [化简库的变量](../lang-lib/variables.md) | `mba` 的全局变量、限值、预算 |
| [宿主怎样登记](../lang-lib/host.md) | `Library`、`install`、Rust 写的内置函数 |
| [命令行和 --passes](../cli.md) | `--passes` 的项和简写 |

<a id="overview"></a>
## 2. 名字、值和函数

语言里的名字只有两类：**变量**（《[变量与作用域](variables.md)》，《[化简库的变量](../lang-lib/variables.md)》）、**函数**（内置的见《[化简库的内置函数](../lang-lib/builtins.md)》 第 2 节，《[表达式](expressions.md#numeric-functions)》 第 3 节，《[化简库的内置函数](../lang-lib/builtins.md)》 第 3、4 节，用户定义的见《[函数定义](functions.md)》）。值是数、文本、函数值、**列表**（`[X]`：一种类型的值的有序序列，不去重，第一个元素在前；空列表是值 `empty`；模块 `list` 的外部类型 `(array X)` 的写法）、**外部值**（库登记的类型的值，如化简库的 `term`）、`X?`（`X` 的一个值或 none，模块 `opt` 的别名 `(opt X)`），**元组**（固定个数的值，各位置类型可以不同，《[元组](tuples.md)》），或**和类型**的值（几个标签之一，可以带一个值，由类型别名的构造子造出、`case` 拆开，《[和类型、case 和类型别名](sums.md)》）；见《[值、类型和管线](pipeline.md#values)》 第 1 节。函数只有参数；调用少写最后一个参数时由上一步的输出填入（《[求值](evaluation.md#model)》 第 0、1 节）；函数返回它的签名写的类型的一个值，也可以没有返回值（`print`、`assert`）。核心函数的签名带类型变量（`(list.filter c:a->num l:[a]) [a]`），`def` 的签名由函数体推出，可以是多态的（《[函数定义](functions.md#params)》 第 2 节）。eggy1 的化简流程由几个**定义的函数**（管线）描述。

<a id="topics"></a>
## 3. 主题索引

| 主题 | 在哪里 |
|---|---|
| 程序、顶层项、语句 | [program.md #program](program.md#program) |
| 程序的值、顶层的序列、开头没有上一步的输出 | [evaluation.md #top-level](evaluation.md#top-level) |
| 程序的库、序言、`mba.pipe` | [program.md #library](program.md#library) |
| 执行函数 `lang::run`、`Options`、`max_depth` | [program.md #run-api](program.md#run-api) |
| 命令行写出的程序、`--show-passes`、`--show-builtins` | [program.md #command-line](program.md#command-line) |
| `parse`、`show`、`num_type`、项的数值类型 | [program.md #parse-show](program.md#parse-show) |
| 词法：名字、全名的写法、数、字符串、注释、记号 | [syntax.md #lexical](syntax.md#lexical) |
| 一行一项、跨行、`;` | [syntax.md #lines](syntax.md#lines) |
| 文法 | [syntax.md #grammar](syntax.md#grammar) |
| 类型的写法、类型变量、`unknown type` | [syntax.md #types](syntax.md#types) |
| 优先级、结合 | [syntax.md #precedence](syntax.md#precedence) |
| 调用还是分组、保留字、参数个数的报错 | [syntax.md #call-or-group](syntax.md#call-or-group) |
| 名字的种类（变量、函数）、名字不重复 | [modules.md #names](modules.md#names) |
| 模块、全名、各模块的成员 | [modules.md #modules](modules.md#modules) |
| `import`、`@qualified`、打开、模块名 | [modules.md #import](modules.md#import) |
| 导入的模块里的语句 | [modules.md #module-statements](modules.md#module-statements) |
| 名字解析、歧义（`is ambiguous`） | [modules.md #lookup](modules.md#lookup) |
| 重新定义别的模块的名字（`mba.NAME`） | [modules.md #define-in-module](modules.md#define-in-module) |
| 名字的打印（最短写法） | [modules.md #printing-names](modules.md#printing-names) |
| `extern`、`foreign` 只在登记的源；运算符的符号作名字 | [modules.md #registered-only](modules.md#registered-only) |
| 值和类型 | [pipeline.md #values](pipeline.md#values) |
| 列表 `[X]`、`empty` | [pipeline.md #lists](pipeline.md#lists) |
| `X?`、`none`、`some`、`X??` | [pipeline.md #opt](pipeline.md#opt) |
| 外部类型、载体、`@integers`、`@strings`、`@brackets`、类型参数 | [pipeline.md #foreign](pipeline.md#foreign) |
| 相等、打印 | [pipeline.md #equality-printing](pipeline.md#equality-printing) |
| 管线、赋值的语义（`let`） | [pipeline.md #pipeline](pipeline.md#pipeline) |
| 求值的模型、函数名就是调用、纯的参数 | [evaluation.md #model](evaluation.md#model) |
| 缺的参数、上一步的输出、写出的最后一个参数 | [evaluation.md #missing-args](evaluation.md#missing-args) |
| 步骤之间传值、没有值的步骤、丢掉前一步的值 | [evaluation.md #passing](evaluation.md#passing) |
| 接点、`@junction`、接点的三条原则 | [evaluation.md #junctions](evaluation.md#junctions) |
| 接点处、缺几个参数要一个元组 | [evaluation.md #junction-site](evaluation.md#junction-site) |
| 选接点、最具体、`mba` 的接点 | [evaluation.md #choosing](evaluation.md#choosing) |
| `@convert`、`X?` 给要 `X` 的地方 | [evaluation.md #convert](evaluation.md#convert) |
| 读值的表达式 | [evaluation.md #reading-expressions](evaluation.md#reading-expressions) |
| 等还没定的类型 | [evaluation.md #pending-types](evaluation.md#pending-types) |
| 单独写的函数名：函数值还是调用、`print` 的参数 | [evaluation.md #bare-names](evaluation.md#bare-names) |
| 函数类型参数里的一步、`&&`、`||` 短路 | [evaluation.md #operator-reading](evaluation.md#operator-reading) |
| 元组在步骤之间 | [evaluation.md #tuples](evaluation.md#tuples) |
| 部分应用、`TYPE...` | [evaluation.md #partial](evaluation.md#partial) |
| 全局变量、作用域、动态作用域 | [variables.md #global-scope](variables.md#global-scope) |
| `inf`、真假、上限和 `check_limits` | [variables.md #global-values](variables.md#global-values) |
| 时间、`clock`、`time_limit` | [variables.md #time](variables.md#time) |
| 开关 `use_NAME` | [variables.md #switches](variables.md#switches) |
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
| 重新定义 `def`、先调用后定义、递归、递归层数 | [functions.md #redefinition-recursion](functions.md#redefinition-recursion) |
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
| 算术、比较、逻辑、饱和 | [expressions.md #arithmetic](expressions.md#arithmetic) |
| 数值函数、`main`、`on_main`、`else`、`same`、`any`、`all`、空列表 | [expressions.md #numeric-functions](expressions.md#numeric-functions) |
| 括号里的管线 | [expressions.md #parenthesized](expressions.md#parenthesized) |
| 检查错误 | [errors.md #check-errors](errors.md#check-errors) |
| 运行时失败 | [errors.md #runtime](errors.md#runtime) |
| 警告 | [errors.md #warnings](errors.md#warnings) |
