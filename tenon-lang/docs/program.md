# 程序

一个程序怎样组成、读入和运行：顶层项、程序的库和序言、宿主做什么、运行的设定。顶层的语句怎样连成一条序列、程序的值是什么见《[求值](evaluation.md#top-level)》 第 6 节；`import` 和模块见《[名字和模块](modules.md#import)》 第 3 节；顶层定义全局变量见《[变量与作用域](variables.md#top-level-definitions)》 第 7 节。

<a id="program"></a>
## 1. 程序和顶层项

一个**程序**是一段源文本，由顶层项组成，一行一项（《[词法和语法](syntax.md#lines)》 第 2 节），按顺序执行一次：

- 定义：`(def ...)`（《[函数定义](functions.md)》）；`(type ...)`：类型别名和它的标签（《[和类型、case 和类型别名](sums.md#aliases)》 第 2 节），之后的项读在它后面；`(trait ...)`、`(impl ...)`：trait 和它的方法、实现（《[trait 和实现](traits.md)》），trait 之后的项读在它后面；`(def @junction ...)`、`(def @convert ...)`：一步的值怎样交给下一步，核心不带任何这样的定义（《[函数定义](functions.md#junction-defs)》 第 10 节，《[求值](evaluation.md#junctions)》 第 3 节）；`NAME = VALUE`：**定义**全局变量 `NAME`（《[变量与作用域](variables.md#top-level-definitions)》 第 7 节）。
- `(import "PATH")`：只能写在顶层，解析时处理（不是运行时的函数），读入并打开一个模块，见《[名字和模块](modules.md#import)》 第 3 节；对程序的序列它是没有值的一步，原样传下收到的值，模块自己的语句在那里执行，自成一条序列（《[名字和模块](modules.md#module-statements)》 第 3.1 节）。
- **语句**：任何步骤或管线（`(print "hello world")`、`1 + 2`、`(1, 2) |> (print "a")`）；它的值不管是什么类型，照它的类型的 `show` 写出。

顶层的语句连成一条序列，开头没有上一步的输出（导入的模块的语句不在这条序列里）；每条语句怎样接着前一条给出的值走、程序的**结果**是什么，见《[求值](evaluation.md#top-level)》 第 6 节。

<a id="library"></a>
## 2. 程序的库、序言和宿主

**程序的库**：程序开头的导入（在它之前什么也没读）是这个程序的库。读好的库按文件和文本缓存在进程里，之后的程序以同样的导入开头时从这份拷贝开始，不再读一遍。库里的定义同别的导入的模块的定义一样不做"定义了却没用到"的警告（《[检查与警告](errors.md#library-warnings)》 第 3.1 节）。

**序言**：每个程序先读入装好的库登记成每个程序都打开的模块（装了 std 时有语言的模块 `tenon-lang/src/std/{opt,list,pipe,num,io,time}.tn`），按库和登记的次序，各在自己的模块里，并打开它们（《[名字和模块](modules.md#import)》 第 3 节）。语言的模块声明内置函数，另外定义 `else` 和 `!= > <= >=`（《[表达式](expressions.md#numeric-functions)》 第 3 节、第 1 节）；不定义接点和转换（《[求值](evaluation.md#junctions)》 第 3 节）。

**宿主**是用这门语言的程序：它登记自己的**库**（源文本里的模块、`extern` 声明、外部类型，和实现它们的 Rust 代码），可以让其中一些模块每个程序都打开，别的由程序 `import`；它给出程序的源文本，运行它，读它的值。语言自己的内置函数、外部类型和模块（`std`）也是一个库，宿主要用它时同自己的库一起装上，一般放在第一个；核心不另加。没有库给出某种写法时，用到它才报错：写 `X?`、`[X]`、没有绑定的字面量，或给出要写出的值而没有 `@display` 的 trait，是检查错误（《[宿主怎样登记](host.md#install)》 第 5.1 节）。Rust 一侧见《[宿主怎样登记](host.md)》。

<a id="run-api"></a>
## 3. 运行

运行一个程序：读入、检查，检查通过后从上到下执行一次；检查的错误和运行时的失败都结束这次运行（《[检查与警告](errors.md)》），警告不结束。程序的值照它的类型的 `show` 写出，`print` 照常写出。

运行的设定由运行入口给（Rust 的 `Options`，《[宿主怎样登记](host.md)》 第 6 节）：运行时嵌套调用的最多层数（默认 2000；《[函数定义](functions.md#redefinition-recursion)》 第 6 节），输出口（`print` 写到的地方；默认是启动它的运行的输出口，最外层是 stderr；命令行 `tenon` 的是 stderr）。全局变量的值不由运行入口给：调用方要设一个变量时，在程序的源里写 `NAME = VALUE`（别的模块的写全名），它照《[变量与作用域](variables.md#top-level-definitions)》 第 7 节在原来的定义的位置替换它，类型要相同。编译成 Rust 的程序（《[宿主怎样登记](host.md)》 第 6 节）在编译时就读入、检查完，运行时不再改它的源：生成的 `Settings` 给类型的载体是 `word` 或 `str` 的全局变量一个值（`set_word`、`set_str`），在那个变量的定义处代替右边（右边不求值），和在源里写同样的 `NAME = 字面量` 替换它的结果相同。

调用方给的程序在模块 `program` 里读，从文件读的程序在文件名去掉 `.tn` 的模块里（《[名字和模块](modules.md#import)》 第 3 节）。

一项一项地读入、执行的程序（`tenon repl`）见《[交互式会话](repl.md)》。
