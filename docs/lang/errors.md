# 检查与警告

读完程序后检查，出错时拒绝整个程序（命令行把它报成 `--passes` 的错误）：

- 顶层：读了顶层不一定绑定过的局部变量（`the program reads variable t where it may be unbound: ...`）；`import` 写在顶层以外、找不到文件、成环；同一个变量再定义时存的是另一种值（全局变量和顶层的函数变量互换：`NAME is defined before as A; a later definition replaces it only with the same kind of value, not B`；全局变量换了类型：`s = 3: s holds text, so it cannot be bound to num: 3 gives num`，《[管线语言](README.md)》 第 1.1 节）；全局变量的定义定不下类型（`e = ((parse "x") | empty): ... gives [a]: a variable holds a value of one type, which its definition decides`）；一行写了几项（`;` 报 `unexpected character ';' in pipeline`，《[词法和语法](syntax.md)》 第 2 节）。
- 顶层的定义次序（《[管线语言](README.md)》 第 1.1 节）：一步读它自己定义的名字（`iter_limit = iter_limit * 2 reads iter_limit, the name it defines`），或读一个定义在它之后执行的变量（替换的定义在被替换的位置执行，`iter_limit = max_leaves * 2 reads max_leaves before it is defined`），直接读或在它调用的函数体里读，都在检查时报错。没有定义过的变量是未知的名字，Rust 代码读的变量也一样（`unknown name keep in an expression`）。

- 名字：未知的变量、函数、规则集，按一般的未知名字报（`unknown pass nope`、`unknown name x in an expression`；`print` 的参数也一样），和某个已知名字只差一两个字母时加上 `; did you mean any?`。名字里的 `-`、`/` 读作减号、除号，所以 `tfunc-whole` 报 `unexpected - after the pipeline`，`polish/factor` 报 `unexpected / after the pipeline`。
- 类型，照签名（《[化简库的内置函数](../lang-lib/builtins.md)》 第 2 节；`def` 的签名见《[函数定义](functions.md)》 第 5 节）检查，报错时附上签名：管线开头写了数值函数（`mixed gives a number, not a list: (mixed t:term) num`），表达式里写了列表函数（`egglog gives a list, not a number`）；参数多写了（`lowbits takes 1 argument; | gives the last: (lowbits t:term) term`）；参数的类型接不上（`f takes r:[term]; 3 gives num`、`size takes t:term; here it gets a number: (size t:term) num`；少写的参数不是错误，这一步给出函数值，《[求值](evaluation.md)》 第 8 节；参数本身的错误只报那个错误，内置函数和 `def` 的调用一样）；下一步接不上函数值（`f1 got 2 of its 3 arguments, so it gives ([term]->[term])->[term]; f2 takes g:[term]`）；由上一步的输出填最后一个参数的调用按接点的规则（《[求值](evaluation.md)》 第 3 节）接不上那个值（`rewrite takes g:[term]; here it gets a number: ...`，数、文本、元组之后也一样）；要数的地方给了列表（`size takes t:term and gives num; here it gets a list: write the element, as in (size main) or (size (list.index i r))`）；`X?` 给了不在接点上、要 `X` 的地方（运算符的操作数、条件、别的参数，《[求值](evaluation.md)》 第 3 节规则 5）：`(size main) gives num?, where a num is needed: write (else D (size main))`，全局变量的右边报 `keep holds num, so it cannot be bound to num?: (size main) gives num?; write (else D (size main))`；单独写的函数名填入后还少参数、给出的函数值接不上所在的位置（`add got 1 of its 2 arguments, so it gives num->num; two takes k:num`，《[求值](evaluation.md)》 第 4 节）；程序开头没有上一步的输出、函数值写在要别的类型的地方（`size gives term->num here, where + needs a num (the program starts with no previous output)`，《[求值](evaluation.md)》 第 6 节）；没有结果的函数写在要值的地方（`print gives no value, where id takes x:a`）；`print` 的函数值传给 `any` 以外的位置；一个值交给两个要不同类型的接点（`parameter g goes where ... write g:TYPE`）；要元素相等的函数（声明带 `@eq`，也包括 `==`、`!=`）用在含函数值的列表上；`==`、`!=` 两边的类型不同（`x == 3 compares term and num`）；以数结束的管线写在要列表的地方，或括号里的管线写在要数的地方却不以数结束。
- 赋值（《[变量与作用域](variables.md)》 第 6 节）：给函数、参数赋值；全局变量的右边不是它的类型（`keep = rewrite` 报 `keep holds num, so it cannot be bound to [term]: rewrite gives [term]`，`rewrites = 8` 报 `rewrites holds counter, so it cannot be bound to num: 8 gives num`，`keep = ns` 报 `ns holds [num], not a number`）；局部变量再绑定时右边的类型和前面的不同（`n holds num?, so it cannot be bound to [term]: rewrite gives [term]`）（前一个绑定的类型在那里还不知道时也是这条，《[变量与作用域](variables.md)》 第 5 节），或者值变量和函数变量互换（`f is a function variable, so it cannot hold the value 3 gives`）；函数变量的值给它所在的运行的局部变量赋值（`g:[term]->[term] = (c = (union c id) | id)`，《[函数定义](functions.md)》 第 8 节）；值变量存的是函数值（`(h, k) = (f, 2)` 报 `position 0 of (f, 2) gives term->num, a function value: a variable holds one where its type is written, as in (h:term->num, k) = (f, 2)`）。条件里写了 `=`（`(if (size = 3) ...)`）报 `an assignment is a step; compare with ==`。
- 定义（《[函数定义](functions.md)》）：`def` 名和变量、函数同名，重新定义 `def` 时签名不同，带不带 `@inline` 的定义互相替换（《[函数定义](functions.md)》 第 6 节）；未知的属性、类型；`def` 的参数和已有的名字同名或重复、用法矛盾（一个参数既作值又作函数、或作两种类型）。
- `extern` 写在语言和宿主登记的源以外。
- 名字：有歧义（几个看得见的模块都有它）、全名的模块没读入或没有这个名字、给别的模块新建名字、局部名字带 `.`、文件名不能作模块名、两个文件给出同一个模块名（《[词法和语法](syntax.md)》 第 3.2 节）。
- 递归不检查：运行时嵌套多于 2000 层调用时报 `recursion deeper than 2000 calls in f`（《[函数定义](functions.md)》 第 6 节）。
- 局部变量的读（值变量和函数变量，写在哪里都一样）前面必须有**一定**先执行的、绑定它的赋值（明确赋值，规则只按结构定，《[变量与作用域](variables.md)》 第 5 节）：序列里一步的绑定在它后面的各步算数（这一步是分组序列、赋值的右边、不带 `@timed` 的 `@inline` 函数体时也是）；写在某个调用的参数里的绑定（内置函数和 `def` 一样：函数参数、`if` 的条件和分支、`best`、`union`、`first`、`retry` 的各个参数、带 `@timed` 的 `@inline` 调用的函数体）只在那个参数自己后面的各步算数，所以 `(if c (t = id) id) | t`、`(best 1 (d = id) (d | p))`、循环体里读上一轮的绑定都报 `reads variable t where it may be unbound: bind it (t = ...) before the read, not in an argument of a call`。`R = p` 先算右边，所以 `t = (filter (same (main t)))`、`t = t` 报错；`t = u` 是读 `u`。没绑定过、也不是任何名字的单独一个名字写在步骤位置报 `unknown pass`。每个 `def` 的函数体单独检查（它有自己的局部变量，参数算已绑定）；`@inline` 函数按写出的样子在调用处检查。函数参数读写调用处的局部变量，在调用处检查。检查通过的程序运行时读到的局部变量都已绑定。

检查通过的程序求值不出错（《[求值](evaluation.md)》 第 0 节）。运行时结束一次运行的只有语言之外的失败：`assert` 不成立（错误是它的 `msg`）；递归超过 2000 层（`recursion deeper than 2000 calls in f`）；库函数自己失败（`(parse "x +")` 读不了的文本）。

以下只给警告：`eggy1` 和 `bench` 的父进程打印到 stderr，`bench --one` 子进程不打印。

- 程序库（《[管线语言](README.md)》 第 1 节）之后定义了却没用到的 `def`（`(def (f p n) ...) is never used: it runs only where a later item calls it`）。
- 程序库之后定义的、Rust 代码和任何管线、语句都不读的全局变量（`NAME is defined and never read`，和某个已有的变量只差一两个字母时加上 `; did you mean keep?`）：`--passes kep=3` 这样写错的名字由它发现。

以下几条对每条管线和每个 `def` 的函数体单独检查：

- 新的局部变量名和某个全局变量只差一两个字母（3、4 个字母的名字差 1 个，更长的差 1 或 2 个；编辑距离）：`prepass_steps: variable kep is a new local variable; did you mean keep?`，和"绑定了却从不读"的警告一起给出，用来发现写错的全局变量名。
- 函数体里没用到的参数（`parameter q is never used in the body`），每个函数都一样，没有函数体的 `def` 也是。
- 绑定了却从不读的局部变量（`variable t is bound and never read`，也包括作所在序列最后一步的赋值）；同一层又绑定了一次、中间没读的死存储（写在 `if`（`cand`）、`first` 的后几支、`retry` 的 `b` 或循环体里的绑定不和外面的比较，所以 `t = id | (if c (t = id) id)` 这种先存默认值再覆盖的写法不算）。
- 同一条序列里同一个变量连赋两次，中间只有赋值，也没有读它。
- 不读上一步输出的一步（`a | t`、`a | empty`、`a | (lowbits lowbits_lims t)`、`a | (size (main t))`、`a | (t | ...)`）丢掉了前一步给出、没人读过的值：`t does not read the previous step's output, which is dropped`（《[求值](evaluation.md)》 第 2 节，那里有不警告的情况）；`@inline` 调用生成的绑定（`g#N`）也不警告。

默认管线没有警告，`mba.pipe` 的 `def` 除了给程序调用的 `simplify` 都用到了，Rust 代码读的变量都有定义、`mba.pipe` 定义的变量都有人读，执行完 `mba.pipe` 后为数 `inf` 的变量正好是 `time_limit`，没有命令行时还有 `restarts`、`iter_limit`（都有测试检查）。程序顶层的项除了丢掉值的那条（顶层的语句连成一条序列，同别处的序列）不做这几条警告检查。
