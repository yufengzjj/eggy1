# 变量与作用域

## 1. 一条规则

> `NAME = VALUE` 在**当前作用域**里绑定变量 `NAME`；同一作用域里再赋值，就是覆盖这个绑定。读 `NAME` 时先在当前作用域找，没有就沿**调用链**往上找，直到程序的顶层。作用域结束时，它的绑定随之消失。

- 这条规则说的是《[化简库的变量](../lang-lib/variables.md)》的变量（**全局变量**，定义在源文件里，见《[命令行和 --passes](../cli.md)》 第 3 节；Rust 的 pass 也读它们）。给别的名字赋值是**局部变量**（第 5 节）：数、列表、函数值都可以存，按词法查找，每次运行一套，不参与这种查找。
- 顶层的 `NAME = VALUE` 是变量的**定义**：程序最外层的作用域里的绑定，同一个名字再定义时替换前一个（《[管线语言](README.md)》 第 1.1 节），程序结束时撤销。
- **作用域**有三种：序列（`a | b | ...`，包括分组 `( ... )`）、`scope`、每条管线的一次运行。其他形式（`if`、`retry`、`union`、`best`……）不是作用域：`(if C (split_runs = 1) id)` 的绑定落在 `if` 所在的序列里，`(if C (split_runs = 1 | p) id)` 的绑定只在那条分组序列里。`@inline` 函数的函数体接在调用处的序列里，不是作用域（《[函数定义](functions.md)》 第 4 节）。
- "往上"沿调用链走（动态作用域）：`semi_leaves = 2 | polish` 里，`polish` 读到 2，除非它自己在内层再赋值。
- 赋值是没有值的步骤，原样传下收到的值（《[求值](evaluation.md)》 第 2 节），所以可以写在序列的任何位置。
- 赋值右边在执行到这一步时求值，读的是当时的输入。

普通变量是**最内层的绑定起作用**。预算和时限是**链上所有绑定都起作用**：

- **预算**（`rewrites`、`bit_split_budget`）：每用掉一次，链上每一层的绑定都减 1，任何一层到 0 就停。所以退出时外层已经减去了里面用掉的次数，里面赋得再大也超不过外层剩下的。
- **时限**（`time_limit`）：存的是截止时刻（第 3 节）。链上最早的截止时刻起作用，所以里层的绑定不会晚于外层。

## 2. 值

- 全局变量的值是非负整数，或 `inf`。变量要先定义才能读：读一个还没有定义的名字（也包括 Rust 代码读的变量，`mba.pipe` 定义它们）是未知的名字（`unknown name keep in an expression`），在管线里给它赋值是 `unknown variable keep`。没有不定义就能读的变量：pass 的开关也是 `mba.pipe` 定义的普通变量（第 4 节），`time_limit` 由语言的序言 `src/lang/prelude.pipe` 定义，每个程序都有。
- `inf` 是一个数，比所有整数都大（+∞），算术照《[表达式](expressions.md)》 第 1 节。上限类变量（`split_runs`、预算、`time_limit`……）是 `inf` 就是不限。
- 布尔值就是数：开关写 1（开）或 0（关），非 0 都算开，比如 `use_relate = 0`、`prove_minimal = 1`。`inf` 不是 0，所以作开关时算开。
- 有上限的变量（`max_leaves` 最多 6）的上限不在 Rust 里，而是 `mba.pipe` 的检查 `(def @inline (check_limits) ...)`：一串 `(assert (NAME <= CAP) "NAME is at most CAP")`。`simplify` 开始时执行它一次（`simplify` 读到的是读它时的定义，之后重新定义 `check_limits` 不影响 `simplify`）。赋值本身不检查；程序给的值超过上限（`inf` 也算超过）时 `simplify` 停下，返回这个错误（`max_leaves is at most 6`），所以 `--passes max_leaves=7` 在化简开始时报。管线里的赋值（`(max_leaves = 7 | rewrite)`）不检查，超限的值交给 Rust，后果自负；需要时在赋值后面自己写 `check_limits` 或 `assert`。不经 `simplify` 直接调用 pass 的程序（`(parse s) | prepass`）也不检查。

## 3. 时限

- `time_limit`（模块 `time` 的变量，`src/lang/core/time.pipe` 定义为 `inf`）存截止时刻，单位是内置函数 `(clock)` 的毫秒（进程开始以来的毫秒数）：`time_limit = clock + 2000` 是从此刻起 2000 ms，`time_limit = 0` 是已经过去的截止时刻，`time_limit = inf` 是不限。读它得到截止时刻本身，剩下的毫秒数写 `time_limit - clock`。作用域里的绑定不晚于外层的（第 1 节）。
- 过了截止时刻，调用带 `@timed` 的函数时跳过这次调用，原样返回输入（取元组的函数返回它取的元组，《[元组](tuples.md)》 第 4 节），所以任何时候停下来结果都正确；不带 `@timed` 的函数照常执行。只看这个属性，内置函数（`extern`）和 `def`（`@inline` 的也一样）都是：`(def @timed (f g:[term]) ...)` 整个跳过，不带它的 `def` 运行函数体，函数体的各步按各自的属性跳过。带 `@timed` 的是计算列表的内置函数：单项 pass、alternative、polish pass、`prepass`、`polish`、`egglog`、`take_minimal`、`reprint`，以及高阶函数 `best`、`first`、`if`、`retry`、`scope`、`regions`、`again`、`tag`、`origin`；`mba.pipe` 里是 `cand`。不带的有序列、`union`、`used`、`label`、`filter`、`id`、`empty`、`within`、`pre_done`、`assert`、`print`、`parse`、`show`、`settle`、`index`（和序言的 `main`）、数值函数和运算符；`mba.pipe` 的 `pipeline`、`simplify`、`smallest_first` 也不带（它们的各步各自跳过），所以 `time_limit = 0` 之后 `simplify` 照常给出输入并记下截断，`smallest_first` 照常把记下的最小的项放到前面。赋值不是函数调用，照常执行。所以列表变量照常可用，时限所在的作用域结束后，外面的步骤接着运行。每次跳过都计数，并计入 `time_limit/skipped`。
- 时限只在步骤之间检查，打断不了正在运行的单个步骤（一轮 egglog、一次大的 `poly_mba` 展开）。一轮 egglog 开始前，按上一轮用的时间估计：估计会超过截止时刻就跳过。
- 一次运行里因时限跳过了几步是运行的结果（`lang::run`、`lang::execute` 返回的 `skipped`），不是语言里能读的值；算不算截断由调用方定：`eggy1` 有跳过时打印提示，bench 把有跳过、没解出的用例记作 `cut`。
- 截断时得到的结果不进缓存。

```
a | time_limit = clock + 1000 | b | time_limit = inf | c     # 只限 b
a | (time_limit = clock + 1000 | b) | c                     # 同上
a | time_limit = clock + 1000 | b | c                       # b、c 共用 1000 ms
a | (if ((size main) > 100) (time_limit = clock + 200) id) | b | c   # 输入大时 b、c 共用 200 ms
```

## 4. 开关

开关是普通的全局变量，和别的变量一样定义、赋值、读：pass `NAME` 的开关是 `mba.pipe` 定义的 `use_NAME = 1`（《[化简库的变量](../lang-lib/variables.md)》 第 2 节），和函数名分开，一个名字不会既是函数又是变量。关掉一个 pass 就是给它的开关赋 0，绑定照第 1 节到所在作用域结束：

```
(use_wide_blocks = 0 | rebuild_main)                       # 只在这条分组序列里关掉 wide_blocks
use_poly_mba = use_poly_mba && (mul main) > 0                 # 按输入关掉，已经关掉的仍然关着
```

命令行的 `off=a,b`、`off+=`、`off-=` 只是写出这些赋值的简写（《[命令行和 --passes](../cli.md)》 第 3 节）。

## 5. 局部变量

给一个不是全局变量（《[化简库的变量](../lang-lib/variables.md)》）的名字赋值，就在本次运行里新建一个**局部变量**；存什么由右边定（第 6 节）：一个数（**数变量**，`n = ((size main) * 2)`，之后 `(repeat n p)`、`(if (n > 3) ...)` 读它）、一个列表（**列表变量**，下面）、一个文本（**文本变量**，`s = "x + 1"`、`s = (main | show)`，之后写在要文本的地方：`(parse s)`、`s | parse`、`(tag s p)`、`print`）、一个函数值（**函数变量**，要写类型，`f:term->num = size`，《[函数定义](functions.md)》 第 8 节）、一个元组（《[元组](tuples.md)》 第 3 节）。局部变量都按词法查找，规则同下面的列表变量；一个名字只存一种（`n is a number variable, so it cannot be bound to a list`、`f is a function variable, so it cannot hold a number`、`s is a text variable, so it cannot be bound to a list`）；不能和全局变量、函数、`def` 名或参数同名，所以遮不住全局变量。数变量和文本变量的右边在执行到这一步时、对当时的输入求一次值（`main | n = size | rewrite | (if (n > (size main)) ...)` 比的是 `rewrite` 前后的大小）。

**列表变量**存一个列表。`R = p` 在当前输入上运行步骤 `p`，把它给出的列表绑定到 `R`，输入原样传下去（同其他赋值）；`R = U`（`U` 是列表变量）把 `U` 的列表绑定到 `R`；`R = empty` 绑定空列表；`R = id` 绑定当前输入；单独写 `R` 是它的值（管线从它开始，`... | R` 丢掉前一步的值、给出 `R` 的列表，《[求值](evaluation.md)》 第 2 节），`(main R)`、`(list.index I R)` 取它的一个元素（`(size (main R))`、`(same (main R) main)`），`(label R)` 读它的第一个元素。

```
t = (lowbits | unshift) | rewrite | (filter (size < (size (main t))))   # rewrite 的结果比 t 小才留下
(t = id) | rewrite | t = (union t id)                            # t 是 rewrite 前后的元素
(t = id) | u = t | (u | rewrite)                                 # u 和 t 是同一个列表
```

- `p` 的步骤是本次运行的步骤：读写本次运行的列表变量，过了截止时刻 `p` 的计算步骤照常跳过（绑定本身是赋值，照常执行，所以 `R` 得到当时的输入）。`p` 总是一个作用域，只是一步时也是：`t = (use_relate = 0)` 的赋值到 `p` 结束为止，不影响后面的步骤（所以这样写什么也不做，给警告）。
- 列表变量**按词法**查找：每次运行（`pipeline`、`prepass`、`polish`、`def` 的调用……）有自己的一套，不受序列、`scope` 的作用域限制；被调用的 `def` 看不到调用处的列表变量，管线参数读写写下它的那次运行的，`@inline` 调用共用调用处的（《[函数定义](functions.md)》 第 3、4 节；`@inline` 函数体里绑定的列表变量，调用之后的文字也能读）。存数的变量沿调用链动态查找（第 1 节），列表变量不参与这种查找。
- 同一个名字不能既是存数的变量又是列表变量（`keep = id`、`keep = rewrite` 报错）；写成 `R = p` 时，`R` 也不能是函数、`def` 名或参数（`rewrite = id` 报错）。
- 局部变量（列表变量和其他）读之前**一定**要绑定过，这在运行前按结构检查（同 Java 的明确赋值）：序列里一步的绑定在它之后的各步算数，包括这一步是一条分组序列、赋值的右边或 `@inline` 函数（不带 `@timed`）的函数体时；写在某个调用的参数里的绑定（管线参数、函数参数、`if` 的分支和条件、`best`、`union`、`first` 的各个参数、带 `@timed` 的调用）只在那个参数自己后面的各步里算数，因为调用者可能不运行它、运行几次或者过了时限跳过它。读的时候不是一定绑定过就报 `R where it may be unbound: bind it (R = ...) before the read, not in an argument of a call`（《[检查与警告](errors.md)》）。只在某个分支里才有的列表要先给它一个值：`n = empty | ... (if c (... | n = id) ...) ... | n`。

## 6. 赋值的右边

赋值右边只读一次，读完按它给出的东西定是哪一种：

- 给出数（表达式，包括括号里以数结束的管线 `(rewrite | main | size)`、`((lowbits | main | size) + 1)`）：左边是全局变量（《[化简库的变量](../lang-lib/variables.md)》）时给它赋值，否则绑定一个数变量（第 5 节）。右边的意思只由右边定：`n = (size main)`、`t = (big 3)`、`t = (rewrite | main | size)` 都在当前输入上求出一个数，不是函数值；要存函数值写类型，`f:term->num = size`。表达式读到 `|`、`)` 或项尾为止：`split_runs = (vars main) * 2 | (split_bits (rebuild rewrite))`。
- 给出列表：绑定列表变量（第 5 节）。右边是**一个步骤**，读到 `|` 或 `)` 为止：`t = rewrite | relate` 是 `(t = rewrite) | relate`；含 `|` 的管线要加括号，`t = (lowbits | unshift)`、`t = (use_relate = 0 | rewrite)`。右边单独一个不是变量、函数或定义的名字（后面是 `|`、`)` 或项尾）是列表变量：`t = u` 把 `u` 的列表绑定到 `t`。
- 右边开头的名字两种都说得通时由左边定：没注解的参数 `r` 在 `keep = r` 里是数值参数，在 `t = r` 里是给出列表的函数（《[函数定义](functions.md)》 第 2 节）。
- 类型对不上是错误，报错写出两边：`keep = (lowbits | unshift)` 报 `keep is a variable that holds a number, so it cannot be bound to a list: (lowbits | unshift) gives a list`；前面绑定过的列表变量赋数报 `t is a list variable, so it cannot hold a number: 1 gives a number`；右边像表达式却读不下去时报右边的错（`t = u + 1`，`u` 不是任何名字：`unknown name u in an expression`）。管线里全局变量写错了名字（`kep = 3`）会成为一个新的数变量，由警告提示（`number variable kep is bound and never read`、`number variable kep is a new local variable; did you mean keep?`）；顶层写错的是一个新定义的变量（`kep is defined and never read; did you mean keep?`）。
