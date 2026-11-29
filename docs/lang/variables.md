# 变量与作用域

## 1. 一条规则

> `NAME = VALUE` 在**当前作用域**里绑定变量 `NAME`；同一作用域里再赋值，就是覆盖这个绑定。读 `NAME` 时先在当前作用域找，没有就沿**调用链**往上找，直到程序的顶层。作用域结束时，它的绑定随之消失。

- 这条规则说的是《[化简库的变量](../lang-lib/variables.md)》的变量（**全局变量**，定义在源文件里，见《[命令行和 --passes](../cli.md)》 第 3 节；Rust 的 pass 也读它们）。给别的名字赋值是**局部变量**（第 5 节）：数、组、函数值都可以存，按词法查找，每次运行一套，不参与这种查找。
- 顶层的 `NAME = VALUE` 是变量的**定义**：程序最外层的作用域里的绑定，同一个名字再定义时替换前一个（《[管线语言](README.md)》 第 1.1 节），程序结束时撤销。
- **作用域**有三种：序列（`a | b | ...`，包括分组 `( ... )`）、`scope`、每条管线的一次运行。其他形式（`if`、`retry`、`union`、`best`……）不是作用域：`(if C x = 1)` 的绑定落在 `if` 所在的序列里，`(if C (x = 1 | p))` 的绑定只在那条分组序列里。`@inline` 函数的函数体接在调用处的序列里，不是作用域（《[函数定义](functions.md)》 第 4 节）。
- "往上"沿调用链走（动态作用域）：`semi_leaves = 2 | polish` 里，`polish` 读到 2，除非它自己在内层再赋值。
- 赋值是没有值的步骤，原样传下收到的值（《[求值](evaluation.md)》 第 2 节），所以可以写在序列的任何位置。
- 赋值右边在执行到这一步时求值，读的是当时的输入。

普通变量是**最内层的绑定起作用**。预算和时限是**链上所有绑定都起作用**：

- **预算**（`rewrites`、`bit_split_budget`）：每用掉一次，链上每一层的绑定都减 1，任何一层到 0 就停。所以退出时外层已经减去了里面用掉的次数，里面赋得再大也超不过外层剩下的。
- **时限**（`time_limit`）：存的是截止时刻（第 3 节）。链上最早的截止时刻起作用，所以里层的绑定不会晚于外层。

## 2. 值

- 全局变量的值是非负整数，或 `inf`。变量要先定义才能读：读一个还没有定义的名字（也包括 Rust 代码读的变量，`default.pipe` 定义它们）是未知的名字（`unknown name keep in an expression`），在管线里给它赋值是 `unknown variable keep`；只有 `src/builtins.pipe` 声明的 pass 开关（`extern @switch`）不用定义，没赋值时是 `inf`，即开着。
- `inf` 是一个数，比所有整数都大（+∞），算术照《[表达式](expressions.md)》 第 1 节。上限类变量（`split_runs`、预算、`time_limit`……）是 `inf` 就是不限。
- 布尔值就是数：开关写 1（开）或 0（关），非 0 都算开，比如 `relate = 0`、`cut = 1`。`inf` 不是 0，所以作开关时算开。
- 有上限的变量（`max_leaves` 最多 6）的上限不在 Rust 里，而是 `default.pipe` 的检查 `(def @inline (check_limits) ...)`：一串 `(assert (NAME <= CAP) "NAME is at most CAP")`。`simplify` 开始时执行它一次（`simplify` 读到的是读它时的定义，之后重新定义 `check_limits` 不影响 `simplify`）。赋值本身不检查；程序给的值超过上限（`inf` 也算超过）时 `simplify` 停下，返回这个错误（`max_leaves is at most 6`），所以 `--passes max_leaves=7` 在化简开始时报。管线里的赋值（`(max_leaves = 7 | rewrite)`）不检查，超限的值交给 Rust，后果自负；需要时在赋值后面自己写 `check_limits` 或 `assert`。不经 `simplify` 直接调用 pass 的程序（`(parse s) | prepass`）也不检查。
- 开关不收字面的 `inf`（解析时报错）；右边是表达式、算出 `inf` 时，开关为开。

## 3. 时限

- `time_limit` 存截止时刻，单位是内置函数 `(clock)` 的毫秒（进程开始以来的毫秒数）：`time_limit = clock + 2000` 是从此刻起 2000 ms，`time_limit = 0` 是已经过去的截止时刻，`time_limit = inf` 是不限。读它得到截止时刻本身，剩下的毫秒数写 `time_limit - clock`。作用域里的绑定不晚于外层的（第 1 节）。
- 过了截止时刻，调用带 `@timed` 的函数时跳过这次调用，原样返回输入（取元组的函数返回它取的元组，《[元组](tuples.md)》 第 4 节），所以任何时候停下来结果都正确；不带 `@timed` 的函数照常执行。只看这个属性，内置函数（`extern`）和 `def`（`@inline` 的也一样）都是：`(def @timed (f g:group) ...)` 整个跳过，不带它的 `def` 运行函数体，函数体的各步按各自的属性跳过。带 `@timed` 的是计算组的内置函数：单项 pass、alternative、polish pass、`prepass`、`polish`、`egglog`、`take_minimal`、`reprint`，以及高阶函数 `best`、`first`、`if`、`retry`、`scope`、`regions`、`again`、`tag`、`origin`；`default.pipe` 里是 `cand`。不带的有序列、`union`、`used`、`save`、`label`、`filter`、`id`、`empty`、`within`、`pre_done`、`assert`、`print`、`parse`、`show`、`settle`、`index`（和序言的 `main`）、数值函数和运算符；`default.pipe` 的 `pipeline`、`simplify`、`smallest_first` 也不带（它们的各步各自跳过），所以 `time_limit = 0` 之后 `simplify` 照常给出输入并记下截断，`smallest_first` 照常把记下的最小的项放到前面。赋值和 `on`、`off` 不是函数调用，照常执行。所以组变量照常可用，时限所在的作用域结束后，外面的步骤接着运行。跳过算作截断（开关 `cut` 开着时），并计入 `time_limit/skipped`。
- 时限只在步骤之间检查，打断不了正在运行的单个步骤（一轮 egglog、一次大的 `poly_mba` 展开）。一轮 egglog 开始前，按上一轮用的时间估计：估计会超过截止时刻就跳过。
- 开关 `cut` 开着时，因时限跳过的步骤会把整次运行记为截断：`eggy1` 打印提示，bench 把没解出的用例记作 `cut`。默认 `pipeline` 开头写 `cut = 1`。不想算的地方写 `cut = 0`。
- 截断时得到的结果不进缓存。

```
a | time_limit = clock + 1000 | b | time_limit = inf | c     # 只限 b
a | (time_limit = clock + 1000 | b) | c                     # 同上
a | time_limit = clock + 1000 | b | c                       # b、c 共用 1000 ms
a | (if ((size main) > 100) time_limit = clock + 200) | b | c   # 输入大时 b、c 共用 200 ms
```

## 4. 宏：`on`、`off`

宏在解析时展开，不建新作用域：

- `(off A B ...)` 展开成 `A = 0 | B = 0 | ...`，`(on A B ...)` 同理（`A = 1`）；`A`、`B` 必须是写出来的开关名（不能是参数）。它们不是函数：如果是函数，绑定会在返回时撤销。

每个宏调用解析成一个宏展开节点，记着原样（宏名和参数）和展开后的赋值：运行只跑展开，`--show-passes`、报错、检查和警告看原样。命令行的 `off=a,b`、`off+=`、`off-=` 也展开成这种节点（`(on ...)`、`(off ...)`）。

## 5. 局部变量

给一个不是全局变量（《[化简库的变量](../lang-lib/variables.md)》）的名字赋值，就在本次运行里新建一个**局部变量**；存什么由右边定（第 6 节）：一个数（**数变量**，`n = ((size main) * 2)`，之后 `(fix n p)`、`(if (n > 3) ...)` 读它）、一个组（**组变量**，下面）、一个文本（**文本变量**，`s = "x + 1"`、`s = (main | show)`，之后写在要文本的地方：`(parse s)`、`s | parse`、`(tag s p)`、`print`）、一个函数值（**函数变量**，要写类型，`f:term->num = size`，《[函数定义](functions.md)》 第 8 节）、一个元组（《[元组](tuples.md)》 第 3 节）。局部变量都按词法查找，规则同下面的组变量；一个名字只存一种（`n is a number variable, so it cannot be bound to a group`、`f is a function variable, so it cannot hold a number`、`s is a text variable, so it cannot be bound to a group`）；不能和全局变量、函数、宏、`def` 名或参数同名，所以遮不住全局变量。数变量和文本变量的右边在执行到这一步时、对当时的输入求一次值（`main | n = size | rewrite | (if (n > (size main)) ...)` 比的是 `rewrite` 前后的大小）。

**组变量**存一个组。`R = p` 在当前输入上运行步骤 `p`，把它给出的组绑定到 `R`，输入原样传下去（同其他赋值）；`R = U`（`U` 是组变量）把 `U` 的组绑定到 `R`；`R = empty` 绑定空组；`(save R)` 是 `R = id` 的简写；单独写 `R` 是它的值（管线从它开始，`... | R` 丢掉前一步的值、给出 `R` 的组，《[求值](evaluation.md)》 第 2 节），`(main R)`、`(index I R)` 取它的一个元素（`(size (main R))`、`(same (main R) main)`），`(label R)` 读它的第一个元素。

```
t = (lowbits | unshift) | rewrite | (filter (size < (size (main t))))   # rewrite 的结果比 t 小才留下
(save t) | rewrite | t = (union t id)                            # t 是 rewrite 前后的元素
(save t) | u = t | (u | rewrite)                                 # u 和 t 是同一组
```

- `p` 的步骤是本次运行的步骤：读写本次运行的组变量，过了截止时刻 `p` 的计算步骤照常跳过（绑定本身是赋值，照常执行，所以 `R` 得到当时的输入）。`p` 总是一个作用域，只是一步时也是：`t = (off relate)` 的 `off` 到 `p` 结束为止，不影响后面的步骤（所以这样写什么也不做，给警告）。
- 组变量**按词法**查找：每次运行（`pipeline`、`prepass`、`polish`、`def` 的调用……）有自己的一套，不受序列、`scope` 的作用域限制；被调用的 `def` 看不到调用处的组变量，管线参数读写写下它的那次运行的，`@inline` 调用共用调用处的（《[函数定义](functions.md)》 第 3、4 节；`@inline` 函数体里绑定的组变量，调用之后的文字也能读）。存数的变量沿调用链动态查找（第 1 节），组变量不参与这种查找。
- 同一个名字不能既是存数的变量又是组变量（`(save keep)`、`keep = rewrite` 报错）；写成 `R = p` 时，`R` 也不能是函数、`def` 名或参数（`rewrite = id` 报错）。
- 读一个没绑定的组变量得空组（`(main R)` 得 none，`(same (main R) main)` 得 0，`(size (main R))` 报错，《[表达式](expressions.md)》 第 3 节）；静态检查要求读之前有可能先执行的绑定（《[检查与警告](errors.md)》）。

## 6. 赋值的右边

赋值右边只读一次，读完按它给出的东西定是哪一种：

- 给出数（表达式，包括括号里以数结束的管线 `(rewrite | main | size)`、`((lowbits | main | size) + 1)`）：左边是全局变量（《[化简库的变量](../lang-lib/variables.md)》）时给它赋值，否则绑定一个数变量（第 5 节）。右边的意思只由右边定：`n = (size main)`、`t = (big 3)`、`t = (rewrite | main | size)` 都在当前输入上求出一个数，不是函数值；要存函数值写类型，`f:term->num = size`。表达式读到 `|`、`)` 或项尾为止：`split_runs = (vars main) * 2 | (split_bits (rebuild rewrite))`。
- 给出组：绑定组变量（第 5 节）。右边是**一个步骤**，读到 `|` 或 `)` 为止：`t = rewrite | relate` 是 `(t = rewrite) | relate`；含 `|` 的管线要加括号，`t = (lowbits | unshift)`、`t = (relate = 0 | rewrite)`。右边单独一个不是变量、函数或定义的名字（后面是 `|`、`)` 或项尾）是组变量：`t = u` 把 `u` 的组绑定到 `t`。
- 右边开头的名字两种都说得通时由左边定：`relate` 既是 pass 又是开关变量，`t = relate` 是 pass，`keep = relate` 是开关变量；没注解的参数 `r` 在 `keep = r` 里是数值参数，在 `t = r` 里是给出组的函数（《[函数定义](functions.md)》 第 2 节）。
- 类型对不上是错误，报错写出两边：`keep = (lowbits | unshift)` 报 `keep is a variable that holds a number, so it cannot be bound to a group: (lowbits | unshift) gives a group`；前面绑定过的组变量赋数报 `t is a group variable, so it cannot hold a number: 1 gives a number`；右边像表达式却读不下去时报右边的错（`t = u + 1`，`u` 不是任何名字：`unknown name u in an expression`）。管线里全局变量写错了名字（`kep = 3`）会成为一个新的数变量，由警告提示（`number variable kep is bound and never read`、`number variable kep is a new local variable; did you mean keep?`）；顶层写错的是一个新定义的变量（`kep is defined and never read; did you mean keep?`）。
