# 变量与作用域

## 1. 一条规则

> `NAME = VALUE` 在**当前作用域**里绑定变量 `NAME`；同一作用域里再赋值，就是覆盖这个绑定。读 `NAME` 时先在当前作用域找，没有就沿**调用链**往上找，直到程序的顶层。作用域结束时，它的绑定随之消失。

- 这条规则说的是**全局变量**：源文件顶层的 `NAME = VALUE` 定义的变量（第 6 节，《[命令行和 --passes](../cli.md)》 第 3 节），如《[化简库的变量](../lang-lib/variables.md)》；Rust 的 pass 也读其中一些。全局变量存任何类型的值（函数值除外），类型是定义它的右边的类型。给别的名字赋值是**局部变量**（第 5 节）：任何类型的值和函数值都可以存，按词法查找，每次运行一套，不参与这种查找。
- 顶层的 `NAME = VALUE` 是变量的**定义**：程序最外层的作用域里的绑定，同一个名字再定义时替换前一个（《[管线语言](README.md)》 第 1.1 节），程序结束时撤销。
- **作用域**有三种：序列（`a | b | ...`，包括分组 `( ... )`）、`scope`、每条管线的一次运行。其他形式（`if`、`retry`、`union`、`best`……）不是作用域：`(if C (split_runs = 1) id)` 的绑定落在 `if` 所在的序列里，`(if C (split_runs = 1 | p) id)` 的绑定只在那条分组序列里。`@inline` 函数的函数体接在调用处的序列里，不是作用域（《[函数定义](functions.md)》 第 4 节）。
- "往上"沿调用链走（动态作用域）：`semi_leaves = 2 | polish` 里，`polish` 读到 2，除非它自己在内层再赋值。
- 赋值是没有值的步骤，原样传下收到的值（《[求值](evaluation.md)》 第 2 节），所以可以写在序列的任何位置。
- 赋值右边在执行到这一步时求值，里面没写最后一个参数的调用由当时上一步的输出填入。

变量是**最内层的绑定起作用**，只有时限是**链上所有绑定都起作用**：`time_limit` 存的是截止时刻（第 3 节），链上最早的截止时刻起作用，所以里层的绑定不会晚于外层。化简库的预算不是这样的变量，而是它的外部类型 `counter` 的值：里层绑定一个由外层的值做出的计数器（`rewrites = (counter 8 rewrites)`），用掉的也从外层扣（《[化简库的变量](../lang-lib/variables.md)》 第 3 节）。

## 2. 值

- 全局变量的值是定义它的右边那一类型的值：数（非负整数，或 `inf`）、文本、列表、元素、元组、库的外部类型（`counter`）。变量要先定义才能读：读一个还没有定义的名字是未知的名字（`unknown name keep in an expression`），在管线里给它赋值是 `unknown variable keep`。没有不定义就能读的变量：pass 的开关也是 `mba.pipe` 定义的普通变量（第 4 节），`time_limit` 由语言的模块 `time`（`src/lang/core/time.pipe`）定义，每个程序都有。
- `inf`（模块 `num` 的函数 `(extern @pure (inf) num)`）给出一个数，比所有整数都大（+∞），算术照《[表达式](expressions.md)》 第 1 节。上限类变量（`split_runs`、`time_limit`……）是 `inf` 就是不限。
- 布尔值就是数：开关写 1（开）或 0（关），非 0 都算开，比如 `use_relate = 0`、`prove_minimal = 1`。`inf` 不是 0，所以作开关时算开。
- 有上限的变量（`max_leaves` 最多 6）的上限不在 Rust 里，而是 `mba.pipe` 的检查 `(def @inline (check_limits) ...)`：一串 `(assert (NAME <= CAP) "NAME is at most CAP")`。`simplify` 开始时执行它一次（`simplify` 读到的是读它时的定义，之后重新定义 `check_limits` 不影响 `simplify`）。赋值本身不检查；程序给的值超过上限（`inf` 也算超过）时 `simplify` 停下，返回这个错误（`max_leaves is at most 6`），所以 `--passes max_leaves=7` 在化简开始时报。管线里的赋值（`(max_leaves = 7 | rewrite)`）不检查，超限的值交给 Rust，后果自负；需要时在赋值后面自己写 `check_limits` 或 `assert`。不经 `simplify` 直接调用 pass 的程序（`(parse num_type s) | (prepass prepass_steps)`）也不检查。

## 3. 时限

- `time_limit`（模块 `time` 的变量，`src/lang/core/time.pipe` 写成 `@deadline time_limit = inf`）存截止时刻。语言按属性 `@deadline` 认它（只能写在登记的源里，一个程序只有一个；别处写报 `@deadline is written only in the sources the language and the host register`），不按名字：它定义的类型要由字承载（`num` 的载体是 `word`，否则报 `time_limit is the deadline, a time held in a word; found ...`），最大的字（`inf`）是不限。它单位是内置函数 `(clock)` 的毫秒（进程开始以来的毫秒数）：`time_limit = clock + 2000` 是从此刻起 2000 ms，`time_limit = 0` 是已经过去的截止时刻，`time_limit = inf` 是不限。读它得到截止时刻本身，剩下的毫秒数写 `time_limit - clock`。作用域里的绑定不晚于外层的（第 1 节）。
- 过了截止时刻，调用带 `@timed` 的函数时跳过这次调用，返回最后一个参数的值，照接点的规则作成调用给出的类型（《[求值](evaluation.md)》 第 3 节：`a->a` 原样，`a->a?` 作成它的 `some`，`a->[a]` 作成只含它的列表，`a?->[a]` 作成零个或一个元素的列表；取元组的函数返回它取的元组，《[元组](tuples.md)》 第 4 节），所以任何时候停下来结果都正确；做法由检查按调用处的类型记下，类型在泛型的函数体里还不知道时原样返回；不带 `@timed` 的函数照常执行。只看这个属性，内置函数（`extern`）和 `def`（`@inline` 的也一样）都是：`(def @timed (f g:[term]) ...)` 整个跳过；带 `@timed` 的 `@inline` 宏跳过时给出它取的值（头里写了最后一个参数时是它的值，否则是调用处上一步的输出），同样作成展开处函数体给出的类型，不带它的 `def` 运行函数体，函数体的各步按各自的属性跳过。带 `@timed` 的是 std 的 `first`、`if`。`mba` 计算项的内置函数（单项 pass、alternative、polish pass、`prepass`、`polish`、`egglog`、`take_minimal`、`reprint`，高阶函数 `best`、`retry`、`scope`、`regions`、`again`、`tag`、`origin`）不带属性，由宿主在调用时自己查时限，给回输入的做法相同（《[化简库的内置函数](../lang-lib/builtins.md)》 第 2 节）；`mba.pipe` 的 `cand` 用库里的 `timed`。不带的有序列、`union`、`used`、`label`、`filter`、`id`、`empty`、`pre_done`、`assert`、`print`、`parse`、`show`、`settle`、`index`（和序言的 `main`）、数值函数和运算符；`mba.pipe` 的 `pipeline`、`simplify`、`smallest_first`、`within` 也不带（它们的各步各自跳过），所以 `time_limit = 0` 之后 `simplify` 照常给出 `g` 并记下截断，`smallest_first` 照常把记下的最小的项放到前面。赋值不是函数调用，照常执行。所以局部变量照常可用，时限所在的作用域结束后，外面的步骤接着运行。每次跳过都计数，并计入 `time_limit/skipped`。
- 时限只在步骤之间检查，打断不了正在运行的单个步骤（一轮 egglog、一次大的 `poly_mba` 展开）。一轮 egglog 开始前，按上一轮用的时间估计：估计会超过截止时刻就跳过。
- 一次运行里因时限跳过了几步由宿主计数（`builtin_passes::skips`，`@timed` 的跳过也计入），不是语言里能读的值；算不算截断由调用方定：`eggy1` 有跳过时打印提示，bench 把有跳过、没解出的用例记作 `cut`。
- 截断时得到的结果不进缓存。

```
a | time_limit = clock + 1000 | b | time_limit = inf | c     # 只限 b
a | (time_limit = clock + 1000 | b) | c                     # 同上
a | time_limit = clock + 1000 | b | c                       # b、c 共用 1000 ms
a | (if ((else 0 (size main)) > 100) (time_limit = clock + 200) id) | b | c   # 上一步的输出大时 b、c 共用 200 ms
```

## 4. 开关

开关是普通的全局变量，和别的变量一样定义、赋值、读：pass `NAME` 的开关是 `mba.pipe` 定义的 `use_NAME = 1`（《[化简库的变量](../lang-lib/variables.md)》 第 1 节），和函数名分开，一个名字不会既是函数又是变量。读它们的是库的管线：`(if use_relate (relate relate_lims memo_key rewrite) id)`，或者作参数传给内置函数，`(wide_blocks block_lims use_wide_blocks)`。关掉一个 pass 就是给它的开关赋 0，绑定照第 1 节到所在作用域结束：

```
(use_wide_blocks = 0 | rebuild_main)                       # 只在这条分组序列里关掉 wide_blocks
use_poly_mba = use_poly_mba && (else 0 (mul main)) > 0        # 按上一步输出的形状关掉，已经关掉的仍然关着
```

命令行的 `off=a,b`、`off+=`、`off-=` 只是写出这些赋值的简写（《[命令行和 --passes](../cli.md)》 第 3 节）。

## 5. 局部变量

给一个不是全局变量（《[化简库的变量](../lang-lib/variables.md)》）的名字赋值，就在本次运行里新建一个**局部变量**。局部变量有两种，由左边写没写类型定（第 6 节），不由名字或右边的写法定：

- **值变量**存右边给出的值，它的类型是检查时右边的类型，同一条规则对所有的类型：`n = (size main)` 是 `num?`，`n = ((else 0 (size main)) * 2)` 是 `num`，`ns = (t | size)`（`t` 是列表）是 `[num]`，`x = main` 是元素 `term?`，`s = (main | show)` 是 `text`，`u = (f 3)`（`f` 给出元组）是元组。
- **函数变量**存函数值，要写类型：`f:term->num = size`、`(h:term->num, k) = fs`（《[函数定义](functions.md)》 第 8 节，《[元组](tuples.md)》 第 3 节）。右边是函数值而左边没写类型时报错（`... gives term->num, a function value: a variable holds one where its type is written`），检查给出的类型是函数时也一样。

**一个变量只有一种类型**，运行前就定下：再绑定时右边要给出同一类型的值，否则报 `n holds num?, so it cannot be bound to [term]: rewrite gives [term]`（`t = empty | ... | t = id` 可以：`[a]` 和 `[term]` 是同一类型）。前一个绑定的类型在再绑定处还不知道时，它由前一个绑定和别的用法定下（和先后无关），再绑定照样要给出这个类型，报的也是这条（`(def (f g) g | r = id | r = (size g) | r)` 报 `r holds term, so it cannot be bound to num: (size g) gives num`）；值变量和函数变量之间也不能互换（`f is a function variable, so it cannot hold the value 3 gives`）。不能和全局变量、函数、`def` 名或参数同名，所以遮不住全局变量。

**读值变量**：单独写成一个名字时就是它的值，写在哪里都一样，不读上一步的输出：写在步骤位置时给出它的值（管线从它开始，`... | ns` 丢掉前一步的值，《[求值](evaluation.md)》 第 2 节），写在表达式里、要数或文本的参数里、列表参数的位置（`(main R)`、`(list.index I R)`、`(label R)`）也是这个值；它的类型对不上那个位置时报类型错误（`ns holds [num], not a num`、`main takes l:[a] ...`）。右边在执行到这一步时求一次值（`main | n = (else 0 size) | rewrite | (if (n > (else 0 (size main))) ...)` 比的是 `rewrite` 前后的大小）。

```
t = ((lowbits lowbits_lims) | unshift) | rewrite | (filter (size < (else inf (size (main t)))))   # rewrite 的结果比 t 小才留下
(t = id) | rewrite | t = (union t id)                            # t 是 rewrite 前后的元素
ns = (t | size) | (print ns) | ns | (list.index 0)               # ns 是 [num]
```

- 右边的步骤是本次运行的步骤：读写本次运行的局部变量，过了截止时刻右边的计算步骤照常跳过（绑定本身是赋值，照常执行，所以 `R = rewrite` 得到当时上一步的输出）。右边总是一个作用域，只是一步时也是：`t = (use_relate = 0)` 的赋值到右边结束为止，不影响后面的步骤（所以这样写什么也不做，给警告）。
- 局部变量**按词法**查找：每次运行（`pipeline`、`prepass`、`polish`、`def` 的调用……）有自己的一套，不受序列、`scope` 的作用域限制；被调用的 `def` 看不到调用处的局部变量，函数参数读写写下它的那次运行的，`@inline` 调用共用调用处的（《[函数定义](functions.md)》 第 3、4 节；`@inline` 函数体里绑定的变量，调用之后的文字也能读）。全局变量沿调用链动态查找（第 1 节），局部变量不参与这种查找。函数变量的值存的是它读到的局部变量的副本，所以里面不能给它所在的运行的局部变量赋值（《[函数定义](functions.md)》 第 8 节）。
- 局部变量读之前**一定**要绑定过，这在运行前按结构检查（同 Java 的明确赋值）：序列里一步的绑定在它之后的各步算数，包括这一步是一条分组序列、赋值的右边或 `@inline` 函数（不带 `@timed`）的函数体时；写在某个调用的参数里的绑定（函数参数、`if` 的分支和条件、`best`、`union`、`first` 的各个参数、带 `@timed` 的调用）只在那个参数自己后面的各步里算数，因为调用者可能不运行它、运行几次或者过了时限跳过它。读的时候不是一定绑定过就报 `R where it may be unbound: bind it (R = ...) before the read, not in an argument of a call`（《[检查与警告](errors.md)》）。只在某个分支里才有的值要先给它一个值：`n = empty | ... (if c (... | n = id) ...) ... | n`（`n` 的类型是两次绑定共同的类型）。

## 6. 赋值的右边

赋值右边只读一次。读法由左边是全局变量还是局部变量定，不看变量存什么类型：

- **左边是全局变量**（《[化简库的变量](../lang-lib/variables.md)》）：右边是那个变量的类型的值参数的实参（《[函数定义](functions.md)》 第 2.1 节），所有全局变量都一样（全局变量不存函数值，第 1 节）：一项，读到 `|`、`)` 或项尾为止（`split_runs = (else 0 (vars main)) * 2 | (split_bits split_lims (rebuild rewrite))`），可以是运算符表达式、括号里的管线（`(rewrite | main | size | (else 0))`）、调用、变量、字面量。单独写的没写类型的参数是值参数，类型由这个变量的类型定（`(def (put u) t = u)` 在 `t` 存 `term` 时是 `(put u:term)`）。给出的值要是变量的类型，接不上时报错，写出两边：`keep = rewrite` 报 `keep holds num, so it cannot be bound to [term]: rewrite gives [term]`，`keep = (t | size)`（`t` 是列表，`size` 对每个元素调用）报 `keep holds num, so it cannot be bound to [num]: (t | size) gives [num]`，`keep = (size main)` 报 `keep holds num, so it cannot be bound to num?: (size main) gives num?; write (else D (size main))`，`rewrites = 8` 报 `rewrites holds counter, so it cannot be bound to num: 8 gives num`。
- **左边是局部变量**：右边是**一个步骤**，同写在 `... |` 后面的一步，读到 `|` 或 `)` 为止：`t = rewrite | (relate relate_lims)` 是 `(t = rewrite) | (relate relate_lims)`；含 `|` 的管线要加括号，`t = ((lowbits lowbits_lims) | unshift)`、`ns = (t | size)`。运算符表达式、字面量、元组、单独一个名字都是这样的一步：`n = (size main)`、`n = size + 1`、`s = (main | show)`、`t = u`（把 `u` 的值绑定到 `t`）、`x = main`。变量的类型就是这一步给出的值的类型（单独写的函数在列表上照《[求值](evaluation.md)》 第 3 节的接点规则逐个取：`ns = size` 在列表上是 `[num]`）。右边单独一个不是变量、函数或定义的名字是局部变量（读写检查判断它绑定过没有）。
- 右边单独一个没注解的参数两种都说得通时由左边定：`r` 在 `keep = r` 里是值参数（类型是 `keep` 的类型 `num`），在 `t = r` 里是这一步的函数（《[函数定义](functions.md)》 第 2 节）。
- **顶层的 `NAME = VALUE`** 定义一个全局变量（第 1 节；`def` 里也读得到，管线里可以给它赋值），类型是检查给右边的类型：`n = 3` 是 `num`，`n = (size main)` 是 `num?`（要 `num` 写 `n = (else 0 (size main))`），`t = ((parse num_type "x") | (union id))` 是 `[term]`，`ns = ((parse num_type "x") | (union id (parse num_type "y")) | size)` 是 `[num]`（最后一步是数值函数也照接口规则对列表逐个调用），`s = "y"` 是 `text`，`rewrites = (new_counter inf)` 是 `counter`。右边同值参数的实参读（类型由右边定）。类型要由定义定下：`e = ((parse num_type "x") | empty)` 给出 `[a]`，报 `... gives [a]: a variable holds a value of one type, which its definition decides`（写 `((parse num_type "x") | (filter 0))`）；右边是函数值时报错，要存函数值就写类型（`f:term->num = size`，这是顶层的函数变量）。同一个名字再定义时类型要相同（`t = 3: t holds term, so it cannot be bound to num: 3 gives num`）。名字还没有定义时，`NAME = A | B` 是一条语句（`(NAME = A) | B`，`NAME` 是顶层的局部变量），已有定义时报 `unexpected | after the pipeline`。
- 右边像表达式却读不下去时报右边的错（`t = u + 1`，`u` 不是任何名字：`unknown name u in an expression`）。管线里全局变量写错了名字（`kep = 3`）会成为一个新的局部变量，由警告提示（`variable kep is bound and never read`、`variable kep is a new local variable; did you mean keep?`）；顶层写错的是一个新定义的变量（`kep is defined and never read; did you mean keep?`）。
