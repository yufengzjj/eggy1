# 变量与作用域

变量分全局变量和局部变量。全局变量由顶层的 `NAME = VALUE` 定义（第 7 节），沿调用链动态查找；局部变量按词法查找，每次运行一套，分值变量和函数变量。这里是作用域、变量的值、开关、局部变量的明确赋值、赋值的右边和顶层定义的唯一说明。

<a id="global-scope"></a>
## 1. 全局变量的作用域：一条规则

> `NAME = VALUE` 在**当前作用域**里绑定变量 `NAME`；同一作用域里再赋值，就是覆盖这个绑定。读 `NAME` 时先在当前作用域找，没有就沿**调用链**往上找，直到程序的顶层。作用域结束时，它的绑定随之消失。

- 这条规则说的是**全局变量**：源文件顶层的 `NAME = VALUE` 定义的变量（第 7 节，《[命令行和 --passes](../cli.md)》 第 3 节），如《[化简库的变量](../lang-lib/variables.md)》；Rust 的 pass 也读其中一些。全局变量存任何类型的值（函数值除外），类型是定义它的右边的类型。给别的名字赋值是**局部变量**（第 5 节）：任何类型的值和函数值都可以存，按词法查找，每次运行一套，不参与这种查找。
- 顶层的 `NAME = VALUE` 是变量的**定义**：程序最外层的作用域里的绑定，同一个名字再定义时替换前一个（第 7 节），程序结束时撤销。
- **作用域**有三种：序列（`a | b | ...`，包括分组 `( ... )`）、`scope`、每条管线的一次运行。其他形式（`if`、`retry`、`union`、`best`……）不是作用域：`(if C (split_runs = 1) id)` 的绑定落在 `if` 所在的序列里，`(if C (split_runs = 1 | p) id)` 的绑定只在那条分组序列里。`@inline` 函数的函数体接在调用处的序列里，不是作用域，它绑定的局部变量在每个调用处各自改名（《[函数定义](functions.md#inline)》 第 4 节）。
- "往上"沿调用链走（动态作用域）：`semi_leaves = 2 | polish` 里，`polish` 读到 2，除非它自己在内层再赋值。
- 赋值是没有值的步骤，原样传下收到的值（《[求值](evaluation.md#passing)》 第 2 节），所以可以写在序列的任何位置。
- 赋值右边在执行到这一步时求值，里面没写最后一个参数的调用由当时上一步的输出填入。

变量是**最内层的绑定起作用**。化简库的预算不是这样的变量，而是它的外部类型 `counter` 的值：里层绑定一个由外层的值做出的计数器（`rewrites = (counter 8 rewrites)`），用掉的也从外层扣（《[化简库的变量](../lang-lib/variables.md)》 第 3 节）。

<a id="global-values"></a>
## 2. 全局变量的值：inf、真假和上限

- 全局变量的值是定义它的右边那一类型的值：数（非负整数，或 `inf`）、文本、列表、元素、元组、库的外部类型（`counter`）。变量要先定义才能读：读一个还没有定义的名字是未知的名字（`unknown name keep in an expression`），在管线里给它赋值是 `unknown variable keep`。没有不定义就能读的变量：pass 的开关和时限 `time_limit` 也是 `mba.pipe` 定义的普通变量（第 4 节）。
- `inf`（模块 `num` 的函数 `(extern @pure (inf) num)`）给出一个数，比所有整数都大（+∞），算术照《[表达式](expressions.md#operators)》 第 1 节。上限类变量（`split_runs`……）是 `inf` 就是不限。
- 布尔值就是数：开关写 1（开）或 0（关），非 0 都算开，比如 `use_relate = 0`、`prove_minimal = 1`。`inf` 不是 0，所以作开关时算开。
- 有上限的变量（`max_leaves` 最多 6）的上限不在 Rust 里，而是 `mba.pipe` 的检查 `(def @inline (check_limits) ...)`：一串 `(assert (NAME <= CAP) "NAME is at most CAP")`。`simplify` 开始时执行它一次（`simplify` 读到的是读它时的定义，之后重新定义 `check_limits` 不影响 `simplify`）。赋值本身不检查；程序给的值超过上限（`inf` 也算超过）时 `simplify` 停下，返回这个错误（`max_leaves is at most 6`），所以 `--passes max_leaves=7` 在化简开始时报。管线里的赋值（`(max_leaves = 7 | rewrite)`）不检查，超限的值交给 Rust，后果自负；需要时在赋值后面自己写 `check_limits` 或 `assert`。不经 `simplify` 直接调用 pass 的程序（`(parse num_type s) | (prepass prepass_steps)`）也不检查。

<a id="time"></a>
## 3. 时间

语言没有时限：核心不在步骤之间查时间，也不跳过步骤。模块 `time` 的 `(clock)` 给出进程开始以来的毫秒数，同别的数一样比较、计算。化简库的时限是它自己的全局变量 `mba.time_limit`：`mba` 的内置函数和库里的 `timed` 过了这个时刻给回最后一个参数的值（《[化简库的变量](../lang-lib/variables.md)》 第 3 节，《[化简库的内置函数](../lang-lib/builtins.md)》 第 2 节）。

<a id="switches"></a>
## 4. 开关

开关是普通的全局变量，和别的变量一样定义、赋值、读：pass `NAME` 的开关是 `mba.pipe` 定义的 `use_NAME = 1`（《[化简库的变量](../lang-lib/variables.md)》 第 1 节），和函数名分开，一个名字不会既是函数又是变量。读它们的是库的管线：`(if use_relate (relate relate_lims memo_key rewrite) id)`，或者作参数传给内置函数，`(wide_blocks block_lims use_wide_blocks)`。关掉一个 pass 就是给它的开关赋 0，绑定照第 1 节到所在作用域结束：

```
(use_wide_blocks = 0 | rebuild_main)                       # 只在这条分组序列里关掉 wide_blocks
use_poly_mba = use_poly_mba && (on_main 0 mul) > 0        # 按上一步输出的形状关掉，已经关掉的仍然关着
```

命令行的 `off=a,b`、`off+=`、`off-=` 只是写出这些赋值的简写（《[命令行和 --passes](../cli.md)》 第 3 节）。

<a id="locals"></a>
## 5. 局部变量：值变量和函数变量

给一个不是全局变量（《[化简库的变量](../lang-lib/variables.md)》）的名字赋值，就在本次运行里新建一个**局部变量**。局部变量有两种，由左边写没写类型定（第 6 节），不由名字或右边的写法定：

- **值变量**存右边给出的值，它的类型是检查时右边的类型，同一条规则对所有的类型：`n = main` 是 `term?`，`n = ((on_main 0 size) * 2)` 是 `num`，`ns = (t | size)`（`t` 是列表）是 `[num]`，`x = main` 是元素 `term?`，`s = (main | show)` 是 `text`，`u = (f 3)`（`f` 给出元组）是元组。
- **函数变量**存函数值，要写类型：`f:term->num = size`、`(h:term->num, k) = fs`、`case` 的分支 `(some f:num->num)`（《[函数定义](functions.md#function-values)》 第 8 节，《[元组](tuples.md#binding)》 第 3 节，《[和类型、case 和类型别名](sums.md#case)》 第 4 节）。右边是函数值而左边没写类型时报错（`... gives term->num, a function value: a variable holds one where its type is written`），检查给出的类型是函数时也一样。

**一个变量只有一种类型**，运行前就定下：再绑定时右边要给出同一类型的值，否则报 `n holds num?, so it cannot be bound to [term]: rewrite gives [term]`（`t = empty | ... | t = id` 可以：`[a]` 和 `[term]` 是同一类型）。前一个绑定的类型在再绑定处还不知道时，它由前一个绑定和别的用法定下（和先后无关），再绑定照样要给出这个类型，报的也是这条（`(def (f g) g | r = id | r = (size g) | r)` 报 `r holds term, so it cannot be bound to num: (size g) gives num`）；值变量和函数变量之间也不能互换（`f is a function variable, so it cannot hold the value 3 gives`）。不能和全局变量、函数、`def` 名或参数同名，所以遮不住全局变量。

**读值变量**：单独写成一个名字时就是它的值，写在哪里都一样，不读上一步的输出：写在步骤位置时给出它的值（管线从它开始，`... | ns` 丢掉前一步的值，《[求值](evaluation.md#passing)》 第 2 节），写在表达式里、任何值参数的位置（`(main R)`、`(list.index I R)`、`(label R)`、`(size T)`）也是这个值；它的类型对不上那个位置时报类型错误（`ns holds [num], not a num`、`main takes l:[a] ...`）。值变量不能带参数调用：`(w 3)` 报 `w is a value variable, which takes no arguments: write w alone; a variable holds a function where its type is written (w:TYPE)`（`case` 分支绑定的没写类型的名字也是值变量）；全局变量也一样（`(split_runs 3)` 报 `split_runs is a global variable, which holds a value and takes no arguments: write split_runs alone`）。右边在执行到这一步时求一次值（`n = (on_main 0 size) | rewrite | (if (n > (on_main 0 size)) ...)` 比的是 `rewrite` 前后的大小）。

```
t = ((lowbits lowbits_lims) | unshift) | rewrite | (filter (size < (on_main inf size t)))   # rewrite 的结果比 t 小才留下
(t = all_of) | rewrite | t = (union t id)                         # t 是 rewrite 前后的元素
ns = (t | size) | (print ns) | ns | (list.index 0)               # ns 是 [num]
```

- 右边的步骤是本次运行的步骤，读写本次运行的局部变量。右边总是一个作用域，只是一步时也是：`t = (use_relate = 0)` 的赋值到右边结束为止，不影响后面的步骤（所以这样写什么也不做，给警告）。
- 局部变量**按词法**查找：每次运行（`pipeline`、`prepass`、`polish`、`def` 的调用……）有自己的一套，不受序列、`scope` 的作用域限制；被调用的 `def` 看不到调用处的局部变量，函数参数读写写下它的那次运行的，`@inline` 调用在调用处的那次运行里，函数体绑定的局部变量是每次展开自己的（《[函数定义](functions.md#calls-closures)》 第 3、4 节；调用之后读不到）。全局变量沿调用链动态查找（第 1 节），局部变量不参与这种查找。函数变量的值存的是它读到的局部变量的副本，所以里面不能给它所在的运行的局部变量赋值（《[函数定义](functions.md#function-values)》 第 8 节）。
- 局部变量读之前**一定**要绑定过，这在运行前按结构检查（同 Java 的明确赋值）：序列里一步的绑定在它之后的各步算数，包括这一步是一条分组序列或赋值的右边时；写在某个调用的参数里的绑定只在那个参数自己后面的各步里算数，每个调用的每个参数都一样，只看签名、不看是哪个函数：函数参数可能不运行，也可能运行几次；值参数的实参在调用时求一次值，但调用本身可能不发生（上一步给出 `none` 时）。`@inline` 调用按展开后的样子算。读的时候不是一定绑定过就报 `R where it may be unbound: bind it (R = ...) before the read, not in an argument of a call`（《[检查与警告](errors.md)》）。只在某个分支里才有的值要先给它一个值：`n = empty | ... (if c (... | n = id) ...) ... | n`（`n` 的类型是两次绑定共同的类型）。
- 所以 `(if c (t = id) id) | t`、`(best 1 (d = id) (d | p))`、循环体里读上一轮的绑定都报 `reads variable t where it may be unbound: bind it (t = ...) before the read, not in an argument of a call`。`R = p` 先算右边，所以 `t = (filter (same (main t)))`、`t = t` 报错；`t = u` 是读 `u`。没绑定过、也不是任何名字的单独一个名字写在步骤位置报 `unknown name foo`。每个 `def` 的函数体单独检查（它有自己的局部变量，参数算已绑定）；`@inline` 函数按写出的样子在调用处检查。函数参数读写调用处的局部变量，在调用处检查。检查通过的程序运行时读到的局部变量都已绑定。

<a id="assignment-rhs"></a>
## 6. 赋值的右边

赋值右边只读一次。读法由左边是全局变量还是局部变量定，不看变量存什么类型：

- **左边是全局变量**（《[化简库的变量](../lang-lib/variables.md)》）：右边是那个变量的类型的值参数的实参（《[函数定义](functions.md#value-params)》 第 2.1 节），所有全局变量都一样（全局变量不存函数值，第 1 节）：一项，读到 `|`、`)` 或项尾为止（`split_runs = (on_main 0 vars) * 2 | (split_bits split_lims (rebuild rewrite))`），可以是运算符表达式、括号里的管线（`(rewrite | (on_main 0 size))`）、调用、变量、字面量。单独写的没写类型的参数是值参数，类型由这个变量的类型定（`(def (put u) t = u)` 在 `t` 存 `term` 时是 `(put u:term)`）。给出的值要是变量的类型，接不上时报错，写出两边：`keep = rewrite` 报 `keep holds num, so it cannot be bound to [term]: rewrite gives [term]`，`keep = (t | size)`（`t` 是列表，`size` 对每个元素调用）报 `keep holds num, so it cannot be bound to [num]: (t | size) gives [num]`，`keep = o` 报 `keep holds num, so it cannot be bound to num?: o gives num?; write (else D o)`，`rewrites = 8` 报 `rewrites holds counter, so it cannot be bound to num: 8 gives num`。
- **左边是局部变量**：右边是**一个步骤**，同写在 `... |` 后面的一步，读到 `|` 或 `)` 为止：`t = rewrite | (relate relate_lims)` 是 `(t = rewrite) | (relate relate_lims)`；含 `|` 的管线要加括号，`t = ((lowbits lowbits_lims) | unshift)`、`ns = (t | size)`。运算符表达式、字面量、元组、单独一个名字都是这样的一步：`n = main`、`n = size + 1`、`s = (main | show)`、`t = u`（把 `u` 的值绑定到 `t`）、`x = main`。变量的类型就是这一步给出的值的类型（单独写的函数在列表上经接点逐个取，《[求值](evaluation.md#junctions)》 第 3 节：用 `mba` 的定义时 `ns = size` 在列表上是 `[num]`）。右边单独一个不是变量、函数或定义的名字是局部变量（读写检查判断它绑定过没有）。
- 右边单独一个没注解的参数两种都说得通时由左边定：`r` 在 `keep = r` 里是值参数（类型是 `keep` 的类型 `num`），在 `t = r` 里是这一步的函数（《[函数定义](functions.md#params)》 第 2 节）。
- 右边像表达式却读不下去时报右边的错（`t = u + 1`，`u` 不是任何名字：`unknown name u in an expression`）。管线里全局变量写错了名字（`kep = 3`）会成为一个新的局部变量，由警告提示（`variable kep is bound and never read`、`variable kep is a new local variable; did you mean keep?`）；顶层写错的是一个新定义的变量（`kep is defined and never read; did you mean keep?`）。

<a id="top-level-definitions"></a>
## 7. 顶层定义全局变量

顶层的 `NAME = VALUE` 总是**定义** `NAME`：不带模块时是本模块的 `NAME`，即使打开的模块里有同名的变量；要替换别的模块的变量写全名（`mba.keep = 3`，《[名字和模块](modules.md#define-in-module)》 第 5 节）。同一个名字在顶层再定义一次时，后面的定义**在前一个的位置**替换它（同后面的 `def` 替换前面的）：它在前一个定义所在的地方执行，所以读这个名字的地方，在前在后，读到的都是最后的定义。它定义的是全局变量，类型是右边的类型（见下）。替换的定义要给出同一类型的值，否则报 `NAME holds A, so it cannot be bound to B: ...`；顶层的函数变量（`f:term->num = size`）要换成同一类型的函数值，否则报 `NAME is defined before as A; a later definition replaces it only with the same kind of value, not B`。

**顶层的 `NAME = VALUE`** 定义一个全局变量（第 1 节；`def` 里也读得到，管线里可以给它赋值），类型是检查给右边的类型：`n = 3` 是 `num`，`n = main` 是 `term?`（要第一个元素的大小写 `n = (on_main 0 size)`），`t = ((parse num_type "x") | (union id))` 是 `[term]`，`ns = ((parse num_type "x") | (union id (parse num_type "y")) | size)` 是 `[num]`（最后一步是数值函数也照接口规则对列表逐个调用），`s = "y"` 是 `text`，`rewrites = (new_counter inf)` 是 `counter`。右边同值参数的实参读（类型由右边定）。类型要由定义定下：`e = ((parse num_type "x") | empty)` 给出 `[a]`，报 `... gives [a]: a variable holds a value of one type, which its definition decides`（写 `((parse num_type "x") | (filter 0))`）；右边是函数值时报错，要存函数值就写类型（`f:term->num = size`，这是顶层的函数变量）。同一个名字再定义时类型要相同（`t = 3: t holds term, so it cannot be bound to num: 3 gives num`）。名字还没有定义时，`NAME = A | B` 是一条语句（`(NAME = A) | B`，`NAME` 是顶层的局部变量），已有定义时报 `unexpected | after the pipeline`。

```
n = 2
(print n)      # 3
n = 3
```

右边在它执行的位置求值，所以定义不能读它自己定义的名字：替换 `mba.pipe` 里 `iter_limit = inf` 的 `mba.iter_limit = iter_limit * 2` 报 `iter_limit = iter_limit * 2 reads iter_limit, the name it defines`。同样，一个顶层的步骤（定义或语句）不能读一个定义在它后面执行的变量：`mba.pipe` 先定义 `iter_limit` 后定义 `max_leaves`，所以替换它们的 `mba.max_leaves = 5`、`mba.iter_limit = max_leaves * 2` 报 `iter_limit = max_leaves * 2 reads max_leaves before it is defined`。这条规则在检查时用，看步骤直接读的变量，也看它调用的函数体（按最后的定义）读的变量，减去这一步自己绑定的。新的名字的定义写在最后，读得到之前的所有定义。写错名字（`kep = 3`）定义本模块的一个新的变量，由警告 `kep is defined and never read; did you mean keep?` 指出（《[检查与警告](errors.md)》）。管线里的 `NAME = VALUE` 只在所在序列的其余部分绑定 `NAME`（第 1 节）。
