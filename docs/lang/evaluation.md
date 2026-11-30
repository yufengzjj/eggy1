# 求值

这里是管线语言怎样求值的唯一说明：输入从哪里来，值怎样在步骤之间传，列表和元素怎样相接，单独写的函数名是什么，表达式读什么输入，顶层、元组和部分应用。别的文档讲各自的主题，用到这些规则时链到这里。

下面的例子都在 `tests/lang/evaluation.pipe` 里运行；用到化简库的函数（`rewrite`、`lowbits`、`size`……）的例子在那里以 `(import "mba")` 开头，这里略去。

## 1. 输入

每个函数的最后一个参数是它的**输入**。调用时少写它，就由这一步的输入填入：`a | (f x)` 即 `(f x a)`，`a | f` 即 `(f a)`。写全时，输入就是写出的那个值。

```
(def (add k n:num) n + k)
(print (add 1 2))      # 3
2 | (add 1)            # 3
```

```
t = (parse "x + 0")
(drop_identities t) | main | show    # x，同 t | drop_identities | main | show
```

显式写出的输入可以是列表变量、列表参数或括号里的一步（《[函数定义](functions.md)》 第 3 节）。

写出的参数加上输入填不满参数时，这一步的值是剩下参数的函数值（部分应用，第 8 节）：

```
(parse "x") | (repeat 3)     # 函数值 ([term]->[term])->[term]：3 填 n，输入填 g，剩下 p
```

```
(def (add k n:num) n + k)
3 | add                   # 函数值 num->num：3 填 n，剩下 k
```

## 2. 步骤和值的传递

管线 `a | b | c` 的每一步依次求值。步骤之间传的是一个**值**：列表、数、文本、元组或函数值（第 8 节）。一步给不给出值、用不用到输入，解析时就定下。

- **给出值的一步**把它的值往下传，作为下一步的输入，不管它用没用到输入：

  ```
  (def (add k n:num) n + k)
  (parse "x") | 1 | (add 1) | (add 1)                   # 3
  ```

  ```
  (parse "x + y") | main | show | parse | main | show   # (x + y)
  ```

- **没有值的步骤**：`print`、`assert`、赋值（也包括 `(a, b) = ...`）。它们照常执行，把收到的值原样传给下一步：

  ```
  (def (add k n:num) n + k)
  2 | (print "a") | k = 5 | time_limit = inf | (assert (k > 0) "positive") | (add k)   # 写 a，给出 7
  ```

- **括号不特殊**：括号里的管线是一步，给出它最后一步给出或传下的值（列表、数、文本或元组），写在哪里都一样。以值开头的括号管线不用外面的输入：

  ```
  (parse "x") | ((parse "y") | (print "a")) | main | show   # 写 a，给出 y
  ```

  ```
  (def (sum t:(num, num)) (tuple.index 0 t) + (tuple.index 1 t))
  (parse "x") | ((1, 2) | (print "a")) | sum               # 写 a，给出 3
  ```

- **管线可以从任何值开始**：列表变量、`(parse ...)`、数、字符串、元组、写全了的调用；括号里的管线也是。

  ```
  "x + y" | parse | main | show    # (x + y)
  ```

  ```
  (def (add k n:num) n + k)
  x = (1 | (add 1))
  (print x ((1) | (add 1)) (1 | (add 1)))   # 2 2 2
  (1 | (add 1)) | (add 1)                   # 3
  ```

  ```
  ("x + y" | parse) | main | show  # (x + y)
  ```

  ```
  (def (sum t:(num, num)) (tuple.index 0 t) + (tuple.index 1 t))
  (print ((1, 2) | sum))           # 3
  t = (parse "x")
  t | main | show                  # x
  ```

- **用到输入**：一步里某处有一个少写了输入的调用（最外层的，或嵌在参数里、括号里的步骤里的），或者数值参数里有读输入的函数（`(print "size" (size main))`）。不用输入的一步（列表变量 `t`、写全的调用、`(parse "x")`、不读输入的表达式、以值开头的括号管线）写在 `|` 后面时，它的值往下传，前一步的值不再用。前一步给出的值没人读过就这样被丢掉时，警告 `... does not use its input; the value of the step before is dropped`：

  ```
  (def (f) main | (parse "y") | main)
  (parse "x") | f      # 警告 f: (parse "y") does not use its input; ...，给出 y
  ```

  管线开头、读了这个值的赋值（`R = id`）或 `print` 之后（`main | (print size) | (parse "y")`）不警告；程序顶层的语句不做警告检查。

- **接不上时报类型错误**，写出两边。读输入的下一步要的输入类型和这个值的类型对不上（接点的规则，第 3 节）；这对所有的值一样，数、文本、元组之后也是：`1 | 2` 给出 2，`"a" | (parse "x")` 给出 `x`，`1 | (add 1)` 给出 2：

  ```
  (parse "x") | 1 | lowbits     # lowbits takes t:term; its input here is a number: (lowbits t:term) term
  ```

  管线最后一步的值是整条管线的值；以数结束的管线写在要列表的地方报 `... gives a number, not a list`。

## 3. 列表和元素之间

一个列表送进输入是 `term` 的函数时，对列表里每个元素各调用一次，结果按原来的顺序收集（第一个元素的结果在前），不去重（要去重写 `distinct`）。按函数的返回：

| 返回 | 结果 |
|---|---|
| `term` | 收集成列表；结果不变时保留原元素 |
| `term?` | 给出 none 的元素不收 |
| `[term]` | 各个结果列表按顺序接起来 |
| 数、文本 | 报错，要写明对哪个元素 |

```
(parse "x + 0") | (union id (parse "x") (parse "y * 1")) | drop_identities              # [x, x, y]
(parse "x + 0") | (union id (parse "x") (parse "y * 1")) | drop_identities | distinct   # [x, y]
```

```
(parse "x * y") | (union id (parse "(x | y) - (x & y)")) | small_blocks      # [x ^ y]：x * y 没有结果
```

```
(parse "x") | (union id (parse "y")) | reprint                                # [x, y]
```

```
(parse "x + y") | size     # size takes t:term and gives num; its input here is a list: write the element, as in (size main) or (size (list.index i r))
```

这些转换只看两边的外层（列表、`X?`、其它），而且只在函数声明的输入类型的外层已知时做：声明的是类型变量（`id`、`if` 的 `x:a`，没写类型的参数）时值原样给它，一个列表就是整个列表；两边都是列表时也原样（`[term]` 给要 `[[term]]` 的地方是错误）。值的类型还不知道时等后面的用法定下它；函数体或顶层查完还不知道的，当成函数在那里要的类型，两处要的不同是错误（`parameter g goes where rewrite takes g:[term] and where size takes t:term; the types written do not tell which it is: write g:TYPE`）。这样类型和每个接点的做法在运行前定下，和写的先后无关。

没有隐式的"取第一个元素"：要第一个元素写 `main`（或 `(list.index i r)`），之后这一步给出一个项。

反过来，一个项送进输入是 `[term]` 的函数时，是只含它的列表；`term?` 的 none 是空列表。`term?` 也可以给要 `term` 的地方，解析时不报错：none 时单项 pass 不调用（结果是空列表）；数值函数和文本函数（`size`、`mixed`、`show`……）报运行时错误 `size takes an element; its input is an empty list`。要处理空列表的地方显式写，如 `(if (any 1) ...)`、`((any 1) && (size main) < k)`。

```
(parse "x") | (union id (parse "y")) | main | (union id (parse "z"))   # [x, z]
```

```
(parse "x") | empty | main | (print (any 1)) | (union id (parse "z"))  # 写 0，给出 [z]
```

```
(parse "x") | empty | main | lowbits                                  # []
```

列表和元素怎样相接在解析时检查（`src/lang/flow.rs`），运行时没有额外的开销；none 交给数值函数和文本函数的错误在运行时报。

## 4. 单独写的函数

不带括号、不带参数写出的函数名（内置函数和 `def` 一样），按它所在的位置解读，解析时就定：

1. 位置要函数类型时，是函数值：`(filter small)`、`f:term->num = size`、元组传给 `fs:(term->num, num)` 的参数，在程序顶层也是。
2. 位置能接它的结果、这一步有输入、它又只差输入（没有别的要写的参数）时，用在这一步的输入上，求值。
3. 位置也能接函数值、但求不了值时（这一步没有输入，或者它还少别的参数），是函数值。
4. 位置只能接结果、又求不了值时报错。

```
(def (small) size <= 1)
(parse "x + y") | (union id (parse "x")) | (filter small)    # 规则 1：[x]
```

```
(def (h) size + 1)
(parse "x + y") | main | (print size h (size + 1) rewrite)   # 规则 2：写 3 4 4 (x + y)
```

```
(def (sz t:term) (size t))                    # (sz t:term) num：只差输入 t
(parse "x + y") | (filter (sz < 5)) | main | sz    # 规则 2：条件里用在每个元素上，最后一步给出 3
```

```
(def (under k) size <= k)
(print size under)                     # 规则 3，没有输入：写 (size t:term) num (under k:num t:term) num
(parse "x") | main | (print under)     # 规则 3，under 还少 k：写 (under k:num t:term) num
```

```
size + 1      # 规则 4：size has no input here: the top level of the program starts with none; ...
```

求值时照常按第 3 节相接：`(parse "x") | (print size)` 里 `size` 拿到一个列表，报 `size takes t:term and gives num; its input here is a list ...`。

步骤位置上单独写的函数没法求值时（顶层开头没有输入，或者它还少别的参数）是它的函数值（第 8 节）：顶层开头单独写 `rewrite`、`show`、`size` 是函数值，`(parse "x") | main | repeat` 是 `num->([term]->[term])->[term]`。参数都写了、只差输入的调用也一样：顶层开头的 `(rewrite_top rewrite)` 是 `term->term` 的函数值，`(print (repeat 2 rewrite) (h 4))`（`(def (h n g:[term]) ...)`）写 `[term]->[term] [term]->[term]`。函数值不能存进没写类型的变量：`t = rewrite` 在顶层开头报 `rewrite gives [term]->[term], a function value: a variable holds one where its type is written, as in t:[term]->[term] = ...`。表达式的位置（数、`term->num`、`[term]->num` 的参数）仍按规则 4：`(filter under)` 报 `under needs parentheses: (under ...); (under k:num t:term) num`。

**`any` 位置**（`print` 的 `x:any...`）接所有的值（数、文本、列表、元组）和函数值。单独写的函数由规则 2、3 定：有输入时求值，写出结果；求不了值时写它的签名。括号里的写法按它给出的东西读：给出列表的调用（也包括写了输入的调用）、括号里的管线给出列表，表达式给出数。函数变量写它的名字和类型（`f:term->num`）。

```
t = ((parse "x + 0") | (union id (parse "y")))
(print (drop_identities t) (t | drop_identities) (t | main | size) ((parse "z") | (print "inner")))   # 写 inner，再写 x, y x, y 3 z
```

"有输入"是静态的，见第 6 节；`def` 函数体和函数类型的参数里总有输入。写了括号的 `(minimal)`、`(h)` 是调用，用在这一步的输入上；没有输入时和单独写的一样报 `... has no input here`。

## 5. 表达式里的隐式输入

表达式在执行到它的那一刻、对这一步的输入求值。表达式里少写了输入的函数取这一步的输入：`(if ((size main) <= 3) p id)` 里的 `main` 是这一步输入的第一个元素。数值参数（`best` 的个数，`def` 的数值参数，如 `repeat`、`repeat_smaller` 的次数）在调用处、对调用时的输入求一次值。

写在函数类型参数里的表达式，是以隐式输入为参数的函数，输入由接它的函数给：

- `term->num`（`filter`、`any`、`all` 的条件）：给每个元素，各自求值。
- `[term]->num`（`if`、`retry` 的条件）：给一个列表，`if` 是这一步的输入，`retry` 是 `a` 的结果。在 `main |` 之后这一步的输入是一个项，条件拿到的也是这个项。

```
t = ((parse "x + y") | (union id (parse "x")))
(print (t | (filter (size <= 1)) | main | size))                      # 1
(print (t | (if (any (size <= 1)) (filter (size > 1)) id) | main | size))  # 3
t | main | (if (size > 1) (print "one term after main") id)               # 写 one term after main
```

```
t = ((parse "x + y") | (union id (parse "x")))
t | (if (size > 1) empty id)    # size takes t:term and gives num; its input here is a list ...
```

函数体是读隐式输入的表达式的 `def`（`(def (under k) size <= k)`），像内置的数值函数那样取输入，见《[函数定义](functions.md)》 第 8 节。

## 6. 顶层

程序的顶层语句连成**一条序列**，依次是它的步骤。

- **开头没有输入**（不是空列表）。在还没有值的时候，要数或项的地方写了读输入的函数（`(print (size main))`、`(minimal)`、`(h)`），检查时报 `... has no input here: the top level of the program starts with none; ...`；写在步骤位置、只差输入的调用是函数值（第 4 节）：

  ```
  (print "hello")                  # 写 hello，程序没有值
  ```

  ```
  (rewrite_top rewrite)            # 参数都写了、只差输入：term->term 的函数值，是程序的值
  ```

  单独写的函数名和函数变量在这里是函数值（第 8 节）：`rewrite` 单独一条语句时是程序的值；`size | double` 报 `size got 0 of its 1 argument, so it gives term->num; double takes n:num`。

  ```
  split_runs = (vars main) * 3     # main has no input here: ...
  ```

- **每条语句接着前一条给出的值走**：前面的某一步给出了值，后面的语句就有输入；以值开头的语句（`(parse s)`、列表变量）从那个值开始。赋值把输入原样传下，所以只有赋值的语句之后仍然没有输入：`u = (parse "x") | (print size)` 写的是 `size` 的签名。

  ```
  (parse "x + y") | main
  (print size)        # 3
  show                # 程序的值：(x + y)
  ```

- **程序的值**是最后一步给出或传下的值：最后一步是 `print`、`assert` 时是传下的值；最后一步是赋值时，以及从没有一步给出过值时，程序没有值。

  ```
  (parse "x") | (print "a")     # 写 a，程序的值是 [x]
  ```

  ```
  (parse "x") | k = 5           # 程序没有值
  ```

## 7. 元组

- 元组的各位置按第 4 节读：位置要函数类型时是函数值；这一步有输入时用在输入上，几个位置用的是同一个输入；没有输入时是函数值。
- 元组和数、文本一样在步骤之间传：没有值的步骤把它原样传下；`|` 后面不用输入的元组丢掉前一步的值，同第 2 节。
- 给出元组的一步后面，`(tuple.index i)`（`i` 是写出来的数）取那个位置，最后一个参数取同一种元组的函数把元组作为它的输入；别的读输入的步骤照接点规则取它，接不上时报错，写出两边；不读输入的步骤给出自己的值（`(1, 2) | 3` 给出 3）。

```
(def (mk n) (n + 1, n))
(def (swap t:(num, num)) ((tuple.index 1 t), (tuple.index 0 t)))
(def (sum t:(num, num)) (tuple.index 0 t) + (tuple.index 1 t))
(def (pair n:num g:[term]) (g, n))
(print (size, 1))                                   # (term->num, 1)
(print ((parse "x + y") | main | (size, mul)))       # (3, 0)
(print ((mk 2) | (print "a") | swap) ((3, 4) | sum)) # 写 a，再写 (2, 3) 7
(parse "x + y") | (pair 4) | (tuple.index 0) | main | show # (x + y)
```

```
(def (pair n:num g:[term]) (g, n))
(parse "x") | (pair 3) | main     # (pair 3) gives ([term], num); main takes g:[term]
```

元组的写法、类型、`index`、拆开绑定和取元组的函数见《[元组](tuples.md)》。

## 8. 部分应用

**规则**：每一步都求值。写出的参数从左往右填参数，这一步的输入填最后一个参数；填不满时，这一步的值是剩下的参数组成的**函数值**，剩下的参数保持原来的顺序。这个值照常往下传，只有下一步接不上时才报错。

- `(def (f1 x:num p:[term]->[term] g:[term]) g | p | (print x))`：`a | (f1 3)` 里 3 填 `x`，`a` 填 `g`，给出 `([term]->[term])->[term]`；`a | f1` 给出 `num->([term]->[term])->[term]`；顶层开头没有输入时 `(f1 3)` 给出 `([term]->[term])->[term]->[term]`（两个参数 `[term]->[term]` 和 `[term]`，给出 `[term]`）。
- 内置函数一样：`(parse "x") | (repeat 2)` 是 `([term]->[term])->[term]`；`(if mixed)` 少了 `a` 和 `b`，给出 `([term]->[term])->([term]->[term])->[term]`。
- 内置函数按名字读的列表参数（`(label r)` 的 `r`）、`TYPE...` 的参数在解析时就要写出，不能留给函数值；少写它们仍按个数报错。表达式的位置（数值函数的参数、条件）不做部分应用。
- 管线可以以函数值结束（顶层语句、括号里的管线、`def` 的函数体），程序的值也可以是函数值；函数值只能存进写了类型的局部变量（`k:([term]->[term])->[term] = ((parse "x") | (repeat 2))`）。

**函数类型**有任意个参数，每个参数可以是数、项、列表、文本、元组或函数，结果可以是这些或 `term?`：`num->([term]->[term])->[term]`、`text->[term]`、`(num, num)->num`、`(text->[term])->[term]`。参数的个数是类型的一部分：`A->B->C` 取 `A` 和 `B` 两个参数，给出 `C`；结果是函数时写在括号里，`A->(B->C)` 只取 `A`，给出 `B->C` 的函数值。两者是不同的类型，不能互相给。

**给出函数值的 `def`**：函数体给出函数值时，这个值就是函数的结果，签名的结果写成那个函数类型。`(def (f1 x:num p:[term]->[term] g:[term]) g | p | (print x))` 之后：

- `(def (h x) (f1 x))` 的签名是 `(h x:num g:[term]) ([term]->[term])->[term]`，类型是 `num->[term]->(([term]->[term])->[term])`；`a | (h 5)` 给出 `([term]->[term])->[term]`。
- `(def (h2 g:[term]) g | (f1 3))` 的类型是 `[term]->(([term]->[term])->[term])`；`a | h2` 填 `h2` 自己的最后一个参数 `g`，给出 `([term]->[term])->[term]`；`a | h` 填 `h` 的 `g`，给出 `num->(([term]->[term])->[term])`。
- 得到的函数值照同样的规则再用：`(def (use3 f:num->(([term]->[term])->[term])) (f 9) | use)` 里 `(f 9)` 填满 `f` 的参数，给出 `([term]->[term])->[term]`，交给 `use`。
- 这样的 `def` 是自己的一次运行，不能是 `@inline`（`a function that gives a function value is a run of its own, so it cannot be @inline`），也不能带 `@timed`。
- 写类型时照样加括号：`k:num->[term]->(([term]->[term])->[term]) = h`、`(def (use6 f:[term]->(([term]->[term])->[term]) g:[term]) ...)`；签名、`print` 和报错里写出的类型也带着括号，读回来是同一个类型。

**怎样用函数值**，规则和调用函数一样：

- 下一步的输入接它：`(parse "x + 0") | (f1 3) | f2`，`f2` 的最后一个参数是 `h:([term]->[term])->[term]`。
- 带参数调用存函数值的参数或变量：`(h drop_identities)`；参数从左填，少写时这一步的输入填最后一个，还剩的就是新的函数值：`k:([term]->[term])->[term]->[term] = (h 2)` 给 `h:num->([term]->[term])->[term]->[term]` 填了 `num`，`(parse "x + 0") | (k drop_identities)` 再填 `[term]->[term]`，输入填最后的 `[term]`，这才调用 `f1`。
- 传给函数类型的参数：`(call2 f1)`、`(call2 (f1))`，`call2` 取 `h:num->([term]->[term])->[term]->[term]`。这种参数位置（参数不止一个，参数不是项和列表，或者结果是函数）没有隐含的输入，写的就是那个函数值；只取一个项或列表、结果不是函数的函数类型（`[term]->[term]`、`term->num`）照第 5 节读成对输入的函数。
- 单独写在步骤位置时，输入填最后一个参数：`x | h`。

**接不上时**报错写明那次调用给了几个参数：

```
(def (f1 x:num p:[term]->[term] g:[term]) g | p | (print x))
(def (f2 g:[term]) g)
(parse "x") | (f1 3) | f2     # f1 got 2 of its 3 arguments, so it gives ([term]->[term])->[term]; f2 takes g:[term]
```

`def` 给出的函数值接不上时，报的类型带着括号；参数个数不同的函数类型也接不上：

```
(def (h x) (f1 x))
(parse "x") | h | f2          # h got 1 of its 2 arguments, so it gives num->(([term]->[term])->[term]); f2 takes g:[term]
(parse "x") | (h 1) | f2      # (h 1) gives ([term]->[term])->[term]; f2 takes g:[term]
w:num->[term]->([term]->[term])->[term] = h   # w holds num->[term]->([term]->[term])->[term]; h is num->[term]->(([term]->[term])->[term])
```

```
(parse "x") | (best 1 repeat)    # repeat got 1 of its 3 arguments, so it gives num->([term]->[term])->[term]; best takes p:[term]->[term]...
```

输入填的是最后一个参数，类型不对也报错：`parse | (mix 1 (2, 3))`（`mix` 的最后一个参数是元组）报 `parse got 0 of its 1 argument, so it gives text->[term]; mix takes t:(num, num)`。

**推断**：没写类型的参数带着参数调用时（`(def (k h) (h 3 drop_identities))`），写出的参数就是它的全部参数，类型按写法定（数、文本、元组、列表变量，步骤是 `[term]->[term]`），结果由这一步所在的位置定，所以 `h` 是 `num->([term]->[term])->[term]`；传给函数类型的参数时取那个参数的类型（`(def (k2 h) (call3 h))`，结果是函数的类型也一样：`(def (k6 f g:[term]) g | (use6 f))` 的 `f` 是 `[term]->(([term]->[term])->[term])`）。

**运行时**：函数值是"一次调用加上已经填了的参数"（`eval::Closure`，填了的参数在它的 `Lex::given` 里）。参数都填上时，调用读 `Slot::Given(k)` 取第 `k` 个参数，直接传值，不经过任何变量。一个元组或函数值作为下一步调用的最后一个参数时也这样直接传。

这一节的例子在 `tests/lang/eval-partial.pipe` 里运行。
