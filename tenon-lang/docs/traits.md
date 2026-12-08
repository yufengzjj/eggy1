# trait 和实现

**trait** 声明一组函数（**方法**），对一个类型参数写出它们的签名；**实现**（`impl`）给一个类型写出这些方法。调用方法时，用哪个实现由检查按参数的类型定下，运行时不按值查类型。用到方法的 `def` 不必知道具体的类型：它的签名带一个**约束**（`where a: pretty`），由推断推出，程序不写；调用它的地方再按那里的类型定下实现。

```
(trait (pretty a)
  (pretty x:a) text)

(impl (pretty num)
  (def (pretty x) "a number"))

(impl (pretty a?)                         # a? 即 (opt a)
  (def (pretty x) x |> (case (some v) (pretty v) none "none")))

(def (twice x) (pretty x) |> (pretty))     # 错误：text 没有 pretty 的实现（第 6 节）
(def (show_it x) (pretty x))              # (show_it x:a) text where a: pretty

(show_it (some 3))                        # "a number"
(some 3) |> pretty                         # 同上
```

语言自己的 trait `eq`（`==` 是它的方法）、`ord`（`<`、`<=`）、`arith`（`+ - * /` 和前缀的 `-`）和 `show`（`print` 照它写出值）见第 7 节，`@derive` 见第 8 节。这一节的例子在 `tests/lang/parse-trait.tn`、`infer-trait.tn`、`eval-eq.tn`、`eval-ord-arith.tn` 和 `tenon-lang/tests/lang/eval-trait.tn` 里运行。本文件的例子都先写《[求值](evaluation.md#choosing)》 第 3.2 节的那组接点定义，和 `(def (inc n:num) n + 1)`。

<a id="trait"></a>
## 1. trait 的写法

```
(trait [@ROLE] [@rust PATH] (NAME a)
  METHOD
  ...)
METHOD := [@pure] [@rust RNAME] (MNAME PARAM:TYPE ...) RESULT
```

- trait 是顶层的一项，任何源都可以写。头 `(NAME a)` 写 trait 的名字和它的**参数**：一个小写字母（`eg: the parameter of a trait is one letter, as in (eg a); found (eg a b)`）。
- 后面是一个或多个**方法**，每个照 `extern` 的写法写出签名（《[语言的模块](std.md#declarations)》 第 1 节）：每个参数写类型，结果写在后面；方法都给出一个值，没写结果报 `m: a method gives a value: write its type after (m ...)`。类型里可以写 trait 的参数和任何程序能写的类型；别的字母报 `unknown type b in (trait (eg a) ...)`。`TYPE...` 不能写。参数和结果可以是函数类型，规则同 `extern`。
- 头前的 `@ROLE` 只写在登记的源里（第 7 节）。方法的属性只有 `@pure`（写在签名前，见第 5 节）；别的报 `a method is @pure or has no attribute; found @inline`。
- **`@rust`**：登记的源给 trait 写 `@rust PATH`，是这个 trait 在 Rust 里的 trait 的路径，约束了 `extern` 的宿主函数收它的实现的字典（《[宿主怎样登记](host.md#dictionaries)》 第 3 节）；方法名不是 Rust 的名字（运算符的符号）时，方法前写 `@rust RNAME` 给出它在 Rust trait 里的名字，别的方法就用自己的名字：`(trait @equality @rust tenon_lang::std::num::Eq (eq a) @pure @rust eq (== x:a y:a) num)`。约束了某个 `extern` 的 trait 要写它（`install` 查）；写了 `@rust PATH` 时每个方法都要有 Rust 的名字（`trait eq: == is no Rust name: write @rust NAME before the method`），没写时方法不能写 `@rust`（`trait eq: == has a Rust name, and the trait no @rust PATH`）。程序的 trait 不写（`trait eg: @rust is written only in the sources the language and the host register`）。`--show-builtins` 和程序读到的 trait 项不写 `@rust`。
- 至少一个方法（`trait eg has no methods: write (trait (eg a) (METHOD PARAM:TYPE ...) RESULT)`）。方法名是名字（`pretty`、`size_of`），不能重复（`eg has two methods named m`）。
- trait 的参数和程序别处写的字母无关：这一项之外没有类型变量（《[词法和语法](syntax.md#types)》 第 4 节）。

<a id="trait-names"></a>
### 1.1 trait 名和方法名

- **trait 名是类型名**，同别名（《[和类型、case 和类型别名](sums.md#aliases)》 第 2 节）：属于定义它的模块，和函数、变量、模块名分开；查找同别名：不带模块的 `pretty` 在本模块和打开的模块里找，几个模块都有时报歧义，写 `m.pretty`。一个模块里 trait 和别名不同名（`pretty is defined in module m as a type and as a trait`），一个 trait 不定义两次（`trait pretty is defined twice in module m`），不能和外部类型、`num`、`text` 同名（`trait num has the name of a type`）。
- **方法是所在模块的函数**：`(trait (pretty a) (pretty x:a) text)` 写在模块 `m` 里就定义了函数 `m.pretty`，签名是 `(pretty x:a) text where a: pretty`。查找、全名、打开、歧义、打印同别的函数（《[名字和模块](modules.md#lookup)》 第 4 节）；一个模块里方法和函数、变量、`def`、标签互不同名（`m is defined in module m as a method of other and as a method of eg`、`m is defined in module m as a tag of maybe and as a method of eg`，`def` 用方法的名字报 `def (m x): m is a method of eg; impls give it, not a definition`）；方法不能重新定义（`pretty is a method of pretty; impls give it, not a definition`）。trait 名和方法名可以相同，因为类型名和函数名分开。
- trait 写在用到它的项（方法的调用、`impl`）之前：`(trait ...)` 之后的每一项都排在它后面读，同别名。

<a id="impl"></a>
## 2. 实现（impl）

```
(impl (TRAIT TYPE)
  (def (MNAME PARAM ...) BODY)
  ...)
```

- `impl` 是顶层的一项，任何源都可以写。头 `(TRAIT TYPE)` 写 trait 和实现它的类型。`TYPE` 是一个类型构造子带各不相同的字母：`num`、`text`、外部类型 `(table k v)`（测试登记的），别名 `result`、`(list a)`、`(opt a)`（写作 `a?`，两种写法是同一个头），列表 `[a]`。不能是 `(opt num)`、`(table a a)`、单独的字母、函数类型或元组：`the type of an impl is a type with distinct letters as its parameters, as in (opt a); found (opt num)`。字母只在这一项里有意义。
- 后面是 trait 的每个方法恰好一个实现，写成 `def`：名字是方法名，参数个数同方法的签名，没有属性，只有前缀的方法写 `@prefix`（`(def @prefix (- x) ...)`）。参数的类型是方法的签名代入 `TYPE` 之后的类型（`(impl (pretty (opt a)) ...)` 里 `(pretty x)` 的 `x` 是 `(opt a)`）；函数体照这个签名检查，同重新定义的 `def`（《[函数定义](functions.md#redefinition-recursion)》 第 6 节），要给出方法的结果类型。函数体不能把 `TYPE` 的字母定成具体的类型（`the body of pretty takes num?, where pretty in (impl (pretty (opt a))) takes a?`）。缺一个方法报 `(impl (pretty (opt a))) has no pretty: write (def (pretty x) ...)`（缺前缀的方法时 `(impl (arith money)) has no -: write (def @prefix (- x) ...)`）；不是方法的报 `k is no method of pretty; its methods: pretty`；写两次报 `(impl (pretty (opt a))) writes pretty twice`；参数个数不对报 `def (m x y) in (impl (eg num)): m takes 1 argument: (m x:num) num`；写出的类型不同报 `def (m x) in (impl (eg num)): parameter x:text is num in (impl (eg num))`；带属性报 `def (m x) in (impl (eg num)): the def of a method has no attributes`。
- 这些 `def` 不是模块的名字，只能经过方法调用。函数体里的名字照所在的源查找，可以调用别的 `def`、方法（也包括这个 trait 的方法，在别的类型或同一个类型上：递归的类型的实现这样调用自己）。
- 登记的源里方法也可以写成 `extern`（函数体在 Rust 里）：`(extern @pure (MNAME PARAM:TYPE ...) RESULT [where ...])`，类型里的字母是 `TYPE` 的字母，签名要是方法的签名代入 `TYPE` 之后的样子，参数名可以不同；`where` 写它要的这些字母的实现（第 3 节）。Rust 的实现按全名 `MODULE.(TRAIT TYPE).MNAME` 找（测试登记的 `table.(weighted (table k v)).weight`）。别处报 `extern declarations are only read from the sources the language and the host register`。
- **结构化的实现**：登记的源可以在 `impl` 之后、头之前写 `@structural`：`(impl @structural (eq num) (extern ...))`，声明这个实现等价于按值的载体比较、写出（`word` 是同一个数、十进制，`float` 是 IEEE 754 的 `==`（`NaN` 不等于任何值，`0.0` 等于 `-0.0`）、Rust 的 `{:?}`，`str` 是同一段文本、原样，`seq` 逐个元素，外部值按 `Foreign::same`、`Foreign::show`，`X?` 和别的和类型按标签和带的值），所带的字母的实现也是结构化的时候成立（`(impl @structural (eq [a]) ...)`）。核心照这个标注走快路（第 7 节），不检查它是否属实，那是登记它的库的保证。只能标在 `@equality` 或 `@display` 的 trait 的实现上（`(impl (ord num)): @structural marks an implementation of a trait @equality or @display, ...`），方法要是 `extern`（`@structural marks an implementation whose method is an extern`）；别的属性报 `unknown attribute @fast; known: @structural`。程序写不出 `extern`，所以只有登记的源能标；没有标注的实现都不是结构化的。
- **实现的上下文**：实现可以要它的字母有别的 trait 的实现，如 `(impl (pretty (opt a)))` 的函数体调用 `(pretty v)`，`v` 的类型是 `a`，所以要 `a: pretty`。上下文由方法的函数体推出（`extern` 的方法由它的 `where` 给出），程序不写；用这个实现时，字母代入的类型也要有那些实现。
- **一致性**：
  - `impl` 只能写在 trait 所在的模块，或类型所在的模块（别名所在的模块、登记外部类型的源的模块）；`[X]` 是模块 `list` 的外部类型 `array`，它的实现写在 trait 所在的模块或 `list`（语言的 `(impl (eq [a]) ...)`、`(impl (show [a]) ...)` 写在 trait 所在的 `num`、`io`）；`X?` 是模块 `opt` 的别名，它的实现写在 trait 所在的模块或 `opt`（语言的 `(impl (eq a?) ...)`、`(impl (show a?) ...)` 写在 trait 所在的 `num`、`io`）；`num`、`text` 是外部类型，它们的模块是声明它们的 `num`、`io`。别处报 `(impl (sized text)) is written in module program; an impl is written in the module of sized (sized) or of text (io)`。
  - 一个 trait 对一个类型只有一个实现。和类型按结构比较，两个模块的结构相同的别名是同一个类型，所以这条对程序读入的**所有模块**的实现查：读入一个 `impl` 时，同一个 trait 已有的实现的类型和它的类型能是同一个类型就报 `pretty (maybe a) is implemented in program and in opt2: one impl for a type`。结构同 `X?` 的别名就是 `X?`，所以有语言给 `a?` 的实现，不能再写或 derive：`eq (maybe a) is implemented in num and by @derive in program: one impl for a type`。
  - 实现在读入它的程序里处处起作用，不管它的模块打开没有：实现不是名字，找到的只有一个。
- 同一个源里 `impl` 和 `def` 的先后不影响什么：约束在整个源读完后一起定下（第 4 节）。`impl` 要写在它的 trait 之后。
- 打印程序时，程序的 trait 和 `impl` 照写下的样子写在别名之后、`def` 之前。

<a id="constraints"></a>
## 3. 约束（where）和签名

- 调用一个方法要它的 trait 对那个类型的实现：`(pretty 3)` 要 `pretty num`。类型在检查时定下，所以实现也在检查时定下；没有实现是检查错误（第 6 节）。
- 方法的参数是 trait 的参数时，它是类型变量（《[求值](evaluation.md#choosing)》 第 3.2 节）：`[num] |> pretty` 同 `[num] |> id`，有 `apply` 和 `map` 时两个一样具体，要写出类型（`(pretty l)`）。别的参数、调用的各种写法（写出最后一个参数、由上一步的输出填入、单独写的名字、部分应用、函数类型的位置）都同别的函数。
- **约束**：一个 `def` 在自己签名的类型变量上调用方法（直接，或经过别的带约束的函数），推出的签名带上这个约束，写在结果后面：

  ```
  (def (show_it x) (pretty x))                 # (show_it x:a) text where a: pretty
  (def (pair_it x y) ((pretty x), (pretty y))) # (pair_it x:a y:b) (text, text) where a: pretty, b: pretty
  ```

  一个变量要几个 trait 时用 `+` 连起：`where a: pretty + size_of`。变量按签名里第一次出现的先后，trait 按名字。调用 `show_it` 的地方照那里的类型定下实现，所以约束是签名的一部分：列出声明和打印程序时 `def` 的注释、报错里附的签名都写出它（约束在源读完后定下：读一个源时某一项出了错，它后面不用到出错的项的那些项照样读完，它们的错误不报，约束照读到的定下，再写出这个错误，所以附的签名也带约束，后面的 `impl` 给的也在内）。函数值不能打印（《[函数定义](functions.md#function-values)》 第 8 节），看签名用工具；测试里用 `# expect signature show_it: (show_it x:a) text where a: pretty`。`def` 的头照旧不写含类型变量的类型，所以也不写约束；读回来再推一遍得同一个签名。
- 约束只在类型变量上：要的实现在具体的类型上时（`(pretty (some x))` 里 `a?` 的实现），换成那个实现的上下文代入后的约束（`a: pretty`）。
- 互相调用的 `def`（同一组）一起推出约束：组里的调用者带上被调者在共有的变量上的约束。
- `@inline` 的 `def` 是宏，在调用处检查，它用到的方法的约束算在调用处，宏没有约束。
- **登记的源**里 `extern` 声明（`impl` 的方法和别的内置函数）可以在结果后写约束（`(extern @pure (weight t:(table k v)) num where k: weighted)`、`(extern @pure (distinct l:[a]) [a] where a: eq)`）。登记的源的 trait 在读它们的 `extern` 声明之前就读好，所以 `where` 可以写任何登记的源的 trait（本模块的、每个程序打开的模块的，或写全名）。实现的宿主函数把这些实现的字典作为泛型的类型参数收下（每个约束一个 `&E`，`E` 是 trait 的 `@rust` 给出的 Rust trait，按签名写约束的次序；进程里是 `RunDict`，《[宿主怎样登记](host.md#dictionaries)》 第 3 节），照 Rust 调用它们的方法（`eq.eq(cx, a, b)`）。程序不写约束，写了报 `a program writes no constraints: the check gives them`。
- **重新定义**一个带约束的 `def`（《[函数定义](functions.md#redefinition-recursion)》 第 6 节）时，新的函数体只能要原来签名里有的约束（可以更少）：之前读好的调用按原来的约束传实现。多要的报 `f is defined before as (f x:a) text where a: pretty; a later definition replaces it only with the same signature, not (f x:a) text where a: pretty + size_of`。

<a id="when"></a>
## 4. 什么时候定下、歧义

- 类型照常在每一项（或互相调用的一组 `def`）读的时候推出；约束在**一个源读完之后**一起定下：这个源的每个 `def` 的约束、每个 `impl` 的上下文。所以同一个源里，一个 `impl` 的函数体可以调用后面才定义的 `def`，那个 `def` 又可以在别的类型上用这个 `impl`。
- 程序的顶层语句不推广：约束在检查整个程序时定下，这时每个类型都要定下。
- **歧义**：要的实现落在一个什么都定不下的类型上，是检查错误，没有默认：在 `def` 里是签名里没有的类型变量，在顶层是没有定下的类型。没有例外。

  ```
  (pretty none)                     # pretty needs pretty for a type nothing tells: write the type of a parameter, as in x:TYPE
  (def (f g) g |> (if ((pretty empty) == "") id id))   # 同上，在 f 里：empty 的元素的类型定不下
  ```

<a id="pure"></a>
## 5. `@pure` 的方法

带 `@pure` 的方法，每个实现都要是纯的（《[求值](evaluation.md#model)》 第 0 节）：`def` 的函数体要纯（只读全局变量、元组、运算符、`@pure` 的函数和纯的 `def` 的调用），`extern` 要带 `@pure`；不纯报 `(impl (pretty num)): pretty is @pure in pretty, and its body is not pure`。所以方法的调用按方法的声明判断纯不纯，不管用哪个实现。

<a id="errors"></a>
## 6. 检查时的错误

| 情形 | 报错 |
|---|---|
| trait 的头 | `eg: the parameter of a trait is one letter, as in (eg a); found (eg a b)` |
| 方法签名里的类型、没写结果 | `unknown type b in (trait (eg a) (m x:b) num)`、`m: a method gives a value: write its type after (m ...)` |
| 方法的属性、重复、没有方法 | `a method is @pure or has no attribute; found @inline`、`eg has two methods named m`、`trait eg has no methods: ...` |
| trait 名冲突、重复 | `maybe is defined in module program as a type and as a trait`、`trait eg is defined twice in module program`、`trait num has the name of a type` |
| 方法名冲突、重新定义 | `m is defined in module program as a method of other and as a method of eg`、`def (m x): m is a method of eg; impls give it, not a definition` |
| 未知的 trait | `unknown trait egg; did you mean eg?` |
| `impl` 的类型 | `the type of an impl is a type with distinct letters as its parameters, as in (opt a); found (opt num)` |
| `impl` 写的模块 | `(impl (sized text)) is written in module program; an impl is written in the module of sized (sized) or of text (io)` |
| 一个类型两个实现 | `sized (maybe a) is implemented in optsized and in program: one impl for a type` |
| 方法缺、多、重复 | `(impl (eg num)) has no n: write (def (n x) ...)`、`k is no method of eg; its methods: m`、`(impl (eg num)) writes m twice` |
| 方法的 `def` | `def (m x y) in (impl (eg num)): m takes 1 argument: (m x:num) num`、`... parameter x:text is num in (impl (eg num))`、`... the def of a method has no attributes`、`def (pretty x) in (impl (pretty (opt a))): the body of pretty takes num?, where pretty in (impl (pretty (opt a))) takes a?` |
| `@pure` 的方法不纯 | `(impl (sized num)): size_of is @pure in sized, and its body is not pure` |
| 没有实现 | `def (f x): pretty: text has no pretty: write (impl (pretty text) ...)`、`pretty: num? has no pretty: write (impl (pretty a?) ...)`、`pretty: [num] has no pretty: write (impl (pretty [a]) ...)` |
| 函数类型、元组 | `pretty: num->num has no pretty: function values have no impls`、`pretty: (num, num) has no pretty: a tuple has no impls`（`eq`、`ord`、`show` 的元组见第 7 节） |
| 写出的值、比较的值、运算符的操作数没有实现 | `print writes (a 1): t has no show: write (impl (show t) ...)`、`the program writes its value inc (the program starts with no previous output): num->num has no show: function values have no impls`、`(a 1) == (a 1): t has no eq: write (impl (eq t) ...)`、`distinct: t has no eq: write (impl (eq t) ...)` |
| `@derive` | `@derive takes eq, ord or show; found pretty: write (impl (pretty (maybe a)) ...)`、`(maybe a) derives eq twice`、`cannot derive eq for budget: plain has no eq: write (impl (eq plain) ...)`、`unknown attribute @derived of a type; known: @derive @postfix @default` |
| 歧义 | `pretty needs pretty for a type nothing tells: write the type of a parameter, as in x:TYPE`（`(pretty none)`） |
| 重新定义多出约束 | `def (f x): f is defined before as (f x:a) text; a later definition replaces it only with the same signature, not (f x:a) text where a: pretty` |
| 程序写约束 | `a program writes no constraints: the check gives them` |

都在检查时报，求值不出错。

<a id="builtin-traits"></a>
## 7. 语言的 trait：`eq`、`ord`、`arith` 和 `show`

语言的源声明四个 trait，每个程序都看得见（模块 `num`、`io` 都是打开的）：

```
(trait @equality (eq a) @pure (== x:a y:a) num)   # 模块 num：x 等于 y 时为 1
(trait @order (ord a)                       # 模块 num：x 在 y 之前、x 在 y 之前或等于 y 时为 1
  @pure (< x:a y:a) num @pure (<= x:a y:a) num)
(trait (arith a)                            # 模块 num：x 加、减、乘、除 y，0 减 x
  @pure (+ x:a y:a) a @pure (- x:a y:a) a @pure (* x:a y:a) a @pure (/ x:a y:a) a @prefix @pure (- x:a) a)
(trait @display (show a) @pure (show x:a) text)   # 模块 io：x 写成的文本
```

源里还给每个写了 `@rust`（第 1 节）：Rust trait `tenon_lang::std::num::Eq`（方法 `eq`）、`tenon_lang::std::num::Ord`（`lt le`）、`tenon_lang::std::num::Arith`（`add sub mul div neg`）、`tenon_lang::std::io::Show`（`show`）。

- **角色的属性**：`@equality`、`@order`、`@display` 告诉核心这个 trait 担任的角色：`@equality` 的方法是比较（`distinct`、`==` 的元组规则、结构化的比较），`@order` 的是先后，`@display` 的是 `print` 和程序的值的写出；元组的规则和 `@derive` 只对这三个。核心按属性找它们，不按名字。属性写在 `trait` 之后、头之前，每个 trait 至多一个（`trait eq has one role; found @equality and @order`），每个属性至多一个 trait 有（`@equality is declared on eq and on eq2: one trait has it`），方法要合这个角色：`@equality` 的 trait 只有一个方法、是两个参数类型的值给出一个载体为 `word` 的类型（std 的是 `num`）的运算符，`@order` 的恰好有两个这样的方法（先是“在前”，再是“在前或相等”），`@display` 的只有一个方法、取一个参数类型的值给出一个载体为 `str` 的类型（std 的是 `text`），不合时报 `trait NAME: @order is on a trait whose methods are (== x:a y:a), or (< x:a y:a) and (<= x:a y:a), giving a type carried as word, or (show x:a) giving one carried as str`（三个角色同一段话）；核心只看载体，不按名字认结果的类型，元组的规则和 `@derive` 的结果是 trait 声明的那个类型；别的属性报 `unknown attribute @hash; known: @equality @order @display`。这些是读登记的源时的错误；程序的 trait 不能写属性（`trait same2: @equality is written only in the sources the language and the host register`）。

- **运算符是方法**：`==`、`<`、`<=`、`+ - * /` 和前缀的 `-` 是这些 trait 的方法，只写成中缀或前缀（`a == b`、`a <= b`、`-a`、带模块 `a num.< b`），不按名字写成调用；程序的 trait 也能用运算符名作方法名，写出来要有看得见的声明（《[词法和语法](syntax.md#fixity)》 第 7 节），写在操作数前的方法标 `@prefix`。`!= > >=` 不是方法，是模块 `num` 的 `@inline` 定义（《[表达式](expressions.md#operators)》 第 1 节），所以一个类型有 `ord` 就有 `> >=`，有 `eq` 就有 `!=`。`ord` 没有超类：有 `ord` 不要求有 `eq`。
- **`eq`**：两边要是同一类型（`"x" == 3 compares text and num`），同其他 trait 的方法，没有例外：一边是 `X?`、另一边是 `X` 也是类型不同（`o == 3 compares num? and num: write (else D o)`），和类型的值也一样（`(some (some 1)) == (some 1)` 报两边的类型不同）。
- **`show`** 的方法 `show` 是普通的函数：`(show x)`、`x |> show`。它的参数是类型变量，所以列表交给它时 `apply` 和 `map` 一样具体，`[num] |> show` 报 `show gets [num] by @junction apply and @junction map alike: write the type it takes`（《[求值](evaluation.md#choosing)》 第 3.2 节）；整个列表的文本写 `(show l)`（`[1, 2]`），每个元素的文本给元素类型的参数写函数（`(def (txt n:num) (show n))`，`l |> txt`）。`(list.index 0) |> show` 给出 `text`（none 写成 `none`）。
- **实现**：

  | 类型 | `eq` | `ord` | `arith` | `show` | 写在 |
  |---|---|---|---|---|---|
  | `num` | 同一个数 | 从小到大 | 《[表达式](expressions.md#arithmetic)》 第 2 节的回绕算术 | 十进制 | `core/num.tn`、`core/io.tn` |
  | `f64` | IEEE 754 的 `==`（`nan` 不等于任何值，`0.0` 等于 `-0.0`） | 从 `-inf` 到 `inf`，`nan` 和谁都比不出先后（`<`、`<=` 都是 0） | IEEE 754 | 能读回同一个值的最短的文本（《[语言的模块](std.md#io)》 第 6 节） | 同上 |
  | `u8 u16 u32 i8 i16 i32 i64` | 同一个数 | 从最小的值（有符号的从最负的）起 | 模 2^n 回绕，`/` 向 0 截断、除以 0 得全 1 | 十进制，负数带 `-` | 结构化的 `eq` |
  | `f32` | 同 `f64` | 同 `f64` | IEEE 754，单精度舍入 | 能读回同一个 `f32` 的最短的文本 | 同上 |
  | `text` | 同一段文本 | 逐个字节的字典序，前缀在前 | 没有 | 原样 | 同上 |
  | `[a]` | 长度相同、逐个位置按 `a` 的相等，要 `a: eq` | 没有 | 没有 | `[x, y, ...]`，要 `a: show` | 同上 |
  | `a?`（`opt` 的别名，结构相同的别名也是） | 都是 none 为相等，一个是 none 不等，否则按 `a` 的，要 `a: eq` | 没有 | 没有 | 值照 `a` 的写，none 写 `none`，要 `a: show` | 同上 |
  | 元组 | 语言的规则：每个位置的类型有 `eq` 时有，逐个位置比 | 语言的规则：每个位置的类型有 `ord` 时有，逐个位置看：`<` 成立的位置给出 1，`<=` 不成立的（在后，或比不出先后，如 `nan`）给出 0，否则看下一个；到头时 `<` 给出 0、`<=` 给出 1（`(nan, 1) < (nan, 2)` 是 0，同 Rust 的元组） | 没有 | 同样，写成 `(a, b, ...)` | 无 |
  | 宿主的外部类型 | 登记它的源写的实现（可以没有） | 同左 | 同左 | 同左 | 登记它的源 |
  | 别名 | `@derive eq` 或写出的 `impl` | `@derive ord` 或写出的 `impl` | 写出的 `impl` | `@derive show` 或写出的 `impl` | 别名所在的模块 |
  | 函数类型 | 没有，也写不出 | 没有 | 没有 | 没有 | — |

  元组的位置个数不定，写不成有限个 `impl` 项，所以是语言的一条规则；只对 `eq`、`ord`、`show`，程序的 trait 照旧没有元组的实现（`a tuple has no impls`）。`core/num.tn`、`core/io.tn` 各写一行注释说明它。列表、`X?` 先没有 `ord`；`arith` 有十个数类型的，程序可以给自己的类型写（`(impl (arith money) (def (+ x y) ...) ...)`），要写出全部五个方法，`ord` 的实现写出 `<` 和 `<=`（缺 `<=` 报 `(impl (ord money)) has no <=: write (def (<= x y) ...)`）。
- **没有实现**：`(type t <a: num>)` 之后 `(a 1) < (a 1)` 报 `(a 1) < (a 1): t has no ord: write (impl (ord t) ...)`，`>`、`<=`、`>=` 同样；`"a" + "b"` 报 `"a" + "b": text has no arith: write (impl (arith text) ...)`。一个操作数是 `X?` 或列表、而另一个是 `X` 或要的实现在 `X` 上有时，提示写出 `X`：`(o < 3)` 报 `o gives num?, where a num is needed: write (else D o)`，在列表上 map 出 `[num]` 的调用报 `inc takes n:num and gives num; here it gets a list: write (inc X), X one element of it`（`((l |> inc) < 3)`）。
- **约束**：只用比较、算术的没写类型的参数，类型由检查给，签名带约束：`(def (lt m n) m < n)` 是 `(lt m:a n:a) num where a: ord`，`(def (add m n) m + n)` 是 `(add m:a n:a) a where a: arith`；字面量定下类型：`(def (inc n) n + 1)` 是 `(inc n:num) num`。
- **用到它们的内置函数**带约束：`(extern @pure (distinct l:[a]) [a] where a: eq)`、`(extern (first p:[a]->[a]... l:[a]) [a] where a: eq)`（"和收到的值不同"逐个元素按 `eq` 比）、`(extern @pure (same r:a? x:a?) num where a: eq)`、`(extern (print x:a...) where a: show)`。它们照约束收实现，写出的实现（不按结构比较的 `eq`）对 `==`、`distinct`、`same`、`first`、列表、`X?`、元组、derive 的和都给出同一个答案。
- **`print`** 的每个实参各有自己的类型：声明里只有最后一个 `TYPE...` 参数用到的类型变量（`print` 的 `a`）在每个实参处各是那个实参的类型（《[语言的模块](std.md#declarations)》 第 1 节），所以 `(print 1 "a" (1, "x"))` 对 `num`、`text`、`(num, text)` 各要一个 `show`；没写实参、写上一步的输出时要那个值的类型的 `show`。每个值照它的类型的 `show` 写出，用空格隔开。
- **程序的值**同样照它的类型的 `show` 写出（运行程序时写到 stdout），所以检查整个程序时要它的类型有 `show`。
- 所以**函数值不能写出**：`print` 和程序的值照值的类型的 `show` 写出（`(extern (print x:a...) where a: show)`），函数类型没有 `show`（同 Haskell 的 `print` 要 `Show`，函数没有）。函数变量、单独写的函数名、部分应用都是函数值，含函数值的列表、元组、`X?`、和类型的值也一样没有 `show`：`(print inc)` 报 `print writes inc: num->num has no show: function values have no impls`，`(print (inc, 1))` 报 `print writes (inc, 1): num->num has no show: function values have no impls`，最后一步给出 `inc` 的程序报 `the program writes its value inc (the program starts with no previous output): num->num has no show: function values have no impls`（《[求值](evaluation.md#bare-names)》 第 4、6 节）。经过类型变量传过去的也在检查时报出：`(def (f x) (print x))` 推出 `(f x:a) where a: show`，之后的 `(f inc)` 报 `f: num->num has no show: function values have no impls`。
- 类型定不下时同第 4 节的歧义，`print` 的参数、程序的值、比较都没有例外：`empty |> distinct` 报 `distinct needs eq for a type nothing tells: ...`，`empty == empty` 报 `empty == empty needs eq for a type nothing tells: ...`，`(print none)`（`none` 是 `a?` 的标签）报 `print writes none needs show for a type nothing tells: ...`。写出类型的写法：给参数写类型的 `def`（`(def (unset x:(opt num)) x)`，`(print (unset none))`），或让别的步骤定下它（`l |> (filter 0)` 在 `l` 是 `[num]` 时是 `[num]`）。
- **运行时**：`eq`、`show` 的实现是**结构化的**（标了 `@structural` 的（第 2 节），derive 的，元组的规则，而且所带的实现也是；derive 的和类型带着自己时（`(type @derive eq nums <nil | cons: (num, nums)>)`、`<leaf | node: [tree]>`），它自己算作结构化的，所以只看所带的别的实现）时，比较和写出只看值的载体，不运行实现的方法：这样的 `==` 检查不给它写实现，按结构比较（`Rhs::Same`）；`distinct`、`same`、`first` 按结构比较，`print` 和程序的值按结构写。别的实现都运行方法。默认不是结构化的，由登记的源标出，核心不按名字认：std 标了十个数类型的 `eq`、`(eq text)`、`(eq [a])`、`(eq a?)`、`(show num)`、`(show text)`；`num` 以外的数类型的 `show`、`(show [a])`、`(show a?)`（值不写标签）没有标，照它们的方法写。检查定下的字典已知、方法的实现是不收字典的 `extern` 时，调用直接运行那个 `extern` 的代码，不经字典（`num` 的 `<`、`<=`、`+ - * /`、前缀 `-` 的代码是字上的有类型宿主函数，进程里经字快路径直接在字上算，《[宿主怎样登记](host.md)》 第 3 节）。

<a id="derive"></a>
## 8. `@derive`

```
(type @derive eq @derive show (maybe a) <nothing | just: a>)
(type @derive eq @derive show (list a) <nil | cons: (a, (list a))>)
```

- 写在别名的项上，`(type` 之后、头之前，每个 `@derive` 后面一个 trait 名；能 derive 的只有带角色（`@equality`、`@order`、`@display`）的 trait，std 里是 `eq`、`ord` 和 `show`（报错列出看得见的这些 trait，`@derive takes eq, ord or show; found pretty: write (impl (pretty (maybe a)) ...)`），一个 trait 写一次（`(maybe a) derives eq twice`）。别名的别的属性报 `unknown attribute @derived of a type; known: @derive @postfix @default`（`@postfix` 见《[和类型、case 和类型别名](sums.md#aliases)》 第 2 节）。
- 生成的实现是普通的 `impl`，写在别名所在的模块，方法的结果是 trait 声明的类型；带的值的类型的实现都是结构化的时，`eq`、`show` 的 derive 的实现也是（第 7 节）：`eq` 在两个值的标签相同、带的值按它的类型的 `eq` 相等时为 1（带的值是元组时照元组的规则）；`ord` 先按标签的名字排（和类型的标签没有先后，所以只能按名字），标签相同时按带的值的 `<`、`<=`（不带值的标签相同时 `<` 是 0、`<=` 是 1）：`(type @derive ord (shape a) <dot | box: a | circle: (a, a)>)` 里 `(box 9) < (circle (1, 1))`、`(circle (1, 2)) < (circle (1, 3))`；`show` 写不带值的标签的名字，带值的写 `(TAG VALUE)`（`(just 3)`、`(cons (1, nil))`，标签只写名字，不写模块），带的值照它的类型的 `show` 写。递归的别名（`list`）带的值里的它自己用这个实现。
- 上下文由带的值的类型推出（同写出的 `impl`，第 2 节）：`(maybe a)` 的 `eq` 要 `a: eq`；带的类型没有实现时报错（`(type plain <p>)` 之后的 `(type @derive eq budget <b: plain>)` 报 `cannot derive eq for budget: plain has no eq: write (impl (eq plain) ...)`）。
- 两个模块里结构相同的别名是同一个类型（《[和类型、case 和类型别名](sums.md#tags)》 第 3 节）：都 `@derive` 同一个 trait 时它们是同一个实现，留先读的那个；一个 derive、一个写出 `impl` 报 `eq (maybe a) is implemented in optderived and in program: one impl for a type`。和 `X?` 结构相同的别名不能 derive `eq`、`show`，语言已给 `a?` 写了（第 2 节）。
- 不写 `@derive` 的别名没有 `eq`、`ord`、`show`：比较它的值报 `(a 1) == (a 1): t has no eq: write (impl (eq t) ...)`，打印报 `print writes (a 1): t has no show: write (impl (show t) ...)`。
- 打印程序时照写下的样子写别名的项（带 `@derive`），生成的实现不另写；列出声明时也不写它们。
