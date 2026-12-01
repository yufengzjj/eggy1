# trait 和实现

**trait** 声明一组函数（**方法**），对一个类型参数写出它们的签名；**实现**（`impl`）给一个类型写出这些方法。调用方法时，用哪个实现由检查按参数的类型定下，运行时不按值查类型。用到方法的 `def` 不必知道具体的类型：它的签名带一个**约束**（`where a: pretty`），由推断推出，程序不写；调用它的地方再按那里的类型定下实现。

```
(type (opt a) <none | some: a>)

(trait (pretty a)
  (pretty x:a) text)

(impl (pretty num)
  (def (pretty x) "a number"))

(impl (pretty (opt a))
  (def (pretty x) x | (case (some v) (pretty v) none "none")))

(def (twice x) (pretty x) | (pretty))     # 错误：text 没有 pretty 的实现（第 6 节）
(def (show_it x) (pretty x))              # (show_it x:a) text where a: pretty

(show_it (some 3))                        # "a number"
(some 3) | pretty                         # 同上
```

这一节的例子在 `tests/lang/parse-trait.pipe`、`infer-trait.pipe`、`eval-trait.pipe` 里运行。

## 1. trait

```
(trait (NAME a)
  METHOD
  ...)
METHOD := [@pure] (MNAME PARAM:TYPE ...) RESULT
```

- trait 是顶层的一项，任何源都可以写。头 `(NAME a)` 写 trait 的名字和它的**参数**：一个小写字母（`eg: the parameter of a trait is one letter, as in (eg a); found (eg a b)`）。
- 后面是一个或多个**方法**，每个照 `extern` 的写法写出签名（《[化简库的内置函数](../lang-lib/builtins.md)》 第 2 节）：每个参数写类型，结果写在后面；方法都给出一个值，没写结果报 `m: a method gives a value: write its type after (m ...)`。类型里可以写 trait 的参数和任何程序能写的类型；别的字母报 `unknown type b in (trait (eg a) ...)`。`TYPE...` 不能写。参数和结果可以是函数类型，规则同 `extern`。
- 方法的属性只有 `@pure`（写在签名前，见第 5 节）；别的报 `a method is @pure or has no attribute; found @timed`。
- 至少一个方法（`trait eg has no methods: write (trait (eg a) (METHOD PARAM:TYPE ...) RESULT)`）。方法名是名字（`pretty`、`size_of`），不能重复（`eg has two methods named m`）。
- trait 的参数和程序别处写的字母无关：这一项之外没有类型变量（《[词法和语法](syntax.md)》 第 3 节）。

### 1.1 名字

- **trait 名是类型名**，同别名（《[和类型、case 和类型别名](sums.md)》 第 2 节）：属于定义它的模块，和函数、变量、模块名分开；查找同别名：不带模块的 `pretty` 在本模块和打开的模块里找，几个模块都有时报歧义，写 `m.pretty`。一个模块里 trait 和别名不同名（`pretty is defined in module m as a type and as a trait`），一个 trait 不定义两次（`trait pretty is defined twice in module m`），不能和外部类型、`num`、`text`、`any` 同名（`trait term has the name of a type`）。
- **方法是所在模块的函数**：`(trait (pretty a) (pretty x:a) text)` 写在模块 `m` 里就定义了函数 `m.pretty`，签名是 `(pretty x:a) text where a: pretty`。查找、全名、打开、歧义、打印同别的函数（《[词法和语法](syntax.md)》 第 3.2 节）；一个模块里方法和函数、变量、`def`、标签互不同名（`m is defined in module m as a method of other and as a method of eg`、`m is defined in module m as a tag of opt and as a method of eg`，`def` 用方法的名字报 `def (m x): m is a method of eg; impls give it, not a definition`）；方法不能重新定义（`pretty is a method of pretty; impls give it, not a definition`）。trait 名和方法名可以相同，因为类型名和函数名分开。
- trait 写在用到它的项（方法的调用、`impl`）之前：`(trait ...)` 之后的每一项都排在它后面读，同别名。

## 2. 实现

```
(impl (TRAIT TYPE)
  (def (MNAME PARAM ...) BODY)
  ...)
```

- `impl` 是顶层的一项，任何源都可以写。头 `(TRAIT TYPE)` 写 trait 和实现它的类型。`TYPE` 是一个类型构造子带各不相同的字母：`num`、`text`、外部类型 `term`、`(table k v)`，别名 `result`、`(opt a)`，列表 `[a]`，`a?`。不能是 `(opt num)`、`(table a a)`、单独的字母、函数类型或元组：`the type of an impl is a type with distinct letters as its parameters, as in (opt a); found (opt num)`。字母只在这一项里有意义。
- 后面是 trait 的每个方法恰好一个实现，写成 `def`：名字是方法名，没有属性，参数个数同方法的签名。参数的类型是方法的签名代入 `TYPE` 之后的类型（`(impl (pretty (opt a)) ...)` 里 `(pretty x)` 的 `x` 是 `(opt a)`）；函数体照这个签名检查，同重新定义的 `def`（《[函数定义](functions.md)》 第 6 节），要给出方法的结果类型。函数体不能把 `TYPE` 的字母定成具体的类型（`the body of pretty takes (opt num), where pretty in (impl (pretty (opt a))) takes (opt a)`）。缺一个方法报 `(impl (pretty (opt a))) has no pretty: write (def (pretty x) ...)`；不是方法的报 `size is no method of pretty; its methods: pretty`；写两次报 `(impl (pretty (opt a))) writes pretty twice`；参数个数不对报 `def (m x y) in (impl (eg num)): m takes 1 argument: (m x:num) num`；写出的类型不同报 `def (m x) in (impl (eg num)): parameter x:text is num in (impl (eg num))`；带属性报 `def (m x) in (impl (eg num)): the def of a method has no attributes`。
- 这些 `def` 不是模块的名字，只能经过方法调用。函数体里的名字照所在的源查找，可以调用别的 `def`、方法（也包括这个 trait 的方法，在别的类型或同一个类型上：递归的类型的实现这样调用自己）。
- 登记的源里方法也可以写成 `extern`（函数体在 Rust 里）：`(extern @pure (MNAME PARAM:TYPE ...) RESULT [where ...])`，类型里的字母是 `TYPE` 的字母，签名要是方法的签名代入 `TYPE` 之后的样子，参数名可以不同；`where` 写它要的这些字母的实现（第 3 节）。Rust 的实现按全名 `MODULE.(TRAIT TYPE).MNAME` 找（测试登记的 `table.(weighted (table k v)).weight`）。别处报 `extern declarations are only read from the sources the language and the host register`。
- **实现的上下文**：实现可以要它的字母有别的 trait 的实现，如 `(impl (pretty (opt a)))` 的函数体调用 `(pretty v)`，`v` 的类型是 `a`，所以要 `a: pretty`。上下文由方法的函数体推出（`extern` 的方法由它的 `where` 给出），程序不写；用这个实现时，字母代入的类型也要有那些实现。
- **一致性**：
  - `impl` 只能写在 trait 所在的模块，或类型所在的模块（别名所在的模块、登记外部类型的源的模块）；`num`、`text`、`[X]`、`X?` 是语言的类型，它们的实现只能写在 trait 所在的模块。别处报 `(impl (sized text)) is written in module program; an impl is written in the module of sized (sized) or of text (the language)`。
  - 一个 trait 对一个类型只有一个实现。和类型按结构比较，两个模块的结构相同的别名是同一个类型，所以这条对程序读入的**所有模块**的实现查：读入一个 `impl` 时，同一个 trait 已有的实现的类型和它的类型能是同一个类型就报 `pretty (opt a) is implemented in program and in opt2: one impl for a type`。
  - 实现在读入它的程序里处处起作用，不管它的模块打开没有：实现不是名字，找到的只有一个。
- 同一个源里 `impl` 和 `def` 的先后不影响什么：约束在整个源读完后一起定下（第 4 节）。`impl` 要写在它的 trait 之后。
- `--show-passes` 把程序的 trait 和 `impl` 照写下的样子写在别名之后、`def` 之前。

## 3. 约束和签名

- 调用一个方法要它的 trait 对那个类型的实现：`(pretty 3)` 要 `pretty num`。类型在检查时定下，所以实现也在检查时定下；没有实现是检查错误（第 6 节）。
- 方法的参数是 trait 的参数时，它是类型变量，值照接点的规则 1 原样交给它（《[求值](evaluation.md)》 第 3 节）：`[num] | pretty` 要的是 `pretty [num]`，不对每个元素调用（同 `id`）。别的参数、调用的各种写法（写出最后一个参数、由上一步的输出填入、单独写的名字、部分应用、函数类型的位置）都同别的函数。
- **约束**：一个 `def` 在自己签名的类型变量上调用方法（直接，或经过别的带约束的函数），推出的签名带上这个约束，写在结果后面：

  ```
  (def (show_it x) (pretty x))                 # (show_it x:a) text where a: pretty
  (def (pair_it x y) ((pretty x), (pretty y))) # (pair_it x:a y:b) (text, text) where a: pretty, b: pretty
  ```

  一个变量要几个 trait 时用 `+` 连起：`where a: pretty + size_of`。变量按签名里第一次出现的先后，trait 按名字。调用 `show_it` 的地方照那里的类型定下实现，所以约束是签名的一部分：`--show-builtins`、`--show-passes` 的 `def` 注释、报错里附的签名都写出它（约束在源读完后定下，所以同一个源里读的时候报的错误附的签名还没有约束）。`print` 写不出带约束的函数的签名：那里的类型变量定不下，是歧义的错误（第 4 节）。`def` 的头照旧不写含类型变量的类型，所以也不写约束；读回来再推一遍得同一个签名。
- 约束只在类型变量上：要的实现在具体的类型上时（`(pretty (some x))` 里 `(opt a)` 的实现），换成那个实现的上下文代入后的约束（`a: pretty`）。
- 互相调用的 `def`（同一组）一起推出约束：组里的调用者带上被调者在共有的变量上的约束。
- `@inline` 的 `def` 是宏，在调用处检查，它用到的方法的约束算在调用处，宏没有约束。
- **登记的源**里 `impl` 的 `extern` 方法可以在结果后写约束（`(extern @pure (weight t:(table k v)) num where k: weighted)`），实现在 Rust 里用 `Env::where_dicts` 读这些实现的字典，经 `Dict::call` 调用它们的方法。别的 `extern` 声明不写 `where`（`NAME: where is written on the extern methods of an impl`）。程序不写约束，写了报 `a program writes no constraints: the check gives them`。
- **重新定义**一个带约束的 `def`（《[函数定义](functions.md)》 第 6 节）时，新的函数体只能要原来签名里有的约束（可以更少）：之前读好的调用按原来的约束传实现。多要的报 `f is defined before as (f x:a) text where a: pretty; a later definition replaces it only with the same signature, not (f x:a) text where a: pretty + size_of`。

## 4. 什么时候定下

- 类型照常在每一项（或互相调用的一组 `def`）读的时候推出；约束在**一个源读完之后**一起定下：这个源的每个 `def` 的约束、每个 `impl` 的上下文。所以同一个源里，一个 `impl` 的函数体可以调用后面才定义的 `def`，那个 `def` 又可以在别的类型上用这个 `impl`。
- 程序的顶层语句不推广：约束在检查整个程序时定下，这时每个类型都要定下。
- **歧义**：要的实现落在一个什么都定不下的类型上，是检查错误，没有默认：在 `def` 里是签名里没有的类型变量，在顶层是没有定下的类型。`print` 的参数、程序的值也一样：单独写的带约束的函数要在那里定下它的类型变量。

  ```
  (print show_it)                   # show_it needs pretty for a type nothing tells: write the type of a parameter, as in x:TYPE
  (def (f g) g | (if ((pretty empty) == "") id id))   # 同上，在 f 里：empty 的元素的类型定不下
  ```

## 5. `@pure`

带 `@pure` 的方法，每个实现都要是纯的（《[求值](evaluation.md)》 第 0 节）：`def` 的函数体要纯（只读全局变量、元组、运算符、`@pure` 的函数和纯的 `def` 的调用），`extern` 要带 `@pure`；不纯报 `(impl (pretty num)): pretty is @pure in pretty, and its body is not pure`。所以方法的调用按方法的声明判断纯不纯，不管用哪个实现。

## 6. 检查时的错误

| 情形 | 报错 |
|---|---|
| trait 的头 | `eg: the parameter of a trait is one letter, as in (eg a); found (eg a b)` |
| 方法签名里的类型、没写结果 | `unknown type b in (trait (eg a) (m x:b) num)`、`m: a method gives a value: write its type after (m ...)` |
| 方法的属性、重复、没有方法 | `a method is @pure or has no attribute; found @timed`、`eg has two methods named m`、`trait eg has no methods: ...` |
| trait 名冲突、重复 | `opt is defined in module program as a type and as a trait`、`trait eg is defined twice in module program`、`trait term has the name of a type` |
| 方法名冲突、重新定义 | `m is defined in module program as a method of other and as a method of eg`、`def (m x): m is a method of eg; impls give it, not a definition` |
| 未知的 trait | `unknown trait egg; did you mean eg?` |
| `impl` 的类型 | `the type of an impl is a type with distinct letters as its parameters, as in (opt a); found (opt num)` |
| `impl` 写的模块 | `(impl (sized text)) is written in module program; an impl is written in the module of sized (sized) or of text (the language)` |
| 一个类型两个实现 | `sized (opt a) is implemented in optsized and in program: one impl for a type` |
| 方法缺、多、重复 | `(impl (eg num)) has no n: write (def (n x) ...)`、`k is no method of eg; its methods: m`、`(impl (eg num)) writes m twice` |
| 方法的 `def` | `def (m x y) in (impl (eg num)): m takes 1 argument: (m x:num) num`、`... parameter x:text is num in (impl (eg num))`、`... the def of a method has no attributes`、`def (pretty x) in (impl (pretty (opt a))): the body of pretty takes (opt num), where pretty in (impl (pretty (opt a))) takes (opt a)` |
| `@pure` 的方法不纯 | `(impl (sized num)): size_of is @pure in sized, and its body is not pure` |
| 没有实现 | `def (f x): pretty: text has no pretty: write (impl (pretty text) ...)`、`pretty: (opt num) has no pretty: write (impl (pretty (opt a)) ...)`、`pretty: [num] has no pretty: write (impl (pretty [a]) ...)` |
| 函数类型、元组 | `pretty: term->num has no pretty: function values have no impls`、`pretty: (num, num) has no pretty: a tuple has no impls` |
| 歧义 | `pretty needs pretty for a type nothing tells: write the type of a parameter, as in x:TYPE`（`(pretty none)`、`(print show_it)`、程序的值 `pretty`） |
| 重新定义多出约束 | `def (f x): f is defined before as (f x:a) text; a later definition replaces it only with the same signature, not (f x:a) text where a: pretty` |
| 程序写约束 | `a program writes no constraints: the check gives them` |

都在检查时报，求值不出错。
