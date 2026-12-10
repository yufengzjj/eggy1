# 库和宿主

Tenon 本身（语法、求值、类型、语言的模块）见《[Tenon](https://github.com/tenon-pl/tenon/blob/master/docs/README.md)》。这里是宿主一侧：语言的 Rust 接口（登记库、运行程序），和宿主 eggy1 的化简库（模块 `mba`、`term`）与命令行。

| 文件 | 内容 |
|---|---|
| [宿主怎样登记](https://github.com/tenon-pl/tenon/blob/master/docs/host.md) | Rust 一侧：`Library`、`install`、有类型的宿主函数（`typed!`、`Cx`、`Step`）、`Fun`；运行（`Program`、`Compiled`、`run`、`execute`、`Options`、`Outcome`、`Ran`）；值和 Rust 类型；`Global`；视图 |
| [eggy1 的程序](program.md) | 化简库、序言和 `mba.tn`、`mba` 的接点；带 mba 的 `tenon`；命令行写出的程序、`--show-builtins`；`parse`、`show`、`num_type` |
| [化简库的内置函数](builtins.md) | 交给 pass 的函数；化简库的声明和外部类型；化简库的组合子和 pass（语言的模块见《[语言的模块](https://github.com/tenon-pl/tenon/blob/master/docs/std.md)》） |
| [化简库的变量](variables.md) | `mba` 的开关、运行的变量、预算与时限、限值 |
| [命令行](../cli.md) | 选项、`--time-limit`、`--program` 的文件和常用的程序项、源文件 |
