# eggy1

[中文文档](README_CN.md)

Simplifies integer expressions with arithmetic and bitwise operators, in particular
MBA-style (mixed boolean-arithmetic) obfuscated ones, under wrapping arithmetic of a fixed
width. It combines algebraic rebuilds of linear, semi-linear and polynomial MBA with
equality saturation in [egglog-experimental](https://github.com/egraphs-good/egglog-experimental).

## Examples

| Command | Output |
|---|---|
| `eggy1 -n i32 "(x ^ y) + 2*(x & y)"` | `(x + y)` |
| `eggy1 -n u32 "2*(x \| y) - (x & ~y) - (~x & y)"` | `(x + y)` |
| `eggy1 -n u32 "(x & 0xf0) + (x & 0x0f)"` | `(x & 0xff)` |
| `eggy1 -n u32 "(x & y)*(x \| y) + (x & ~y)*(~x & y)"` | `(x * y)` |
| `eggy1 -n u32 "(x \| 0x10)*(x & 0x10) + (x & ~0x10)*(~x & 0x10)"` | `(0x10 * x)` |
| `eggy1 -n u32 "x - ((2*x) \| ~(2*0x1234)) - 0x1234 - 1"` | `(x ^ 0x1234)` |
| `eggy1 -n u32 "mulhi(x, 0xaaaaaaab) >> 1"` | `(x / 3)` |
| `eggy1 -n u8 "(x*(x+3)+2) & 1"` | `0` |

Constants with absolute value above 9 are printed in hex. In PowerShell, quote the
expression; when it starts with `-`, put `--` before it (`eggy1 -n i32 -- "-x + y"`).

## Installation

```bash
git clone <repository-url>
cd eggy1
cargo install --path .   # the first build fetches and compiles egglog-experimental
```

To install `tenon-mba` as well, which runs Tenon programs with the simplifier as a library,
turn on the feature `tenon`:

```bash
cargo install --path . --features tenon
```

## Usage

```
Usage: eggy1 [OPTIONS] [EXPR]

  -n, --num-type <NUM_TYPE>          i64 (default), u64, i32, u32, i16, u16, i8, u8
  -i, --iter-limit <ITER_LIMIT>      Rule iterations per egglog round [default: 10]
  -m, --max-restarts <MAX_RESTARTS>  Extract-and-restart rounds [default: 2]
      --trace                        Print pre-pass candidates and round sizes to stderr
      --stats                        Print per-pass counts, times and wins to stderr
      --time-limit <MS>              Stop starting passes after MS ms (0: at once, inf: no limit)
      --program <FILE>               Read a file of program items before the simplification (see below)
      --show-builtins                Print the signatures of the built-in pipeline functions and exit
```

Operators: `+ - * / % & | ^ ~ << >>`, unary `-`, and `mulhi(a, b)` (the high half of the
product). Literals may be decimal or hex (`0xff`). Every result is equivalent to the input
for the chosen width; rules that hold only for some types are applied only there.

## How it works

1. **Pre-pass.** The input is cut into linear regions (constant multiples of bitwise
   functions of leaves) and each region is rebuilt from its values: SiMBA-style for linear
   MBA, bit by bit for regions with constant masks (semi-linear), and GAMBA-style expansion
   and factoring for polynomial MBA. Other passes undo known obfuscations: known-bit
   reasoning (`lowbits`), small T-function lookup (`tfunc`), case splits on single bits
   (`split_bits`), halving of `2^k·a + c` operands (`halve`), and more. Several rebuilt
   candidates are kept.
2. **Equality saturation.** The candidates are unioned in an e-graph and the rule sets run
   (canonicalization, constant folding, analyses, identities, directed MBA rules,
   magic-number division recognition). The smallest term is extracted, and the next round
   starts from it on a fresh e-graph, until nothing changes. A rebuild proved minimal by
   enumeration skips saturation.
3. **Polish.** Local rewrites on the result (pushing `~` inward, joining constants,
   factoring), each kept only when it makes the term smaller.

The order of these steps is a pipeline written in Tenon, a small language, in `src/mba.tn`.

## Changing the pipeline

`--program FILE` reads a file of Tenon program items before the simplification; its
definitions replace those of `src/mba.tn` in place:

```
mba.max_leaves = 5                 # a limit
mba.use_relate = 0                 # turn an inner pass off
(def (mba.prepass_steps g) g |> (lowbits lowbits_lims) |> rewrite)   # another pre-pass
```

```bash
eggy1 --program my.tn -n u32 "expr"
```

[docs/cli.md](docs/cli.md) lists the command line and the program items for common changes; the
language is described in [Tenon's docs](https://github.com/tenon-pl/tenon/blob/master/docs/README.md) (in Chinese).

## Running Tenon programs with `tenon-mba`

`tenon-mba` runs a whole Tenon program, which reads the simplifier with `(import mba)`:

```
# prog.tn
(import mba)
mba.num_type = "u32"
(def (simplified e) (parse num_type e) |> simplify |> main |> show)
(print (simplified "(x ^ y) + 2*(x & y)"))   # (x + y), to stderr
(simplified "x + (~y + 1)")                  # the program's value (x - y), to stdout
```

```bash
tenon-mba prog.tn       # run a file
tenon-mba -             # read the program from standard input
tenon-mba -e "SOURCE"   # run a piece of source text
tenon-mba repl          # interactive session; :q leaves it
```

Each item of a program is on a line of its own, `(import mba)` too. From the repository,
without installing: `cargo run --features tenon --bin tenon-mba -- prog.tn`. The functions and
variables of `mba` are described in [docs/mba/](docs/mba/) (in Chinese); `eggy1 --show-builtins`
lists the functions.

## Benchmarks and fuzzing

```bash
sh scripts/fetch-datasets.sh                                       # MBA datasets into bench-data/
cargo run --release --example bench -- -l 100 bench-data/*.txt     # 100 cases per section
python -I scripts/bench-shards.py -j 26 -o out/quick --cases scripts/quick-cases.tsv   # quick set, in parallel shards
python -I scripts/bench-diff.py out/old out/new --show             # compare two runs
cargo run --release --example fuzz -- -c 20000 -j 13 -o fails.txt  # differential fuzzer
```

The benchmark checks every output against its input by evaluation and reports per
section how many cases reach the dataset's ground-truth size (`solved`), get smaller
(`partial`), stay unchanged, time out, or are wrong. `scripts/gen-*.py` generate further
case sets (semi-linear, deeper, shifts and division).

## Development

```bash
cargo build
cargo test -- --test-threads=8              # all tests (a few minutes)
cargo test --test lang_files simplify-      # the simplification cases (tests/lang/simplify-*.tn)
cargo test --lib                            # unit tests
```

| Path | Contents |
|---|---|
| `src/lib.rs` | egglog rules (`make_egg`), primitives, CLI, driver |
| `src/mba.tn`, `src/term.tn` | the driver and the passes' pipelines, written in Tenon |
| `src/builtin_passes.rs`, `src/lims.rs`, `src/schedule.rs` | the built-in functions of the library `mba`, its limits, the egglog schedule |
| `src/linear_mba/` | linear and semi-linear rebuilds, wide regions, `relate`, `halve`, `split_bits`, polish |
| `src/poly_mba.rs` | polynomial MBA expansion and factoring |
| `src/lowbits.rs`, `src/known_bits.rs` | known-bits reasoning |
| `src/tfunc.rs` | small-expression lookup with exact T-function proofs |
| `src/minimal.rs` | minimality proofs by enumeration |
| `src/expr_convert.rs`, `src/eval.rs`, `src/dag.rs` | parsing and printing, evaluation, shared subterms |
| `examples/bench.rs`, `examples/fuzz.rs`, `scripts/` | benchmark, fuzzer, case generators and run tools |

New rules go in `make_egg` with the `rewrite!` macro, which takes infix patterns. A rule
must be sound under wrapping arithmetic for every supported width or be gated on the type
or a guard primitive; adding a numeric type needs every per-type primitive and an entry in
the `--num-type` value list. Simplification tests hold the one form the run gives; after a
change, rewrite them with `UPDATE_GOLDEN=1` and check each changed form.

## Limitations

- Integers of 8 to 64 bits only.
- Linear regions are rebuilt exactly up to 6 leaves; wider ones only by splitting into
  smaller groups, so wide MBA can stay partly simplified.
- Large or deeply nested inputs can take seconds; `--time-limit MS` bounds the run (it stops
  starting passes after MS ms and prints the smallest form found by then).

## License

MIT.

## Acknowledgments

Built on [egglog-experimental](https://github.com/egraphs-good/egglog-experimental) and
[clap](https://github.com/clap-rs/clap). Methods follow *Hacker's Delight* and published MBA
simplification work (SiMBA, GAMBA and others).
