"""Times the pure Tenon benchmark programs of tenon-lang/tests/bench at their bench sizes.

Each program's `scale = N` line is set to the N of its `# bench: scale = N` line, and the program
is run by `tenon` (target/release/tenon by default) several times; the median and least seconds
are printed, and with --perf the instructions `perf stat` counts (Linux), pinned to --cpu.
With --compiled each program is also compiled to Rust by `tenonc --main` (target/release/tenonc
by default), built as a crate of its own in release under target/tenon-bench, and run the same
way; the seconds `tenonc` and the build of the crate (its dependency built before) took are
printed too.
"""

import argparse
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BENCH = os.path.join(ROOT, "tenon-lang", "tests", "bench")
CRATES = os.path.join(ROOT, "target", "tenon-bench")


def bench_source(path):
    text = open(path, encoding="utf-8").read()
    m = re.search(r"^# bench: scale = (\d+)$", text, re.M)
    if not m:
        return None
    return re.sub(r"^scale = \d+$", "scale = " + m.group(1), text, count=1, flags=re.M)


def run(cmd, **kw):
    start = time.perf_counter()
    p = subprocess.run(cmd, capture_output=True, text=True, **kw)
    took = time.perf_counter() - start
    if p.returncode != 0:
        sys.exit(f"{' '.join(cmd)} failed: {p.stderr.strip()}")
    return took, p


def instructions(cmd, cpu):
    pinned = ["taskset", "-c", str(cpu)] if cpu is not None and shutil.which("taskset") else []
    _, p = run(pinned + ["perf", "stat", "-x,", "-e", "instructions"] + cmd)
    for line in p.stderr.splitlines():
        fields = line.split(",")
        if len(fields) > 2 and "instructions" in fields[2] and fields[0].isdigit():
            return int(fields[0])
    return None


def compiled(tenonc, name, path):
    """The executable of the program `path` compiled to Rust, and the seconds `tenonc` and the
    build took."""
    crate = os.path.join(CRATES, name)
    os.makedirs(os.path.join(crate, "src"), exist_ok=True)
    lang = os.path.join(ROOT, "tenon-lang").replace("\\", "/")
    manifest = (
        f'[package]\nname = "{name}"\nversion = "0.1.0"\nedition = "2024"\n\n'
        f'[dependencies]\ntenon-lang = {{ path = "{lang}", default-features = false }}\n\n'
        '[profile.release]\nlto = "thin"\n\n[workspace]\n'
    )
    open(os.path.join(crate, "Cargo.toml"), "w", encoding="utf-8").write(manifest)
    gen, _ = run([tenonc, "--main", "-o", os.path.join(crate, "src", "main.rs"), path])
    env = dict(os.environ, CARGO_TARGET_DIR=os.path.join(CRATES, "target"))
    run(["cargo", "build", "--release", "--quiet", "-p", "tenon-lang"], cwd=crate, env=env)
    build, _ = run(["cargo", "build", "--release", "--quiet"], cwd=crate, env=env)
    exe = os.path.join(CRATES, "target", "release", name + (".exe" if os.name == "nt" else ""))
    return exe, gen, build


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    suffix = ".exe" if os.name == "nt" else ""
    ap.add_argument("--tenon", default=os.path.join(ROOT, "target", "release", "tenon" + suffix))
    ap.add_argument("--tenonc", default=os.path.join(ROOT, "target", "release", "tenonc" + suffix))
    ap.add_argument("-n", "--runs", type=int, default=5)
    ap.add_argument("--perf", action="store_true", help="also count instructions with perf stat")
    ap.add_argument("--cpu", type=int, default=2, help="the CPU perf runs are pinned to")
    ap.add_argument("--compiled", action="store_true", help="also run each program compiled to Rust")
    ap.add_argument("names", nargs="*", help="programs to run (file names without .tn), default all")
    args = ap.parse_args()
    names = args.names or sorted(f[:-3] for f in os.listdir(BENCH) if f.endswith(".tn"))
    with tempfile.TemporaryDirectory() as tmp:
        head = f"{'program':<10} {'median s':>9} {'min s':>8}" + (f" {'instructions':>15}" if args.perf else "")
        if args.compiled:
            head += f" {'rust med s':>10} {'rust min s':>10}" + (f" {'rust instr':>15}" if args.perf else "") + f" {'gen s':>6} {'build s':>8}"
        print(head)
        for name in names:
            source = bench_source(os.path.join(BENCH, name + ".tn"))
            if source is None:
                continue
            path = os.path.join(tmp, name + ".tn")
            open(path, "w", encoding="utf-8").write(source)
            cmd = [args.tenon, path]
            times = [run(cmd)[0] for _ in range(args.runs)]
            line = f"{name:<10} {statistics.median(times):>9.3f} {min(times):>8.3f}"
            if args.perf:
                n = instructions(cmd, args.cpu)
                line += f" {n if n is not None else '-':>15}"
            if args.compiled:
                exe, gen, build = compiled(args.tenonc, name, path)
                want = run(cmd)[1].stdout
                got = run([exe])[1].stdout
                if got != want:
                    sys.exit(f"{name}: compiled gives {got.strip()!r}, tenon {want.strip()!r}")
                times = [run([exe])[0] for _ in range(args.runs)]
                line += f" {statistics.median(times):>10.4f} {min(times):>10.4f}"
                if args.perf:
                    n = instructions([exe], args.cpu)
                    line += f" {n if n is not None else '-':>15}"
                line += f" {gen:>6.2f} {build:>8.2f}"
            print(line, flush=True)


if __name__ == "__main__":
    main()
