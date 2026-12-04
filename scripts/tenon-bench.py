"""Times the pure Tenon benchmark programs of tenon-lang/tests/bench at their bench sizes.

Each program's `scale = N` line is set to the N of its `# bench: scale = N` line, and the program
is run by `tenon` (target/release/tenon by default) several times; the median and least seconds
are printed, and with --perf the instructions `perf stat` counts (Linux), pinned to --cpu.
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


def bench_source(path):
    text = open(path, encoding="utf-8").read()
    m = re.search(r"^# bench: scale = (\d+)$", text, re.M)
    if not m:
        return None
    return re.sub(r"^scale = \d+$", "scale = " + m.group(1), text, count=1, flags=re.M)


def run(cmd):
    start = time.perf_counter()
    p = subprocess.run(cmd, capture_output=True, text=True)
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


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    exe = "tenon.exe" if os.name == "nt" else "tenon"
    ap.add_argument("--tenon", default=os.path.join(ROOT, "target", "release", exe))
    ap.add_argument("-n", "--runs", type=int, default=5)
    ap.add_argument("--perf", action="store_true", help="also count instructions with perf stat")
    ap.add_argument("--cpu", type=int, default=2, help="the CPU perf runs are pinned to")
    ap.add_argument("names", nargs="*", help="programs to run (file names without .tn), default all")
    args = ap.parse_args()
    names = args.names or sorted(f[:-3] for f in os.listdir(BENCH) if f.endswith(".tn"))
    with tempfile.TemporaryDirectory() as tmp:
        print(f"{'program':<10} {'median s':>9} {'min s':>8}" + (f" {'instructions':>15}" if args.perf else ""))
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
            print(line, flush=True)


if __name__ == "__main__":
    main()
