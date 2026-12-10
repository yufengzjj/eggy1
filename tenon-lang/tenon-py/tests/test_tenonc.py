"""`tenonc python`: the library plain-lib, declared by tenon-rust's tests/plain/plain.tn, in a
Python module of its own built in debug under target/tenon-rust-build, imported beside `tenon`."""

import importlib.util
import os
import subprocess
from pathlib import Path

import pytest
import tenon

RUST = Path(__file__).resolve().parents[2] / "tenon-rust"
ROOT = RUST.parents[1]
BUILD = ROOT / "target" / "tenon-rust-build"
PLAIN = RUST / "tests" / "plain"

# What tests/plain/prog.tn writes before it fails, as tenon-rust's tests/build.rs has it.
PROG = (
    "5 42\n1 0\n3 3\nhello, tenon QUIET\n[1, 2, 3, 4] 55\n4 none\n-7 2.5\n[2, 4, 6]\n"
    "128 13330 8 -128 -7000\n-3 -3 none [-3, -1, 1]\n6.75 18446744073709551609 2 none\n"
    "5 8\n<2 5> <1 5> none 1 0\n[<0 0>, <1 1>, <2 2>] [<0 0>, <1 1>, <2 2>]\nDot Line(4)\n7 <6 2> 6 [0, 1, 2]\n6 4 0\n"
    "4 gz none txt none 3 of them\nin 131 plain [x, yy, z]\nx+yy+z yy none [A, B]\n"
    "two none (ABC, 3) 12\n6 5\n123\n"
)


@pytest.fixture(scope="module")
def plain():
    subprocess.run(["cargo", "build", "-q", "-p", "tenon-rust", "--bin", "tenonc"], cwd=ROOT, check=True)
    tenonc = ROOT / "target" / "debug" / ("tenonc.exe" if os.name == "nt" else "tenonc")
    env = dict(os.environ, CARGO_TARGET_DIR=str(BUILD / "target"))
    out = subprocess.run(
        [str(tenonc), "python", "tests/plain/plain.tn", "--name", "plain_py", "--debug", "-o", str(BUILD / "py-plain")],
        cwd=RUST, env=env, capture_output=True, text=True,
    )
    assert out.returncode == 0, out.stderr
    path = Path(out.stdout.strip())
    assert path.parent == (BUILD / "py-plain").resolve()
    spec = importlib.util.spec_from_file_location("plain_py", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def test_programs_run_on_the_library(plain, monkeypatch):
    monkeypatch.chdir(PLAIN)
    out = []
    with pytest.raises(plain.Error, match="^plain.parse: invalid digit found in string$"):
        plain.run((PLAIN / "prog.tn").read_text(), output=out.append)
    assert "".join(out) == PROG
    out = []
    with pytest.raises(plain.Error, match="^plain.sum_x takes its argument, which the program still holds"):
        plain.run((PLAIN / "shared.tn").read_text(), output=out.append)
    assert "".join(out) == "1 [0, 1, 2] [0, 1, 2]\n"


def test_values_of_the_library(plain, monkeypatch):
    monkeypatch.chdir(PLAIN)
    v = plain.run('(import "plain.tn")\n((diff 3i64 10i64), (half 5.0), (upto 3), (first_over 9 (upto 3)), (diagonal 2i64))')
    assert v[:4] == (-7, 2.5, [1, 2, 3], None)
    assert [type(p) for p in v[4]] == [plain.Foreign, plain.Foreign]
    p, q, r, shape = plain.run('(import "plain.tn")\n((point 1i64 2i64), (point 1i64 2i64), (at_xy 2i64 1i64), (shape 4))')
    assert (p.type_name, str(p), repr(p)) == ("point", "<1 2>", "<point <1 2>>")
    assert p == q and p != r and p == p
    assert (shape.type_name, str(shape)) == ("shape", "Line(4)")
    assert shape == shape and shape != plain.run('(import "plain.tn")\n(shape 4)')
    s = plain.Session()
    s.feed('(import "plain.tn")')
    assert s.feed('(shout "hi")') == "HI"


def test_the_module_stands_beside_tenon(plain):
    assert plain.run("1 + 2") == tenon.run("1 + 2") == 3
    assert plain.Error is not tenon.Error
