import contextlib
import io
import math

import pytest
import tenon


def test_values():
    assert tenon.run("1 + 2") == 3
    assert tenon.run('"a"') == "a"
    assert tenon.run("(concat (one 1) (one 2))") == [1, 2]
    assert tenon.run("(1, \"x\")") == (1, "x")
    assert tenon.run("(index 5 (one 1))") is None
    assert tenon.run("(index 0 (one 1))") == 1
    big = 2**64 - 1
    assert tenon.run("0xffffffffffffffff") == big
    assert tenon.run("(0xffffffffffffffff, (one 0xffffffffffffffff), (some 0xffffffffffffffff), 0 - 1, 5 / 0, -1)") == (big, [big], big, big, big, big)
    assert tenon.run("0x1f") == 31
    assert tenon.run("x = 3") is None


def test_floats():
    v = tenon.run("1.5 + 2.25")
    assert type(v) is float and v == 3.75
    assert tenon.run("3.0") == 3.0 and type(tenon.run("3.0")) is float
    assert tenon.run("(1.0 / 0.0, 0.0 - 1.0 / 0.0, inf, -inf, -1.5)") == (math.inf, -math.inf, math.inf, -math.inf, -1.5)
    assert math.isnan(tenon.run("nan"))
    assert math.isnan(tenon.run("0.0 / 0.0"))
    assert math.copysign(1.0, tenon.run("0.0 * (0.0 - 1.0)")) == -1.0
    assert tenon.run("(concat (one 0.5) (one 2.0e-3))") == [0.5, 0.002]
    assert tenon.run("(index 0 (one 1.5))") == 1.5
    p = tenon.Program('(import "f64")\n((round 2.5), (f64 0xffffffffffffffff), (f64 3), (num inf))')
    assert p.value_type == "(f64, f64, f64, num)"
    assert p.run() == (3.0, 2.0**64, 3.0, 2**64 - 1)
    s = tenon.Session()
    assert s.feed("1.0e20") == 1e20 and s.shown == "1.0e20"
    assert s.feed("0.1 + 0.2") == 0.1 + 0.2 and s.shown == "0.30000000000000004"


def test_number_types():
    assert tenon.run("(-1i8, -128i8, 255u8, -9223372036854775808i64, 4294967295u32, -2i16 * 3i16)") == (-1, -128, 255, -2**63, 2**32 - 1, -6)
    assert tenon.run("(concat (one (-1i32)) (one 7i32))") == [-1, 7]
    assert tenon.run("(index 0 (one (-5i64)))") == -5
    assert tenon.run("((num (-1i8)), (i64 18446744073709551615), (u16 (-1i32)))") == (2**64 - 1, -1, 65535)
    v = tenon.run("0.1_f32")
    assert type(v) is float and v == 0.10000000149011612
    p = tenon.Program("(type @derive eq @derive show r <neg: i32 | pos: u8>)\n((neg (-3i32)), (pos 200u8))")
    assert p.value_type == "(r, r)"
    assert p.run() == (tenon.Tagged("neg", -3), tenon.Tagged("pos", 200))
    s = tenon.Session()
    assert s.feed("-7i32") == -7 and s.shown == "-7"
    assert s.feed("1.5_f32 / 3.0_f32") == 0.5 and s.shown == "0.5"


def test_sums():
    p = tenon.Program("(type @derive eq @derive show color <red | green: num>)\nc = red\n(c, (green 3))")
    assert p.value_type == "(color, color)"
    assert p.run() == (tenon.Tagged("red"), tenon.Tagged("green", 3))
    assert repr(tenon.Tagged("green", 5)) == "Tagged(\"green\", 5)"


def test_assignments_in_source():
    p = tenon.Program("x = 3\ny = (some 4)\nx = 5\n(x, y)")
    assert p.value_type == "(num, num?)"
    assert p.run() == (5, 4)
    with pytest.raises(tenon.Error, match="x holds num, so it cannot be bound to text"):
        tenon.Program('x = 3\nx\nx = "s"')


def test_errors_and_warnings():
    with pytest.raises(tenon.Error, match="has operands of two types"):
        tenon.run('1 + "x"')
    with pytest.raises(tenon.Error, match="assertion"):
        tenon.run('(assert 0 "assertion")')
    assert tenon.check("2") == []
    assert any("never used" in w for w in tenon.check("(def (f x) 1)\n2"))
    p = tenon.Program("(def (f x) 1)\n2")
    assert p.warnings and p.run() == 2


def test_max_depth():
    p = tenon.Program("(def (f n:num) (f (n + 1)) + 1)\n(f 0)")
    with pytest.raises(tenon.Error, match="deeper than 2000 calls"):
        p.run()
    with pytest.raises(tenon.Error, match="deeper than 10 calls"):
        p.run(max_depth=10)


def test_session():
    s = tenon.Session()
    assert s.feed("20") == 20
    assert s.feed("0 - 1") == 2**64 - 1 and s.shown == "18446744073709551615"
    assert s.feed("inf") == math.inf and s.shown == "inf"
    assert s.feed("-0.0") == 0.0 and s.shown == "-0.0"
    assert s.feed("(def (inc x) x + 1)") is None
    assert s.feed("(inc 1)") == 2 and s.shown == "2"
    f = s.feed("inc")
    assert isinstance(f, tenon.Function) and s.shown == "num->num"
    assert s.type_of("inc") == "num->num"
    assert s.feed('"t"') == "t" and s.shown == '"t"'
    assert "(def (inc x) x + 1)" in s.history
    assert "inc" in s.complete("in")
    assert "inc" in s.show()
    assert "inc" in s.info("inc")
    assert "filter" in s.browse("list")
    with pytest.raises(tenon.Error):
        s.feed("(inc")
    assert s.feed("n = 3") is None
    assert s.feed("n = 4") is None and s.feed("n") == 4
    s.feed("(def (g x) x)")
    assert s.warnings == []


def test_session_load(tmp_path):
    f = tmp_path / "m.tn"
    f.write_text("(def (twice x) x * 2)\n")
    s = tenon.Session()
    assert s.load(str(f)) is None
    assert s.feed("(m.twice 4)") == 8


def test_print_to_sys_stderr(capsys):
    assert tenon.run('(print "a" 1)\n2') == 2
    assert capsys.readouterr().err == "a 1\n"
    out = io.StringIO()
    with contextlib.redirect_stderr(out):
        tenon.Program('(print "b")').run()
    assert out.getvalue() == "b\n"


def test_output_callback():
    lines = []
    assert tenon.run('(print "a")\n(print "b" 2)\n3', output=lines.append) == 3
    assert lines == ["a\n", "b 2\n"]
    s = tenon.Session()
    s.feed("(def (f x:num) (print \"f\" x) |> x)")
    assert s.feed("(f 4)", output=lines.append) == 4
    assert lines[-1] == "f 4\n"


def test_output_callback_error():
    def fail(text):
        raise KeyError(text)
    with pytest.raises(KeyError):
        tenon.run('(print "a")\n1', output=fail)
