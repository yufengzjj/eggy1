from concurrent.futures import ThreadPoolExecutor

import eggy1
import pytest


def test_simplify():
    assert eggy1.simplify("(a + b) * 0") == "0"
    assert eggy1.simplify("(x ^ y) + 2*(x & y)", num_type="u32") == "(x + y)"
    assert eggy1.simplify("x - ((2*x) | ~(2*7)) - 7 - 1", num_type="u64", iter_limit=5, restarts=1) == "(x ^ 7)"


def test_simplify_cut():
    assert eggy1.simplify_cut("(x ^ y) + 2*(x & y)", num_type="u32") == ("(x + y)", False)
    text, cut = eggy1.simplify_cut("(x ^ y) + 2*(x & y)", num_type="u32", time_limit=0)
    assert cut and text == "((x ^ y) + (2 * (x & y)))"


def test_program():
    assert eggy1.simplify("(x | y) - (x & y)", num_type="u32", program="mba.max_leaves = 3") == "(x ^ y)"
    assert eggy1.simplify("(x | y) - (x & y)", num_type="u32", program="(def (mba.pipeline g) g)") == "((x | y) - (x & y))"
    with pytest.raises(eggy1.Error):
        eggy1.simplify("x", program="mba.max_leaves = ((")


def test_errors():
    with pytest.raises(eggy1.Error, match="expected an operand"):
        eggy1.simplify("(a +")
    with pytest.raises(eggy1.Error):
        eggy1.simplify("x", num_type="u7")


def test_threads():
    es = ["(x ^ y) + 2*(x & y)", "(x | y) - (x & y)", "x - ((2*x) | ~(2*7)) - 7 - 1"] * 4
    alone = [eggy1.simplify(e, num_type="u32") for e in es]
    with ThreadPoolExecutor(4) as ex:
        assert list(ex.map(lambda e: eggy1.simplify(e, num_type="u32"), es)) == alone


def test_terms():
    s = eggy1.Session()
    s.feed('(import "mba")')
    t = s.feed('(parse "u32" "x + 0")')
    assert isinstance(t, eggy1.Foreign) and t.type_name == "term"
    assert str(t) == "(x + 0)" and repr(t) == "<term (x + 0)>"
    assert t == s.feed('(parse "u32" "x + 0")') and t != s.feed('(parse "u32" "y")')
    assert [str(u) for u in s.feed('(parse "u32" "x + 0") |> simplify')] == ["x"]


def test_program():
    p = eggy1.Program('(import "mba")\n(parse "u32" "x*1") |> simplify |> main')
    assert str(p.run()) == "x"
    past = eggy1.Program('(import "mba")\nmba.time_limit = 0\n(parse "u32" "x*1") |> simplify |> main')
    assert str(past.run()) == "(1 * x)"
