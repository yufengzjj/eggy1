"""
Simplifies MBA expressions (mixed arithmetic and bitwise operations) by equality saturation.

simplify(expr, num_type) gives the smallest form found of an infix expression, as the command
eggy1 prints it; simplify_cut also tells whether the time limit cut the run short. The module
also runs Tenon programs, which simplify with (import mba): run, check, Program, Session.
Errors are eggy1.Error.
"""

import collections.abc
from typing import Any, final

class Error(Exception):
    """
    An error of reading, checking or running a program; its text is the line `tenon` writes for it.
    """

@final
class Foreign:
    """
    A value of a foreign type a library registers (std's `dict` among them): `str` is its `show`,
    `==` its `eq`. Not hashable; used only in the thread that made it.
    """
    def __eq__(self, other: object, /) -> bool: ...
    def __repr__(self, /) -> str: ...
    def __str__(self, /) -> str: ...
    @property
    def type_name(self, /) -> str:
        """
        The name of its type.
        """

@final
class Function:
    """
    A function value, which Python cannot call.
    """
    def __repr__(self, /) -> str: ...

@final
class Program:
    """
    Program(source): `source` read and checked once (as the module `program`), run as often as
    wanted; raises Error where reading or checking fails. Used only in the thread that made it.
    """
    def __new__(cls, /, source: str) -> Program: ...
    def run(self, /, max_depth: int | None = None, output: "collections.abc.Callable[[str], object] | None" = None) -> Any:
        """
        Runs the program once and gives its value, `None` where it gives none.

        max_depth: the largest number of nested calls, 2000 when None.
        output: called with each text the program writes (each line `print` writes, with its
        newline); when None, the text goes to `sys.stderr`.
        Raises Error where the run fails (`assert`, recursion depth, a library function).
        """
    @property
    def value_type(self, /) -> str | None:
        """
        The type of the program's value, as the language writes it (`"(num, [num])"`); None where it
        gives no value.
        """
    @property
    def warnings(self, /) -> list[str]:
        """
        The warnings of reading and checking the source.
        """

@final
class Session:
    """
    Session(): an interactive session, a program that grows an item at a time (`tenon repl`). Used
    only in the thread that made it.
    """
    def __new__(cls, /) -> Session: ...
    def browse(self, /, module: str | None = None) -> str:
        """
        The functions, types, traits and variables of the module `module`, the session's own module
        where None (`:browse`).
        """
    def complete(self, /, prefix: str) -> list[str]:
        """
        The names visible to the program that start with `prefix`, fields (`.FIELD`) too, sorted.
        """
    def feed(self, /, text: str, output: "collections.abc.Callable[[str], object] | None" = None) -> Any:
        """
        Reads, checks and runs the items of `text` as the next item and gives the value its statement
        gives; definitions, imports and assignments give None.

        output: called with each text the item writes; when None, the text goes to `sys.stderr`.
        Raises Error, and the session goes back to before this item, where it fails.
        """
    @property
    def history(self, /) -> str:
        """
        The items read successfully, as `:save` writes them.
        """
    def info(self, /, name: str) -> str:
        """
        What the name `name` is, each of its meanings: a function's module, comment, signature and
        definition; a variable's type and value; a type, trait or module's comment and source (`:i`).
        """
    def load(self, /, module: str, output: "collections.abc.Callable[[str], object] | None" = None) -> Any:
        """
        Reads the module `module` as `(import MODULE)`, again where it was read before (`:load`);
        `output` as for `feed`.
        """
    def show(self, /) -> str:
        """
        The program so far, an item a line (`:show`).
        """
    @property
    def shown(self, /) -> str | None:
        """
        The value of the last `feed` or `load` as its type's `show` writes it (text quoted, a
        function value its type); None where it gave no value or failed.
        """
    def type_of(self, /, expr: str) -> str:
        """
        The type of the expression `expr`, as the language writes it (`:t`).
        """
    @property
    def warnings(self, /) -> list[str]:
        """
        The warnings of the last `feed` or `load`; empty after an error.
        """

@final
class Tagged:
    """
    Tagged(tag, value=None): a value of a sum type other than `X?`, its tag and the value it carries
    (None for a tag with no value); `==` compares both. Not hashable.
    """
    def __eq__(self, other: object, /) -> bool: ...
    def __new__(cls, /, tag: str, value: Any | None = None) -> Tagged: ...
    def __repr__(self, /) -> str: ...
    @property
    def tag(self, /) -> str:
        """
        The tag's name.
        """
    @property
    def value(self, /) -> Any | None:
        """
        The value the tag carries, None where it carries none.
        """

def check(source: str) -> list[str]:
    """
    Reads and checks `source` without running it and gives its warnings; raises Error where reading
    or checking fails.
    """

def run(source: str, max_depth: int | None = None, output: "collections.abc.Callable[[str], object] | None" = None) -> Any:
    """
    Reads, checks and runs `source` (the module `program`) and gives its value, `None` where it gives
    none; the same as `Program(source).run(max_depth, output)`.

    max_depth: the largest number of nested calls, 2000 when None.
    output: called with each text the program writes; when None, the text goes to `sys.stderr`.
    Raises Error where reading, checking or running fails. Warnings are dropped.
    """

def simplify(expr: str, num_type: str = "i64", iter_limit: int = 10, restarts: int = 2, time_limit: int | None = None, program: str | None = None) -> str:
    """
    The smallest form found of the infix expression `expr`, as the command `eggy1` prints it
    (constants of 10 and more in hexadecimal).

    expr: variables, integer constants, + - * / % & | ^ ~ << >> and parentheses; or an egglog
    term such as `(Add (Var "x") (Num 1))`.
    num_type: the integer type the expression computes in, with wrapping arithmetic: one of
    i64 u64 i32 u32 i16 u16 i8 u8 (`-n`).
    iter_limit: the iterations of each equality saturation round (`-i`).
    restarts: the rounds that start again from the smallest form found so far (`-m`).
    time_limit: milliseconds after which no step starts and the smallest form found by then is
    given; None for no limit (`--time-limit`).
    program: the text of a Tenon program file read before the simplification, such as
    "mba.use_relate = 0" (`--program`, docs/cli.md section 2).
    Raises Error where `expr` cannot be read, `num_type` is not known, `program` fails to read
    or check, or the simplification fails. Releases the GIL while it runs.
    """

def simplify_cut(expr: str, num_type: str = "i64", iter_limit: int = 10, restarts: int = 2, time_limit: int | None = None, program: str | None = None) -> tuple[str, bool]:
    """
    `simplify`, and whether the run was cut short: a step skipped past `time_limit`.

    Gives (form, cut). The arguments are those of `simplify`.
    """
