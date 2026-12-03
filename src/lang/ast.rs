//! The tree of the pipeline language and how it is printed back as source.

use super::defs::Call;
use super::eval::Value;
use super::lexer::quoted;
use super::types::{Param, Ty};
use super::vars::var;
use std::fmt;

/// A term of the pipeline language (`crate::lang`): a step, which maps the value it is given
/// to another (`lowbits | rewrite | (repeat 3 egglog)`, `size + 1`). Every function, built-in
/// (the operators too) or defined, is applied by an `App`.
#[derive(Clone, Debug, PartialEq)]
pub enum Pipe {
    /// A literal of the type declared `@integers` or `@strings`, a string with its escapes
    /// read; also the value of a call of a `@pure` function without parameters, computed before
    /// the run (`builtins::constant`), and an argument evaluated in a run.
    Lit(Lit),
    /// The value variable a built-in binds or reads (`(label t)`).
    Name(String),
    /// A read of a variable or parameter.
    Var(Slot),
    /// A function applied to its arguments in the order of its parameters; a last parameter
    /// written follows the others (`(minimal lim g)`, `(size (main g))`;
    /// `builtins::Builtin::last_at`). Written without the arguments it is a function value
    /// (`print`).
    App(Fun, Args),
    /// Each in turn on what the one before gives (`a | b`), as a scope; it gives what the last
    /// gives (`(lowbits | size)`).
    Seq(Vec<Pipe>),
    /// `NAME = VALUE`, the value it is given passing on unchanged. A global binds in the enclosing
    /// scope to the value the right side gives, a value variable to the value the right side gives
    /// as a scope of its own, in the run's table, a function variable to the right side as a
    /// closure over the values of the variables it reads (`crate::lang::eval::Closure`). The cell
    /// holds how the value bound is made the one the variable holds (`Feed::Whole`,
    /// `Feed::WholePure`); for a function variable, how its result is made the one its type gives.
    Bind(Slot, std::sync::Arc<Pipe>, Cell),
    /// A function, built-in or `def`, written alone where it is not applied: in an argument
    /// of a type of its own (`Sig::each`, `print`) where it lacks other arguments or the step
    /// has no previous output, or a function without a result with no previous output.
    FnValue(std::sync::Arc<Pipe>),
    /// A tuple `(a, b, ...)`: each position and its type, evaluated on the value the step is given.
    Tuple(std::sync::Arc<[(Pipe, Ty)]>),
    /// `(a, b, ...) = t`: each local variable bound to its position of the tuple `t`, the value
    /// it is given passing on.
    Unpack(std::sync::Arc<[Slot]>, std::sync::Arc<Pipe>),
    /// A function applied to fewer arguments than it takes, or a function value applied to
    /// arguments (`docs/lang/evaluation.md` section 8).
    Apply(std::sync::Arc<Apply>),
    /// The readings of one item where how it is read depends on a type the check gives: an
    /// argument of a function of the group read together, or the steps after a call of one
    /// (`Choice`). Only the check sees it: the reading it picks takes its place before the run.
    Choice(std::sync::Arc<Choice>),
}

/// A literal: an integer, carried as a word, or a string, carried as a text.
#[derive(Clone, Debug, PartialEq)]
pub enum Lit {
    Word(u64),
    Str(std::sync::Arc<str>),
}

impl Lit {
    pub fn value(&self) -> Value {
        match self {
            Lit::Word(n) => Value::Word(*n),
            Lit::Str(t) => Value::Str(t.clone()),
        }
    }

    /// The literal that holds `v`, where its carrier is a word or a text; else `v`.
    pub fn of(v: Value) -> Result<Lit, Value> {
        match v {
            Value::Word(n) => Ok(Lit::Word(n)),
            Value::Str(t) => Ok(Lit::Str(t)),
            v => Err(v),
        }
    }
}

/// The readings of one item, the check picking one by a type (`On`): each read as the item
/// is written, an error where it cannot be read so.
#[derive(Clone, Debug, PartialEq)]
pub struct Choice {
    pub on: On,
    pub readings: Vec<Result<Pipe, String>>,
    /// The reading picked, written by the check.
    pub picked: Cell,
}

/// What a `Choice` is picked by.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum On {
    /// An argument for a parameter whose type the head leaves open: read as a value
    /// (`VALUE`), a step on the value a function is given (`STEP`), or a function value
    /// (`WHOLE`), by the type of the parameter.
    Arg,
    /// The steps after a call that is the first to maybe give a value: read without
    /// (`NO_PREVIOUS`) and with (`PREVIOUS`) a previous step's output, by whether the call gives
    /// one.
    Previous,
}

impl Choice {
    pub const VALUE: usize = 0;
    pub const STEP: usize = 1;
    pub const WHOLE: usize = 2;
    pub const NO_PREVIOUS: usize = 0;
    pub const PREVIOUS: usize = 1;

    /// The reading the check picked.
    pub fn pick(&self) -> Option<usize> {
        self.picked.pick()
    }

    /// The reading at `k`, or its error.
    pub fn reading(&self, k: usize) -> Result<&Pipe, String> {
        self.readings[k].as_ref().map_err(String::clone)
    }

    /// The reading taken where no type tells which.
    pub fn default(&self) -> usize {
        match self.on {
            On::Arg => Choice::VALUE,
            On::Previous => Choice::PREVIOUS,
        }
    }

    /// A reading that is read, for printing: the one picked, else the first.
    pub fn shown(&self) -> Option<&Pipe> {
        self.pick().and_then(|k| self.readings[k].as_ref().ok()).or_else(|| self.readings.iter().find_map(|r| r.as_ref().ok()))
    }
}

/// A function applied to the arguments written and, where `takes_previous`, the previous step's
/// output: the parameters left (`holes`) make the function value the step gives; a function value
/// applied so that none are left gives its result.
#[derive(Clone, Debug, PartialEq)]
pub struct Apply {
    /// A named function: its call with each parameter not written read as `Slot::Given(k)`,
    /// `k` the position among `holes`; or the function value applied (`Head::Value`).
    pub head: Head,
    /// The parameters left after the arguments written, in order, the one the previous step's
    /// output fills last when it is one of them.
    pub holes: Vec<Param>,
    /// The previous step's output fills the last of `holes`.
    pub takes_previous: bool,
    /// What the function gives once every parameter is filled.
    pub result: Ty,
    /// How the previous step's output is fed to it.
    pub feed: Cell,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Head {
    /// The call with every parameter, the call as written (`(f1 3)`), how many parameters it
    /// takes, and whether the last hole is the list the call runs on rather than an argument.
    Call { call: Pipe, written: Pipe, arity: usize, on_set: bool },
    /// A function value (a parameter, a function variable) and the arguments written for its
    /// first parameters, with their types.
    Value(Pipe, Vec<(Pipe, Ty)>),
}

impl Apply {
    /// The type of what the step gives: the function of the parameters left, or the result
    /// where the previous step's output fills them all.
    pub fn gives(&self) -> Ty {
        let left = if self.takes_previous { 0 } else { self.holes.len() };
        Ty::function(&self.holes[..left].iter().map(|p| p.ty.clone()).collect::<Vec<_>>(), self.result.clone())
    }

    /// Whether it is a call with no argument written and no previous step's output to fill its
    /// last parameter: the start of a program.
    pub fn unfilled(&self) -> bool {
        !self.takes_previous
            && match &self.head {
                Head::Call { arity, .. } => *arity == self.holes.len(),
                Head::Value(_, args) => args.is_empty(),
            }
    }

    /// The function's name, for errors.
    pub fn name(&self) -> String {
        match &self.head {
            Head::Call { written: Pipe::App(Fun::Builtin(b), _), .. } => b.shown(),
            Head::Call { written: Pipe::App(Fun::Def(c), _), .. } => c.def.shown(),
            Head::Call { written, .. } => show(written),
            Head::Value(f, _) => show(f),
        }
    }

    /// `f` on each term inside, the rest as it is.
    pub fn map<E>(&self, mut f: impl FnMut(&Pipe) -> Result<Pipe, E>) -> Result<Apply, E> {
        let head = match &self.head {
            Head::Call { call, written, arity, on_set } => Head::Call { call: f(call)?, written: f(written)?, arity: *arity, on_set: *on_set },
            Head::Value(h, args) => Head::Value(f(h)?, args.iter().map(|(q, t)| Ok((f(q)?, t.clone()))).collect::<Result<_, E>>()?),
        };
        Ok(Apply { head, ..self.clone() })
    }

    /// How many arguments it got, the previous step's output among them, and how many it takes:
    /// `got 2 of its 3 arguments`.
    pub fn got(&self) -> String {
        let all = match &self.head {
            Head::Call { arity, .. } => *arity,
            Head::Value(_, args) => args.len() + self.holes.len(),
        };
        let got = if self.takes_previous { all } else { all - self.holes.len() };
        format!("got {got} of its {all} argument{}", if all == 1 { "" } else { "s" })
    }
}

/// How a value given to a function is fed to its last parameter, as the check decides it from the
/// types (`docs/lang/evaluation.md` 3): one of the 15 ways the junction rule applies with one
/// declared seq (lists) and one declared sum (`X?`), which converts to the seq (`junctions`).
/// Each is three parts (`Parts`): what it takes apart, how each result is made, and what it
/// does to a value before handing it on; the names say them in that order, `Pure` last for a
/// value handed on made the pure of the sum. The ways that take nothing apart also make a
/// result or an argument the value its parameter takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Feed {
    Whole,
    SeqMap,
    SeqConv,
    SeqJoin,
    SumJoin,
    SumMap,
    SumSeqJoin,
    ToSeq,
    SumToSeq,
    WholePure,
    SeqMapPure,
    SeqConvPure,
    SeqJoinPure,
    ToSeqPure,
    SumToSeqPure,
    /// No junction fits: the step is the function value of the call, no value filling it.
    NoFlow,
}

/// What a feed takes apart: nothing, a seq (each element), the sum (the value its bind tag
/// carries), or the sum converted to the seq first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Split {
    None,
    Seq,
    Sum,
    SumToSeq,
}

/// How a feed that takes a value apart makes each result: kept, being of what it took apart
/// already; made its pure; or converted to it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Each {
    Kept,
    Pure,
    Conv,
}

/// What a feed does to a value before handing it on: nothing, makes the seq of it alone, or
/// converts the sum to the seq.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Hand {
    AsIs,
    ToSeq,
    SumToSeq,
}

/// The parts of a feed; `pure`: each value handed on is first made the pure of the sum.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Parts {
    pub split: Split,
    pub each: Each,
    pub hand: Hand,
    pub pure: bool,
}

impl Parts {
    /// Any feed.
    pub fn any(self) -> bool {
        true
    }

    /// The value handed on as it is.
    pub fn as_is(self) -> bool {
        self.split == Split::None && self.hand == Hand::AsIs && !self.pure
    }

    /// The value handed on as it is or as the pure of the sum.
    pub fn whole(self) -> bool {
        self.split == Split::None && self.hand == Hand::AsIs
    }
}

const fn parts(split: Split, each: Each, hand: Hand, pure: bool) -> Parts {
    Parts { split, each, hand, pure }
}

impl Feed {
    pub const ALL: [Feed; 16] = [
        Feed::Whole, Feed::SeqMap, Feed::SeqConv, Feed::SeqJoin, Feed::SumJoin, Feed::SumMap,
        Feed::SumSeqJoin, Feed::ToSeq, Feed::SumToSeq, Feed::WholePure, Feed::SeqMapPure,
        Feed::SeqConvPure, Feed::SeqJoinPure, Feed::ToSeqPure, Feed::SumToSeqPure, Feed::NoFlow,
    ];

    /// The parts of each feed, in the order of `ALL`.
    const PARTS: [Parts; 16] = [
        parts(Split::None, Each::Kept, Hand::AsIs, false),
        parts(Split::Seq, Each::Pure, Hand::AsIs, false),
        parts(Split::Seq, Each::Conv, Hand::AsIs, false),
        parts(Split::Seq, Each::Kept, Hand::AsIs, false),
        parts(Split::Sum, Each::Kept, Hand::AsIs, false),
        parts(Split::Sum, Each::Pure, Hand::AsIs, false),
        parts(Split::SumToSeq, Each::Kept, Hand::AsIs, false),
        parts(Split::None, Each::Kept, Hand::ToSeq, false),
        parts(Split::None, Each::Kept, Hand::SumToSeq, false),
        parts(Split::None, Each::Kept, Hand::AsIs, true),
        parts(Split::Seq, Each::Pure, Hand::AsIs, true),
        parts(Split::Seq, Each::Conv, Hand::AsIs, true),
        parts(Split::Seq, Each::Kept, Hand::AsIs, true),
        parts(Split::None, Each::Kept, Hand::ToSeq, true),
        parts(Split::None, Each::Kept, Hand::SumToSeq, true),
        parts(Split::None, Each::Pure, Hand::AsIs, false),
    ];

    fn of(bits: u64) -> Feed {
        Feed::ALL[(bits & 15) as usize]
    }

    pub fn parts(self) -> Parts {
        Feed::PARTS[self as usize]
    }

    /// The feed of the parts `p`; the sum never takes its own pure, so the feeds that take it
    /// apart have no `pure`.
    pub fn with(p: Parts) -> Feed {
        let i = Feed::PARTS.iter().position(|q| *q == p).unwrap_or_else(|| unreachable!("no feed has the parts {p:?}"));
        Feed::ALL[i]
    }

    /// This feed with each value it hands on made the pure of the declared sum.
    pub fn pure(self) -> Feed {
        Feed::with(Parts { pure: true, ..self.parts() })
    }

    /// Whether it feeds each element of a seq.
    pub fn maps(self) -> bool {
        self.parts().split == Split::Seq
    }

    /// Whether it makes the seq of the value.
    pub fn lists(self) -> bool {
        self.parts().hand != Hand::AsIs
    }
}

/// Where the check writes how a node is fed (`Feed`) and how the results of its arguments are
/// made lists, and for a call of a function with constraints the dictionaries it passes:
/// shared by the copies of the node, which the copies of inline bodies hold.
#[derive(Clone, Copy)]
pub struct Cell(&'static CellData);

pub struct CellData {
    bits: std::sync::atomic::AtomicU64,
    dicts: std::sync::atomic::AtomicPtr<CallDicts>,
    fast: std::sync::atomic::AtomicU8,
    junction: std::sync::atomic::AtomicPtr<super::defs::Def>,
}

/// How a call of a method runs where the implementation the check found for it needs no steps of
/// a call: in place on words (`Impl::Operator`), or, for a comparison `==` whose dictionary is
/// structural, by `Value::same`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Fast {
    /// Not looked at yet.
    Unknown,
    /// As a call, by its dictionary.
    Call,
    Same,
    Op(super::std::Operator),
}

/// The dictionaries a call passes: how each is got, and all of them where none reads the run's
/// own, made once.
pub struct CallDicts {
    pub srcs: std::sync::Arc<[super::traits::DictSrc]>,
    pub built: Option<std::sync::Arc<[super::traits::Dict]>>,
}

/// The arguments whose result conversion a cell holds, 4 bits each after the feed's 4; the
/// check reports a conversion past them (`Cell::set_wrap`).
pub const WRAPPED: usize = 15;

impl Cell {
    pub fn new() -> Cell {
        const CHUNK: usize = 1024;
        thread_local! {
            static FREE: std::cell::Cell<&'static [CellData]> = const { std::cell::Cell::new(&[]) };
        }
        FREE.with(|f| {
            let mut free = f.get();
            if free.is_empty() {
                use std::sync::atomic::{AtomicPtr, AtomicU8, AtomicU64};
                let empty = |_| CellData {
                    bits: AtomicU64::new(0),
                    dicts: AtomicPtr::new(std::ptr::null_mut()),
                    fast: AtomicU8::new(0),
                    junction: AtomicPtr::new(std::ptr::null_mut()),
                };
                free = Box::leak((0..CHUNK).map(empty).collect::<Box<[_]>>());
            }
            let (c, rest) = free.split_first().unwrap();
            f.set(rest);
            Cell(c)
        })
    }

    #[inline]
    pub fn feed(self) -> Feed {
        Feed::of(self.0.bits.load(std::sync::atomic::Ordering::Relaxed))
    }

    /// Takes what `o` holds, its feed as it is (`Feed::Whole`).
    pub fn copy_whole(self, o: Cell) {
        let v = o.0.bits.load(std::sync::atomic::Ordering::Relaxed);
        self.0.bits.store(v & !15, std::sync::atomic::Ordering::Relaxed);
        if let Some(ds) = o.dicts() {
            self.set_dicts(ds.srcs.clone());
        }
        self.set_fast(o.fast());
    }

    pub fn set_feed(self, f: Feed) {
        let v = self.0.bits.load(std::sync::atomic::Ordering::Relaxed);
        self.0.bits.store(v & !15 | f as u64, std::sync::atomic::Ordering::Relaxed);
    }

    /// The reading of a `Choice` the check picked; its cell holds no feed.
    pub fn pick(self) -> Option<usize> {
        (self.0.bits.load(std::sync::atomic::Ordering::Relaxed) as usize).checked_sub(1)
    }

    pub fn set_pick(self, k: usize) {
        self.0.bits.store(k as u64 + 1, std::sync::atomic::Ordering::Relaxed);
    }

    /// How the result of argument `i` is made the value its parameter takes.
    #[inline]
    pub fn wrap(self, i: usize) -> Feed {
        match i < WRAPPED {
            true => Feed::of(self.0.bits.load(std::sync::atomic::Ordering::Relaxed) >> (4 + 4 * i)),
            false => Feed::Whole,
        }
    }

    /// Writes the conversion of argument `i`; false where it is past those a cell holds and is
    /// not `Whole`.
    pub fn set_wrap(self, i: usize, f: Feed) -> bool {
        if i >= WRAPPED {
            return f == Feed::Whole;
        }
        let v = self.0.bits.load(std::sync::atomic::Ordering::Relaxed);
        self.0.bits.store(v & !(15 << (4 + 4 * i)) | (f as u64) << (4 + 4 * i), std::sync::atomic::Ordering::Relaxed);
        true
    }

    /// The `@junction` definition the check chose for the node, where it chose one.
    pub fn junction(self) -> Option<&'static super::defs::Def> {
        let p = self.0.junction.load(std::sync::atomic::Ordering::Acquire);
        // SAFETY: a non-null pointer is one `set_junction` took from an `Arc` it never drops.
        unsafe { p.as_ref() }
    }

    /// Writes the `@junction` definition chosen for the node.
    pub fn set_junction(self, d: std::sync::Arc<super::defs::Def>) {
        if self.junction().is_none_or(|e| !std::ptr::eq(e, &*d)) {
            let p = std::sync::Arc::into_raw(d).cast_mut();
            self.0.junction.store(p, std::sync::atomic::Ordering::Release);
        }
    }

    /// The dictionaries a call passes, one for each constraint of the function it calls.
    #[inline]
    pub fn dicts(self) -> Option<&'static CallDicts> {
        let p = self.0.dicts.load(std::sync::atomic::Ordering::Acquire);
        // SAFETY: a non-null pointer is one `set_dicts` leaked, never freed.
        unsafe { p.as_ref() }
    }

    /// Whether `o` is this cell.
    pub fn same(self, o: Cell) -> bool {
        std::ptr::eq(self.0, o.0)
    }

    /// Writes the dictionaries the check gives the call, once.
    pub fn set_dicts(self, srcs: std::sync::Arc<[super::traits::DictSrc]>) {
        if self.dicts().is_none() {
            let built = (!srcs.iter().any(super::traits::DictSrc::reads_run)).then(|| srcs.iter().map(|s| s.get(None)).collect());
            let p = Box::leak(Box::new(CallDicts { srcs, built }));
            let _ = self.0.dicts.compare_exchange(std::ptr::null_mut(), p, std::sync::atomic::Ordering::AcqRel, std::sync::atomic::Ordering::Acquire);
        }
    }

    /// How the call of a method runs (`Fast`).
    #[inline]
    pub fn fast(self) -> Fast {
        match self.0.fast.load(std::sync::atomic::Ordering::Relaxed) {
            0 => Fast::Unknown,
            1 => Fast::Call,
            2 => Fast::Same,
            c => Fast::Op(super::std::Operator::of_code(c - 3)),
        }
    }

    pub fn set_fast(self, f: Fast) {
        let c = match f {
            Fast::Unknown => 0,
            Fast::Call => 1,
            Fast::Same => 2,
            Fast::Op(o) => 3 + o.code(),
        };
        self.0.fast.store(c, std::sync::atomic::Ordering::Relaxed);
    }
}

impl Default for Cell {
    fn default() -> Cell {
        Cell::new()
    }
}

impl PartialEq for Cell {
    fn eq(&self, _: &Cell) -> bool {
        true
    }
}

impl fmt::Debug for Cell {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{:?}", self.feed())
    }
}

/// Where the check writes the type of a node: shared by the copies of the node.
#[derive(Clone, Copy)]
pub struct TyCell(&'static std::sync::RwLock<Option<Ty>>);

impl TyCell {
    pub fn get(self) -> Option<Ty> {
        self.0.read().ok().and_then(|t| t.clone())
    }

    pub fn set(self, t: Ty) {
        if let Ok(mut s) = self.0.write() {
            *s = Some(t);
        }
    }
}

impl Default for TyCell {
    fn default() -> TyCell {
        TyCell(Box::leak(Box::new(std::sync::RwLock::new(None))))
    }
}

impl PartialEq for TyCell {
    fn eq(&self, _: &TyCell) -> bool {
        true
    }
}

impl fmt::Debug for TyCell {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{:?}", self.get())
    }
}

/// The arguments of an application, and the cell of how it is fed.
#[derive(Clone)]
pub struct Args {
    list: std::sync::Arc<[Pipe]>,
    pub cell: Cell,
}

impl Args {
    /// `list` with the cell `cell`, as a copy of an application keeps it.
    pub fn with_cell(list: Vec<Pipe>, cell: Cell) -> Args {
        Args { list: list.into(), cell }
    }
}

impl std::ops::Deref for Args {
    type Target = [Pipe];

    #[inline]
    fn deref(&self) -> &[Pipe] {
        &self.list
    }
}

impl From<Vec<Pipe>> for Args {
    fn from(v: Vec<Pipe>) -> Args {
        Args { list: v.into(), cell: Cell::new() }
    }
}

impl From<&[Pipe]> for Args {
    fn from(v: &[Pipe]) -> Args {
        Args { list: v.into(), cell: Cell::new() }
    }
}

impl FromIterator<Pipe> for Args {
    fn from_iter<I: IntoIterator<Item = Pipe>>(it: I) -> Args {
        it.into_iter().collect::<Vec<_>>().into()
    }
}

impl PartialEq for Args {
    fn eq(&self, o: &Args) -> bool {
        self.list == o.list
    }
}

impl fmt::Debug for Args {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        self.list.fmt(f)
    }
}

/// A variable or parameter, resolved when parsed.
#[derive(Clone, Debug, PartialEq)]
pub enum Slot {
    /// A global variable, by its position in `VARS`, looked up along the calls.
    Global(usize),
    /// A local variable of the run, looked up in the text. A value variable read gives its
    /// value whatever the step is given; a function variable is applied to that value.
    Local(String, Holds),
    /// A function parameter of the function whose body this is, by its position, and its name:
    /// the argument runs where the call is written (a value parameter is read as a local
    /// variable; this reads its argument only where an `@inline` call binds it). The cell holds
    /// how a step of it is fed the value it is given.
    Param(usize, String, Cell),
    /// The argument a function value was given for its parameter `k` (`Apply::holes`), in the
    /// run of the call it completes.
    Given(usize),
}

/// What a local variable holds.
#[derive(Clone, Debug, PartialEq)]
pub enum Holds {
    /// The value its binding gives, of the type the check gives that binding.
    Value,
    /// A function value of the type; the cell of a read holds how it is fed the value it is given.
    Fn(super::types::Ty, Cell),
}

impl Holds {
    /// The value it holds, for messages.
    pub fn what(&self) -> String {
        match self {
            Holds::Value => "a value".into(),
            Holds::Fn(t, _) => format!("a function {t}"),
        }
    }
}

/// The function an `App` applies: a built-in or a `def`.
#[derive(Clone, Debug, PartialEq)]
pub enum Fun {
    Builtin(&'static super::builtins::Builtin),
    Def(std::sync::Arc<Call>),
}

impl Fun {
    /// The type of the parameter argument `i` of `args` is for; `None` for the last parameter
    /// written after the arguments of a function that gives a number, or as the only one (`parse`).
    pub fn param_ty(&self, args: &[Pipe], i: usize) -> Option<&super::types::Ty> {
        match self {
            Fun::Builtin(b) if b.last_at(args) == Some(i) => None,
            Fun::Builtin(b) => b.sig.params.get(i).or(b.sig.params.last()).map(|p| &p.ty),
            Fun::Def(c) => c.def.params.get(i).map(|p| &p.ty),
        }
    }
}

impl Pipe {
    /// The built-in function `name` applied to `args`; `name` must be declared.
    #[cfg(test)]
    pub fn app(name: &str, args: Vec<Pipe>) -> Pipe {
        let b = super::builtins::builtin(name).unwrap_or_else(|| panic!("no built-in {name}"));
        Pipe::App(Fun::Builtin(b), args.into())
    }

    /// The same node fed its value as it is where the check found no junction for it
    /// (`Feed::NoFlow`): the call its function value makes.
    pub fn fed_whole(&self) -> Pipe {
        let p = self.with_fresh_cell();
        match (self, &p) {
            (Pipe::App(_, a), Pipe::App(_, b)) => b.cell.copy_whole(a.cell),
            _ => {}
        }
        p
    }

    /// The same node with a cell of its own, for a use of it that the check feeds apart; an
    /// `@inline` call with a copy of the body of its own.
    pub fn with_fresh_cell(&self) -> Pipe {
        match self {
            Pipe::App(Fun::Def(c), args) if c.def.inline => {
                let c = Call::new(&c.def, args).unwrap_or_else(|e| unreachable!("the arguments of a call read before take the same names: {e}"));
                Pipe::App(Fun::Def(std::sync::Arc::new(c)), Args::from(&args[..]))
            }
            Pipe::App(f, args) => Pipe::App(f.clone(), Args::from(&args[..])),
            p => p.clone(),
        }
    }

    /// The `Def` this calls, and the arguments.
    pub fn call(&self) -> Option<(&std::sync::Arc<Call>, &[Pipe])> {
        match self {
            Pipe::App(Fun::Def(c), args) => Some((c, args)),
            _ => None,
        }
    }

    /// Whether this is a function value or a function variable: `print` writes its signature.
    pub fn is_function_value(&self) -> bool {
        matches!(self, Pipe::Var(Slot::Local(_, Holds::Fn(..))) | Pipe::FnValue(_))
    }

    /// Whether this gives a term? (`(main r)`, `(index i r)`, `main`): steps whose last takes a
    /// value of a junction declaration and gives one of a declaration that converts to it, one
    /// element or none.
    pub fn picks(&self) -> bool {
        match self {
            Pipe::App(Fun::Builtin(b), _) => {
                let outer = super::junctions::outer;
                b.sig.last.as_ref().and_then(|i| outer(&i.ty)).zip(outer(&b.sig.result)).is_some_and(|((n, _), (m, _))| m.converts(n))
            }
            Pipe::Seq(ps) => ps.last().is_some_and(Pipe::picks),
            Pipe::App(Fun::Def(c), _) => c.def.picks(),
            _ => false,
        }
    }

    /// The global variable at `i`, read.
    pub fn global(i: usize) -> Pipe {
        Pipe::Var(Slot::Global(i))
    }

    /// `x = e` for the global variable at `i`.
    pub fn assign(i: usize, e: Pipe) -> Pipe {
        Pipe::Bind(Slot::Global(i), std::sync::Arc::new(e), Default::default())
    }
}

impl fmt::Display for Pipe {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", show(self))
    }
}

impl Pipe {
    /// `f` on each pipeline directly inside `self`, also inside its expressions: the
    /// pipeline arguments, the steps of a sequence and the last arguments written of calls, the
    /// pipeline arguments of a call (not the body it calls).
    pub fn each<'p>(&'p self, f: &mut dyn FnMut(&'p Pipe)) {
        match self {
            Pipe::App(fun, args) => {
                for (i, a) in args.iter().enumerate() {
                    match fun.param_ty(args, i) {
                        Some(t) if !t.is_step() => a.each_in_expr(f),
                        _ => f(a),
                    }
                }
            }
            Pipe::Seq(ps) => ps.iter().for_each(f),
            Pipe::Bind(_, p, _) => f(p),
            Pipe::Tuple(ps) => ps.iter().for_each(|(q, _)| f(q)),
            Pipe::Unpack(_, q) => f(q),
            Pipe::Apply(a) => match &a.head {
                Head::Call { call, .. } => call.each(f),
                Head::Value(h, args) => {
                    f(h);
                    args.iter().for_each(|(q, _)| f(q));
                }
            },
            Pipe::Choice(c) => c.readings.iter().flatten().for_each(f),
            Pipe::Lit(_) | Pipe::Name(_) | Pipe::Var(_) | Pipe::FnValue(_) => {}
        }
    }

    /// `each` for the value argument `self`: a sequence's steps before the last are pipelines,
    /// the last is read as a value argument again.
    fn each_in_expr<'p>(&'p self, f: &mut dyn FnMut(&'p Pipe)) {
        match self {
            Pipe::Seq(ps) => {
                let (e, steps) = ps.split_last().expect("a sequence has a last step");
                steps.iter().for_each(&mut *f);
                e.each_in_expr(f);
            }
            e => e.each(f),
        }
    }
}

/// The operator `p` is a call of, written infix or prefix, and its operands.
pub(crate) fn op_of(p: &Pipe) -> Option<(&str, &[Pipe])> {
    match p {
        Pipe::App(Fun::Builtin(b), args) if b.sig.is_op() => Some((b.name, args)),
        Pipe::App(Fun::Def(c), args) if super::lexer::is_operator(&c.def.name) => Some((c.def.name.as_str(), args)),
        _ => None,
    }
}

/// Whether `p` is written as a value: a literal or a call written infix or prefix.
pub(crate) fn written_value(p: &Pipe) -> bool {
    matches!(p, Pipe::Lit(_)) || op_of(p).is_some()
}

/// The local variable `n` as written: the copy of an `@inline` call's own (`g#3`) is `g`.
pub(crate) fn written(n: &str) -> &str {
    n.split('#').next().unwrap_or(n)
}

/// The name of the value variable or the global variable `p` reads.
pub(crate) fn value_name(p: &Pipe) -> Option<String> {
    match p {
        Pipe::Var(Slot::Local(n, Holds::Value)) => Some(n.clone()),
        Pipe::Var(Slot::Global(i)) => Some(var(*i).shown()),
        _ => None,
    }
}

/// Whether `p` gives what it gives whatever it is given: it starts with a value.
pub fn starts_with_value(p: &Pipe) -> bool {
    match p {
        p if value_name(p).is_some() => true,
        Pipe::Lit(_) | Pipe::Var(Slot::Global(_)) => true,
        Pipe::Seq(ps) => ps.first().is_some_and(starts_with_value),
        Pipe::App(Fun::Def(c), args) if c.def.step() && args.len() > c.def.sig.params.len() => starts_with_value(&args[c.def.sig.params.len()]) && !super::check::reads_beside(&args[..c.def.sig.params.len()], &c.def.sig.params),
        Pipe::App(Fun::Def(c), _) => !c.def.step(),
        Pipe::App(Fun::Builtin(b), args) if let Some(k) = b.last_at(args) => starts_with_value(&args[k]) && !super::check::reads_beside(&args[..k], &b.sig.params),
        Pipe::App(Fun::Builtin(b), _) => b.sig.last.is_none() && b.sig.params.is_empty() && !b.sig.gives_nothing(),
        Pipe::Apply(a) => !a.takes_previous,
        _ => false,
    }
}

/// The type of the value `p` gives where it is a tuple by how it is written: a tuple, a call
/// of a function that gives a tuple, or a sequence that ends in one; `None` for anything else,
/// whose type the check gives.
pub fn value_ty(p: &Pipe) -> Option<Ty> {
    match p {
        Pipe::Tuple(ps) => Some(Ty::Tuple(ps.iter().map(|(_, t)| t.clone()).collect())),
        Pipe::App(Fun::Def(c), _) => c.def.gives().cloned(),
        Pipe::App(Fun::Builtin(b), _) => b.sig.result.positions().map(|_| b.sig.result.clone()),
        Pipe::Seq(ps) => ps.iter().rev().find(|q| !passes_on(q)).and_then(value_ty),
        _ => None,
    }
}

/// The name of the value a step is given, which the arms of `case` bind: no name of the
/// language.
pub(crate) const GIVEN: &str = "#given";

/// The tuple the step is given, read: a name, which a step reads as the value it is given.
pub(crate) fn given_value() -> Pipe {
    Pipe::Name(GIVEN.into())
}

/// Whether `p` reads the tuple the step is given (`given_value`).
pub(crate) fn is_given(p: &Pipe) -> bool {
    matches!(p, Pipe::Name(n) if n == GIVEN)
}

/// Whether the step `p` gives no value of its own, passing on the one it is given: an
/// assignment, or a call of a function without a result (`print`, `assert`, such a `def`).
pub(crate) fn passes_on(p: &Pipe) -> bool {
    match p {
        Pipe::Bind(..) | Pipe::Unpack(..) => true,
        Pipe::App(Fun::Builtin(b), _) => b.sig.gives_nothing(),
        Pipe::App(Fun::Def(c), _) => c.def.sig.gives_nothing(),
        _ => false,
    }
}

/// The function without a result the step `p` calls where `p` gives no value of its own (a
/// call of it, or steps that are all such), for errors; `None` where it gives one.
pub(crate) fn no_value_of(p: &Pipe) -> Option<String> {
    match p {
        Pipe::App(Fun::Builtin(b), _) if b.sig.gives_nothing() => Some(b.shown()),
        Pipe::App(Fun::Def(c), _) if c.def.sig.gives_nothing() => Some(c.def.shown()),
        Pipe::Seq(ps) if !ps.is_empty() && ps.iter().all(passes_on) => ps.iter().rev().find_map(no_value_of),
        _ => None,
    }
}

/// Whether `p` gives a tuple.
pub fn gives_tuple(p: &Pipe) -> bool {
    value_ty(p).is_some_and(|t| t.positions().is_some())
}

/// The right side of an assignment.
pub fn show_assigned(e: &Pipe) -> String {
    show_expr(e, 1)
}

/// `e` where an operand of precedence `need` stands: `||` is 1, `&&` 2, `!` 3, a comparison
/// 4, `+ -` 5, `* /` 6, the rest 7.
pub(crate) fn show_expr(e: &Pipe, need: u8) -> String {
    let (s, prec) = match e {
        Pipe::Lit(l @ Lit::Word(_)) => (super::builtins::literal_text(l), 7),
        _ if let Some((o, args)) = op_of(e) => {
            let p = super::lexer::precedence(o).expect("an operator");
            match args {
                [x] => (format!("{o}{}", show_expr(x, 7)), p),
                [x, y] if p == 4 => (format!("{} {o} {}", show_expr(x, 5), show_expr(y, 5)), p),
                [x, y] if p > 4 => (format!("{} {o} {}", show_expr(x, p), show_expr(y, p + 1)), p),
                xs => (xs.iter().map(|c| show_expr(c, p + 1)).collect::<Vec<_>>().join(&format!(" {o} ")), p),
            }
        }
        Pipe::App(Fun::Builtin(b), args) if let Some(c) = super::sums::cases(b) => (super::sums::shown(c, args, &stage), 7),
        Pipe::App(Fun::Builtin(b), args) if args.is_empty() => (b.shown(), 7),
        Pipe::App(Fun::Builtin(b), args) => (form(&b.shown(), &args.iter().map(|a| if let Pipe::Name(n) = a { n.clone() } else { show_expr(a, 1) }).collect::<Vec<_>>()), 7),
        Pipe::Var(Slot::Global(i)) => (var(*i).shown(), 7),
        Pipe::Var(Slot::Param(_, n, _)) => (n.clone(), 7),
        p @ Pipe::Seq(_) if let Some(s) = inline_last_written(p) => (s, 7),
        Pipe::Seq(ps) => match &ps[..] {
            [g, f] if let Some(r) = value_name(g)
                && (matches!(f, Pipe::App(Fun::Builtin(b), _) if b.sig.last.as_ref().is_some_and(|i| i.ty.is_value())) || matches!(f, Pipe::Var(Slot::Param(..) | Slot::Local(_, Holds::Fn(..))))) =>
            {
                let s = show_expr(f, 7);
                let inner = s.strip_prefix('(').and_then(|s| s.strip_suffix(')')).unwrap_or(&s);
                (format!("({inner} {r})"), 7)
            }
            _ => (format!("({})", piped(e).unwrap()), 7),
        },
        Pipe::App(Fun::Def(_), _) => (show(e), 7),
        p => (show(p), 7),
    };
    if prec < need { format!("({s})") } else { s }
}

/// The sequence `e` written as steps, `p | e`, its last step where an operand stands.
pub(crate) fn piped(e: &Pipe) -> Option<String> {
    match e {
        Pipe::Seq(ps) => {
            let (last, steps) = ps.split_last()?;
            let steps = match steps {
                [p] => show(p),
                ps => show(&Pipe::Seq(ps.to_vec())),
            };
            Some(format!("{steps} | {}", show_expr(last, 1)))
        }
        _ => None,
    }
}

/// `e` as an argument of a form.
fn show_arg(e: &Pipe) -> String {
    match op_of(e) {
        Some(("!", [x])) => format!("!{}", show_arg(x)),
        _ => show_expr(e, 7),
    }
}

/// `p` written as a stage: a sequence in parentheses.
pub fn show_stage(p: &Pipe) -> String {
    stage(p)
}

/// A call of an `@inline` function with its last parameter written, `(main r)`, as written.
fn inline_last_written(p: &Pipe) -> Option<String> {
    let Pipe::Seq(ps) = p else { return None };
    let [g, call @ Pipe::App(Fun::Def(c), _)] = &ps[..] else { return None };
    let g = match g {
        g if let Some(n) = value_name(g) => n,
        g if c.last_written => stage(g),
        _ => return None,
    };
    if !(c.def.inline && c.def.last.is_some()) {
        return None;
    }
    let f = show(call);
    Some(match f.strip_suffix(')') {
        Some(head) if f.starts_with('(') => format!("{head} {g})"),
        _ => format!("({f} {g})"),
    })
}

pub(crate) fn stage(p: &Pipe) -> String {
    if let Some(s) = inline_last_written(p) {
        return s;
    }
    match p {
        Pipe::Seq(ps) if ps.len() > 1 => format!("({})", show(p)),
        _ => show(p),
    }
}

/// A pipeline argument of a call: a stage, an assignment in parentheses, a value written out as
/// an argument.
fn arg_stage(p: &Pipe) -> String {
    match p {
        Pipe::Bind(..) => format!("({})", show(p)),
        p if written_value(p) => show_arg(p),
        _ => stage(p),
    }
}

pub(crate) fn form(head: &str, args: &[String]) -> String {
    format!("({head} {})", args.join(" "))
}

/// An argument of a step that is not a pipeline.
fn show_fixed(a: &Pipe) -> String {
    match a {
        Pipe::Name(n) => n.clone(),
        a => show_arg(a),
    }
}

/// The argument `a` of a call for the parameter `p`.
fn show_call_arg(a: &Pipe, p: &Param) -> String {
    match (&p.ty, a) {
        (_, Pipe::Name(n)) => n.clone(),
        (t, a) if !t.is_step() && let Some(n) = value_name(a) => n,
        (t, a) if t.is_step() => arg_stage(a),
        (_, a) => show_arg(a),
    }
}

/// `p` in the pipeline language, on one line.
pub fn show(p: &Pipe) -> String {
    let stages = |ps: &[Pipe]| ps.iter().map(stage).collect::<Vec<_>>();
    match p {
        p if op_of(p).is_some() => show_expr(p, 1),
        Pipe::App(Fun::Builtin(b), args) if let Some(c) = super::sums::cases(b) => super::sums::shown(c, args, &stage),
        Pipe::App(Fun::Builtin(b), args) if b.sig.params.is_empty() && !args.is_empty() => form(&b.shown(), &args.iter().map(|a| if let Pipe::Lit(Lit::Str(t)) = a { quoted(t) } else { show_expr(a, 7) }).collect::<Vec<_>>()),
        Pipe::App(Fun::Builtin(b), args) => {
            let shown: Vec<String> = args.iter().enumerate().map(|(i, a)| if b.sig.param(i).is_some_and(|p| p.ty.is_step()) { arg_stage(a) } else { show_fixed(a) }).collect();
            if shown.is_empty() { b.shown() } else { form(&b.shown(), &shown) }
        }
        p if let Some(s) = inline_last_written(p) => s,
        Pipe::Seq(ps) if ps.len() > 1 => stages(ps).join(" | "),
        Pipe::Seq(ps) => format!("({})", stages(ps).join(" | ")),
        Pipe::FnValue(q) => show(q),
        Pipe::Choice(c) => c.shown().map_or_else(String::new, show),
        Pipe::Apply(a) => match &a.head {
            Head::Call { written, .. } => show(written),
            Head::Value(h, args) if args.is_empty() => show(h),
            Head::Value(h, args) => form(&show(h), &args.iter().map(|(q, t)| show_value_arg(q, t)).collect::<Vec<_>>()),
        },
        Pipe::Tuple(ps) => format!("({})", ps.iter().map(|(q, _)| if written_value(q) { show_expr(q, 1) } else { stage(q) }).collect::<Vec<_>>().join(", ")),
        Pipe::Unpack(slots, q) => {
            let names: Vec<String> = slots
                .iter()
                .map(|x| match x {
                    Slot::Local(n, Holds::Fn(t, _)) => format!("{n}:{t}"),
                    Slot::Local(n, _) => n.clone(),
                    x => format!("{x:?}"),
                })
                .collect();
            format!("({}) = {}", names.join(", "), show_tuple_taken(q))
        }
        Pipe::App(Fun::Def(c), args) => {
            let all: Vec<String> = args.iter().zip(c.params().iter()).map(|(a, p)| show_call_arg(a, p)).chain(args.get(c.def.params.len()).map(stage)).collect();
            if all.is_empty() { c.def.shown() } else { form(&c.def.shown(), &all) }
        }
        Pipe::Var(Slot::Param(_, n, _) | Slot::Local(n, _)) | Pipe::Name(n) => written(n).into(),
        Pipe::Var(Slot::Given(k)) => format!("#{k}"),
        Pipe::Lit(Lit::Str(t)) => quoted(t),
        Pipe::Bind(Slot::Local(n, Holds::Value), q, _) => format!("{} = {}", written(n), bound(q, show(q))),
        Pipe::Bind(Slot::Local(n, Holds::Fn(t, _)), q, _) if t.is_step() => format!("{n}:{t} = {}", stage(q)),
        Pipe::Bind(Slot::Local(n, Holds::Fn(t, _)), q, _) => format!("{n}:{t} = {}", show_assigned(q)),
        Pipe::Bind(Slot::Global(i), v, _) => format!("{} = {}", var(*i).shown(), show_assigned(v)),
        Pipe::Bind(Slot::Param(..), _, _) => unreachable!("a parameter is not assigned"),
        e => show_expr(e, 1),
    }
}

/// The argument `q` of type `t` of a function value.
fn show_value_arg(q: &Pipe, t: &Ty) -> String {
    match (t, q) {
        (_, q) if written_value(q) => show_arg(q),
        (_, Pipe::Var(Slot::Local(n, _))) => n.clone(),
        (_, q) => stage(q),
    }
}

/// `q` written where a value is taken: a call with its last parameter written as written
/// (`(f x g)`), else as a stage.
fn show_taken(q: &Pipe) -> String {
    match q {
        Pipe::Seq(ps) if matches!(&ps[..], [g, Pipe::App(..)] if value_name(g).is_some()) => {
            let (Some(g), call) = (value_name(&ps[0]), show(&ps[1])) else { unreachable!() };
            match call.strip_suffix(')') {
                Some(c) if call.starts_with('(') => format!("{c} {g})"),
                _ => format!("({call} {g})"),
            }
        }
        q => show(q),
    }
}

/// `q` written where a tuple is taken: as `show_taken`, a sequence in parentheses.
pub(crate) fn show_tuple_taken(q: &Pipe) -> String {
    match q {
        Pipe::Seq(ps) if ps.len() == 2 && value_name(&ps[0]).is_some() => show_taken(q),
        q => stage(q),
    }
}

/// The right side `q` of a `Bind`, written `s`, as a stage: an assignment in parentheses.
fn bound(q: &Pipe, s: String) -> String {
    match q {
        Pipe::Seq(ps) if ps.len() > 1 => format!("({s})"),
        Pipe::Bind(..) => format!("({s})"),
        _ => s,
    }
}

pub(crate) const WIDTH: usize = 100;

/// `p` in the pipeline language over several lines, each at most about `WIDTH` wide, nested
/// pipelines indented.
pub fn pretty(p: &Pipe) -> String {
    pretty_at(p, 0)
}

pub(crate) fn pretty_at(p: &Pipe, indent: usize) -> String {
    let one = show(p);
    if indent + one.len() <= WIDTH {
        return one;
    }
    let pad = " ".repeat(indent + 2);
    let nested = |head: &str, fixed: Vec<String>, ps: Vec<&Pipe>| {
        let mut s = format!("({head}");
        for f in fixed {
            s += &format!(" {f}");
        }
        for q in ps {
            let body = pretty_stage(q, indent + 2);
            s += &format!("\n{pad}{}", if matches!(q, Pipe::Bind(..)) { format!("({body})") } else { body });
        }
        s + ")"
    };
    match p {
        Pipe::Seq(ps) if ps.len() > 1 => {
            let lines: Vec<String> = ps.iter().enumerate().map(|(i, q)| pretty_stage(q, if i == 0 { indent } else { indent + 2 })).collect();
            lines.join(&format!("\n{}| ", " ".repeat(indent)))
        }
        Pipe::Seq(ps) => format!("({})", pretty_at(&ps[0], indent + 1)),
        Pipe::App(Fun::Builtin(b), _) if super::sums::cases(b).is_some() => one,
        Pipe::App(Fun::Builtin(b), args) if b.sig.params.iter().any(|q| nests(&q.ty)) => {
            let step = |i: usize| b.sig.param(i).is_some_and(|p| nests(&p.ty));
            // The arguments after the first on a line of its own each get one, in order.
            let first = (0..args.len()).find(|i| step(*i)).unwrap_or(args.len());
            let fixed = args[..first].iter().map(show_fixed).collect();
            nested(&b.shown(), fixed, args[first..].iter().collect())
        }
        Pipe::App(Fun::Def(c), args) if !args.is_empty() && args.len() <= c.def.params.len() => {
            let params = &*c.params();
            let names = args.iter().zip(params).take_while(|(a, p)| !p.ty.is_step() && (written_value(a) || matches!(a, Pipe::Var(Slot::Global(_))))).count();
            let pipes: Vec<&Pipe> = args.iter().zip(params).skip(names).filter(|(_, p)| nests(&p.ty)).map(|(q, _)| q).collect();
            if names + pipes.len() < args.len() {
                return one;
            }
            nested(&c.def.shown(), args[..names].iter().zip(params).map(|(a, p)| show_call_arg(a, p)).collect(), pipes)
        }
        Pipe::Bind(Slot::Local(n, Holds::Value), q, _) => format!("{} = {}", written(n), bound(q, pretty_at(q, indent + 2))),
        Pipe::Unpack(slots, q) if matches!(&**q, Pipe::App(..)) => {
            let names: Vec<&str> = slots.iter().map(|x| if let Slot::Local(n, _) = x { n.as_str() } else { unreachable!("a tuple binds local variables") }).collect();
            format!("({}) = {}", names.join(", "), pretty_at(q, indent + 2))
        }
        _ => one,
    }
}

/// Whether an argument for a parameter of type `t` is written on a line of its own where a call
/// is spread over several: a function that gives a list or no value of a foreign type.
fn nests(t: &Ty) -> bool {
    matches!(t, Ty::Fn(_, r) if r.is_list() || !matches!(**r, Ty::Foreign(..)))
}

/// A stage of a sequence: a nested sequence in parentheses.
fn pretty_stage(p: &Pipe, indent: usize) -> String {
    let s = pretty_at(p, indent);
    if matches!(p, Pipe::Seq(ps) if ps.len() > 1) { format!("({s})") } else { s }
}
