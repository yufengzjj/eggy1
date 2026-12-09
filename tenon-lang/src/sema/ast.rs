//! The tree of Tenon and how it is printed back as source.

use super::defs::Call;
use crate::sym::{Full, Name, Sym};
use crate::types::{Param, Ty};
use crate::interp::vars::var;
use std::fmt;
use std::fmt::Write as _;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU64, Ordering};

/// A term of Tenon (`crate`): a step, which maps the value it is given
/// to another (`lowbits |> rewrite |> (repeat 3 egglog)`, `size + 1`). Every function, built-in
/// (the operators too) or defined, is applied by an `App`.
#[derive(Clone, Debug, PartialEq)]
pub enum Pipe {
    /// A literal, of the type a `(literal ...)` item seen where it is written binds.
    Lit(Lit),
    /// The value variable a built-in binds or reads (`(label t)`).
    Name(Name),
    /// A read of a variable or parameter.
    Var(Slot),
    /// A function applied to its arguments in the order of its parameters; a last parameter
    /// written follows the others (`(minimal lim g)`, `(size (main g))`;
    /// `builtins::Builtin::last_at`). Written without the arguments it is a function value
    /// (`print`).
    App(Fun, Args),
    /// Each in turn on what the one before gives (`a |> b`), as a scope; it gives what the last
    /// gives (`(lowbits |> size)`).
    Seq(Placed<[Pipe]>),
    /// `NAME = VALUE`, the value it is given passing on unchanged. A global binds in the enclosing
    /// scope to the value the right side gives, a value variable to the value the right side gives
    /// as a scope of its own, in the run's table, a function variable to the right side as a
    /// closure over the values of the variables it reads (`crate::interp::eval::Closure`). The cell
    /// holds the `@convert` the value bound takes, for a function variable the one its result
    /// takes. The right side holds where the whole assignment is written.
    Bind(Slot, Placed<Pipe>, Cell),
    /// A function, built-in or `def`, written alone where it is not applied: in an argument
    /// of a type of its own (`Sig::each`, `print`) where it lacks other arguments or the step
    /// has no previous output, or a function without a result with no previous output.
    FnValue(std::sync::Arc<Pipe>),
    /// A tuple `(a, b, ...)`: each position and its type, evaluated on the value the step is given.
    /// The positions, and the cell of the `@convert`s of the results of those of function type.
    Tuple(Placed<[(Pipe, Ty)]>, Cell),
    /// `(a, b, ...) = t`: each local variable bound to its position of the tuple `t`, the value
    /// it is given passing on. The right side holds where the whole assignment is written.
    Unpack(std::sync::Arc<[Slot]>, Placed<Pipe>),
    /// A function applied to fewer arguments than it takes, or a function value applied to
    /// arguments (`tenon-lang/docs/evaluation.md` section 8).
    Apply(std::sync::Arc<Apply>),
    /// The readings of one item where how it is read depends on a type the check gives: an
    /// argument of a function of the group read together, or the steps after a call of one
    /// (`Choice`). Only the check sees it: the reading it picks takes its place before the run.
    Choice(std::sync::Arc<Choice>),
}

impl Drop for Pipe {
    fn drop(&mut self) {
        if !matches!(self, Pipe::Lit(_) | Pipe::Name(_) | Pipe::Var(_)) {
            crate::interp::eval::drop_deep(self, || Pipe::Var(Slot::Global(0)));
        }
    }
}

/// A fact about nodes of programs, each found once for a pass that asks it of a node and of the
/// nodes around it: a call by its arguments and function, a sequence by its steps, a choice by
/// itself (readings share it, so it is found once however many readings hold it). The table holds
/// each node it has, so no other node takes the address it is found by while the table lives.
pub(crate) struct Facts<V>(crate::hash::FastMap<(usize, usize), (Pipe, V)>);

/// The choices a walk with `Pipe::each` has gone into, by address: readings share them, so it
/// goes into each once.
#[derive(Default)]
pub(crate) struct Walked(std::cell::RefCell<rustc_hash::FxHashSet<usize>>);

impl<V: Copy> Default for Facts<V> {
    fn default() -> Self {
        Facts(Default::default())
    }
}

impl<V: Copy> Facts<V> {
    fn key(p: &Pipe) -> Option<(usize, usize)> {
        match p {
            Pipe::App(f, args) => Some((Arc::as_ptr(&args.list) as *const Pipe as usize, f.addr())),
            Pipe::Seq(ps) => Some((Arc::as_ptr(ps.arc()) as *const Pipe as usize, 0)),
            Pipe::Choice(c) => Some((Arc::as_ptr(c) as usize, 0)),
            _ => None,
        }
    }

    pub(crate) fn get(&self, p: &Pipe) -> Option<V> {
        Self::key(p).and_then(|k| self.0.get(&k)).map(|(_, v)| *v)
    }

    pub(crate) fn put(&mut self, p: &Pipe, v: V) {
        if let Some(k) = Self::key(p) {
            self.0.insert(k, (p.clone(), v));
        }
    }

    /// `f` of `p`, found once.
    pub(crate) fn of(&mut self, p: &Pipe, f: impl FnOnce(&mut Self) -> V) -> V {
        if let Some(v) = self.get(p) {
            return v;
        }
        let v = f(self);
        self.put(p, v);
        v
    }
}

impl Pipe {
    /// The steps of a sequence, or the term alone.
    pub(crate) fn into_steps(self) -> Vec<Pipe> {
        match &self {
            Pipe::Seq(ps) => ps.to_vec(),
            _ => vec![self],
        }
    }
}

/// Where a node is written: the part of its source text it is read from, which names it in
/// messages; none for a node the language makes. Nodes compare equal wherever they are written.
#[derive(Clone, Default)]
pub struct At(Option<crate::parse::source::Written>);

impl At {
    pub fn of(w: crate::parse::source::Written) -> At {
        At(Some(w))
    }

    pub fn get(&self) -> Option<&crate::parse::source::Written> {
        self.0.as_ref()
    }

    pub fn is_some(&self) -> bool {
        self.0.is_some()
    }
}

impl PartialEq for At {
    fn eq(&self, _: &At) -> bool {
        true
    }
}

impl fmt::Debug for At {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("At")
    }
}

/// A part of a node held shared, and where the node is written.
pub struct Placed<T: ?Sized> {
    of: Arc<T>,
    pub at: At,
}

impl<T: ?Sized> Placed<T> {
    /// `of` written at `at`.
    pub fn new(of: Arc<T>, at: At) -> Placed<T> {
        Placed { of, at }
    }

    pub fn arc(&self) -> &Arc<T> {
        &self.of
    }

    /// `v` written where this is.
    pub fn with_value<U: ?Sized>(&self, v: impl Into<Arc<U>>) -> Placed<U> {
        Placed { of: v.into(), at: self.at.clone() }
    }
}

impl<T: ?Sized> Clone for Placed<T> {
    fn clone(&self) -> Placed<T> {
        Placed { of: self.of.clone(), at: self.at.clone() }
    }
}

impl<T: ?Sized> std::ops::Deref for Placed<T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
        &self.of
    }
}

impl<T: ?Sized + PartialEq> PartialEq for Placed<T> {
    fn eq(&self, o: &Placed<T>) -> bool {
        *self.of == *o.of
    }
}

impl<T: ?Sized + fmt::Debug> fmt::Debug for Placed<T> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        self.of.fmt(f)
    }
}

impl<T> From<T> for Placed<T> {
    fn from(v: T) -> Placed<T> {
        Placed { of: Arc::new(v), at: At::default() }
    }
}

impl<T: ?Sized> From<Arc<T>> for Placed<T> {
    fn from(of: Arc<T>) -> Placed<T> {
        Placed { of, at: At::default() }
    }
}

impl<E> From<Vec<E>> for Placed<[E]> {
    fn from(v: Vec<E>) -> Placed<[E]> {
        Placed { of: v.into(), at: At::default() }
    }
}

impl<E: Clone> From<&[E]> for Placed<[E]> {
    fn from(v: &[E]) -> Placed<[E]> {
        Placed { of: v.into(), at: At::default() }
    }
}

impl<E, const N: usize> From<[E; N]> for Placed<[E]> {
    fn from(v: [E; N]) -> Placed<[E]> {
        Placed { of: Arc::new(v), at: At::default() }
    }
}

impl<E> FromIterator<E> for Placed<[E]> {
    fn from_iter<I: IntoIterator<Item = E>>(it: I) -> Placed<[E]> {
        Placed { of: it.into_iter().collect(), at: At::default() }
    }
}

/// A literal as written (`0x1f`, `3u8`, `"abc"`), with its type.
#[derive(Clone, Debug, PartialEq)]
pub enum Lit {
    /// An integer without a suffix, of the type `(literal integer TYPE)` binds, carried as a word.
    Word(u64, Ty, crate::parse::source::Written),
    /// A float without a suffix, of the type `(literal float TYPE)` binds, carried as `float`.
    Float(f64, Ty, crate::parse::source::Written),
    /// A number with a suffix, or a string: the number of the literal the program converts
    /// when it starts (`Literal`).
    Conv(usize, Ty, crate::parse::source::Written),
}

impl Lit {
    pub fn ty(&self) -> &Ty {
        match self {
            Lit::Word(_, t, _) | Lit::Float(_, t, _) | Lit::Conv(_, t, _) => t,
        }
    }

    pub fn written(&self) -> &str {
        match self {
            Lit::Word(_, _, w) | Lit::Float(_, _, w) | Lit::Conv(_, _, w) => w.as_str(),
        }
    }

    pub fn written_as(&self) -> &crate::parse::source::Written {
        match self {
            Lit::Word(_, _, w) | Lit::Float(_, _, w) | Lit::Conv(_, _, w) => w,
        }
    }
}

/// A literal a program converts when it starts: the text the function `callee` reads, a
/// number's digits or a string's content, and the type it gives.
#[derive(Clone, Debug, PartialEq)]
pub struct Literal {
    pub text: Arc<str>,
    pub callee: Full,
    pub ty: Ty,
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
    pub at: At,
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
        let left = if self.filled() { 0 } else { self.holes.len() };
        Ty::function(&self.holes[..left].iter().map(|p| p.ty.clone()).collect::<Vec<_>>(), self.result.clone())
    }

    /// The function parameter it applies to the one value its type takes, no function value:
    /// its argument then runs as a step does, in the run it is written in.
    pub fn applied_param(&self) -> Option<usize> {
        let Head::Value(Pipe::Var(Slot::Param(i, ..)), written) = &self.head else { return None };
        let ts: Vec<&Ty> = written.iter().map(|(_, t)| t).chain(self.holes.iter().map(|p| &p.ty)).collect();
        let given = written.len() == 1 || self.takes_previous;
        (given && ts.len() == 1 && !matches!(ts[0], Ty::Fn(..))).then_some(*i)
    }

    /// Whether the previous step's output fills the parameters left, by a junction the check
    /// found.
    pub fn filled(&self) -> bool {
        self.takes_previous && !self.feed.unfilled()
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
        let got = if self.filled() { all } else { all - self.holes.len() };
        format!("got {got} of its {all} argument{}", if all == 1 { "" } else { "s" })
    }
}

/// A `@junction` or `@convert` definition chosen at a site, as lowering calls it: the call of its
/// body checked on its own (`defs::RoleSig::run`), its arguments (the step, as the first value
/// the run is given) with the cell of the dictionaries of its constraints there, and the
/// built-in its body is one call of, its parameters its arguments in order, which then runs
/// without a call of the body.
pub struct RoleCall {
    pub def: std::sync::Arc<super::defs::Def>,
    pub call: std::sync::Arc<Call>,
    pub args: Args,
    pub direct: Option<crate::host::builtins::BuiltinRef>,
}

impl PartialEq for RoleCall {
    fn eq(&self, o: &RoleCall) -> bool {
        std::ptr::eq(self, o)
    }
}

impl Drop for RoleCall {
    fn drop(&mut self) {
        crate::interp::live::freed(crate::interp::live::Kind::RoleCall);
    }
}

impl Drop for Joint {
    fn drop(&mut self) {
        crate::interp::live::freed(crate::interp::live::Kind::Joint);
    }
}

impl fmt::Debug for RoleCall {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", self.def.full())
    }
}

/// What a site does with the value that flows to it: the `@junction` chosen (none: the value
/// fills the step as it is), whether its body is its step applied to the value, and the
/// `@convert` each value it fills takes.
pub struct Joint {
    pub junction: Option<Arc<RoleCall>>,
    pub applies: bool,
    pub convert: Option<Arc<RoleCall>>,
    /// The value fills the step as it is: no `@convert`, and no junction or one that applies.
    pub plain: bool,
}

/// Where the check writes how a node is fed (`Joint`), the `@convert` the results of its
/// arguments take and the type it gives, and for a call of a function with constraints the
/// dictionaries it passes: shared by the copies of the node, which the copies of inline bodies
/// hold.
#[derive(Clone)]
pub struct Cell(Held);

/// A `CellData` counted like an `Arc`, in a slot `slots` gives and takes back with the last copy.
struct Held(std::ptr::NonNull<CellSlot>);

struct CellSlot {
    count: std::sync::atomic::AtomicUsize,
    data: std::mem::MaybeUninit<CellData>,
}

// SAFETY: `CellData` is all atomics; the count is shared as an `Arc`'s.
unsafe impl Send for Held {}
unsafe impl Sync for Held {}

impl Held {
    fn new(data: CellData) -> Held {
        let p = slots::take();
        // SAFETY: a slot `take` gives is not in use: its count is 0 and its data dropped.
        unsafe {
            let s = p.as_ptr();
            (*s).count.store(1, Ordering::Relaxed);
            (*s).data.write(data);
        }
        Held(p)
    }
}

impl std::ops::Deref for Held {
    type Target = CellData;

    #[inline]
    fn deref(&self) -> &CellData {
        // SAFETY: the slot holds its data while a copy counts it.
        unsafe { self.0.as_ref().data.assume_init_ref() }
    }
}

impl Clone for Held {
    #[inline]
    fn clone(&self) -> Held {
        // SAFETY: as in `deref`.
        unsafe { self.0.as_ref() }.count.fetch_add(1, Ordering::Relaxed);
        Held(self.0)
    }
}

impl Drop for Held {
    fn drop(&mut self) {
        // SAFETY: as in `deref`; the last copy drops the data and gives the slot back.
        unsafe {
            if self.0.as_ref().count.fetch_sub(1, Ordering::Release) != 1 {
                return;
            }
            std::sync::atomic::fence(Ordering::Acquire);
            (*self.0.as_ptr()).data.assume_init_drop();
        }
        slots::give(self.0);
    }
}

/// The slots of freed cells each thread keeps for the next it makes, up to `KEPT`; the others
/// are freed. A slot is allocated alone, where the cell is first made, since slots allocated
/// together moved the heap's other blocks enough to slow down the passes run later.
mod slots {
    use super::CellSlot;
    use std::cell::RefCell;
    use std::ptr::NonNull;

    const KEPT: usize = 1024;

    struct Free(Vec<NonNull<CellSlot>>);

    impl Drop for Free {
        fn drop(&mut self) {
            self.0.drain(..).for_each(free);
        }
    }

    thread_local! {
        static OWN: RefCell<Free> = const { RefCell::new(Free(Vec::new())) };
    }

    fn free(p: NonNull<CellSlot>) {
        // SAFETY: a slot no cell uses, made by `take` as a `Box`.
        drop(unsafe { Box::from_raw(p.as_ptr()) });
    }

    pub(super) fn take() -> NonNull<CellSlot> {
        let kept = OWN.try_with(|f| f.borrow_mut().0.pop()).ok().flatten();
        kept.unwrap_or_else(|| {
            let empty = CellSlot { count: std::sync::atomic::AtomicUsize::new(0), data: std::mem::MaybeUninit::uninit() };
            NonNull::from(Box::leak(Box::new(empty)))
        })
    }

    pub(super) fn give(p: NonNull<CellSlot>) {
        let kept = OWN.try_with(|f| {
            let mut f = f.borrow_mut();
            let room = f.0.len() < KEPT;
            if room {
                f.0.push(p);
            }
            room
        });
        if kept != Ok(true) {
            free(p);
        }
    }
}

pub struct CellData {
    bits: AtomicU64,
    dicts: Owned<CallDicts>,
    structural: AtomicBool,
    unfilled: AtomicBool,
    reads_handed: AtomicBool,
    joint: Owned<Joint>,
    wraps: Owned<Wraps>,
    /// Where the check recorded the type the node gives (`Solved::at`); 0 for none.
    ty: AtomicU64,
    /// What the functions this node is tell themselves apart by (`fun::serial`).
    serial: AtomicU64,
    /// What a later write took the place of, kept while the cell is, since a reader may hold it.
    replaced: Replaced,
}

/// The `@convert` of each argument whose result takes one, shared by the cells that copy it.
pub(crate) struct Wraps {
    each: [Owned<RoleCall>; WRAPPED],
    replaced: Replaced,
}

/// A value held through an `Arc` and read in place without a count; one replaced goes to a
/// `Replaced`.
struct Owned<T>(AtomicPtr<T>);

impl<T> Owned<T> {
    const fn none() -> Owned<T> {
        Owned(AtomicPtr::new(std::ptr::null_mut()))
    }

    #[inline]
    fn get(&self) -> Option<&T> {
        // SAFETY: a non-null pointer is from `Arc::into_raw`, its count held by this or by the
        // `Replaced` beside it, which lives as long.
        unsafe { self.0.load(Ordering::Acquire).as_ref() }
    }

    fn arc(&self) -> Option<Arc<T>> {
        let p = self.0.load(Ordering::Acquire);
        (!p.is_null()).then(|| {
            // SAFETY: as in `get`.
            unsafe {
                Arc::increment_strong_count(p);
                Arc::from_raw(p)
            }
        })
    }

    fn raw(v: Option<Arc<T>>) -> *mut T {
        v.map_or(std::ptr::null_mut(), |v| Arc::into_raw(v).cast_mut())
    }

    fn set(&self, v: Option<Arc<T>>, replaced: &Replaced)
    where
        T: Send + Sync + 'static,
    {
        let old = self.0.swap(Owned::raw(v), Ordering::AcqRel);
        if !old.is_null() {
            // SAFETY: `old` was this one's.
            replaced.keep(Box::new(unsafe { Arc::from_raw(old) }));
        }
    }

    /// Sets `v` where none is set; else `v` is dropped.
    fn set_once(&self, v: Arc<T>) {
        let p = Owned::raw(Some(v));
        if self.0.compare_exchange(std::ptr::null_mut(), p, Ordering::AcqRel, Ordering::Acquire).is_err() {
            // SAFETY: `p` was not stored.
            drop(unsafe { Arc::from_raw(p) });
        }
    }
}

impl<T> Drop for Owned<T> {
    fn drop(&mut self) {
        let p = *self.0.get_mut();
        if !p.is_null() {
            // SAFETY: as in `get`; nothing reads it any more.
            drop(unsafe { Arc::from_raw(p) });
        }
    }
}

/// Values a cell or a table held and replaced, freed with it.
struct Replaced(AtomicPtr<Kept>);

struct Kept {
    value: Box<dyn Send + Sync>,
    next: *mut Kept,
}

impl Replaced {
    const fn new() -> Replaced {
        Replaced(AtomicPtr::new(std::ptr::null_mut()))
    }

    fn keep(&self, value: Box<dyn Send + Sync>) {
        let k = Box::into_raw(Box::new(Kept { value, next: std::ptr::null_mut() }));
        let mut head = self.0.load(Ordering::Acquire);
        loop {
            // SAFETY: `k` is not shared until the exchange succeeds.
            unsafe { (*k).next = head };
            match self.0.compare_exchange_weak(head, k, Ordering::AcqRel, Ordering::Acquire) {
                Ok(_) => return,
                Err(h) => head = h,
            }
        }
    }
}

impl Drop for Replaced {
    fn drop(&mut self) {
        let mut p = *self.0.get_mut();
        while !p.is_null() {
            // SAFETY: each node is one `keep` made, owned by the list.
            let k = unsafe { Box::from_raw(p) };
            p = k.next;
            drop(k.value);
        }
    }
}

/// The dictionaries a call passes: how each is got, and all of them where none reads the run's
/// own, made once.
pub struct CallDicts {
    pub srcs: Arc<[crate::types::traits::DictSrc]>,
    pub built: Option<Arc<[crate::types::traits::Dict]>>,
}

/// The arguments whose `@convert` a cell holds; the check reports a conversion past them
/// (`Cell::set_wrap`).
pub const WRAPPED: usize = 16;

impl Cell {
    pub fn new() -> Cell {
        crate::interp::live::made(crate::interp::live::Kind::Cell);
        Cell(Held::new(CellData {
            bits: AtomicU64::new(0),
            dicts: Owned::none(),
            structural: AtomicBool::new(false),
            unfilled: AtomicBool::new(false),
            reads_handed: AtomicBool::new(false),
            joint: Owned::none(),
            wraps: Owned::none(),
            ty: AtomicU64::new(0),
            serial: AtomicU64::new(crate::host::fun::serial()),
            replaced: Replaced::new(),
        }))
    }

    /// The number no other node made in the process has (`fun::serial`); a copy fed whole
    /// (`Pipe::fed_whole`) has its node's, marked.
    #[inline]
    pub(crate) fn serial(&self) -> u64 {
        self.0.serial.load(Ordering::Relaxed)
    }

    /// How the node is fed the value that flows to it; `None`: as it is.
    #[inline]
    pub fn joint(&self) -> Option<&Joint> {
        self.0.joint.get()
    }

    /// Writes how the node is fed.
    pub fn set_joint(&self, j: Option<Arc<Joint>>) {
        self.0.joint.set(j, &self.0.replaced);
        self.0.unfilled.store(false, Ordering::Relaxed);
    }

    /// Whether no junction fills the step, which is then the function value of its call.
    #[inline]
    pub fn unfilled(&self) -> bool {
        self.0.unfilled.load(Ordering::Relaxed)
    }

    pub fn set_unfilled(&self) {
        self.0.joint.set(None, &self.0.replaced);
        self.0.unfilled.store(true, Ordering::Relaxed);
    }

    /// Whether the arguments of the call read a value the run records apart from the one it
    /// takes (`eval::reading`): the call of an application whose step is handed a value.
    #[inline]
    pub fn reads_handed(&self) -> bool {
        self.0.reads_handed.load(Ordering::Relaxed)
    }

    pub fn set_reads_handed(&self) {
        self.0.reads_handed.store(true, Ordering::Relaxed);
    }

    /// Takes the conversions of the arguments, the dictionaries and the way of running a method
    /// `o` holds; the node is fed as it is.
    pub fn copy_whole(&self, o: &Cell) {
        self.copy_wraps(o);
        if let Some(ds) = o.dicts() {
            self.set_dicts(ds.srcs.clone());
        }
        if o.compares_structurally() {
            self.set_compares_structurally();
        }
    }

    /// Takes the conversions of the arguments `o` holds.
    pub fn copy_wraps(&self, o: &Cell) {
        self.0.wraps.set(o.0.wraps.arc(), &self.0.replaced);
    }

    /// The reading of a `Choice` the check picked.
    pub fn pick(&self) -> Option<usize> {
        (self.0.bits.load(Ordering::Relaxed) as usize).checked_sub(1)
    }

    pub fn set_pick(&self, k: usize) {
        self.0.bits.store(k as u64 + 1, Ordering::Relaxed);
    }

    /// The `@convert` the result of argument `i` takes.
    #[inline]
    pub fn wrap(&self, i: usize) -> Option<&RoleCall> {
        self.0.wraps.get()?.each.get(i)?.get()
    }

    /// `wrap`, held apart from the cell.
    pub fn wrap_arc(&self, i: usize) -> Option<Arc<RoleCall>> {
        self.0.wraps.get()?.each.get(i)?.arc()
    }

    /// Writes the `@convert` of argument `i`; false where it is past those a cell holds.
    pub fn set_wrap(&self, i: usize, r: Option<Arc<RoleCall>>) -> bool {
        if i >= WRAPPED {
            return r.is_none();
        }
        if self.0.wraps.get().is_none() {
            if r.is_none() {
                return true;
            }
            crate::interp::live::made(crate::interp::live::Kind::Wraps);
            let made = Arc::new(Wraps { each: std::array::from_fn(|_| Owned::none()), replaced: Replaced::new() });
            self.0.wraps.set_once(made);
        }
        let ws = self.0.wraps.get().expect("a table of conversions");
        ws.each[i].set(r, &ws.replaced);
        true
    }

    /// The `@junction` definition the check chose for the node, where it chose one.
    pub fn junction(&self) -> Option<&super::defs::Def> {
        Some(&self.joint()?.junction.as_ref()?.def)
    }

    /// The dictionaries a call passes, one for each constraint of the function it calls.
    #[inline]
    pub fn dicts(&self) -> Option<&CallDicts> {
        self.0.dicts.get()
    }

    /// The type the node gives by the check (`Infer::write_checked`): concrete at the top level
    /// and where an `@inline` body is put in place, in the type variables of its signature in
    /// the body of a generalized `def`. None where nothing keeps the check's types any more
    /// (`infer::Recorded`).
    pub fn ty(&self) -> Option<Ty> {
        super::infer::Solved::written_at(self.0.ty.load(Ordering::Acquire))
    }

    /// Records where the type the node gives is (`Solved::at`) where it records `was`; else
    /// what it records.
    pub(crate) fn set_ty(&self, was: u64, at: u64) -> Result<u64, u64> {
        self.0.ty.compare_exchange(was, at, Ordering::AcqRel, Ordering::Acquire)
    }

    /// Whether `o` is this cell.
    pub fn same(&self, o: &Cell) -> bool {
        self.0.0 == o.0.0
    }

    /// A number no other cell has while this one lives.
    pub(crate) fn addr(&self) -> usize {
        self.0.0.as_ptr() as usize
    }

    /// Writes the dictionaries the check gives the call, once.
    pub fn set_dicts(&self, srcs: Arc<[crate::types::traits::DictSrc]>) {
        if self.dicts().is_none() {
            let built = (!srcs.iter().any(crate::types::traits::DictSrc::reads_run)).then(|| srcs.iter().map(|s| s.get(None)).collect());
            crate::interp::live::made(crate::interp::live::Kind::CallDicts);
            self.0.dicts.set_once(Arc::new(CallDicts { srcs, built }));
        }
    }

    /// The call is a comparison `==` whose dictionary is structural (`Rhs::Same`).
    #[inline]
    pub fn compares_structurally(&self) -> bool {
        self.0.structural.load(Ordering::Relaxed)
    }

    pub fn set_compares_structurally(&self) {
        self.0.structural.store(true, Ordering::Relaxed);
    }
}

impl Drop for CellData {
    fn drop(&mut self) {
        crate::interp::live::freed(crate::interp::live::Kind::Cell);
    }
}

impl Drop for CallDicts {
    fn drop(&mut self) {
        crate::interp::live::freed(crate::interp::live::Kind::CallDicts);
    }
}

impl Drop for Wraps {
    fn drop(&mut self) {
        crate::interp::live::freed(crate::interp::live::Kind::Wraps);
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
        write!(f, "Cell")
    }
}

/// Where the check writes the type of a node: shared by the copies of the node.
#[derive(Clone)]
pub struct TyCell(Arc<TyData>);

struct TyData(std::sync::RwLock<Option<Ty>>);

impl TyCell {
    pub fn get(&self) -> Option<Ty> {
        self.0.0.read().ok().and_then(|t| t.clone())
    }

    pub fn set(&self, t: Ty) {
        if let Ok(mut s) = self.0.0.write() {
            *s = Some(t);
        }
    }
}

impl Default for TyCell {
    fn default() -> TyCell {
        crate::interp::live::made(crate::interp::live::Kind::TyCell);
        TyCell(Arc::new(TyData(std::sync::RwLock::new(None))))
    }
}

impl Drop for TyData {
    fn drop(&mut self) {
        crate::interp::live::freed(crate::interp::live::Kind::TyCell);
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

/// The arguments of an application, the cell of how it is fed and where the application is
/// written.
#[derive(Clone)]
pub struct Args {
    list: std::sync::Arc<[Pipe]>,
    pub cell: Cell,
    pub at: At,
}

impl Args {
    /// `list` with the cell `cell`, as a copy of an application keeps it.
    pub fn with_cell(list: Vec<Pipe>, cell: Cell) -> Args {
        Args { list: list.into(), cell, at: At::default() }
    }

    /// The same written at `at`.
    pub fn placed(self, at: At) -> Args {
        Args { at, ..self }
    }

    /// `list` with this cell and place.
    pub fn with_list(&self, list: Vec<Pipe>) -> Args {
        Args { list: list.into(), cell: self.cell.clone(), at: self.at.clone() }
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
        Args::with_cell(v, Cell::new())
    }
}

impl From<&[Pipe]> for Args {
    fn from(v: &[Pipe]) -> Args {
        Args::with_cell(v.to_vec(), Cell::new())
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
    Local(Name, Holds),
    /// A function parameter of the function whose body this is, by its position, and its name:
    /// the argument runs where the call is written (a value parameter is read as a local
    /// variable; this reads its argument only where an `@inline` call binds it). The cell holds
    /// how a step of it is fed the value it is given.
    Param(usize, Name, Cell),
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
    Fn(crate::types::Ty, Cell),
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
    Builtin(crate::host::builtins::BuiltinRef),
    Def(std::sync::Arc<Call>),
}

impl Fun {
    /// The address of the built-in or the call, which tells two functions apart.
    fn addr(&self) -> usize {
        match self {
            Fun::Builtin(b) => &**b as *const crate::host::builtins::Builtin as usize,
            Fun::Def(c) => Arc::as_ptr(c) as usize,
        }
    }

    /// The type of the parameter argument `i` of `args` is for; `None` for the last parameter
    /// written after the arguments of a function that gives a number, or as the only one (`parse`).
    pub fn param_ty(&self, args: &[Pipe], i: usize) -> Option<&crate::types::Ty> {
        match self {
            Fun::Builtin(b) if b.last_at(args) == Some(i) => None,
            Fun::Builtin(b) => b.sig.params.get(i).or(b.sig.params.last()).map(|p| &p.ty),
            Fun::Def(c) => c.def.params.get(i).map(|p| &p.ty),
        }
    }
}

impl Pipe {
    /// The same node fed its value as it is: the call the function value of a step no junction
    /// fills makes, and the step a junction is given.
    pub fn fed_whole(&self) -> Pipe {
        let p = self.with_fresh_cell();
        match (self, &p) {
            (Pipe::App(_, a), Pipe::App(_, b)) => {
                b.cell.copy_whole(&a.cell);
                b.cell.0.serial.store(a.cell.serial() | crate::host::fun::FED, Ordering::Relaxed);
            }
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
                Pipe::App(Fun::Def(std::sync::Arc::new(c)), Args::from(&args[..]).placed(args.at.clone()))
            }
            Pipe::App(f, args) => Pipe::App(f.clone(), Args::from(&args[..]).placed(args.at.clone())),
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

    /// Whether this gives one element of a list or none (`(main r)`, `(index i r)`, `main`):
    /// steps whose last takes `[X]` and gives `X?`.
    pub fn picks(&self) -> bool {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.picks());
        }
        match self {
            Pipe::App(Fun::Builtin(b), _) => {
                let x = b.sig.last.as_ref().and_then(|i| i.ty.elem());
                x.is_some_and(|x| b.sig.result.opt_of() == Some(x))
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
        Pipe::Bind(Slot::Global(i), e.into(), Default::default())
    }

    /// Where the node is written; none for a name alone and for a node the language makes.
    pub fn at(&self) -> Option<&crate::parse::source::Written> {
        match self {
            Pipe::App(_, args) => args.at.get(),
            Pipe::Seq(ps) => ps.at.get(),
            Pipe::Apply(a) => a.at.get(),
            Pipe::Bind(_, q, _) | Pipe::Unpack(_, q) => q.at.get(),
            Pipe::Tuple(ps, _) => ps.at.get(),
            Pipe::FnValue(q) => q.at(),
            Pipe::Lit(l) => Some(l.written_as()),
            Pipe::Choice(c) => c.shown().and_then(Pipe::at),
            Pipe::Var(_) | Pipe::Name(_) => None,
        }
    }

    /// Where the node is written, for a node made from it.
    pub fn place(&self) -> At {
        At(self.at().cloned())
    }

    /// The same node written at `at`.
    pub fn placed(mut self, at: At) -> Pipe {
        match &mut self {
            Pipe::App(_, args) => args.at = at,
            Pipe::Seq(ps) => ps.at = at,
            Pipe::Apply(a) => Arc::make_mut(a).at = at,
            Pipe::Bind(_, q, _) | Pipe::Unpack(_, q) => q.at = at,
            Pipe::Tuple(ps, _) => ps.at = at,
            Pipe::FnValue(q) => {
                let inner = (**q).clone().placed(at);
                *q = Arc::new(inner);
            }
            Pipe::Lit(_) | Pipe::Choice(_) | Pipe::Var(_) | Pipe::Name(_) => {}
        }
        self
    }
}

impl fmt::Display for Pipe {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", show(self))
    }
}

impl Pipe {
    /// The cell the check records the type of the node in (`Cell::ty`); `None` for the nodes
    /// whose type is known without it: a literal, a read of a value variable or of a global
    /// variable (the type of its binding), a sequence (that of its last step).
    pub fn cell(&self) -> Option<Cell> {
        match self {
            Pipe::App(_, args) => Some(args.cell.clone()),
            Pipe::FnValue(f) => f.cell(),
            Pipe::Bind(_, _, c) | Pipe::Tuple(_, c) | Pipe::Var(Slot::Param(_, _, c) | Slot::Local(_, Holds::Fn(_, c))) => Some(c.clone()),
            Pipe::Apply(a) => Some(a.feed.clone()),
            Pipe::Choice(c) => Some(c.picked.clone()),
            Pipe::Lit(_) | Pipe::Name(_) | Pipe::Var(_) | Pipe::Seq(_) | Pipe::Unpack(..) => None,
        }
    }

    /// `f` on each pipeline directly inside `self`, also inside its expressions: the
    /// pipeline arguments, the steps of a sequence and the last arguments written of calls, the
    /// pipeline arguments of a call (not the body it calls); the readings of a choice only where
    /// the walk has not gone into it before (`walked`).
    pub(crate) fn each<'p>(&'p self, walked: &Walked, f: &mut dyn FnMut(&'p Pipe)) {
        match self {
            Pipe::Lit(_) | Pipe::Name(_) | Pipe::Var(_) | Pipe::FnValue(_) => {}
            _ if crate::interp::eval::stack_low() => crate::interp::eval::on_new_stack(|| self.each(walked, f)),
            Pipe::App(fun, args) => {
                for (i, a) in args.iter().enumerate() {
                    match fun.param_ty(args, i) {
                        Some(t) if !t.is_step() => a.each_in_expr(walked, f),
                        _ => f(a),
                    }
                }
            }
            Pipe::Seq(ps) => ps.iter().for_each(f),
            Pipe::Bind(_, p, _) => f(p),
            Pipe::Tuple(ps, _) => ps.iter().for_each(|(q, _)| f(q)),
            Pipe::Unpack(_, q) => f(q),
            Pipe::Apply(a) => match &a.head {
                Head::Call { call, .. } => call.each(walked, f),
                Head::Value(h, args) => {
                    f(h);
                    args.iter().for_each(|(q, _)| f(q));
                }
            },
            Pipe::Choice(c) if walked.0.borrow_mut().insert(Arc::as_ptr(c) as usize) => c.readings.iter().flatten().for_each(f),
            Pipe::Choice(_) => {}
        }
    }

    /// `each` for the value argument `self`: a sequence's steps before the last are pipelines,
    /// the last is read as a value argument again.
    fn each_in_expr<'p>(&'p self, walked: &Walked, f: &mut dyn FnMut(&'p Pipe)) {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.each_in_expr(walked, f));
        }
        match self {
            Pipe::Seq(ps) => {
                let (e, steps) = ps.split_last().expect("a sequence has a last step");
                steps.iter().for_each(&mut *f);
                e.each_in_expr(walked, f);
            }
            e => e.each(walked, f),
        }
    }
}

/// The module and name of the operator `p` is a call of, written infix or prefix, and its
/// operands.
pub(crate) fn op_of(p: &Pipe) -> Option<(Sym, Sym, &[Pipe])> {
    match p {
        Pipe::App(Fun::Builtin(b), args) if b.sig.is_op() => Some((b.module, b.name, args)),
        Pipe::App(Fun::Def(c), args) if crate::parse::lexer::is_operator_name(&c.def.name) => Some((c.def.module, c.def.name, args)),
        _ => None,
    }
}

/// Whether `p` is a call written infix or prefix (`op_of`).
pub(crate) fn is_op(p: &Pipe) -> bool {
    match p {
        Pipe::App(Fun::Builtin(b), _) => b.sig.is_op(),
        Pipe::App(Fun::Def(c), _) => crate::parse::lexer::is_operator_name(&c.def.name),
        _ => false,
    }
}

/// Whether `p` is written as a value: a literal or a call written infix or prefix.
pub(crate) fn written_value(p: &Pipe) -> bool {
    matches!(p, Pipe::Lit(_)) || is_op(p)
}

/// The name of the value variable or the global variable `p` reads, as written.
pub(crate) fn value_name(p: &Pipe) -> Option<String> {
    match p {
        Pipe::Var(Slot::Local(n, Holds::Value)) => Some(n.written().to_string()),
        Pipe::Var(Slot::Global(i)) => Some(var(*i).shown()),
        _ => None,
    }
}

/// Whether `p` gives what it gives whatever it is given: it starts with a value.
pub fn starts_with_value(p: &Pipe) -> bool {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| starts_with_value(p));
    }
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
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| value_ty(p));
    }
    match p {
        Pipe::Tuple(ps, _) => Some(Ty::Tuple(ps.iter().map(|(_, t)| t.clone()).collect())),
        Pipe::App(Fun::Def(c), _) => c.def.gives().cloned(),
        Pipe::App(Fun::Builtin(b), _) => b.sig.result.positions().map(|_| b.sig.result.clone()),
        Pipe::Seq(ps) => ps.iter().rev().find(|q| !passes_on(q)).and_then(value_ty),
        _ => None,
    }
}

/// The name of the value a step is given, which the arms of `case` bind: no name of the
/// language.
pub(crate) const GIVEN: &str = "#given";

/// `GIVEN`.
pub(crate) fn given() -> Sym {
    static G: std::sync::LazyLock<Sym> = std::sync::LazyLock::new(|| Sym::of_static(GIVEN));
    *G
}

/// The tuple the step is given, read: a name, which a step reads as the value it is given.
pub(crate) fn given_value() -> Pipe {
    Pipe::Name(given().into())
}

/// Whether `p` reads the tuple the step is given (`given_value`).
pub(crate) fn is_given(p: &Pipe) -> bool {
    matches!(p, Pipe::Name(n) if *n == given())
}

/// Whether the step `p` gives no value of its own, passing on the one it is given: an
/// assignment, or a call of a function without a result (`print`, `assert`, such a `def`) that
/// the value fills, not its function value where no junction fits.
pub(crate) fn passes_on(p: &Pipe) -> bool {
    match p {
        Pipe::Bind(..) | Pipe::Unpack(..) => true,
        Pipe::App(f, args) => gives_nothing(f) && !args.cell.unfilled(),
        _ => false,
    }
}

fn gives_nothing(f: &Fun) -> bool {
    match f {
        Fun::Builtin(b) => b.sig.gives_nothing(),
        Fun::Def(c) => c.def.sig.gives_nothing(),
    }
}

/// The function without a result the step `p` calls where `p` gives no value of its own (a
/// call of it, or steps that are all such), for errors; `None` where it gives one.
pub(crate) fn no_value_of(p: &Pipe) -> Option<String> {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| no_value_of(p));
    }
    match p {
        Pipe::App(Fun::Builtin(b), args) if b.sig.gives_nothing() && !args.cell.unfilled() => Some(b.shown()),
        Pipe::App(Fun::Def(c), args) if c.def.sig.gives_nothing() && !args.cell.unfilled() => Some(c.def.shown()),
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
    show_expr(e, 0)
}

/// Above every level an operator is declared at: what a name, a literal or a call in
/// parentheses binds at.
pub(crate) const ATOM: u8 = 10;

/// The parameters and operands of each call `Operands` was made for, by its number.
type OperandTable = crate::hash::FastMap<u32, Vec<(Sym, Pipe)>>;

fn operand_table() -> std::sync::MutexGuard<'static, OperandTable> {
    static TABLE: std::sync::LazyLock<std::sync::Mutex<OperandTable>> = std::sync::LazyLock::new(Default::default);
    TABLE.lock().unwrap_or_else(|e| e.into_inner())
}

/// For a call of an `@inline` function written with an operator: its body with each parameter
/// renamed to a `Fresh::Operand` name of the call, which is written as the operand it is given,
/// so that errors of the check of the body name the operands.
#[derive(Debug)]
pub(crate) struct Operands {
    pub(crate) body: Pipe,
    pub(crate) names: Vec<Name>,
    key: u32,
}

impl Operands {
    pub(crate) fn new(own: &Pipe, params: &[Sym], args: &[Pipe]) -> Result<Operands, String> {
        static NEXT: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
        let key = NEXT.fetch_add(1, Ordering::Relaxed);
        let given: Vec<(Sym, Pipe)> = params.iter().copied().zip(args.iter().cloned()).collect();
        let names: Vec<Name> = given.iter().map(|(p, _)| Name::new(*p, crate::sym::Fresh::Operand(key))).collect();
        let body = super::defs::renamed(own, given.iter().zip(&names).map(|((p, _), n)| ((*p).into(), *n)).collect())?;
        operand_table().insert(key, given);
        Ok(Operands { body, names, key })
    }
}

impl Drop for Operands {
    fn drop(&mut self) {
        // Dropped once the lock is let go: the operands may hold calls with operands of their own.
        let gone = operand_table().remove(&self.key);
        drop(gone);
    }
}

/// The position of the parameter the name `n` of an `Operands` body stands for and the operand
/// it is given.
pub(crate) fn operand(n: Name) -> Option<(usize, Pipe)> {
    let crate::sym::Fresh::Operand(k) = n.fresh else { return None };
    let table = operand_table();
    let (i, (_, o)) = table.get(&k)?.iter().enumerate().find(|(_, (p, _))| *p == n.base)?;
    Some((i, o.clone()))
}

/// Steps with a warning of their own, which the warning of a step they are in writes `(...)`.
/// Each is found by the list its sequence or call holds, or else by its address, which the
/// caller keeps from being taken by another node while this lives.
#[derive(Default)]
pub(crate) struct Elide(rustc_hash::FxHashSet<(usize, usize)>);

impl Elide {
    pub(crate) fn key(p: &Pipe) -> (usize, usize) {
        match p {
            Pipe::App(f, args) => (Arc::as_ptr(&args.list) as *const Pipe as usize, f.addr()),
            Pipe::Seq(ps) => (Arc::as_ptr(ps.arc()) as *const Pipe as usize, 0),
            p => (p as *const Pipe as usize, usize::MAX),
        }
    }

    pub(crate) fn insert(&mut self, key: (usize, usize)) {
        self.0.insert(key);
    }

    /// `p` as `show` writes it, the steps of `self` in it but `p` itself written `(...)`.
    pub(crate) fn show(&self, p: &Pipe, key: (usize, usize)) -> String {
        let mut o = Out { s: String::new(), elide: Some((self, key)) };
        w_show(&mut o, p);
        o.s
    }
}

/// Where `show` and the functions beside it write, and the steps it writes `(...)`.
struct Out<'e> {
    s: String,
    elide: Option<(&'e Elide, (usize, usize))>,
}

impl Out<'_> {
    /// Writes `(...)` where `p` is one of the steps it writes so: true where it did.
    fn elided(&mut self, p: &Pipe) -> bool {
        let Some((e, root)) = self.elide else { return false };
        let k = Elide::key(p);
        if k == root || !e.0.contains(&k) {
            return false;
        }
        self.s.push_str("(...)");
        true
    }
}

fn text(f: impl FnOnce(&mut Out)) -> String {
    let mut o = Out { s: String::new(), elide: None };
    f(&mut o);
    o.s
}

/// Ends the call written from `at` on with ` `, so that `g` and `)` follow: its last `)`
/// dropped where it is written in parentheses, else a `(` put before it.
fn open_call(o: &mut Out, at: usize) {
    let t = &o.s[at..];
    if t.len() >= 2 && t.starts_with('(') && t.ends_with(')') {
        o.s.pop();
    } else {
        o.s.insert(at, '(');
    }
    o.s.push(' ');
}

/// `e` where an operand of level `need` stands: in parentheses where it is a call of an operator
/// of a lower level, as the declarations seen here give them (`Space::fixity`).
pub(crate) fn show_expr(e: &Pipe, need: u8) -> String {
    text(|o| w_expr(o, e, need))
}

fn w_expr(o: &mut Out, e: &Pipe, need: u8) {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| w_expr(o, e, need));
    }
    if o.elided(e) {
        return;
    }
    use crate::parse::names::Assoc;
    let op = match e {
        Pipe::Lit(_) => None,
        _ => op_of(e).map(|(m, n, args)| {
            let prefix = crate::parse::lexer::is_prefix(&n);
            let fixity = crate::parse::names::with(|s| s.fixity(m, &n, prefix));
            let (assoc, p) = fixity.map_or((Assoc::None, 0), |f| (f.assoc, f.level));
            (crate::parse::names::shown(m, n), assoc, p, args)
        }),
    };
    let wrap = op.as_ref().map_or(ATOM, |f| f.2) < need;
    if wrap {
        o.s.push('(');
    }
    match (e, op) {
        (Pipe::Lit(l), _) => o.s.push_str(l.written()),
        (_, Some((name, assoc, p, args))) => match (args, assoc) {
            ([x], _) => {
                o.s.push_str(&name);
                w_expr(o, x, ATOM);
            }
            ([x, y], Assoc::Left | Assoc::Right) => {
                let left = matches!(assoc, Assoc::Left);
                w_expr(o, x, if left { p } else { p + 1 });
                let _ = write!(o.s, " {name} ");
                w_expr(o, y, if left { p + 1 } else { p });
            }
            (xs, _) => {
                for (i, c) in xs.iter().enumerate() {
                    if i > 0 {
                        let _ = write!(o.s, " {name} ");
                    }
                    w_expr(o, c, p + 1);
                }
            }
        },
        (Pipe::App(Fun::Builtin(b), args), _) if let Some(c) = crate::types::sums::cases(b) => w_cases(o, c, args),
        (Pipe::App(Fun::Builtin(b), args), _) if args.is_empty() => o.s.push_str(&b.shown()),
        (Pipe::App(Fun::Builtin(b), args), _) => w_form(o, &b.shown(), args, |o, _, a| match a {
            Pipe::Name(n) => {
                let _ = write!(o.s, "{n}");
            }
            a => w_expr(o, a, 0),
        }),
        (Pipe::Var(Slot::Global(i)), _) => o.s.push_str(&var(*i).shown()),
        (Pipe::Var(Slot::Param(_, n, _)), _) => {
            let _ = write!(o.s, "{n}");
        }
        (Pipe::Seq(ps), _) if inline_last(ps).is_some() => w_inline_last(o, ps),
        (Pipe::Seq(ps), _) => match &ps[..] {
            [g, f] if let Some(r) = value_name(g)
                && (matches!(f, Pipe::App(Fun::Builtin(b), _) if b.sig.last.as_ref().is_some_and(|i| i.ty.is_value())) || matches!(f, Pipe::Var(Slot::Param(..) | Slot::Local(_, Holds::Fn(..))))) =>
            {
                let at = o.s.len();
                w_expr(o, f, ATOM);
                open_call(o, at);
                o.s.push_str(&r);
                o.s.push(')');
            }
            ps => {
                o.s.push('(');
                w_piped(o, ps);
                o.s.push(')');
            }
        },
        (p, _) => w_show(o, p),
    }
    if wrap {
        o.s.push(')');
    }
}

fn w_piped(o: &mut Out, ps: &[Pipe]) {
    let Some((last, steps)) = ps.split_last() else { unreachable!("a sequence of steps") };
    match steps {
        [p] => w_show(o, p),
        ps => w_steps(o, ps),
    }
    o.s.push_str(" |> ");
    w_expr(o, last, 0);
}

/// The steps `ps` as `show` writes a sequence of them.
fn w_steps(o: &mut Out, ps: &[Pipe]) {
    if inline_last(ps).is_some() {
        return w_inline_last(o, ps);
    }
    if ps.len() <= 1 {
        o.s.push('(');
    }
    for (i, q) in ps.iter().enumerate() {
        if i > 0 {
            o.s.push_str(" |> ");
        }
        w_stage(o, q);
    }
    if ps.len() <= 1 {
        o.s.push(')');
    }
}

/// `e` as an argument of a form.
fn w_arg(o: &mut Out, e: &Pipe) {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| w_arg(o, e));
    }
    if o.elided(e) {
        return;
    }
    match op_of(e) {
        Some((m, n, [x])) if crate::parse::lexer::is_prefix(&n) => {
            o.s.push_str(&crate::parse::names::shown(m, n));
            w_arg(o, x);
        }
        _ => w_expr(o, e, ATOM),
    }
}

/// `p` written as a stage: a sequence in parentheses.
pub fn show_stage(p: &Pipe) -> String {
    stage(p)
}

/// The value a call of an `@inline` function with its last parameter written, `(main r)`, is
/// given, where the steps `ps` are one.
enum Given<'p> {
    Name(String),
    Stage(&'p Pipe),
}

fn inline_last(ps: &[Pipe]) -> Option<Given<'_>> {
    let [g, Pipe::App(Fun::Def(c), _)] = ps else { return None };
    let g = match g {
        g if let Some(n) = value_name(g) => Given::Name(n),
        g if c.last_written => Given::Stage(g),
        _ => return None,
    };
    (c.def.inline && c.def.last.is_some()).then_some(g)
}

/// A call of an `@inline` function with its last parameter written, as written (`inline_last`).
fn w_inline_last(o: &mut Out, ps: &[Pipe]) {
    let Some(g) = inline_last(ps) else { unreachable!("a call with its last parameter written") };
    let at = o.s.len();
    w_show(o, &ps[1]);
    open_call(o, at);
    match g {
        Given::Name(n) => o.s.push_str(&n),
        Given::Stage(g) => w_stage(o, g),
    }
    o.s.push(')');
}

pub(crate) fn stage(p: &Pipe) -> String {
    text(|o| w_stage(o, p))
}

fn w_stage(o: &mut Out, p: &Pipe) {
    if o.elided(p) {
        return;
    }
    match p {
        Pipe::Seq(ps) if inline_last(ps).is_some() => w_inline_last(o, ps),
        Pipe::Seq(ps) if ps.len() > 1 => {
            o.s.push('(');
            w_show(o, p);
            o.s.push(')');
        }
        _ => w_show(o, p),
    }
}

/// The steps `ps` as a stage, as `stage` writes a sequence of them or the one step.
fn w_stage_steps(o: &mut Out, ps: &[Pipe]) {
    match ps {
        [p] => w_stage(o, p),
        ps if inline_last(ps).is_some() => w_inline_last(o, ps),
        ps if ps.len() > 1 => {
            o.s.push('(');
            w_steps(o, ps);
            o.s.push(')');
        }
        ps => w_steps(o, ps),
    }
}

/// A pipeline argument of a call: a stage, an assignment in parentheses, a value written out as
/// an argument.
fn w_arg_stage(o: &mut Out, p: &Pipe) {
    match p {
        Pipe::Bind(..) => {
            if o.elided(p) {
                return;
            }
            o.s.push('(');
            w_show(o, p);
            o.s.push(')');
        }
        p if written_value(p) => w_arg(o, p),
        _ => w_stage(o, p),
    }
}

/// `(head a b ...)`, each of `args` written by `f` with its position.
fn w_form<T>(o: &mut Out, head: &str, args: &[T], mut f: impl FnMut(&mut Out, usize, &T)) {
    o.s.push('(');
    o.s.push_str(head);
    o.s.push(' ');
    for (i, a) in args.iter().enumerate() {
        if i > 0 {
            o.s.push(' ');
        }
        f(o, i, a);
    }
    o.s.push(')');
}

/// A `case` with its branches `args`.
fn w_cases(o: &mut Out, c: &crate::types::sums::Cases, args: &[Pipe]) {
    o.s.push_str("(case");
    for (b, a) in c.branches.iter().zip(args) {
        o.s.push(' ');
        o.s.push_str(&b.pat);
        o.s.push(' ');
        match (b.binds, a) {
            (true, Pipe::Seq(ps)) => w_stage_steps(o, &ps[1..]),
            _ => w_stage(o, a),
        }
    }
    if let Some(x) = args.get(c.branches.len()) {
        o.s.push(' ');
        w_stage(o, x);
    }
    o.s.push(')');
}

/// An argument of a step that is not a pipeline.
fn w_fixed(o: &mut Out, a: &Pipe) {
    match a {
        Pipe::Name(n) => {
            let _ = write!(o.s, "{n}");
        }
        a => w_arg(o, a),
    }
}

/// The argument `a` of a call for the parameter `p`.
fn w_call_arg(o: &mut Out, a: &Pipe, p: &Param) {
    match (&p.ty, a) {
        (_, Pipe::Name(n)) => {
            let _ = write!(o.s, "{n}");
        }
        (t, a) if !t.is_step() && let Some(n) = value_name(a) => o.s.push_str(&n),
        (t, a) if t.is_step() => w_arg_stage(o, a),
        (_, a) => w_arg(o, a),
    }
}

/// `p` in Tenon, on one line.
pub fn show(p: &Pipe) -> String {
    text(|o| w_show(o, p))
}

fn w_show(o: &mut Out, p: &Pipe) {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| w_show(o, p));
    }
    if o.elided(p) {
        return;
    }
    match p {
        p if is_op(p) => w_expr(o, p, 0),
        Pipe::App(Fun::Builtin(b), args) if let Some(c) = crate::types::sums::cases(b) => w_cases(o, c, args),
        Pipe::App(Fun::Builtin(b), args) if b.sig.params.is_empty() && !args.is_empty() => w_form(o, &b.shown(), args, |o, _, a| w_expr(o, a, ATOM)),
        Pipe::App(Fun::Builtin(b), args) if args.is_empty() => o.s.push_str(&b.shown()),
        Pipe::App(Fun::Builtin(b), args) => w_form(o, &b.shown(), args, |o, i, a| match b.sig.param(i).is_some_and(|p| p.ty.is_step()) {
            true => w_arg_stage(o, a),
            false => w_fixed(o, a),
        }),
        Pipe::Seq(ps) => w_steps(o, ps),
        Pipe::FnValue(q) => w_show(o, q),
        Pipe::Choice(c) => {
            if let Some(q) = c.shown() {
                w_show(o, q);
            }
        }
        Pipe::Apply(a) => match &a.head {
            Head::Call { written, .. } => w_show(o, written),
            Head::Value(h, args) if args.is_empty() => w_show(o, h),
            Head::Value(h, args) => {
                o.s.push('(');
                w_show(o, h);
                o.s.push(' ');
                for (i, (q, _)) in args.iter().enumerate() {
                    if i > 0 {
                        o.s.push(' ');
                    }
                    w_value_arg(o, q);
                }
                o.s.push(')');
            }
        },
        Pipe::Tuple(ps, _) => {
            o.s.push('(');
            for (i, (q, _)) in ps.iter().enumerate() {
                if i > 0 {
                    o.s.push_str(", ");
                }
                match written_value(q) {
                    true => w_expr(o, q, 0),
                    false => w_stage(o, q),
                }
            }
            o.s.push(')');
        }
        Pipe::Unpack(slots, q) => {
            o.s.push('(');
            for (i, x) in slots.iter().enumerate() {
                if i > 0 {
                    o.s.push_str(", ");
                }
                let _ = match x {
                    Slot::Local(n, Holds::Fn(t, _)) => write!(o.s, "{}:{t}", n.written()),
                    Slot::Local(n, _) => write!(o.s, "{}", n.written()),
                    x => write!(o.s, "{x:?}"),
                };
            }
            o.s.push_str(") = ");
            w_tuple_taken(o, q);
        }
        Pipe::App(Fun::Def(c), args) => {
            let params = c.params();
            let n = args.len().min(params.len());
            let last = args.get(c.def.params.len());
            if n == 0 && last.is_none() {
                return o.s.push_str(&c.def.shown());
            }
            o.s.push('(');
            o.s.push_str(&c.def.shown());
            o.s.push(' ');
            for (i, (a, p)) in args.iter().zip(params.iter()).enumerate() {
                if i > 0 {
                    o.s.push(' ');
                }
                w_call_arg(o, a, p);
            }
            if let Some(a) = last {
                if n > 0 {
                    o.s.push(' ');
                }
                w_arg_stage(o, a);
            }
            o.s.push(')');
        }
        Pipe::Var(Slot::Param(_, n, _)) | Pipe::Name(n) => o.s.push_str(&n.written()),
        Pipe::Var(Slot::Local(n, _)) => o.s.push_str(&n.written()),
        Pipe::Var(Slot::Given(k)) => {
            let _ = write!(o.s, "#{k}");
        }
        Pipe::Bind(Slot::Local(n, Holds::Value), q, _) => {
            o.s.push_str(&n.written());
            o.s.push_str(" = ");
            w_bound(o, q);
        }
        Pipe::Bind(Slot::Local(n, Holds::Fn(t, _)), q, _) => {
            let _ = write!(o.s, "{}:{t} = ", n.written());
            match t.is_step() {
                true => w_stage(o, q),
                false => w_expr(o, q, 0),
            }
        }
        Pipe::Bind(Slot::Global(i), v, _) => {
            o.s.push_str(&var(*i).shown());
            o.s.push_str(" = ");
            w_expr(o, v, 0);
        }
        Pipe::Bind(Slot::Param(..), _, _) => unreachable!("a parameter is not assigned"),
        e => w_expr(o, e, 0),
    }
}

/// The argument `q` of a function value.
fn w_value_arg(o: &mut Out, q: &Pipe) {
    match q {
        q if written_value(q) => w_arg(o, q),
        Pipe::Var(Slot::Local(n, _)) => o.s.push_str(&n.written()),
        q => w_stage(o, q),
    }
}

/// `q` written where a value is taken: a call with its last parameter written as written
/// (`(f x g)`), else as a stage.
fn w_taken(o: &mut Out, q: &Pipe) {
    match q {
        Pipe::Seq(ps) if matches!(&ps[..], [g, Pipe::App(..)] if value_name(g).is_some()) => {
            let g = value_name(&ps[0]).expect("a value's name");
            let at = o.s.len();
            w_show(o, &ps[1]);
            open_call(o, at);
            o.s.push_str(&g);
            o.s.push(')');
        }
        q => w_show(o, q),
    }
}

/// `q` written where a tuple is taken: as `show_taken`, a sequence in parentheses.
pub(crate) fn show_tuple_taken(q: &Pipe) -> String {
    text(|o| w_tuple_taken(o, q))
}

fn w_tuple_taken(o: &mut Out, q: &Pipe) {
    match q {
        Pipe::Seq(ps) if ps.len() == 2 && value_name(&ps[0]).is_some() => w_taken(o, q),
        q => w_stage(o, q),
    }
}

/// The right side `q` of a `Bind` as a stage: an assignment in parentheses.
fn w_bound(o: &mut Out, q: &Pipe) {
    if o.elided(q) {
        return;
    }
    match q {
        Pipe::Seq(ps) if ps.len() > 1 => {
            o.s.push('(');
            w_show(o, q);
            o.s.push(')');
        }
        Pipe::Bind(..) => {
            o.s.push('(');
            w_show(o, q);
            o.s.push(')');
        }
        _ => w_show(o, q),
    }
}

fn show_fixed(a: &Pipe) -> String {
    text(|o| w_fixed(o, a))
}

fn show_call_arg(a: &Pipe, p: &Param) -> String {
    text(|o| w_call_arg(o, a, p))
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

/// `p` in Tenon over several lines from the column `indent`, each at most about `WIDTH` wide,
/// nested pipelines indented.
pub(crate) fn pretty_at(p: &Pipe, indent: usize) -> String {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| pretty_at(p, indent));
    }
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
            lines.join(&format!("\n{}|> ", " ".repeat(indent)))
        }
        Pipe::Seq(ps) => format!("({})", pretty_at(&ps[0], indent + 1)),
        Pipe::App(Fun::Builtin(b), _) if crate::types::sums::cases(b).is_some() => one,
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
        Pipe::Bind(Slot::Local(n, Holds::Value), q, _) => format!("{} = {}", n.written(), bound(q, pretty_at(q, indent + 2))),
        Pipe::Unpack(slots, q) if matches!(&**q, Pipe::App(..)) => {
            let names: Vec<String> = slots
                .iter()
                .map(|x| match x {
                    Slot::Local(n, Holds::Fn(t, _)) => format!("{}:{t}", n.written()),
                    Slot::Local(n, _) => n.written().to_string(),
                    _ => unreachable!("a tuple binds local variables"),
                })
                .collect();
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
