//! The intermediate form of a checked program (`lower`): every rule of the language decided
//! (junctions and conversions, `@inline` bodies, which arguments are values and which run as
//! steps, captures, the scopes of global variables, the calls that count toward the depth, the
//! numbers `Fun::id` gives, self tail calls), in A-normal form: each operation on atoms, each
//! value named by a local with its type. `mono` makes one function per instance and resolves the
//! dictionaries; `ownership` marks borrowed parameters and the last use of each local; `lint`
//! checks the invariants of each stage; `dump` writes it as text; `walk` holds the walks over it
//! that the passes and both backends share.

mod dump;
mod lint;
mod lower;
mod mono;
pub(crate) mod own;
pub(crate) mod rules;
mod text;
pub mod walk;

pub use crate::host::rep::Shape;
pub use crate::types::{Elem, Hint, Rep as ParamRep, Sum, Ty};
pub use dump::{dump, dump_with, ty_text};
pub use lint::lint;
pub(crate) use lower::{Left, Lowered, State};
pub(crate) use mono::InstKey;
pub use lower::{callee, extern_decl, extern_methods, extern_path, extern_sig, foreign_path, holds_rc, in_rc, lower, lower_with, module_externs, module_types, opt_tags, role_of, role_trait, rust_trait};
pub use mono::{mono, mono_lazily};
pub use own::ownership;
pub use text::Text;

use crate::sym::{Full, Sym};
use std::sync::Arc;

pub type LocalId = u32;
pub type FnId = u32;
pub type GlobalId = u32;
pub type ImplId = u32;

/// A program: its global variables, the implementations its dictionaries name, its functions
/// and the code of its top level, which gives the program's value.
#[derive(Clone, Debug)]
pub struct Program {
    pub stage: Stage,
    pub globals: Vec<Global>,
    pub impls: Vec<ImplInfo>,
    pub fns: Vec<FnDef>,
    /// The top-level statements in order, imports in place, as one function without parameters
    /// whose result is the program's value.
    pub main: FnDef,
    /// The program has a value, written by this dictionary of `show` where the check gave one.
    pub value: Option<Option<DictExpr>>,
    /// The literals it converts when it starts, by `LitId`, in that order.
    pub literals: Vec<LitDef>,
    pub(crate) names: Arc<text::Names>,
}

/// The number of a literal the program converts when it starts.
pub type LitId = u32;

/// A literal the program converts when it starts: the text the function `callee` reads (a
/// number's digits, a string's content) and the type of the value it gives.
#[derive(Clone, Debug)]
pub struct LitDef {
    pub text: Arc<str>,
    pub callee: Callee,
    pub ty: Ty,
}

/// What has been done to a program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    /// Lowered: functions in the type variables of their signatures, dictionaries as parameters.
    Poly,
    /// One function per instance, no type variable, every dictionary concrete.
    Mono,
    /// `Mono` with ownership marked.
    Owned,
}

/// A global variable: its full name and type.
#[derive(Clone, Debug)]
pub struct Global {
    pub name: Full,
    pub ty: Ty,
}

/// An implementation of a trait, which a dictionary names, and its methods in the trait's order.
#[derive(Clone, Debug)]
pub struct ImplInfo {
    pub tr: Full,
    pub head: Ty,
    pub module: Sym,
    pub methods: Vec<MethodImpl>,
}

/// How a method of an implementation runs.
#[derive(Clone, Debug)]
pub enum MethodImpl {
    /// A `def`: its function and the dictionaries a call passes it, `DictExpr::Param(k)` the
    /// implementation's dictionary `k` of its context; `Instances` after `mono`.
    Def { f: FnId, dicts: Vec<DictExpr> },
    /// The instances of a `def` that its calls call, each a `Rhs::Call` after `mono`.
    Instances(Vec<FnId>),
    /// An `extern`, by its full name.
    Extern(Full),
    /// Made by `@derive`.
    Derived,
}

/// Where a node comes from: the module and the step as written.
#[derive(Clone, Debug, Default)]
pub struct Span {
    pub module: Sym,
    pub text: Text,
}

/// A function: a `def` that is not `@inline`, the function of a `@junction` or `@convert`
/// definition, or (`Program::main`) the top level.
#[derive(Clone, Debug)]
pub struct FnDef {
    pub name: Sym,
    pub span: Span,
    /// The type variables of its signature (`Ty::Var(k)`, `k < vars`); a larger one is a type
    /// nothing tells. 0 after `mono`.
    pub vars: u32,
    /// After `mono`, the types its instance is of.
    pub inst: Vec<Ty>,
    /// Its constraints, each a dictionary a call passes; none after `mono`.
    pub dicts: Vec<DictParam>,
    pub params: Vec<Param>,
    /// The value a call feeds the body (the last parameter it starts from); `None` where the body
    /// reads none.
    pub input: Option<LocalId>,
    /// `Ty::Nothing` for a function without a result.
    pub result: Ty,
    /// A call is a scope of the global variables: the body may bind one outside a sequence, or
    /// it loops (the scope of its rounds).
    pub scope: bool,
    /// It calls itself in tail position (`Tail::Loop`).
    pub loops: bool,
    pub locals: Vec<Local>,
    pub body: Block,
}

#[derive(Clone, Debug)]
pub struct DictParam {
    pub tr: Full,
    pub var: u32,
}

#[derive(Clone, Debug)]
pub struct Param {
    pub local: LocalId,
    pub kind: ParamKind,
    pub own: Own,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParamKind {
    Value,
    /// A function parameter: its argument runs in the caller's run (`Closure::by_ref`).
    Fn,
}

/// How a function takes a parameter, which `ownership` decides.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Own {
    Unknown,
    /// Read only: the caller keeps it.
    Borrow,
    /// Kept or passed on: the caller gives it up.
    Take,
}

#[derive(Clone, Debug)]
pub struct Local {
    pub name: Sym,
    pub ty: Ty,
    pub kind: LocalKind,
    /// A function argument run in the caller's run assigns it: it is shared, not copied.
    pub shared: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalKind {
    Param,
    Input,
    /// A local variable of the language, which an assignment may bind again.
    Var,
    /// An intermediate value, defined once.
    Temp,
    /// A parameter of a closure.
    ClosureParam,
    /// A closure's copy of a variable of the run it is written in.
    Capture,
}

/// Statements, then the value of the block.
#[derive(Debug, Default)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub ret: Atom,
}

impl Clone for Block {
    fn clone(&self) -> Block {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.clone());
        }
        Block { stmts: self.stmts.clone(), ret: self.ret.clone() }
    }
}

impl Drop for Block {
    fn drop(&mut self) {
        if !self.stmts.is_empty() {
            crate::interp::eval::drop_deep(&mut self.stmts, Vec::new);
        }
    }
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Option<Span>,
    /// After `ownership`, the locals read here for the last time, which this statement may move.
    pub moves: Vec<LocalId>,
    /// The number of statements, this one first, that evaluate a pure argument of a call of a
    /// built-in, the last binding its value: a run may keep that value and take it again while no
    /// global variable changed (`eval::Shared`). The Rust backend does not keep them.
    pub keep: Option<u32>,
}

#[derive(Clone, Debug)]
pub enum StmtKind {
    Let(LocalId, Rhs),
    /// Run for what it does; it gives no value.
    Do(Rhs),
    /// Binds the global variable in the innermost scope.
    SetGlobal(GlobalId, Atom),
    /// Binds locals to the positions of a tuple.
    Unpack(Vec<Option<LocalId>>, Atom),
}

/// An operand: a literal, a local, or no value.
#[derive(Clone, Debug, Default, PartialEq)]
pub enum Atom {
    /// An integer literal without a suffix, its value a word, of that type.
    Word(u64, Ty),
    /// A float literal without a suffix, its value carried as `float`, of that type.
    Float(f64, Ty),
    /// The literal of that number, which the program converts when it starts (`Program::literals`).
    Lit(LitId),
    Local(LocalId),
    #[default]
    Nothing,
}

#[derive(Clone, Debug)]
pub enum Rhs {
    Atom(Atom),
    /// The value a global variable holds in the scope under way.
    Global(GlobalId),
    Call(Call),
    Builtin(BuiltinCall),
    /// `==` compared structurally.
    Same(Atom, Atom),
    Method(MethodCall),
    Case(Case),
    Tag(TagMake),
    Tuple(Vec<Atom>),
    Closure(Box<Closure>),
    /// A function value applied: all parameters given, one call deeper, its result made by its
    /// conversion; fewer, the function value of the rest.
    Apply(Apply),
    /// The function value of a function parameter: a closure copying what its argument reads now.
    Freeze(Atom),
    /// The function value with its result made by the conversion.
    Then(Atom, Conv),
    Convert(Conv, Atom),
    /// A sequence that may bind global variables, in a scope of its own.
    Scope(Block),
    /// A top-level definition of a global variable: the value of the block (its right side),
    /// bound in the program's outermost scope. Only a statement of `Program::main`'s body.
    Define(GlobalId, Block),
}

/// A call of a function of `Program::fns`.
#[derive(Clone, Debug)]
pub struct Call {
    pub f: FnId,
    pub types: Vec<Ty>,
    pub dicts: Vec<DictExpr>,
    /// One per parameter of the function.
    pub args: Vec<Atom>,
    pub input: Atom,
    /// The levels of nesting it adds (`Shared::deeper`).
    pub depth: u8,
    pub tail: Tail,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tail {
    No,
    /// A call of the function it is in, in tail position: the body runs again in its place, no
    /// deeper; `through`: it passes each function parameter on as it is.
    Loop { through: bool },
}

/// A call of a built-in.
#[derive(Clone, Debug)]
pub struct BuiltinCall {
    pub callee: Callee,
    pub types: Vec<Ty>,
    pub dicts: Vec<DictExpr>,
    /// The arguments before the last parameter: values, closures for function parameters.
    pub args: Vec<Atom>,
    /// The last parameter's value, where it has one.
    pub last: Option<Atom>,
    /// In tail position of the function it is in, with its `@tail` parameters' closures made
    /// there.
    pub tail: bool,
}

/// A method of a trait through a dictionary: its declaration's parameter types (`last`'s last)
/// and result in the declaration's type variables, and the types those stand for.
#[derive(Clone, Debug)]
pub struct MethodCall {
    pub tr: Full,
    pub method: Sym,
    pub index: usize,
    pub dict: DictExpr,
    pub types: Vec<Ty>,
    pub params: Vec<Ty>,
    pub result: Ty,
    pub args: Vec<Atom>,
    pub last: Option<Atom>,
}

#[derive(Clone, Debug)]
pub struct Case {
    pub on: Atom,
    pub arms: Vec<Arm>,
}

#[derive(Clone, Debug)]
pub struct Arm {
    /// The tag; `None` for `_`.
    pub tag: Option<Sym>,
    /// The local the arm starts on: the value the tag carries, nothing, or the whole value.
    pub bind: Option<LocalId>,
    pub form: Form,
    pub body: Block,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    Carried,
    Bare,
    Whole,
}

#[derive(Clone, Debug)]
pub struct TagMake {
    pub name: Sym,
    pub value: Option<Atom>,
}

/// A function value or a function argument.
#[derive(Clone, Debug)]
pub struct Closure {
    pub kind: ClosureKind,
    pub params: Vec<LocalId>,
    /// For a call with parameters left whose arguments read the value it was handed: that value,
    /// the last argument unless the application gives another.
    pub handed: Option<LocalId>,
    /// For `Copy`: each variable it reads of the run it is written in, and its own copy.
    pub captures: Vec<(LocalId, LocalId)>,
    pub id: IdRule,
    /// Where it is written, for errors.
    pub name: Text,
    pub body: Block,
    /// The conversion its result takes after the call.
    pub out: Option<Conv>,
    /// Its body as one call of a built-in, where a host may call that built-in itself
    /// (`Fun::native`); the Rust backend gives none.
    pub native: Option<Native>,
}

/// A closure whose body is one call of the built-in `callee` fed the value the closure is given,
/// directly or through a function without parameters, its value arguments not reading that
/// value; `junction` the `@junction` definition that feeds the call.
#[derive(Clone, Debug)]
pub struct Native {
    pub callee: Callee,
    pub junction: Option<Arc<crate::sema::defs::Def>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClosureKind {
    /// A function argument: it runs in the run it is written in, reading and binding its
    /// variables there, while the call it is given to lasts.
    ByRef,
    /// A function value: it holds copies of the variables it reads, taken where it is made.
    Copy,
}

/// The number a function argument tells itself apart by (`Fun::id`): what makes `memo` keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IdRule {
    None,
    Fixed(u32),
    /// The number where the run it is written in has no frame and has bound no variable yet.
    IfBare(u32),
    /// The number of the function value the local holds.
    Same(LocalId),
}

#[derive(Clone, Debug)]
pub struct Apply {
    pub f: Atom,
    pub args: Vec<Atom>,
    /// The value the last parameter left takes, after `args` take the first ones.
    pub last: Option<Atom>,
    pub handed: Option<Atom>,
    /// An application written `(f x)`: `f` as written, a call of its own before the function
    /// value's (`Run::deeper`).
    pub written: Option<Text>,
}

/// A `@convert` applied to a value.
#[derive(Clone, Debug)]
pub enum Conv {
    Fn { f: FnId, types: Vec<Ty>, dicts: Vec<DictExpr> },
    Builtin { callee: Callee, types: Vec<Ty>, dicts: Vec<DictExpr> },
}

/// The built-in a call runs: its full name, its place in `Registry::builtins` (none for one made
/// while the program is read), how it runs, and the Rust function the host registered for it
/// where it has one; shared by the calls of one built-in.
#[derive(Clone, Debug)]
pub struct Callee(Arc<CalleeInfo>);

#[derive(Debug)]
pub struct CalleeInfo {
    pub name: Full,
    pub id: Option<usize>,
    pub kind: ImplKind,
    pub host: Option<HostFn>,
}

/// How a built-in runs. A call of a method, a `case` or a tag's constructor is `Rhs::Method`,
/// `Rhs::Case` or `Rhs::Tag`; a `BuiltinCall` is of the others.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ImplKind {
    /// Rust code of the language or the host; `constrained`: given the dictionaries of its
    /// constraints; `tail`: it gives which `@tail` parameter to call.
    Native { constrained: bool, tail: bool },
    /// Declared by a library without code (`Library::declared`).
    Declared,
}

/// The Rust function a built-in runs: its path, as its item declares it (`crate::` the crate
/// that registers it), and its parameters and result where the process has them.
#[derive(Clone, Debug)]
pub struct HostFn {
    pub path: Sym,
    /// `None` where the process has no typed host function for it: a library declared without
    /// code (`Library::declared`).
    pub sig: Option<HostSig>,
}

/// The parameters of a typed host function (`Typed`), the last one last, each borrowed or
/// taken, and its result: a `Shape::Dict` for each dictionary first, then one for each declared
/// parameter.
#[derive(Clone, Debug)]
pub struct HostSig {
    pub params: Vec<HostParam>,
    pub result: Shape,
    /// It gives a `Result`.
    pub fallible: bool,
    /// It takes the run's context first.
    pub takes_cx: bool,
}

#[derive(Clone, Debug)]
pub struct HostParam {
    pub shape: Shape,
    pub borrowed: bool,
}

/// The role a registered source gives a trait by its attribute: `@equality`, `@order`,
/// `@display` (`role_of`, `role_trait`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Role {
    Eq,
    Ord,
    Show,
}

/// The Rust trait a library declares for a trait (`rust_trait`): its path and its methods.
#[derive(Clone, Debug)]
pub struct RustTrait {
    pub path: Sym,
    pub methods: Vec<RustMethod>,
}

/// A method of a Rust trait: its Rust name, the types of its parameters and its result, in the
/// trait's variable 0; the Rust method takes each parameter by reference after the context and
/// gives a `Result` of the result.
#[derive(Clone, Debug)]
pub struct RustMethod {
    pub name: Sym,
    pub params: Vec<Ty>,
    pub result: Ty,
}

/// A dictionary of a trait.
#[derive(Clone, Debug, PartialEq)]
pub enum DictExpr {
    /// An implementation, with the dictionaries of its context.
    Impl { tr: Full, imp: ImplId, subs: Vec<DictExpr> },
    /// The language's own implementation for tuples, by position.
    Tuple { tr: Full, subs: Vec<DictExpr> },
    /// The dictionary the function it is in is given for its constraint `k`.
    Param(u32),
}


impl std::ops::Deref for Callee {
    type Target = CalleeInfo;

    fn deref(&self) -> &CalleeInfo {
        &self.0
    }
}

impl Program {
    /// `f` with the names of the program it was lowered from, which its texts are written with.
    pub fn with_names<R>(&self, f: impl FnOnce() -> R) -> R {
        self.names.enter(f)
    }

    /// The function `f`.
    pub fn function(&self, f: FnId) -> &FnDef {
        &self.fns[f as usize]
    }

    /// Every function, the top level last.
    pub fn all(&self) -> impl Iterator<Item = &FnDef> {
        self.fns.iter().chain(std::iter::once(&self.main))
    }
}

impl HostSig {
    /// The parameters for the declared ones, past the dictionaries.
    pub fn args(&self) -> &[HostParam] {
        let d = self.params.iter().take_while(|p| p.shape == Shape::Dict).count();
        &self.params[d..]
    }
}

impl BuiltinCall {
    /// The parameter of the host function that argument `k` (the last parameter's value after
    /// `args`) goes to: one written `...` takes the arguments past those before it.
    pub fn host_param(&self, k: usize) -> Option<&HostParam> {
        let ps = self.callee.host.as_ref()?.sig.as_ref()?.args();
        let given = self.args.len() + usize::from(self.last.is_some());
        let Some(m) = ps.iter().position(|p| matches!(p.shape, Shape::Many(_))) else { return ps.get(k) };
        let many = (given + 1).checked_sub(ps.len())?;
        match k {
            k if k < m => ps.get(k),
            k if k < m + many => ps.get(m),
            k => ps.get(k + 1 - many),
        }
    }
}

impl FnDef {
    pub fn local(&self, id: LocalId) -> &Local {
        &self.locals[id as usize]
    }
}

/// Lowers `c`, then makes it monomorphic and marks ownership, checking the program after each
/// pass.
pub fn compile(c: &crate::Compiled) -> Result<Program, crate::Error> {
    compile_with(c, &[])
}

/// `compile`, with the functions of the full names `exports` and what they call too.
pub fn compile_with(c: &crate::Compiled, exports: &[&str]) -> Result<Program, crate::Error> {
    let p = lower_with(c, exports)?;
    lint(&p)?;
    let p = mono(&p)?;
    lint(&p)?;
    let p = ownership(&p);
    lint(&p)?;
    Ok(p)
}
