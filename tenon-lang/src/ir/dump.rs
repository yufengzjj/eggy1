//! The IR as text, the same for the same program: `tenonc --ir` and the snapshots of the tests.

use super::*;
use std::fmt::Write;

/// `p` written out: its globals, implementations, functions and top level.
pub fn dump(p: &Program) -> String {
    dump_with(p, None)
}

/// `dump`; with `own`, of the globals and of the top level's statements only those of the module
/// `own`, the program's own, those of the modules it imports left out (a statement without a
/// span goes with the next that has one).
pub fn dump_with(p: &Program, own: Option<&str>) -> String {
    p.with_names(|| written(p, own))
}

fn written(p: &Program, own: Option<&str>) -> String {
    let mut out = String::new();
    let stage = match p.stage {
        Stage::Poly => "poly",
        Stage::Mono => "mono",
        Stage::Owned => "owned",
    };
    let _ = writeln!(out, "program {stage}");
    for (i, g) in p.globals.iter().enumerate() {
        if own.is_none_or(|m| g.name.module == *m) {
            let _ = writeln!(out, "global g{i} {}: {}", g.name, ty_text(&g.ty));
        }
    }
    if own.is_none() {
        for (i, l) in p.literals.iter().enumerate() {
            let _ = writeln!(out, "literal lit{i}: {} = {}({})", ty_text(&l.ty), l.callee.name, crate::parse::lexer::quoted(&l.text));
        }
    }
    for (i, m) in p.impls.iter().enumerate() {
        let methods: Vec<String> = m
            .methods
            .iter()
            .map(|x| match x {
                MethodImpl::Def { f, dicts: ds } => format!("f{f}{}", dicts(ds)),
                MethodImpl::Instances(fs) => format!("[{}]", fs.iter().map(|f| format!("f{f}")).collect::<Vec<_>>().join(" ")),
                MethodImpl::Extern(n) => n.to_string(),
                MethodImpl::Derived => "derived".into(),
            })
            .collect();
        let _ = writeln!(out, "impl i{i} ({} {}) in {}: {}", m.tr, ty_text(&m.head), m.module, methods.join(", "));
    }
    for (i, f) in p.fns.iter().enumerate() {
        out.push('\n');
        function(&mut out, &format!("f{i}"), f, p, None);
    }
    out.push('\n');
    function(&mut out, "main", &p.main, p, own);
    if let Some(d) = &p.value {
        let shown = d.as_ref().map_or_else(|| "as it is".to_string(), dict);
        let _ = writeln!(out, "value shown by {shown}");
    }
    out
}

fn function(out: &mut String, id: &str, f: &FnDef, p: &Program, own: Option<&str>) {
    let params: Vec<String> = f
        .params
        .iter()
        .map(|q| {
            let kind = match q.kind {
                ParamKind::Value => "",
                ParamKind::Fn => " fn",
            };
            let own = match q.own {
                Own::Unknown => "",
                Own::Borrow => " borrow",
                Own::Take => " take",
            };
            format!("{}: {}{kind}{own}", local(f, q.local), ty_text(&f.local(q.local).ty))
        })
        .collect();
    let input = f.input.map_or_else(String::new, |l| format!(" on {}: {}", local(f, l), ty_text(&f.local(l).ty)));
    let mut marks = Vec::new();
    if f.vars > 0 {
        marks.push(format!("vars {}", f.vars));
    }
    if !f.inst.is_empty() {
        marks.push(format!("of [{}]", f.inst.iter().map(ty_text).collect::<Vec<_>>().join(", ")));
    }
    if !f.dicts.is_empty() {
        marks.push(format!("where {}", f.dicts.iter().map(|d| format!("{}: {}", var_text(d.var), d.tr)).collect::<Vec<_>>().join(", ")));
    }
    if f.scope {
        marks.push("scope".into());
    }
    if f.loops {
        marks.push("loops".into());
    }
    let marks = if marks.is_empty() { String::new() } else { format!(" [{}]", marks.join("; ")) };
    let _ = writeln!(out, "fn {id} {}({}){input} -> {}{marks}", f.name, params.join(", "), ty_text(&f.result));
    match own {
        None => block(out, &f.body, f, p, 1),
        Some(m) => {
            let mut stmts = Vec::new();
            let mut module = m;
            for s in f.body.stmts.iter().rev() {
                if let Some(sp) = &s.span {
                    module = &sp.module;
                }
                if module == m {
                    stmts.push(s.clone());
                }
            }
            stmts.reverse();
            block(out, &Block { stmts, ret: f.body.ret.clone() }, f, p, 1);
        }
    }
}

fn block(out: &mut String, b: &Block, f: &FnDef, p: &Program, depth: usize) {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| block(out, b, f, p, depth));
    }
    for s in &b.stmts {
        stmt(out, s, f, p, depth);
    }
    let _ = writeln!(out, "{}ret {}", pad(depth), atom(f, &b.ret));
}

fn pad(depth: usize) -> String {
    "  ".repeat(depth)
}

fn stmt(out: &mut String, s: &Stmt, f: &FnDef, p: &Program, depth: usize) {
    let at = pad(depth);
    let (head, rhs) = match &s.kind {
        StmtKind::Let(l, r) => (format!("let {}: {} = ", local(f, *l), ty_text(&f.local(*l).ty)), Some(r)),
        StmtKind::Do(r) => ("do ".to_string(), Some(r)),
        StmtKind::SetGlobal(g, a) => (format!("set g{g} {} = {}", p.globals[*g as usize].name, atom(f, a)), None),
        StmtKind::Unpack(ls, a) => {
            let names: Vec<String> = ls.iter().map(|l| l.map_or_else(|| "_".into(), |l| local(f, l))).collect();
            (format!("unpack ({}) = {}", names.join(", "), atom(f, a)), None)
        }
    };
    let _ = write!(out, "{at}{head}");
    if let Some(r) = rhs {
        rhs_text(out, r, f, p, depth);
    }
    if !s.moves.is_empty() {
        let _ = write!(out, "  ; moves {}", s.moves.iter().map(|l| local(f, *l)).collect::<Vec<_>>().join(" "));
    }
    if let Some(sp) = &s.span {
        let _ = write!(out, "  # {}", sp.text);
    }
    out.push('\n');
}

fn atoms(f: &FnDef, xs: &[Atom]) -> String {
    xs.iter().map(|a| atom(f, a)).collect::<Vec<_>>().join(", ")
}

fn rhs_text(out: &mut String, r: &Rhs, f: &FnDef, p: &Program, depth: usize) {
    match r {
        Rhs::Atom(a) => out.push_str(&atom(f, a)),
        Rhs::Global(g) => {
            let _ = write!(out, "global g{g} {}", p.globals[*g as usize].name);
        }
        Rhs::Call(c) => {
            let tail = match c.tail {
                Tail::No => String::new(),
                Tail::Loop { through: false } => " loop".into(),
                Tail::Loop { through: true } => " loop through".into(),
            };
            let _ = write!(out, "call f{} {}{}{}({}) on {} depth {}{tail}", c.f, p.function(c.f).name, types(&c.types), dicts(&c.dicts), atoms(f, &c.args), atom(f, &c.input), c.depth);
        }
        Rhs::Builtin(b) => {
            let last = b.last.as_ref().map_or_else(String::new, |l| format!(" on {}", atom(f, l)));
            let tail = if b.tail { " tail" } else { "" };
            let _ = write!(out, "builtin {}{}{}({}){last}{tail}", callee(&b.callee), types(&b.types), dicts(&b.dicts), atoms(f, &b.args));
        }
        Rhs::Same(a, b) => {
            let _ = write!(out, "same({}, {})", atom(f, a), atom(f, b));
        }
        Rhs::Method(m) => {
            let last = m.last.as_ref().map_or_else(String::new, |l| format!(" on {}", atom(f, l)));
            let _ = write!(out, "method {}.{}#{}{} by {}({}){last}", m.tr, m.method, m.index, types(&m.types), dict(&m.dict), atoms(f, &m.args));
        }
        Rhs::Case(c) => {
            let _ = writeln!(out, "case {}", atom(f, &c.on));
            for a in &c.arms {
                let tag = a.tag.map_or_else(|| "_".to_string(), |n| n.to_string());
                let bind = a.bind.map_or_else(String::new, |l| format!(" {}", local(f, l)));
                let form = match a.form {
                    Form::Carried => "",
                    Form::Bare => " bare",
                    Form::Whole => " whole",
                };
                let _ = writeln!(out, "{}{tag}{bind}{form} =>", pad(depth + 1));
                block(out, &a.body, f, p, depth + 2);
            }
            let _ = write!(out, "{}end", pad(depth));
        }
        Rhs::Tag(t) => {
            let v = t.value.as_ref().map_or_else(String::new, |v| format!("({})", atom(f, v)));
            let _ = write!(out, "tag {}{v}", t.name);
        }
        Rhs::Tuple(xs) => {
            let _ = write!(out, "tuple({})", atoms(f, xs));
        }
        Rhs::Closure(c) => {
            let kind = match c.kind {
                ClosureKind::ByRef => "by_ref",
                ClosureKind::Copy => "copy",
            };
            let params: Vec<String> = c.params.iter().map(|l| local(f, *l)).collect();
            let handed = c.handed.map_or_else(String::new, |h| format!(" handed {}", local(f, h)));
            let caps = match c.captures.is_empty() {
                true => String::new(),
                false => format!(" captures [{}]", c.captures.iter().map(|(o, i)| format!("{} as {}", local(f, *o), local(f, *i))).collect::<Vec<_>>().join(", ")),
            };
            let out_conv = c.out.as_ref().map_or_else(String::new, |o| format!(" out {}", conv(o, p)));
            let _ = writeln!(out, "closure {kind} id {}({}){handed}{caps}{out_conv} \"{}\"", id_text(c.id, f), params.join(", "), c.name);
            block(out, &c.body, f, p, depth + 1);
            let _ = write!(out, "{}end", pad(depth));
        }
        Rhs::Apply(a) => {
            let last = a.last.as_ref().map_or_else(String::new, |l| format!(" on {}", atom(f, l)));
            let handed = a.handed.as_ref().map_or_else(String::new, |h| format!(" handed {}", atom(f, h)));
            let written = a.written.as_ref().map_or_else(String::new, |w| format!(" written {w:?}"));
            let _ = write!(out, "apply {}({}){last}{handed}{written}", atom(f, &a.f), atoms(f, &a.args));
        }
        Rhs::Freeze(a) => {
            let _ = write!(out, "freeze {}", atom(f, a));
        }
        Rhs::Then(a, c) => {
            let _ = write!(out, "then {} {}", atom(f, a), conv(c, p));
        }
        Rhs::Convert(c, a) => {
            let _ = write!(out, "convert {} {}", conv(c, p), atom(f, a));
        }
        Rhs::Scope(b) => {
            let _ = writeln!(out, "scope");
            block(out, b, f, p, depth + 1);
            let _ = write!(out, "{}end", pad(depth));
        }
        Rhs::Define(g, b) => {
            let _ = writeln!(out, "define g{g} {}", p.globals[*g as usize].name);
            block(out, b, f, p, depth + 1);
            let _ = write!(out, "{}end", pad(depth));
        }
    }
}

fn conv(c: &Conv, p: &Program) -> String {
    match c {
        Conv::Fn { f, types: ts, dicts: ds } => format!("f{f} {}{}{}", p.function(*f).name, types(ts), dicts(ds)),
        Conv::Builtin { callee: c, types: ts, dicts: ds } => format!("builtin {}{}{}", callee(c), types(ts), dicts(ds)),
    }
}

fn callee(c: &Callee) -> String {
    let kind = match c.kind {
        ImplKind::Declared => " declared".to_string(),
        ImplKind::Native { constrained, tail } => format!("{}{}", if constrained { " where" } else { "" }, if tail { " @tail" } else { "" }),
    };
    let host = c.host.as_ref().map_or_else(String::new, |h| {
        let name = h.path.rsplit("::").next().unwrap_or(&h.path);
        let Some(s) = &h.sig else { return format!(" <{name}>") };
        let ps: Vec<String> = s.params.iter().map(|p| format!("{}{}", if p.borrowed { "&" } else { "" }, shape(&p.shape))).collect();
        let cx = if s.takes_cx { "cx; " } else { "" };
        format!(" <{name}({cx}{}) -> {}>", ps.join(", "), shape(&s.result))
    });
    format!("{}{kind}{host}", c.name)
}

fn shape(s: &Shape) -> String {
    match s {
        Shape::Any => "any".into(),
        Shape::Word => "word".into(),
        Shape::Float => "float".into(),
        Shape::Str => "str".into(),
        Shape::Seq(s) => format!("[{}]", shape(s)),
        Shape::Obj(_, n) => n.to_string(),
        Shape::Opt(s) => format!("{}?", shape(s)),
        Shape::Tuple(ss) => format!("({})", ss.iter().map(shape).collect::<Vec<_>>().join(", ")),
        Shape::Step(a, b) => format!("{}->{}", shape(a), shape(b)),
        Shape::Cond(a) => format!("{}->bool", shape(a)),
        Shape::Many(s) => format!("{}...", shape(s)),
        Shape::Dict => "dict".into(),
        Shape::Apply(r) => format!("dict->{}", shape(r)),
        Shape::Nothing => "nothing".into(),
        Shape::Cx => "cx".into(),
        Shape::TailParam(a) => format!("@tail {}", shape(a)),
        Shape::Tail(a) => format!("tail {}", shape(a)),
    }
}

fn id_text(id: IdRule, f: &FnDef) -> String {
    match id {
        IdRule::None => "none".into(),
        IdRule::Fixed(k) => format!("#{k}"),
        IdRule::IfBare(k) => format!("#{k}?"),
        IdRule::Same(l) => format!("of {}", local(f, l)),
    }
}

fn types(ts: &[Ty]) -> String {
    match ts.is_empty() {
        true => String::new(),
        false => format!("[{}]", ts.iter().map(ty_text).collect::<Vec<_>>().join(", ")),
    }
}

fn dicts(ds: &[DictExpr]) -> String {
    match ds.is_empty() {
        true => String::new(),
        false => format!("{{{}}}", ds.iter().map(dict).collect::<Vec<_>>().join(", ")),
    }
}

fn dict(d: &DictExpr) -> String {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| dict(d));
    }
    match d {
        DictExpr::Impl { imp, subs, .. } if subs.is_empty() => format!("i{imp}"),
        DictExpr::Impl { imp, subs, .. } => format!("i{imp}({})", subs.iter().map(dict).collect::<Vec<_>>().join(", ")),
        DictExpr::Tuple { tr, subs } => format!("tuple {tr}({})", subs.iter().map(dict).collect::<Vec<_>>().join(", ")),
        DictExpr::Param(k) => format!("d{k}"),
    }
}

fn local(f: &FnDef, l: LocalId) -> String {
    match f.locals.get(l as usize) {
        Some(x) if x.name.is_empty() => format!("%{l}"),
        Some(x) => format!("{}%{l}", x.name.trim_start_matches('#')),
        None => format!("?{l}"),
    }
}

fn atom(f: &FnDef, a: &Atom) -> String {
    match a {
        Atom::Word(n, _) => n.to_string(),
        Atom::Float(x, _) => format!("{x:?}"),
        Atom::Lit(i) => format!("lit{i}"),
        Atom::Local(l) => local(f, *l),
        Atom::Nothing => "nothing".into(),
    }
}

fn var_text(k: u32) -> String {
    match k {
        k if k < 26 => ((b'a' + k as u8) as char).to_string(),
        k if k >= super::lower::FREE => format!("?{}", k - super::lower::FREE),
        k => format!("'{k}"),
    }
}

/// `t` written out with full names, the same in any process.
pub fn ty_text(t: &Ty) -> String {
    let mut out = String::new();
    ty_into(t, &mut out);
    out
}

fn ty_into(t: &Ty, out: &mut String) {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| ty_into(t, out));
    }
    let list = |ts: &mut dyn Iterator<Item = &Ty>, sep: &str, out: &mut String| {
        for (i, x) in ts.enumerate() {
            if i > 0 {
                out.push_str(sep);
            }
            ty_into(x, out);
        }
    };
    match t {
        Ty::Foreign(_, args) if t.is_list() => {
            out.push('[');
            if let Some(a) = args.first() {
                ty_into(a, out);
            }
            out.push(']');
        }
        Ty::Foreign(e, args) if args.is_empty() => out.push_str(&e.name()),
        Ty::Foreign(e, args) => {
            write!(out, "({} ", e.name()).unwrap();
            list(&mut args.iter(), " ", out);
            out.push(')');
        }
        Ty::Var(k) => out.push_str(&var_text(*k)),
        Ty::Fn(..) => {
            let (ps, r) = t.params_of();
            out.push_str("fn(");
            list(&mut ps.into_iter(), ", ", out);
            out.push_str(") -> ");
            ty_into(r, out);
        }
        Ty::Returned(t) => ty_into(t, out),
        Ty::Tuple(ts) => {
            out.push('(');
            list(&mut ts.iter(), ", ", out);
            out.push(')');
        }
        Ty::Nothing => out.push_str("nothing"),
        Ty::Sum(s) | Ty::Rec(s) => match (t.opt_of(), &s.hint.0) {
            (Some(x), _) => {
                ty_into(x, out);
                out.push('?');
            }
            (None, Some(h)) if h.1.is_empty() => out.push_str(&h.0.to_string()),
            (None, Some(h)) => {
                write!(out, "({} ", h.0).unwrap();
                list(&mut h.1.iter(), " ", out);
                out.push(')');
            }
            (None, None) => {
                out.push('<');
                for (i, (n, c)) in s.tags.iter().enumerate() {
                    if i > 0 {
                        out.push_str(" | ");
                    }
                    out.push_str(n);
                    if let Some(c) = c {
                        out.push_str(": ");
                        ty_into(c, out);
                    }
                }
                out.push('>');
            }
        },
        Ty::RecVar(k) => write!(out, "rec{k}").unwrap(),
    }
}
