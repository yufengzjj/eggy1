use std::collections::{HashMap, HashSet};
use std::fmt::Write;
use tenon_lang::{Carrier, Sym};
use tenon_lang::ir::*;
use super::{R, Gen};

impl<'p> Gen<'p> {
    // Types.

    /// The Rust type of `t`: a sum is the `enum` of its shape, the same for every way the type
    /// is written (a recursive sum unfolded or not).
    pub(super) fn rty(&mut self, t: &Ty) -> R<String> {
        if let Some(r) = self.rtys.get(t) {
            return Ok(r.clone());
        }
        let mut g = Shapes::default();
        let root = g.build(t, &mut Vec::new())?;
        g.minimize();
        let r = self.render(&g, root)?;
        self.rtys.insert(t.clone(), r.clone());
        Ok(r)
    }

    /// The parameter and result types of a function type: one parameter as it is, several as a tuple.
    pub(super) fn fn_parts(&mut self, t: &Ty) -> R<(String, String)> {
        if let Some(r) = self.fn_rtys.get(t) {
            return Ok(r.clone());
        }
        let mut g = Shapes::default();
        let root = g.build(t, &mut Vec::new())?;
        g.minimize();
        let r = match &g.nodes[root] {
            Node::Fn(ps, r) => {
                let (ps, r) = (ps.clone(), *r);
                (self.params(&g, &ps)?, self.render(&g, r)?)
            }
            _ => return Err(format!("{} is no function type", ty_text(t))),
        };
        self.fn_rtys.insert(t.clone(), r.clone());
        Ok(r)
    }

    fn params(&mut self, g: &Shapes, ps: &[usize]) -> R<String> {
        match ps.len() {
            1 => self.render(g, ps[0]),
            _ => {
                let mut s = String::from("(");
                for p in ps {
                    s += &self.render(g, *p)?;
                    s += ", ";
                }
                Ok(s + ")")
            }
        }
    }

    fn render(&mut self, g: &Shapes, n: usize) -> R<String> {
        if tenon_lang::rt::stack_low() {
            return tenon_lang::rt::on_new_stack(|| self.render(g, n));
        }
        Ok(match &g.nodes[n] {
            Node::Nothing => "()".into(),
            Node::Foreign(t, ks) => {
                let ks = ks.clone();
                let mut args = Vec::new();
                for k in ks {
                    args.push(self.render(g, k)?);
                }
                foreign_path(t, &args).ok_or_else(|| format!("the foreign type {} without a Rust path", ty_text(t)))?
            }
            Node::Tuple(ts) => {
                if ts.len() > 12 {
                    return Err(format!("a tuple of {} positions", ts.len()));
                }
                let mut s = String::from("(");
                for x in ts {
                    s += &self.render(g, *x)?;
                    s += ", ";
                }
                s + ")"
            }
            Node::Fn(ps, r) => {
                let (ps, r) = (ps.clone(), *r);
                format!("rt::FnVal<{}, {}>", self.params(g, &ps)?, self.render(g, r)?)
            }
            Node::Sum(tags) if is_opt(tags) => {
                let v = tags.iter().find_map(|(_, c)| *c).expect("a carried value");
                format!("Option<{}>", self.render(g, v)?)
            }
            Node::Sum(tags) => {
                let key = g.key(n);
                if let Some(i) = self.enum_keys.get(&key) {
                    return Ok(format!("S{i}"));
                }
                let i = self.enums.len();
                let name = format!("S{i}");
                self.enums.push(String::new());
                self.enum_keys.insert(key, i);
                let tags = tags.clone();
                let mut def = format!("#[derive(Clone)]\npub enum {name} {{\n");
                let mut same = String::new();
                for (k, (_, c)) in tags.iter().enumerate() {
                    match c {
                        None => {
                            writeln!(def, "    V{k},").unwrap();
                            writeln!(same, "            ({name}::V{k}, {name}::V{k}) => true,").unwrap();
                        }
                        Some(c) => {
                            let ct = self.render(g, *c)?;
                            writeln!(def, "    V{k}(rt::Carried<{ct}>),").unwrap();
                            writeln!(same, "            ({name}::V{k}(a), {name}::V{k}(b)) => rt::Same::same(a, b),").unwrap();
                        }
                    }
                }
                def += "}\n\n";
                write!(def, "impl rt::Same for {name} {{\n    fn same(&self, o: &{name}) -> bool {{\n        match (self, o) {{\n{same}            _ => false,\n        }}\n    }}\n}}\n\n").unwrap();
                if !g.has_fn(n) {
                    let (mut value, mut of) = (String::new(), String::new());
                    for (k, (_, c)) in tags.iter().enumerate() {
                        match c {
                            None => {
                                writeln!(value, "            {name}::V{k} => rt::sum_value({name}_TAGS.get({k}), None),").unwrap();
                                writeln!(of, "            (Some({k}), None) => {name}::V{k},").unwrap();
                            }
                            Some(_) => {
                                writeln!(value, "            {name}::V{k}(x) => rt::sum_value({name}_TAGS.get({k}), Some(rt::Conv::value(x))),").unwrap();
                                writeln!(of, "            (Some({k}), Some(x)) => {name}::V{k}(rt::Conv::of(x)),").unwrap();
                            }
                        }
                    }
                    let names: Vec<String> = tags.iter().map(|(t, _)| format!("{:?}", t.as_str())).collect();
                    write!(
                        def,
                        "static {name}_TAGS: rt::Tags<{}> = rt::Tags::new([{}]);

    impl rt::Conv for {name} {{
        fn value(&self) -> tenon_lang::Value {{
        match self {{
    {value}        }}
        }}
        fn of(v: &tenon_lang::Value) -> {name} {{
        let (t, c) = rt::sum_parts(v);
        match ({name}_TAGS.at(t), c) {{
    {of}            _ => unreachable!(\"a value of the sum, which the check gives\"),
        }}
        }}
    }}

    ",
                        tags.len(),
                        names.join(", ")
                    )
                    .unwrap();
                }
                self.enums[i] = def;
                name
            }
            Node::Pending => return Err("a recursive sum without its tags".into()),
        })
    }
}

/// Whether `t` names a type variable.
pub(super) fn has_vars(t: &Ty) -> bool {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| has_vars(t));
    }
    match t {
        Ty::Var(_) => true,
        Ty::Foreign(_, ts) | Ty::Tuple(ts) => ts.iter().any(has_vars),
        Ty::Fn(a, b) => has_vars(a) || has_vars(b),
        Ty::Returned(x) => has_vars(x),
        Ty::Sum(s) | Ty::Rec(s) => s.tags.iter().any(|(_, c)| c.as_ref().is_some_and(has_vars)),
        _ => false,
    }
}

/// The parameters of a function type and its result.
pub(super) fn params_of(t: &Ty) -> (Vec<&Ty>, &Ty) {
    let (mut ps, mut t) = (Vec::new(), t);
    while let Ty::Fn(a, b) = t {
        ps.push(&**a);
        t = b;
    }
    match t {
        Ty::Returned(f) => (ps, f),
        t => (ps, t),
    }
}

/// Whether values of `t` are carried by `word`.
pub(super) fn word(t: &Ty) -> bool {
    t.carrier() == Some(Carrier::Word)
}

pub(super) fn sum_of(t: &Ty) -> Option<&Sum> {
    match t {
        Ty::Sum(s) | Ty::Rec(s) => Some(s),
        _ => None,
    }
}

/// The type a tag of `whole` carries, `whole` put for its references to itself.
pub(super) fn unfold(c: &Ty, whole: &Ty) -> Ty {
    match whole {
        Ty::Rec(_) => put_rec(c, 0, whole),
        _ => c.clone(),
    }
}

fn put_rec(t: &Ty, depth: u32, whole: &Ty) -> Ty {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| put_rec(t, depth, whole));
    }
    match t {
        Ty::RecVar(k) if *k == depth => whole.clone(),
        Ty::Rec(s) => Ty::Rec(std::sync::Arc::new(Sum { tags: s.tags.iter().map(|(n, c)| (*n, c.as_ref().map(|c| put_rec(c, depth + 1, whole)))).collect(), hint: s.hint.clone() })),
        Ty::Sum(s) => Ty::Sum(std::sync::Arc::new(Sum { tags: s.tags.iter().map(|(n, c)| (*n, c.as_ref().map(|c| put_rec(c, depth, whole)))).collect(), hint: s.hint.clone() })),
        Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|x| put_rec(x, depth, whole)).collect()),
        Ty::Foreign(e, ts) => Ty::Foreign(*e, ts.iter().map(|x| put_rec(x, depth, whole)).collect()),
        Ty::Fn(a, b) => Ty::Fn(std::sync::Arc::new(put_rec(a, depth, whole)), std::sync::Arc::new(put_rec(b, depth, whole))),
        Ty::Returned(x) => Ty::Returned(std::sync::Arc::new(put_rec(x, depth, whole))),
        t => t.clone(),
    }
}

/// The shapes of types as a graph, a recursive sum a cycle: each type, however written, is
/// one node once `minimize` has merged the nodes no unfolding tells apart.
#[derive(Default)]
pub(super) struct Shapes {
    nodes: Vec<Node>,
    class: Vec<usize>,
}

#[derive(Clone, PartialEq)]
enum Node {
    Nothing,
    /// A foreign type and the nodes of its arguments.
    Foreign(Ty, Vec<usize>),
    Tuple(Vec<usize>),
    Fn(Vec<usize>, usize),
    Sum(Vec<(Sym, Option<usize>)>),
    Pending,
}

impl Shapes {
    fn add(&mut self, n: Node) -> usize {
        self.nodes.push(n);
        self.nodes.len() - 1
    }

    pub(super) fn build(&mut self, t: &Ty, recs: &mut Vec<usize>) -> R<usize> {
        if tenon_lang::rt::stack_low() {
            return tenon_lang::rt::on_new_stack(|| self.build(t, recs));
        }
        Ok(match t {
            Ty::Returned(x) => self.build(x, recs)?,
            Ty::Nothing => self.add(Node::Nothing),
            Ty::Foreign(_, args) => {
                let mut ks = Vec::new();
                for x in args.iter() {
                    ks.push(self.build(x, recs)?);
                }
                self.add(Node::Foreign(t.clone(), ks))
            }
            Ty::Tuple(ts) => {
                let mut ks = Vec::new();
                for x in ts.iter() {
                    ks.push(self.build(x, recs)?);
                }
                self.add(Node::Tuple(ks))
            }
            Ty::Fn(..) => {
                let (ps, r) = params_of(t);
                let mut ks = Vec::new();
                for x in ps {
                    ks.push(self.build(x, recs)?);
                }
                let r = self.build(r, recs)?;
                self.add(Node::Fn(ks, r))
            }
            Ty::Sum(s) => {
                let mut tags = Vec::new();
                for (n, c) in s.tags.iter() {
                    tags.push((*n, match c {
                        Some(c) => Some(self.build(c, recs)?),
                        None => None,
                    }));
                }
                self.add(Node::Sum(tags))
            }
            Ty::Rec(s) => {
                let me = self.add(Node::Pending);
                recs.push(me);
                let mut tags = Vec::new();
                for (n, c) in s.tags.iter() {
                    let c = match c {
                        Some(c) => Some(self.build(c, recs)?),
                        None => None,
                    };
                    tags.push((*n, c));
                }
                recs.pop();
                self.nodes[me] = Node::Sum(tags);
                me
            }
            Ty::RecVar(k) => *recs.iter().rev().nth(*k as usize).ok_or("a recursive reference outside its sum")?,
            Ty::Var(_) => return Err("a type variable after mono".into()),
        })
    }

    fn label(&self, n: usize) -> String {
        match &self.nodes[n] {
            Node::Nothing => "nothing".into(),
            Node::Foreign(t, _) => format!("foreign {}", t.foreign_name().unwrap_or_default()),
            Node::Tuple(ts) => format!("tuple{}", ts.len()),
            Node::Fn(ps, _) => format!("fn{}", ps.len()),
            Node::Sum(tags) => format!("sum<{}>", tags.iter().map(|(n, c)| format!("{n}{}", if c.is_some() { ":" } else { "" })).collect::<Vec<_>>().join("|")),
            Node::Pending => "pending".into(),
        }
    }

    /// Whether a value of node `n` can hold a function value.
    pub(super) fn has_fn(&self, n: usize) -> bool {
        let mut seen = vec![false; self.nodes.len()];
        let mut todo = vec![n];
        while let Some(n) = todo.pop() {
            if std::mem::replace(&mut seen[n], true) {
                continue;
            }
            if matches!(self.nodes[n], Node::Fn(..)) {
                return true;
            }
            todo.extend(self.kids(n));
        }
        false
    }

    fn kids(&self, n: usize) -> Vec<usize> {
        match &self.nodes[n] {
            Node::Foreign(_, ks) => ks.clone(),
            Node::Tuple(ts) => ts.clone(),
            Node::Fn(ps, r) => ps.iter().copied().chain([*r]).collect(),
            Node::Sum(tags) => tags.iter().filter_map(|(_, c)| *c).collect(),
            _ => Vec::new(),
        }
    }

    /// Merges the nodes that no unfolding tells apart: without a cycle, those of the same label
    /// and kids, found after their kids.
    fn minimize(&mut self) {
        if let Some(order) = self.after_kids() {
            let mut ids: HashMap<(String, Vec<usize>), usize> = HashMap::new();
            let mut class = vec![0; self.nodes.len()];
            for n in order {
                let sig = (self.label(n), self.kids(n).iter().map(|k| class[*k]).collect());
                let k = ids.len();
                class[n] = *ids.entry(sig).or_insert(k);
            }
            self.class = class;
            return;
        }
        let mut ids: HashMap<String, usize> = HashMap::new();
        self.class = (0..self.nodes.len()).map(|n| {
            let l = self.label(n);
            let k = ids.len();
            *ids.entry(l).or_insert(k)
        }).collect();
        loop {
            let mut ids: HashMap<(usize, Vec<usize>), usize> = HashMap::new();
            let next: Vec<usize> = (0..self.nodes.len()).map(|n| {
                let sig = (self.class[n], self.kids(n).iter().map(|k| self.class[*k]).collect());
                let k = ids.len();
                *ids.entry(sig).or_insert(k)
            }).collect();
            let done = ids.len() == self.class.iter().collect::<HashSet<_>>().len();
            self.class = next;
            if done {
                return;
            }
        }
    }

    /// The nodes, each after its kids; `None` where a node is a kid of itself through others.
    fn after_kids(&self) -> Option<Vec<usize>> {
        let mut state = vec![0u8; self.nodes.len()];
        let mut out = Vec::with_capacity(self.nodes.len());
        for root in 0..self.nodes.len() {
            if state[root] != 0 {
                continue;
            }
            let mut stack = vec![(root, 0usize)];
            state[root] = 1;
            while let Some((n, i)) = stack.pop() {
                let kids = self.kids(n);
                match kids.get(i) {
                    Some(&k) => {
                        stack.push((n, i + 1));
                        match state[k] {
                            0 => {
                                state[k] = 1;
                                stack.push((k, 0));
                            }
                            1 => return None,
                            _ => {}
                        }
                    }
                    None => {
                        state[n] = 2;
                        out.push(n);
                    }
                }
            }
        }
        Some(out)
    }

    /// A text that names the type of node `n`: the same for nodes of the same type.
    fn key(&self, n: usize) -> String {
        let mut seen: HashMap<usize, usize> = HashMap::new();
        let mut out = String::new();
        self.key_into(n, &mut seen, &mut out);
        out
    }

    fn key_into(&self, n: usize, seen: &mut HashMap<usize, usize>, out: &mut String) {
        if tenon_lang::rt::stack_low() {
            return tenon_lang::rt::on_new_stack(|| self.key_into(n, seen, out));
        }
        let c = self.class[n];
        if let Some(k) = seen.get(&c) {
            write!(out, "@{k}").unwrap();
            return;
        }
        let k = seen.len();
        seen.insert(c, k);
        write!(out, "#{k}{}(", self.label(n)).unwrap();
        for x in self.kids(n) {
            self.key_into(x, seen, out);
            out.push(',');
        }
        out.push(')');
    }
}

/// Whether a sum is `X?`.
fn is_opt(tags: &[(Sym, Option<usize>)]) -> bool {
    tags.len() == 2 && opt_tags().is_some_and(|o| tags.iter().zip(o).all(|((n, c), (m, carries))| *n == m && c.is_some() == carries))
}

/// Whether the head of an implementation, in its letters, matches `t`.
pub(super) fn head_matches(head: &Ty, t: &Ty) -> bool {
    let mut vars: HashMap<u32, Ty> = HashMap::new();
    matches_ty(head, t, &mut vars)
}

pub(super) fn matches_ty(p: &Ty, t: &Ty, vars: &mut HashMap<u32, Ty>) -> bool {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| matches_ty(p, t, vars));
    }
    match (p, t) {
        (Ty::Var(k), _) => match vars.get(k) {
            Some(x) => x == t,
            None => {
                vars.insert(*k, t.clone());
                true
            }
        },
        (Ty::Returned(x), y) | (y, Ty::Returned(x)) => matches_ty(y, x, vars),
        (Ty::Foreign(e, ps), Ty::Foreign(f, ts)) => e == f && ps.len() == ts.len() && ps.iter().zip(ts.iter()).all(|(p, t)| matches_ty(p, t, vars)),
        (Ty::Tuple(ps), Ty::Tuple(ts)) => ps.len() == ts.len() && ps.iter().zip(ts.iter()).all(|(p, t)| matches_ty(p, t, vars)),
        (Ty::Sum(a) | Ty::Rec(a), Ty::Sum(b) | Ty::Rec(b)) => {
            a.tags.len() == b.tags.len()
                && a.tags.iter().zip(b.tags.iter()).all(|((n, x), (m, y))| {
                    n == m
                        && match (x, y) {
                            (Some(x), Some(y)) => matches!(x, Ty::RecVar(_)) || matches!(y, Ty::RecVar(_)) || matches_ty(x, y, vars),
                            (None, None) => true,
                            _ => false,
                        }
                })
        }
        (Ty::Fn(a1, b1), Ty::Fn(a2, b2)) => matches_ty(a1, a2, vars) && matches_ty(b1, b2, vars),
        (a, b) => a == b,
    }
}
