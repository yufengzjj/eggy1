use rustc_hash::{FxHashMap, FxHashSet};
use std::fmt::Write;
use tenon_lang::{Carrier, Sym};
use tenon_lang::ir::*;
use super::{R, Gen};

/// The Rust types of a program: the shape of each type without a recursive sum, one node per
/// shape however often or however the type is written, each written once.
#[derive(Default)]
pub(super) struct Types {
    nodes: Vec<Node>,
    ids: FxHashMap<Key, usize>,
    /// The node of each type whose parts are shared, by the place of those parts and the type
    /// it is kept with; none for a type holding a recursive sum.
    of: FxHashMap<Place, (Ty, Option<usize>)>,
    /// The Rust type of each node and the depth of the type arguments it writes.
    text: Vec<Option<Text>>,
    valueless_memo: Vec<Option<bool>>,
    /// The name of each type written by a `type` item, by the text it names.
    aliases: FxHashMap<String, String>,
}

/// The place of the shared parts of a type, and its kind.
type Place = (usize, u8, Option<Elem>);

/// The text of a node and the depth of the type arguments it writes.
type Text = (String, u8);

#[derive(Clone, PartialEq, Eq, Hash)]
enum Key {
    Nothing,
    Foreign(Elem, Vec<usize>),
    Tuple(Vec<usize>),
    Fn(Vec<usize>, usize),
    Sum(Vec<(Sym, Option<usize>)>),
}

impl Types {
    /// The node of `t`; none where `t` holds a recursive sum.
    fn node(&mut self, t: &Ty) -> R<Option<usize>> {
        let place = match t {
            Ty::Foreign(e, ts) if !ts.is_empty() => Some((ts.place(), 0, Some(*e))),
            Ty::Tuple(ts) => Some((ts.place(), 1, None)),
            Ty::Sum(s) => Some((std::sync::Arc::as_ptr(s) as usize, 2, None)),
            Ty::Rec(s) => Some((std::sync::Arc::as_ptr(s) as usize, 3, None)),
            _ => None,
        };
        if let Some(n) = place.and_then(|p| self.of.get(&p)) {
            return Ok(n.1);
        }
        if tenon_lang::rt::stack_low() {
            return tenon_lang::rt::on_new_stack(|| self.node(t));
        }
        let all = |ts: &mut dyn Iterator<Item = &Ty>, me: &mut Types| -> R<Option<Vec<usize>>> {
            let mut ks = Vec::new();
            for x in ts {
                match me.node(x)? {
                    Some(k) => ks.push(k),
                    None => return Ok(None),
                }
            }
            Ok(Some(ks))
        };
        let n = match t {
            Ty::Returned(x) => self.node(x)?,
            Ty::Nothing => Some(self.add(Key::Nothing, Node::Nothing)),
            Ty::Foreign(e, args) => all(&mut args.iter(), self)?.map(|ks| self.add(Key::Foreign(*e, ks.clone()), Node::Foreign(t.clone(), ks))),
            Ty::Tuple(ts) => all(&mut ts.iter(), self)?.map(|ks| self.add(Key::Tuple(ks.clone()), Node::Tuple(ks))),
            Ty::Fn(..) => {
                let (ps, r) = params_of(t);
                match (all(&mut ps.into_iter(), self)?, self.node(r)?) {
                    (Some(ks), Some(r)) => Some(self.add(Key::Fn(ks.clone(), r), Node::Fn(ks, r))),
                    _ => None,
                }
            }
            // A recursive sum whose tags do not refer to it is the sum of its tags.
            Ty::Sum(s) | Ty::Rec(s) => {
                let mut tags = Vec::new();
                let mut whole = true;
                for (n, c) in s.tags.iter() {
                    let c = match c {
                        Some(c) => match self.node(c)? {
                            Some(k) => Some(k),
                            None => {
                                whole = false;
                                break;
                            }
                        },
                        None => None,
                    };
                    tags.push((*n, c));
                }
                whole.then(|| self.add(Key::Sum(tags.clone()), Node::Sum(tags)))
            }
            Ty::RecVar(_) => None,
            Ty::Var(_) => return Err("a type variable after mono".into()),
        };
        if let Some(p) = place {
            self.of.insert(p, (t.clone(), n));
        }
        Ok(n)
    }

    fn add(&mut self, k: Key, n: Node) -> usize {
        if let Some(i) = self.ids.get(&k) {
            return *i;
        }
        let i = self.nodes.len();
        self.nodes.push(n);
        self.text.push(None);
        self.valueless_memo.push(None);
        self.ids.insert(k, i);
        i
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

    /// Whether a value of node `n` can hold one that has no `Value` (`rt::Conv`): a function value
    /// or a foreign value held in an `Rc`.
    fn valueless(&mut self, n: usize) -> bool {
        if let Some(b) = self.valueless_memo[n] {
            return b;
        }
        if tenon_lang::rt::stack_low() {
            return tenon_lang::rt::on_new_stack(|| self.valueless(n));
        }
        let b = matches!(&self.nodes[n], Node::Fn(..)) || matches!(&self.nodes[n], Node::Foreign(t, _) if in_rc(t)) || self.kids(n).into_iter().any(|k| self.valueless(k));
        self.valueless_memo[n] = Some(b);
        b
    }
}

/// A type argument written in place: as it is where it writes type arguments one deep at most,
/// else by the name of a `type` item, so no text of a type nests deeper than two and each
/// is written once however deep the type is.
fn arg(g: &mut Gen, (s, depth): Text) -> Text {
    if depth < 2 {
        return (s, depth);
    }
    if let Some(n) = g.types.aliases.get(&s) {
        return (n.clone(), 0);
    }
    let n = format!("T{}", g.types.aliases.len());
    g.enums.push(format!("pub type {n} = {s};\n\n"));
    g.types.aliases.insert(s, n.clone());
    (n, 0)
}

/// `name<args>`-like text of type arguments: the deepest argument one deeper.
fn deeper(args: &[Text]) -> u8 {
    1 + args.iter().map(|a| a.1).max().unwrap_or(0)
}

impl<'p> Gen<'p> {
    // Types.

    /// The Rust type of `t`: a sum is the `enum` of its shape, the same for every way the type
    /// is written (a recursive sum unfolded or not).
    pub(super) fn rty(&mut self, t: &Ty) -> R<String> {
        if let Some(r) = self.rtys.get(t) {
            return Ok(r.clone());
        }
        let r = match self.types.node(t)? {
            Some(n) => self.node_text(n)?.0,
            None => {
                let mut g = Shapes::default();
                let root = g.build(&mut self.types, t, &mut Vec::new())?;
                g.minimize();
                self.render(&g, root)?.0
            }
        };
        self.rtys.insert(t.clone(), r.clone());
        Ok(r)
    }

    /// Whether a value of `t` can hold one that has no `Value`: a function value or a foreign
    /// value held in an `Rc`.
    pub(super) fn valueless(&mut self, t: &Ty) -> R<bool> {
        if let Some(n) = self.types.node(t)? {
            return Ok(self.types.valueless(n));
        }
        let mut g = Shapes::default();
        let root = g.build(&mut self.types, t, &mut Vec::new())?;
        Ok(g.valueless_at(&mut self.types, root))
    }

    /// The parameter and result types of a function type: one parameter as it is, several as a tuple.
    pub(super) fn fn_parts(&mut self, t: &Ty) -> R<(String, String)> {
        if let Some(r) = self.fn_rtys.get(t) {
            return Ok(r.clone());
        }
        let r = match self.types.node(t)? {
            Some(n) => match self.types.nodes[n].clone() {
                Node::Fn(ps, r) => {
                    let mut args = Vec::new();
                    for p in &ps {
                        args.push(self.node_text(*p)?);
                    }
                    (params(args), self.node_text(r)?.0)
                }
                _ => return Err(format!("{} is no function type", ty_text(t))),
            },
            None => {
                let mut g = Shapes::default();
                let root = g.build(&mut self.types, t, &mut Vec::new())?;
                g.minimize();
                match g.nodes[root].clone() {
                    Node::Fn(ps, r) => {
                        let mut args = Vec::new();
                        for p in &ps {
                            args.push(self.render(&g, *p)?);
                        }
                        (params(args), self.render(&g, r)?.0)
                    }
                    _ => return Err(format!("{} is no function type", ty_text(t))),
                }
            }
        };
        self.fn_rtys.insert(t.clone(), r.clone());
        Ok(r)
    }

    /// The Rust type of the node `n` of `types` and the depth of the type arguments it writes.
    fn node_text(&mut self, n: usize) -> R<Text> {
        if let Some(r) = &self.types.text[n] {
            return Ok(r.clone());
        }
        if tenon_lang::rt::stack_low() {
            return tenon_lang::rt::on_new_stack(|| self.node_text(n));
        }
        let mut kids = Vec::new();
        let node = self.types.nodes[n].clone();
        let r = match &node {
            Node::Sum(tags) if !is_opt(tags) => {
                let key = format!("g{n}");
                let valueless = self.types.valueless(n);
                self.sum_enum(key, tags, valueless, &mut |g, c| g.node_text(c))?
            }
            _ => {
                for k in self.types.kids(n) {
                    let t = self.node_text(k)?;
                    kids.push(arg(self, t));
                }
                shaped(&node, kids)?
            }
        };
        self.types.text[n] = Some(r.clone());
        Ok(r)
    }

    /// The Rust type of node `n` of the graph `g` of a type holding a recursive sum.
    fn render(&mut self, g: &Shapes, n: usize) -> R<Text> {
        if tenon_lang::rt::stack_low() {
            return tenon_lang::rt::on_new_stack(|| self.render(g, n));
        }
        match &g.nodes[n] {
            Node::Global(k) => {
                let t = self.node_text(*k)?;
                Ok(t)
            }
            Node::Sum(tags) if !is_opt(tags) => {
                let key = g.key(n);
                let valueless = g.valueless_at(&mut self.types, n);
                self.sum_enum(key, tags, valueless, &mut |me, c| me.render(g, c))
            }
            node => {
                let mut kids = Vec::new();
                for k in g.kids(n) {
                    let t = self.render(g, k)?;
                    kids.push(arg(self, t));
                }
                shaped(node, kids)
            }
        }
    }

    /// The `enum` of a sum of the tags `tags` by the text `key` that names its shape.
    fn sum_enum(&mut self, key: String, tags: &[(Sym, Option<usize>)], valueless: bool, text: &mut dyn FnMut(&mut Gen<'p>, usize) -> R<Text>) -> R<Text> {
        if let Some(i) = self.enum_keys.get(&key) {
            return Ok((format!("S{i}"), 0));
        }
        let (slot, i) = (self.enums.len(), self.enum_keys.len());
        let name = format!("S{i}");
        self.enums.push(String::new());
        self.enum_keys.insert(key, i);
        let mut def = format!("#[derive(Clone)]\npub enum {name} {{\n");
        let mut same = String::new();
        for (k, (_, c)) in tags.iter().enumerate() {
            match c {
                None => {
                    writeln!(def, "    V{k},").unwrap();
                    writeln!(same, "            ({name}::V{k}, {name}::V{k}) => true,").unwrap();
                }
                Some(c) => {
                    let t = text(self, *c)?;
                    let ct = arg(self, t).0;
                    writeln!(def, "    V{k}(rt::Carried<{ct}>),").unwrap();
                    writeln!(same, "            ({name}::V{k}(a), {name}::V{k}(b)) => rt::Same::same(a, b),").unwrap();
                }
            }
        }
        def += "}\n\n";
        write!(def, "impl rt::Same for {name} {{\n    fn same(&self, o: &{name}) -> bool {{\n        match (self, o) {{\n{same}            _ => false,\n        }}\n    }}\n}}\n\n").unwrap();
        if !valueless {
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
        self.enums[slot] = def;
        Ok((name, 0))
    }
}

/// Several parameters as a tuple.
fn params(args: Vec<Text>) -> String {
    match args.len() {
        1 => args.into_iter().next().unwrap().0,
        _ => {
            let mut s = String::from("(");
            for (a, _) in args {
                s += &a;
                s += ", ";
            }
            s + ")"
        }
    }
}

/// The Rust type of a node other than an `enum`, its kids' types `kids`.
fn shaped(node: &Node, kids: Vec<Text>) -> R<Text> {
    let depth = deeper(&kids);
    Ok(match node {
        Node::Nothing => ("()".into(), 0),
        Node::Foreign(t, _) => {
            let depth = if kids.is_empty() { 0 } else { depth };
            let args: Vec<String> = kids.into_iter().map(|k| k.0).collect();
            let path = foreign_path(t, &args).ok_or_else(|| format!("the foreign type {} without a Rust path", ty_text(t)))?;
            match in_rc(t) {
                true => (format!("Rc<{path}>"), depth),
                false => (path, depth),
            }
        }
        Node::Tuple(_) => {
            if kids.len() > 12 {
                return Err(format!("a tuple of {} positions", kids.len()));
            }
            let mut s = String::from("(");
            for (x, _) in kids {
                s += &x;
                s += ", ";
            }
            (s + ")", depth)
        }
        Node::Fn(ps, _) => {
            let mut kids = kids;
            let r = kids.pop().expect("a result").0;
            debug_assert_eq!(kids.len(), ps.len());
            (format!("rt::FnVal<{}, {r}>", params(kids)), depth)
        }
        Node::Sum(_) => (format!("Option<{}>", kids.into_iter().next().expect("a carried value").0), depth),
        Node::Pending | Node::Global(_) => return Err("a type node without its shape".into()),
    })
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
        Ty::Rec(s) => Ty::Rec(std::sync::Arc::new(Sum::new(s.tags.iter().map(|(n, c)| (*n, c.as_ref().map(|c| put_rec(c, depth + 1, whole)))).collect(), s.hint.clone()))),
        Ty::Sum(s) => Ty::Sum(std::sync::Arc::new(Sum::new(s.tags.iter().map(|(n, c)| (*n, c.as_ref().map(|c| put_rec(c, depth, whole)))).collect(), s.hint.clone()))),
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
    /// A node of `Types`, in the graph of a type holding a recursive sum.
    Global(usize),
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

    fn build(&mut self, types: &mut Types, t: &Ty, recs: &mut Vec<usize>) -> R<usize> {
        if tenon_lang::rt::stack_low() {
            return tenon_lang::rt::on_new_stack(|| self.build(types, t, recs));
        }
        if let Some(k) = types.node(t)? {
            return Ok(self.add(Node::Global(k)));
        }
        Ok(match t {
            Ty::Returned(x) => self.build(types, x, recs)?,
            Ty::Nothing => self.add(Node::Nothing),
            Ty::Foreign(_, args) => {
                let mut ks = Vec::new();
                for x in args.iter() {
                    ks.push(self.build(types, x, recs)?);
                }
                self.add(Node::Foreign(t.clone(), ks))
            }
            Ty::Tuple(ts) => {
                let mut ks = Vec::new();
                for x in ts.iter() {
                    ks.push(self.build(types, x, recs)?);
                }
                self.add(Node::Tuple(ks))
            }
            Ty::Fn(..) => {
                let (ps, r) = params_of(t);
                let mut ks = Vec::new();
                for x in ps {
                    ks.push(self.build(types, x, recs)?);
                }
                let r = self.build(types, r, recs)?;
                self.add(Node::Fn(ks, r))
            }
            Ty::Sum(s) => {
                let mut tags = Vec::new();
                for (n, c) in s.tags.iter() {
                    tags.push((*n, match c {
                        Some(c) => Some(self.build(types, c, recs)?),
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
                        Some(c) => Some(self.build(types, c, recs)?),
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
            Node::Global(k) => format!("g{k}"),
            Node::Foreign(t, _) => format!("foreign {}", t.foreign_name().unwrap_or_default()),
            Node::Tuple(ts) => format!("tuple{}", ts.len()),
            Node::Fn(ps, _) => format!("fn{}", ps.len()),
            Node::Sum(tags) => format!("sum<{}>", tags.iter().map(|(n, c)| format!("{n}{}", if c.is_some() { ":" } else { "" })).collect::<Vec<_>>().join("|")),
            Node::Pending => "pending".into(),
        }
    }

    /// Whether a value of node `n` can hold one that has no `Value` (`rt::Conv`): a function value
    /// or a foreign value held in an `Rc`.
    fn valueless_at(&self, types: &mut Types, n: usize) -> bool {
        let mut seen = vec![false; self.nodes.len()];
        let mut todo = vec![n];
        while let Some(n) = todo.pop() {
            if std::mem::replace(&mut seen[n], true) {
                continue;
            }
            match self.nodes[n] {
                Node::Fn(..) => return true,
                Node::Foreign(ref t, _) if in_rc(t) => return true,
                Node::Global(k) if types.valueless(k) => return true,
                _ => todo.extend(self.kids(n)),
            }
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
            let mut ids: FxHashMap<(String, Vec<usize>), usize> = FxHashMap::default();
            let mut class = vec![0; self.nodes.len()];
            for n in order {
                let sig = (self.label(n), self.kids(n).iter().map(|k| class[*k]).collect());
                let k = ids.len();
                class[n] = *ids.entry(sig).or_insert(k);
            }
            self.class = class;
            return;
        }
        let mut ids: FxHashMap<String, usize> = FxHashMap::default();
        self.class = (0..self.nodes.len()).map(|n| {
            let l = self.label(n);
            let k = ids.len();
            *ids.entry(l).or_insert(k)
        }).collect();
        loop {
            let mut ids: FxHashMap<(usize, Vec<usize>), usize> = FxHashMap::default();
            let next: Vec<usize> = (0..self.nodes.len()).map(|n| {
                let sig = (self.class[n], self.kids(n).iter().map(|k| self.class[*k]).collect());
                let k = ids.len();
                *ids.entry(sig).or_insert(k)
            }).collect();
            let done = ids.len() == self.class.iter().collect::<FxHashSet<_>>().len();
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
        let mut seen: FxHashMap<usize, usize> = FxHashMap::default();
        let mut out = String::new();
        self.key_into(n, &mut seen, &mut out);
        out
    }

    fn key_into(&self, n: usize, seen: &mut FxHashMap<usize, usize>, out: &mut String) {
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
    let mut vars: FxHashMap<u32, Ty> = FxHashMap::default();
    matches_ty(head, t, &mut vars)
}

pub(super) fn matches_ty(p: &Ty, t: &Ty, vars: &mut FxHashMap<u32, Ty>) -> bool {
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
