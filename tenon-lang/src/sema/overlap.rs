//! The check that the `@junction` definitions, and the `@convert` ones, of a program leave no
//! types where two of them match and neither is more specific (`tenon-lang/docs/functions.md` 10).

use super::defs::{Def, Role, same_up_to_vars};
use super::flow::meet;
use crate::types::Ty;
use std::sync::Arc;

/// An error where two definitions of one role match types in common and no third one is
/// exactly what they meet at, unless one of them is more specific than the other; also where
/// two match the same types. A later definition of a name replaces the earlier one.
pub(crate) fn check<'d>(defs: &'d [Arc<Def>]) -> Result<(), String> {
    for role in [Role::Junction, Role::Convert] {
        let of = |d: &'d Arc<Def>| Some((&**d, d.role.as_ref().filter(|r| r.role == role)?));
        let all: Vec<_> = defs.iter().filter_map(of).collect();
        let replaced = |i: usize, d: &Def| all[i + 1..].iter().any(|(e, _)| e.module == d.module && e.name == d.name);
        let ds: Vec<(&Def, Ty)> = (0..all.len())
            .filter(|i| !replaced(*i, all[*i].0))
            .map(|i| (all[i].0, pair(all[i].1.pattern())))
            .collect();
        for (i, (a, pa)) in ds.iter().enumerate() {
            for (b, pb) in &ds[i + 1..] {
                let Some(m) = meet(pa, pb) else { continue };
                let both = || format!("{} {} and {}", role.attr(), a.shown(), b.shown());
                if variant(pa, pb) {
                    return Err(format!("{} both {}; keep one", both(), matched(role, pa)));
                }
                if variant(&m, pa) || variant(&m, pb) || ds.iter().any(|(_, pc)| variant(&m, pc)) {
                    continue;
                }
                let (m, one) = (matched(role, &m), role.attr());
                let e = format!("{} both {m}, and neither is more specific", both());
                return Err(format!("{e}: define a {one} for that"));
            }
        }
    }
    Ok(())
}

fn pair((x, y): (Ty, Ty)) -> Ty {
    Ty::Tuple(crate::types::Tys::from([x, y]))
}

/// Whether `a` and `b` are the same type up to the names of their variables.
fn variant(a: &Ty, b: &Ty) -> bool {
    same_up_to_vars(a, b, &mut Vec::new())
}

/// What a definition of `role` matching the pair `p` matches: `take a step S on G`,
/// `convert G to T`.
fn matched(role: Role, p: &Ty) -> String {
    let Some([x, y]) = p.positions().and_then(|ts| <&[Ty; 2]>::try_from(ts).ok()) else {
        unreachable!("a pair")
    };
    let names = &mut Vec::new();
    let x = x.shown(names);
    match role {
        Role::Junction => format!("take a step {} on {x}", y.shown(names)),
        Role::Convert => format!("convert {x} to {}", y.shown(names)),
    }
}
