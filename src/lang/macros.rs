//! The macros of the pipeline language, expanded when elaborated: `(on NAME ...)` and
//! `(off NAME ...)`.

use super::ast::{Expanded, Pipe, Slot};
use super::host::{self, INNER, switch_index};
use super::elab::{Elab, Items};

impl Expanded {
    /// `(off NAME ...)` (`on` false) or `(on NAME ...)`: `NAME = 0 | ...` or `NAME = 1 | ...`
    /// for the `INNER` passes and `FLAGS` switches named, in the enclosing sequence. A name
    /// that is no switch (a parameter until a call puts its argument in place) expands to
    /// nothing.
    pub fn switches(on: bool, names: &[&str]) -> Pipe {
        let steps = names.iter().filter_map(|n| switch_index(n)).map(|i| Pipe::Bind(Slot::Global(i), std::sync::Arc::new(Pipe::Num(on as u64)))).collect();
        let args = names.iter().map(|n| Pipe::Name(n.to_string())).collect();
        Pipe::Expanded(Box::new(Expanded { head: if on { "on" } else { "off" }, args, steps }))
    }

    /// For `on` and `off`: whether it is `on`, and the names.
    pub fn switch_names(&self) -> Option<(bool, Vec<&str>)> {
        let on = match self.head {
            "on" => true,
            "off" => false,
            _ => return None,
        };
        let names = self.args.iter().map(|a| if let Pipe::Name(n) = a { n.as_str() } else { unreachable!("a switch name") });
        Some((on, names.collect()))
    }
}

impl<'a> Elab<'a> {
    /// The macro `(off NAME ...)` or `(on NAME ...)` after its name: one pass for all the
    /// names, since a sequence of them would end their effect.
    pub(crate) fn switches(&mut self, f: &str, c: &mut Items) -> Result<Pipe, String> {
        let mut ns = Vec::new();
        while !c.at_close() {
            let n = self.name_item(c, &format!("a pass name after {f}"))?;
            host::switch(&n).ok_or_else(|| super::warn::unknown(format!("unknown {f} name {n}"), &n, INNER.iter().chain(&host::FLAGS).copied()))?;
            ns.push(n);
        }
        if ns.is_empty() {
            return Err(format!("{f} needs a pass name"));
        }
        Ok(Expanded::switches(f == "on", &ns.iter().map(String::as_str).collect::<Vec<_>>()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::ast::show;
    use crate::lang::elab::parse;
    
    #[test]
    fn macros_print_as_written_and_run_their_expansion() {
        let off = parse("(off relate lowbits)").unwrap();
        let Pipe::Expanded(m) = &off else { panic!("{off:?}") };
        assert_eq!((show(&off).as_str(), show(&Pipe::Seq(m.steps.clone())).as_str()), ("(off relate lowbits)", "relate = 0 | lowbits = 0"));
        let on = parse("(on cut)").unwrap();
        let Pipe::Expanded(m) = &on else { panic!("{on:?}") };
        assert_eq!(show(&Pipe::Seq(m.steps.clone())), "(cut = 1)");
        assert_eq!(on, parse(&show(&on)).unwrap(), "compared as written");
    }
}
