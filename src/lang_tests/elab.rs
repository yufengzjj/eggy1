use crate::passes::Passes;

#[test]
fn defaults_read_back() {
    let d = Passes::default();
    for name in ["pipeline", "prepass", "polish", "rewrite", "simba"] {
        let (_, def) = crate::cli::passes::PIPELINES.iter().find(|(n, _)| *n == name).unwrap();
        let body = d.def_body(def).unwrap_or_else(|| panic!("no {def}"));
        for s in [body.text(), body.pretty()] {
            assert_eq!(Passes::parse(&format!("{name}={s}")).unwrap(), d, "{s}");
        }
    }
}
