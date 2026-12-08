use crate::parse::source::Program;

const PROGRAMS: [&str; 6] = [
    include_str!("../../tests/bench/fib.tn"),
    include_str!("../../tests/bench/junc.tn"),
    include_str!("../../tests/bench/list.tn"),
    include_str!("../../tests/bench/tree.tn"),
    include_str!("../../tests/bench/tuples.tn"),
    include_str!("../../tests/ir/methods.tn"),
];

#[test]
fn lowering_one_function_at_a_time_gives_the_program_lowered_whole() {
    super::install();
    for source in PROGRAMS {
        let mut p = Program::new();
        p.read(source).unwrap();
        let c = p.finish().unwrap().0;
        let whole = crate::ir::lower(&c).unwrap();
        let lazy = c.lowered_lazily().unwrap();
        crate::ir::lint(&lazy).unwrap();
        assert_eq!(crate::ir::dump(&lazy), crate::ir::dump(&whole), "{source}");
    }
}

#[test]
fn instances_made_one_at_a_time_are_those_made_whole() {
    super::install();
    for source in PROGRAMS {
        let mut p = Program::new();
        p.read(source).unwrap();
        let c = p.finish().unwrap().0;
        let whole = crate::ir::mono(&crate::ir::lower(&c).unwrap()).unwrap();
        let lazy = c.mono_lazily().unwrap();
        crate::ir::lint(&lazy).unwrap();
        assert_eq!(crate::ir::dump(&lazy), crate::ir::dump(&whole), "{source}");
    }
}
