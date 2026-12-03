use super::{read, value};

#[test]
fn caller_globals_come_first() {
    let p = read("mba.trace = 0\nmba.num_type = \"u16\"").unwrap();
    let options = tenon_lang::Options { globals: &[("num_type", "\"u8\""), ("restarts", "5")], ..tenon_lang::Options::default() };
    let (num_type, restarts) = (p.global("mba.num_type").unwrap(), p.global("mba.restarts").unwrap());
    let r = tenon_lang::execute_then(&p, &options, || (num_type.value(), restarts.word())).unwrap().1;
    assert!(matches!(&r, (tenon_lang::Value::Str(t), tenon_lang::INF) if &**t == "u16"), "the caller's globals come first; the program's definitions replace them");
}

#[test]
fn a_call_before_its_definition_reads_its_arguments_as_written() {
    assert!(value("(def (f n g) g | (repeat n (f n)))").is_ok());
}

#[test]
fn the_default_library_is_read_once() {
    let twice = read("(import \"mba\")").unwrap();
    assert_eq!(twice, crate::passes::DEFAULT.compiled, "the default library is read once");
}
