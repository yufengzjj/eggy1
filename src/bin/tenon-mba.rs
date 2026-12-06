fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    tenon_lang::shell::main(vec![tenon_lang::std::library(), eggy1::builtin_passes::library()], &args)
}
