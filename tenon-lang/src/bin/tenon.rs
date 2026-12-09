#![forbid(unsafe_code)]

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    tenon_lang::shell::main(vec![tenon_lang::std::library()], &args)
}
