fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    pipe_lang::shell::main(vec![eggy1::builtin_passes::library()], &args)
}
