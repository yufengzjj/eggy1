use clap::{CommandFactory, FromArgMatches};
use eggy1::{Cli, cli};

fn main() {
    let matches = Cli::command().get_matches();
    let cli = Cli::from_arg_matches(&matches).unwrap_or_else(|e| e.exit());
    let runs = !(cli.show_builtins || cli.show_passes || cli.expr.trim().is_empty());
    if runs && let Some(settings) = eggy1::compiled::settings(&cli, &cli.expr) {
        finish(&cli, || eggy1::compiled::run(&settings).map(|(t, _)| Some(t)));
        return;
    }
    let given = matches.value_source("passes") == Some(clap::parser::ValueSource::CommandLine);
    let statement = runs.then(|| cli::statement(&cli.expr));
    let (passes, warnings, text) = cli::parse(&cli, statement.as_deref()).unwrap_or_else(|e| {
        eprintln!("error: invalid value '{}' for '--passes <PASSES>': {e}\n\nFor more information, try '--help'.", cli.passes);
        std::process::exit(2)
    });
    if given {
        for w in warnings {
            eprintln!("--passes: warning: {w}");
        }
    }
    if cli.show_builtins {
        print!("{}", cli::listing(&passes));
        return;
    }
    if cli.show_passes {
        print!("# The program:\n{}", cli::comment_lines(&format!("{text}{}", cli::statement("EXPR"))));
        println!("{passes:#}");
        return;
    }
    if cli.expr.is_empty() {
        println!("please enter a expression");
        return;
    }
    if !runs {
        println!("please enter a valid expression");
        return;
    }
    finish(&cli, || match passes.execute(&tenon_lang::Options::default()) {
        Ok(tenon_lang::Ran { value: Some(tenon_lang::Value::Str(v)), .. }) => Ok(Some(v.to_string())),
        Ok(_) => Ok(None),
        Err(e) => Err(e.to_string()),
    });
    // The process ends here: freeing the program, its IR and code would only cost time.
    std::mem::forget(passes);
}

/// Runs the program `run` runs for `cli`, and writes its text or its error.
fn finish(cli: &Cli, run: impl FnOnce() -> Result<Option<String>, String>) {
    if cli.stats {
        eggy1::stats::enable();
    }
    let result = run();
    if result.is_ok() && eggy1::builtin_passes::skips() > 0 {
        eprintln!("time limit reached: the result is the smallest form found by then");
    }
    if cli.stats {
        eprint!("{}", eggy1::stats::report(&eggy1::stats::take()));
    }
    match result {
        Ok(Some(v)) => println!("\n{v}"),
        Ok(None) => {
            eprintln!("error: the program gave no text");
            std::process::exit(1)
        }
        Err(v) => {
            eprintln!("error: {v}");
            std::process::exit(1)
        }
    }
}
