#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::process::ExitCode;

use aletheia_reset::DEFAULT_FUEL;
use aletheia_reset::check::check_decls;
use aletheia_reset::sexpr::parse_decls;

fn parse_cli(args: &[String]) -> Result<(String, usize), String> {
    let mut path: Option<String> = None;
    let mut fuel = DEFAULT_FUEL;
    let mut idx = 0usize;
    if let Some(first) = args.first()
        && first == "check"
    {
        idx = 1;
    }
    while let Some(arg) = args.get(idx) {
        if arg == "--fuel" {
            let Some(val_str) = args.get(idx.saturating_add(1)) else {
                return Err("missing value after --fuel".to_string());
            };
            fuel = val_str
                .parse::<usize>()
                .map_err(|_| format!("invalid --fuel value: '{val_str}'"))?;
            idx = idx.saturating_add(2);
        } else if path.is_none() {
            path = Some(arg.clone());
            idx = idx.saturating_add(1);
        } else {
            return Err(format!("unexpected argument: '{arg}'"));
        }
    }
    match path {
        Some(p) => Ok((p, fuel)),
        None => Err("Usage: aletheia-reset [check] <file.alecore> [--fuel N]".to_string()),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let (path, fuel) = match parse_cli(&args) {
        Ok(parsed) => parsed,
        Err(msg) => {
            eprintln!("{msg}");
            return ExitCode::from(2);
        }
    };
    let content = match fs::read_to_string(&path) {
        Ok(c) => c,
        Err(err) => {
            eprintln!("IO ERROR: {err}");
            return ExitCode::from(1);
        }
    };
    let decls = match parse_decls(&content) {
        Ok(ds) => ds,
        Err(err) => {
            eprintln!("PARSE ERROR: {err}");
            return ExitCode::from(1);
        }
    };
    match check_decls(fuel, &decls) {
        Ok(env) => {
            println!("OK ({} declarations verified)", env.len());
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("KERNEL ERROR: {err}");
            ExitCode::from(1)
        }
    }
}
