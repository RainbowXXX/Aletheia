use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};
use std::process;

use aletheia::elab::ElabState;
use aletheia::export;

fn print_usage() {
    println!(
        "\
Aletheia (Ἀλήθεια) v0.1.0 — Observational Dependent Type Theory Proof Language

Usage:
  aletheia check <file.ale> [--export <out.alecore>]
                               Parse, elaborate, kernel-verify, and optionally export core terms
  aletheia export <file.ale> <out.alecore>
                               Verify a file and export its core environment to `.alecore`
  aletheia repl                Start an interactive theorem-proving REPL
  aletheia help                Show this help message"
    );
}

fn new_elab_with_default_paths() -> ElabState {
    let mut elab = ElabState::new();
    // Add executable-relative stdlib search path if available
    if let Ok(exe) = std::env::current_exe() {
        if let Some(dir) = exe.parent() {
            elab.add_search_path(dir.join("stdlib"));
            if let Some(parent) = dir.parent() {
                elab.add_search_path(parent.join("stdlib"));
                if let Some(grand) = parent.parent() {
                    elab.add_search_path(grand.join("stdlib"));
                }
            }
        }
    }
    elab
}

fn cmd_check(path: &Path, export_path: Option<&Path>) {
    let mut elab = new_elab_with_default_paths();
    if let Err(err) = elab.load_file(path) {
        eprintln!("✗ Verification failed in `{}`:\n  {err}", path.display());
        process::exit(1);
    }
    for line in &elab.outputs {
        println!("{line}");
    }
    println!(
        "✓ Verified `{}` ({} kernel declarations)",
        path.display(),
        elab.env.len()
    );
    if let Some(out_path) = export_path {
        if let Err(err) = export::export_env_to_file(&elab.env, out_path) {
            eprintln!("✗ Export failed: {err}");
            process::exit(1);
        }
        println!("✓ Exported core environment to `{}`", out_path.display());
    }
}

fn cmd_repl() {
    let mut elab = new_elab_with_default_paths();
    // Auto-load prelude if present
    let prelude_candidates = [
        PathBuf::from("stdlib/prelude.ale"),
        PathBuf::from("prelude.ale"),
    ];
    for p in &prelude_candidates {
        if p.exists() {
            if let Err(e) = elab.load_file(p) {
                eprintln!("Warning: failed to load `{}`: {e}", p.display());
            } else {
                println!(
                    "Loaded `{}` ({} declarations).",
                    p.display(),
                    elab.env.len()
                );
            }
            break;
        }
    }

    println!("Aletheia (Ἀλήθεια) REPL — type `:help` for commands, `:quit` to exit.");
    let stdin = io::stdin();
    let mut stdout = io::stdout();

    loop {
        print!("aletheia> ");
        let _ = stdout.flush();
        let mut line = String::new();
        match stdin.lock().read_line(&mut line) {
            Ok(0) => break,
            Ok(_) => {}
            Err(e) => {
                eprintln!("Read error: {e}");
                break;
            }
        }
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if trimmed == ":quit" || trimmed == ":q" {
            break;
        }
        if trimmed == ":help" || trimmed == ":h" {
            println!(
                "\
REPL commands:
  <declaration>     Define `def`, `theorem`, `inductive`, `quotient`, `class`, `instance`, ...
  :check <expr>     Check type of an expression (or `#check <expr>`)
  :eval <expr>      Normalize an expression via NbE (or `#eval <expr>`)
  :print <name>     Print signature of a declaration (or `#print <name>`)
  :core <name>      Print elaborated core term of a declaration (or `#core <name>`)
  :env              List all verified declarations in the kernel
  :quit             Exit REPL"
            );
            continue;
        }
        if trimmed == ":env" {
            println!("Kernel environment ({} entries):", elab.env.len());
            for name in elab.env.names() {
                println!("  {name}");
            }
            continue;
        }

        let src = if let Some(rest) = trimmed.strip_prefix(":check ") {
            format!("#check {rest}")
        } else if let Some(rest) = trimmed.strip_prefix(":eval ") {
            format!("#eval {rest}")
        } else if let Some(rest) = trimmed.strip_prefix(":print ") {
            format!("#print {rest}")
        } else if let Some(rest) = trimmed.strip_prefix(":core ") {
            format!("#core {rest}")
        } else {
            trimmed.to_string()
        };

        let prev_out_len = elab.outputs.len();
        match elab.load_source(&src, Some(Path::new("."))) {
            Ok(()) => {
                if elab.outputs.len() > prev_out_len {
                    for out in &elab.outputs[prev_out_len..] {
                        println!("{out}");
                    }
                } else {
                    println!("ok");
                }
            }
            Err(e) => eprintln!("error: {e}"),
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(|s| s.as_str()) {
        Some("check") => {
            let Some(file) = args.get(2) else {
                eprintln!("Missing file path. Usage: aletheia check <file.ale> [--export <out.alecore>]");
                process::exit(1);
            };
            let export_path = match args.get(3).map(|s| s.as_str()) {
                None => None,
                Some("--export") => match args.get(4) {
                    Some(out) => Some(Path::new(out.as_str())),
                    None => {
                        eprintln!("Missing output path after `--export`.");
                        process::exit(1);
                    }
                },
                Some(other) => {
                    eprintln!("Unknown option `{other}`. Usage: aletheia check <file.ale> [--export <out.alecore>]");
                    process::exit(1);
                }
            };
            cmd_check(Path::new(file), export_path);
        }
        Some("export") => match (args.get(2), args.get(3)) {
            (Some(file), Some(out)) => cmd_check(Path::new(file), Some(Path::new(out))),
            _ => {
                eprintln!("Usage: aletheia export <file.ale> <out.alecore>");
                process::exit(1);
            }
        },
        Some("repl") => cmd_repl(),
        Some("help") | Some("--help") | Some("-h") => print_usage(),
        Some(file) if file.ends_with(".ale") => cmd_check(Path::new(file), None),
        _ => print_usage(),
    }
}
