use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};
use std::process;

use aletheia::elab::ElabState;

fn print_usage() {
    println!(
        "\
Aletheia (Ἀλήθεια) v0.1.0 — Observational Dependent Type Theory Proof Language

Usage:
  aletheia check <file.ale>    Parse, elaborate, and kernel-verify a file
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

fn cmd_check(path: &Path) {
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
        elab.env.decls.len()
    );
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
                    elab.env.decls.len()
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
            println!("Kernel environment ({} entries):", elab.env.order.len());
            for name in &elab.env.order {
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
            if let Some(file) = args.get(2) {
                cmd_check(Path::new(file));
            } else {
                eprintln!("Missing file path. Usage: aletheia check <file.ale>");
                process::exit(1);
            }
        }
        Some("repl") => cmd_repl(),
        Some("help") | Some("--help") | Some("-h") => print_usage(),
        Some(file) if file.ends_with(".ale") => cmd_check(Path::new(file)),
        _ => print_usage(),
    }
}
