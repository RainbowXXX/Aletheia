import Aletheia

open Aletheia

def defaultFuel : Nat := 10000

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let content ← IO.FS.readFile path
    match SExpr.parseDecls content with
    | .error e =>
      IO.eprintln s!"PARSE ERROR: {e}"
      return 1
    | .ok decls =>
      match Check.checkDecls defaultFuel decls with
      | .error e =>
        IO.eprintln s!"KERNEL ERROR: {repr e}"
        return 1
      | .ok env =>
        IO.println s!"OK ({env.length} declarations verified)"
        return 0
  | _ =>
    IO.eprintln "Usage: aletheia-check <file.alecore>"
    return 2
