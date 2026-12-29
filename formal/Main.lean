import Aletheia

open Aletheia

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let content ← try
      IO.FS.readFile path
    catch e =>
      IO.eprintln s!"✗ Failed to read `{path}`: {e}"
      return 1
    match SExpr.decodeFile content with
    | .error err =>
      IO.eprintln s!"✗ Parse error in `{path}`: {err}"
      return 1
    | .ok decls =>
      match Check.checkDecls decls with
      | .error err =>
        IO.eprintln s!"✗ Verification FAILED in `{path}`:\n  {err}"
        return 1
      | .ok (_, count) =>
        IO.println s!"✓ Lean 4 external checker verified `{path}` ({count} top-level declarations)"
        return 0
  | _ =>
    IO.eprintln "Usage: aletheia-check <file.alecore>"
    return 1
