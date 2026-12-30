import Aletheia

open Aletheia
open Aletheia.Proofs.VerifiedSmallCLI

def defaultFuel : Nat := 10000

private def runDefault (path : String) : IO UInt32 := do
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

private def runVerifiedSmall (path : String) : IO UInt32 := do
  let content ← IO.FS.readFile path
  match checkVerifiedSmallSource defaultFuel content with
  | .error (.parseError e) =>
    IO.eprintln s!"PARSE ERROR: {e}"
    return 3
  | .error .outsideSmallFragment =>
    IO.eprintln "FRAGMENT ERROR: declaration list is outside the verified small fragment (isSmallDecls = false)"
    return 4
  | .error (.kernelError e) =>
    IO.eprintln s!"KERNEL ERROR: {repr e}"
    return 1
  | .ok (_, env) =>
    IO.println s!"OK ({env.length} declarations verified; verified-small fragment)"
    return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    if path.startsWith "-" then
      IO.eprintln "Usage: aletheia-check [--verified-small] <file.alecore>"
      return 2
    runDefault path
  | ["--verified-small", path] | [path, "--verified-small"] =>
    runVerifiedSmall path
  | _ =>
    IO.eprintln "Usage: aletheia-check [--verified-small] <file.alecore>"
    return 2
