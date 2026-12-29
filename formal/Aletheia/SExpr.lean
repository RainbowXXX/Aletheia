import Aletheia.Syntax

namespace Aletheia

/-- Minimal S-expression AST for `.alecore` files. -/
inductive SExpr where
  | atom (s : String)
  | str (s : String)
  | list (xs : List SExpr)
  deriving Repr

namespace SExpr

private inductive Tok where
  | lparen
  | rparen
  | atom (s : String)
  | str (s : String)

private def readStrAux : List Char → List Char → Except String (String × List Char)
  | [], _ => .error "unterminated string literal"
  | '"' :: rest, buf => .ok (String.ofList buf.reverse, rest)
  | '\\' :: esc :: rest, buf =>
    let ch := match esc with
      | '"' => '"'
      | '\\' => '\\'
      | 'n' => '\n'
      | 'r' => '\r'
      | 't' => '\t'
      | other => other
    readStrAux rest (ch :: buf)
  | '\\' :: [], _ => .error "unterminated escape in string literal"
  | ch :: rest, buf => readStrAux rest (ch :: buf)

private def tokenizeAux : Nat → List Char → List Tok → Except String (List Tok)
  | 0, _, _ => .error "S-expression tokenizer fuel exhausted"
  | _, [], acc => .ok acc.reverse
  | fuel + 1, c :: cs, acc =>
    if c.isWhitespace then tokenizeAux fuel cs acc
    else if c == '(' then tokenizeAux fuel cs (.lparen :: acc)
    else if c == ')' then tokenizeAux fuel cs (.rparen :: acc)
    else if c == ';' then
      let rest := cs.dropWhile (· != '\n')
      tokenizeAux fuel rest acc
    else if c == '"' then
      match readStrAux cs [] with
      | .ok (s, rest) => tokenizeAux fuel rest (.str s :: acc)
      | .error e => .error e
    else
      let isAtomChar (ch : Char) := !ch.isWhitespace && ch != '(' && ch != ')' && ch != '"' && ch != ';'
      let atomChars := c :: cs.takeWhile isAtomChar
      let rest := cs.dropWhile isAtomChar
      tokenizeAux fuel rest (.atom (String.ofList atomChars) :: acc)

mutual

private def parseOne : Nat → List Tok → Except String (SExpr × List Tok)
  | 0, _ => .error "S-expression parser fuel exhausted"
  | _, [] => .error "unexpected end of input"
  | _, .rparen :: _ => .error "unexpected `)`"
  | _, .atom s :: rest => .ok (.atom s, rest)
  | _, .str s :: rest => .ok (.str s, rest)
  | fuel + 1, .lparen :: rest => parseList fuel rest []

private def parseList : Nat → List Tok → List SExpr → Except String (SExpr × List Tok)
  | 0, _, _ => .error "S-expression parser fuel exhausted"
  | _, [], _ => .error "unterminated `(`"
  | _, .rparen :: rest, acc => .ok (.list acc.reverse, rest)
  | fuel + 1, toks, acc => do
    let (e, rest) ← parseOne fuel toks
    parseList fuel rest (e :: acc)

end

def parse (input : String) : Except String SExpr := do
  let chars := input.toList
  let toks ← tokenizeAux (chars.length + 1) chars []
  let (expr, rest) ← parseOne (toks.length + 1) toks
  if rest.isEmpty then .ok expr
  else .error "trailing tokens after top-level S-expression"

-- ==================== Decoders for `.alecore` ====================

def asStr : SExpr → Except String String
  | .str s => .ok s
  | _ => .error "expected string literal"

def asBool : SExpr → Except String Bool
  | .atom "true" => .ok true
  | .atom "false" => .ok false
  | _ => .error "expected boolean `true` or `false`"

def asNat : SExpr → Except String Nat
  | .atom s =>
    match s.toNat? with
    | some n => .ok n
    | none => .error s!"expected natural number, got `{s}`"
  | _ => .error "expected natural number atom"

def asList : SExpr → Except String (List SExpr)
  | .list xs => .ok xs
  | _ => .error "expected S-expression list"

def decodeLevel : SExpr → Except String Level
  | .list [.atom "z"] => .ok .zero
  | .list [.atom "s", l] => return .succ (← decodeLevel l)
  | .list [.atom "m", a, b] => return .max (← decodeLevel a) (← decodeLevel b)
  | .list [.atom "p", u] => return .param (← asStr u)
  | _ => .error "invalid level S-expression"

def decodeUSort : SExpr → Except String USort
  | .list [.atom "sprop"] => .ok .sprop
  | .list [.atom "type", l] => return .type (← decodeLevel l)
  | _ => .error "invalid sort S-expression"

mutual

def decodeTerm : SExpr → Except String Term
  | .list [.atom "var", n] => return .var (← asNat n)
  | .list [.atom "const", n, ls] => do
    let name ← asStr n
    let levels ← (← asList ls).mapM decodeLevel
    return .const name levels
  | .list [.atom "sort", s] => return .sort (← decodeUSort s)
  | .list [.atom "pi", n, ds, cs, dom, cod] =>
    return .pi (← asStr n) (← decodeUSort ds) (← decodeUSort cs) (← decodeTerm dom) (← decodeTerm cod)
  | .list [.atom "lam", n, dom, body] =>
    return .lam (← asStr n) (← decodeTerm dom) (← decodeTerm body)
  | .list [.atom "app", f, a] =>
    return .app (← decodeTerm f) (← decodeTerm a)
  | .list [.atom "sigma", n, fs, ss, fst, snd] =>
    return .sigma (← asStr n) (← decodeUSort fs) (← decodeUSort ss) (← decodeTerm fst) (← decodeTerm snd)
  | .list [.atom "pair", fst, snd, sigTy] =>
    return .pair (← decodeTerm fst) (← decodeTerm snd) (← decodeTerm sigTy)
  | .list [.atom "fst", p] => return .fst (← decodeTerm p)
  | .list [.atom "snd", p] => return .snd (← decodeTerm p)
  | .list [.atom "units"] => .ok .unitS
  | .list [.atom "tts"] => .ok .ttS
  | .list [.atom "emptys"] => .ok .emptyS
  | .list [.atom "exfalso", t, p] => return .exfalso (← decodeTerm t) (← decodeTerm p)
  | .list [.atom "obseq", s, t, l, r] =>
    return .obsEq (← decodeUSort s) (← decodeTerm t) (← decodeTerm l) (← decodeTerm r)
  | .list [.atom "refl", s, t, v] =>
    return .refl (← decodeUSort s) (← decodeTerm t) (← decodeTerm v)
  | .list [.atom "substs", s, t, m, l, r, e, p] =>
    return .substS (← decodeUSort s) (← decodeTerm t) (← decodeTerm m)
      (← decodeTerm l) (← decodeTerm r) (← decodeTerm e) (← decodeTerm p)
  | .list [.atom "cast", lvl, f, t, e, v] =>
    return .cast (← decodeLevel lvl) (← decodeTerm f) (← decodeTerm t) (← decodeTerm e) (← decodeTerm v)
  | .list [.atom "castrefl", lvl, t, e, v] =>
    return .castRefl (← decodeLevel lvl) (← decodeTerm t) (← decodeTerm e) (← decodeTerm v)
  | .list [.atom "quot", lvl, t, r, e] =>
    return .quot (← decodeLevel lvl) (← decodeTerm t) (← decodeTerm r) (← decodeTerm e)
  | .list [.atom "quotmk", lvl, t, r, e, v] =>
    return .quotMk (← decodeLevel lvl) (← decodeTerm t) (← decodeTerm r) (← decodeTerm e) (← decodeTerm v)
  | .list [.atom "quotrec", lvl, t, r, e, ms, m, onMk, resp, sc] =>
    return .quotRec (← decodeLevel lvl) (← decodeTerm t) (← decodeTerm r) (← decodeTerm e)
      (← decodeUSort ms) (← decodeTerm m) (← decodeTerm onMk) (← decodeTerm resp) (← decodeTerm sc)
  | .list [.atom "indrec", ind, ls, ms, .list ps, m, .list bs, sc] => do
    let indName ← asStr ind
    let levels ← (← asList ls).mapM decodeLevel
    let motiveUSort ← decodeUSort ms
    let params ← decodeTermList ps
    let motive ← decodeTerm m
    let branches ← decodeTermList bs
    let scrut ← decodeTerm sc
    return .indRec indName levels motiveUSort params motive branches scrut
  | _ => .error "invalid term S-expression"

def decodeTermList : List SExpr → Except String (List Term)
  | [] => .ok []
  | x :: xs => return (← decodeTerm x) :: (← decodeTermList xs)

end

def decodeParam : SExpr → Except String ParamDecl
  | .list [.atom "param", n, ty, s] =>
    return { name := ← asStr n, ty := ← decodeTerm ty, sort := ← decodeUSort s }
  | _ => .error "invalid param S-expression"

def decodeField : SExpr → Except String (String × Term × USort)
  | .list [.atom "field", n, ty, s] =>
    return (← asStr n, ← decodeTerm ty, ← decodeUSort s)
  | _ => .error "invalid field S-expression"

def decodeCtor : SExpr → Except String (String × List (String × Term × USort))
  | .list [.atom "ctor", n, fs] => do
    let name ← asStr n
    let fields ← (← asList fs).mapM decodeField
    return (name, fields)
  | _ => .error "invalid ctor S-expression"

def decodeDecl : SExpr → Except String RawDecl
  | .list [.atom "axiom", n, ups, ty, nc] => do
    let name ← asStr n
    let univParams ← (← asList ups).mapM asStr
    return .axiomDecl name univParams (← decodeTerm ty) (← asBool nc)
  | .list [.atom "def", n, ups, ty, body, isThm, nc] => do
    let name ← asStr n
    let univParams ← (← asList ups).mapM asStr
    return .defn name univParams (← decodeTerm ty) (← decodeTerm body) (← asBool isThm) (← asBool nc)
  | .list [.atom "inductive", n, ups, ps, s, cs] => do
    let name ← asStr n
    let univParams ← (← asList ups).mapM asStr
    let params ← (← asList ps).mapM decodeParam
    let sort ← decodeUSort s
    let ctors ← (← asList cs).mapM decodeCtor
    return .inductiveDecl name univParams params sort ctors
  | _ => .error "invalid declaration S-expression"

def decodeFile (input : String) : Except String (List RawDecl) := do
  let root ← parse input
  match root with
  | .list (.atom "alecore" :: .atom "1" :: decls) =>
    decls.mapM decodeDecl
  | _ => .error "invalid `.alecore` header (expected `(alecore 1 ...)`)"

end SExpr

end Aletheia
