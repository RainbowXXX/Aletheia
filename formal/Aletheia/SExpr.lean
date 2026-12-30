import Aletheia.Syntax

namespace Aletheia.SExpr

/-- S-expression AST for `.alecore` v2 interchange format (zero `partial`). -/
inductive SExp where
  | atom (s : String)
  | str (s : String)
  | list (items : List SExp)
  deriving Repr, Inhabited

/-- Total character-list tokenizer (0 `partial`). -/
def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

def skipLineComment : List Char → List Char
  | [] => []
  | '\n' :: cs => cs
  | _ :: cs => skipLineComment cs

def readQuotedAux (acc : List Char) : List Char → Except String (String × List Char)
  | [] => .error "unterminated string literal"
  | '"' :: cs => .ok (String.ofList acc.reverse, cs)
  | '\\' :: '"' :: cs => readQuotedAux ('"' :: acc) cs
  | '\\' :: '\\' :: cs => readQuotedAux ('\\' :: acc) cs
  | '\\' :: 'n' :: cs => readQuotedAux ('\n' :: acc) cs
  | '\\' :: 't' :: cs => readQuotedAux ('\t' :: acc) cs
  | '\\' :: c :: cs => readQuotedAux (c :: acc) cs
  | c :: cs => readQuotedAux (c :: acc) cs

def readAtomAux (acc : List Char) : List Char → String × List Char
  | [] => (String.ofList acc.reverse, [])
  | c :: cs =>
    if isWs c || c == '(' || c == ')' || c == ';' || c == '"' then
      (String.ofList acc.reverse, c :: cs)
    else
      readAtomAux (c :: acc) cs

inductive Tok where
  | lparen
  | rparen
  | atom (s : String)
  | str (s : String)
  deriving Repr

def tokenizeAux : Nat → List Char → List Tok → Except String (List Tok)
  | 0, [], acc => .ok acc.reverse
  | 0, _ :: _, _ => .error "tokenizer fuel exhausted"
  | _ + 1, [], acc => .ok acc.reverse
  | n + 1, c :: cs, acc =>
    if isWs c then tokenizeAux n cs acc
    else if c == ';' then tokenizeAux n (skipLineComment cs) acc
    else if c == '(' then tokenizeAux n cs (.lparen :: acc)
    else if c == ')' then tokenizeAux n cs (.rparen :: acc)
    else if c == '"' then
      match readQuotedAux [] cs with
      | .ok (s, rest) => tokenizeAux n rest (.str s :: acc)
      | .error e => .error e
    else
      let (a, rest) := readAtomAux [c] cs
      tokenizeAux n rest (.atom a :: acc)

def tokenize (input : String) : Except String (List Tok) :=
  let cs := input.toList
  tokenizeAux (cs.length + 1) cs []

mutual

def parseOne : Nat → List Tok → Except String (SExp × List Tok)
  | 0, _ => .error "parser fuel exhausted"
  | _, [] => .error "unexpected end of input"
  | _, .rparen :: _ => .error "unexpected ')'"
  | _, .atom s :: rest => .ok (.atom s, rest)
  | _, .str s :: rest => .ok (.str s, rest)
  | n + 1, .lparen :: rest => parseList n rest []

def parseList : Nat → List Tok → List SExp → Except String (SExp × List Tok)
  | 0, _, _ => .error "parser fuel exhausted"
  | _, [], _ => .error "unterminated '('"
  | _, .rparen :: rest, acc => .ok (.list acc.reverse, rest)
  | n + 1, toks, acc => do
    let (e, rest) ← parseOne n toks
    parseList n rest (e :: acc)

end

def parseAllAux : Nat → List Tok → List SExp → Except String (List SExp)
  | _, [], acc => .ok acc.reverse
  | 0, _ :: _, _ => .error "parser fuel exhausted"
  | n + 1, toks, acc => do
    let (e, rest) ← parseOne (toks.length + 1) toks
    parseAllAux n rest (e :: acc)

def parseAll (input : String) : Except String (List SExp) := do
  let toks ← tokenize input
  parseAllAux (toks.length + 1) toks []

-- ==================== Decoders for Level / USort / Term / RawDecl ====================

def expectStr : SExp → Except String String
  | .str s => .ok s
  | .atom s => .ok s
  | _ => .error "expected string or atom"

def expectNat : SExp → Except String Nat
  | .atom s =>
    match s.toNat? with
    | some n => .ok n
    | none => .error s!"expected nat, got '{s}'"
  | _ => .error "expected nat atom"

def expectBool : SExp → Except String Bool
  | .atom "true" => .ok true
  | .atom "false" => .ok false
  | _ => .error "expected bool ('true' or 'false')"

def decodeLevel : SExp → Except String Level
  | .atom "0" => .ok .zero
  | .list [.atom "zero"] => .ok .zero
  | .list [.atom "succ", l] => return .succ (← decodeLevel l)
  | .list [.atom "max", a, b] => return .max (← decodeLevel a) (← decodeLevel b)
  | .list [.atom "param", p] => return .param (← expectStr p)
  | _ => .error "invalid level s-expression"

def decodeLevelList : SExp → Except String (List Level)
  | .list xs => xs.mapM decodeLevel
  | _ => .error "expected list of levels"

def decodeUSort : SExp → Except String USort
  | .atom "sprop" => .ok .sprop
  | .list [.atom "sprop"] => .ok .sprop
  | .list [.atom "type", l] => return .type (← decodeLevel l)
  | _ => .error "invalid sort s-expression"

def decodeTerm : SExp → Except String Term
  | .list [.atom "var", i] => return .var (← expectNat i)
  | .list [.atom "const", n, ls] => return .const (← expectStr n) (← decodeLevelList ls)
  | .list [.atom "sort", s] => return .sort (← decodeUSort s)
  | .list [.atom "ulift", u, v, t] => return .ulift (← decodeLevel u) (← decodeLevel v) (← decodeTerm t)
  | .list [.atom "uliftMk", u, v, t, x] =>
    return .uliftMk (← decodeLevel u) (← decodeLevel v) (← decodeTerm t) (← decodeTerm x)
  | .list [.atom "uliftDown", u, v, t, x] =>
    return .uliftDown (← decodeLevel u) (← decodeLevel v) (← decodeTerm t) (← decodeTerm x)
  | .list [.atom "pi", n, ds, cs, d, c] =>
    return .pi (← expectStr n) (← decodeUSort ds) (← decodeUSort cs) (← decodeTerm d) (← decodeTerm c)
  | .list [.atom "lam", n, d, b] => return .lam (← expectStr n) (← decodeTerm d) (← decodeTerm b)
  | .list [.atom "app", f, a] => return .app (← decodeTerm f) (← decodeTerm a)
  | .list [.atom "sigma", n, fs, ss, a, b] =>
    return .sigma (← expectStr n) (← decodeUSort fs) (← decodeUSort ss) (← decodeTerm a) (← decodeTerm b)
  | .list [.atom "pair", a, b, s] => return .pair (← decodeTerm a) (← decodeTerm b) (← decodeTerm s)
  | .list [.atom "fst", p] => return .fst (← decodeTerm p)
  | .list [.atom "snd", p] => return .snd (← decodeTerm p)
  | .atom "unitS" => .ok .unitS
  | .list [.atom "unitS"] => .ok .unitS
  | .atom "ttS" => .ok .ttS
  | .list [.atom "ttS"] => .ok .ttS
  | .atom "emptyS" => .ok .emptyS
  | .list [.atom "emptyS"] => .ok .emptyS
  | .list [.atom "exfalso", t, p] => return .exfalso (← decodeTerm t) (← decodeTerm p)
  | .atom "unit" => .ok .unit
  | .list [.atom "unit"] => .ok .unit
  | .atom "tt" => .ok .tt
  | .list [.atom "tt"] => .ok .tt
  | .list [.atom "unitRec", ms, m, o, sc] =>
    return .unitRec (← decodeUSort ms) (← decodeTerm m) (← decodeTerm o) (← decodeTerm sc)
  | .atom "empty" => .ok .empty
  | .list [.atom "empty"] => .ok .empty
  | .list [.atom "emptyRec", ms, m, sc] =>
    return .emptyRec (← decodeUSort ms) (← decodeTerm m) (← decodeTerm sc)
  | .atom "bool" => .ok .bool
  | .list [.atom "bool"] => .ok .bool
  | .atom "btrue" => .ok .btrue
  | .list [.atom "btrue"] => .ok .btrue
  | .atom "bfalse" => .ok .bfalse
  | .list [.atom "bfalse"] => .ok .bfalse
  | .list [.atom "boolRec", ms, m, t, f, sc] =>
    return .boolRec (← decodeUSort ms) (← decodeTerm m) (← decodeTerm t) (← decodeTerm f) (← decodeTerm sc)
  | .list [.atom "wType", u, a, b] =>
    return .wType (← decodeLevel u) (← decodeTerm a) (← decodeTerm b)
  | .list [.atom "sup", u, a, b, x, f] =>
    return .sup (← decodeLevel u) (← decodeTerm a) (← decodeTerm b) (← decodeTerm x) (← decodeTerm f)
  | .list [.atom "wRec", u, a, b, ms, m, st, sc] =>
    return .wRec (← decodeLevel u) (← decodeTerm a) (← decodeTerm b) (← decodeUSort ms)
      (← decodeTerm m) (← decodeTerm st) (← decodeTerm sc)
  | .list [.atom "quot", u, t, r, e] =>
    return .quot (← decodeLevel u) (← decodeTerm t) (← decodeTerm r) (← decodeTerm e)
  | .list [.atom "quotMk", u, t, r, e, v] =>
    return .quotMk (← decodeLevel u) (← decodeTerm t) (← decodeTerm r) (← decodeTerm e) (← decodeTerm v)
  | .list [.atom "quotRec", u, t, r, e, ms, m, o, rp, sc] =>
    return .quotRec (← decodeLevel u) (← decodeTerm t) (← decodeTerm r) (← decodeTerm e)
      (← decodeUSort ms) (← decodeTerm m) (← decodeTerm o) (← decodeTerm rp) (← decodeTerm sc)
  | .list [.atom "obsEq", s, t, l, r] =>
    return .obsEq (← decodeUSort s) (← decodeTerm t) (← decodeTerm l) (← decodeTerm r)
  | .list [.atom "refl", s, t, v] =>
    return .refl (← decodeUSort s) (← decodeTerm t) (← decodeTerm v)
  | .list [.atom "substS", s, t, m, l, r, e, p] =>
    return .substS (← decodeUSort s) (← decodeTerm t) (← decodeTerm m)
      (← decodeTerm l) (← decodeTerm r) (← decodeTerm e) (← decodeTerm p)
  | .list [.atom "cast", u, f, t, e, v] =>
    return .cast (← decodeLevel u) (← decodeTerm f) (← decodeTerm t) (← decodeTerm e) (← decodeTerm v)
  | .list [.atom "castRefl", u, t, e, v] =>
    return .castRefl (← decodeLevel u) (← decodeTerm t) (← decodeTerm e) (← decodeTerm v)
  | _ => .error "invalid term s-expression"

def decodeStringList : SExp → Except String (List String)
  | .list xs => xs.mapM expectStr
  | _ => .error "expected list of strings"

def decodeRawDecl : SExp → Except String RawDecl
  | .list [.atom "axiom", n, ups, ty, nc] =>
    return .axiomDecl (← expectStr n) (← decodeStringList ups) (← decodeTerm ty) (← expectBool nc)
  | .list [.atom "def", n, ups, ty, body, isThm, nc] =>
    return .defDecl (← expectStr n) (← decodeStringList ups) (← decodeTerm ty) (← decodeTerm body)
      (← expectBool isThm) (← expectBool nc)
  | _ => .error "invalid declaration s-expression"

def parseDecls (input : String) : Except String (List RawDecl) := do
  let exps ← parseAll input
  match exps with
  | [.list (.atom "alecore" :: .atom "2" :: declExps)] =>
    declExps.mapM decodeRawDecl
  | _ => .error "expected top-level (alecore 2 ...)"

end Aletheia.SExpr
