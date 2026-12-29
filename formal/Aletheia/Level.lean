namespace Aletheia

/-- Three-valued algebraic equality decision for universe levels / sorts across all `String → Nat` assignments. -/
inductive LevelEq where
  | equal
  | disjoint
  | unknown
  deriving DecidableEq, Repr, BEq

/-- Universe level expressions: `0`, `ℓ + 1`, `max(ℓ₁, ℓ₂)`, or universe parameter `u`. -/
inductive Level where
  | zero
  | succ (l : Level)
  | max (a b : Level)
  | param (name : String)
  deriving Repr, Inhabited

namespace Level

/-- Semantic denotation of a level under an assignment `σ : String → Nat`. -/
def eval (σ : String → Nat) : Level → Nat
  | .zero => 0
  | .succ l => eval σ l + 1
  | .max a b => Nat.max (eval σ a) (eval σ b)
  | .param u => σ u

/-- Sorted association-list insertion keeping the maximum offset for each parameter. -/
def insertMax (k : String) (v : Nat) : List (String × Nat) → List (String × Nat)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k == k' then (k', Nat.max v v') :: rest
    else if k < k' then (k, v) :: (k', v') :: rest
    else (k', v') :: insertMax k v rest

def lookupOpt (k : String) : List (String × Nat) → Option Nat
  | [] => none
  | (k', v') :: rest => if k == k' then some v' else lookupOpt k rest

def collect (offset : Nat) (acc : Nat × List (String × Nat)) : Level → Nat × List (String × Nat)
  | .zero => (Nat.max acc.1 offset, acc.2)
  | .succ l => collect (offset + 1) acc l
  | .max a b => collect offset (collect offset acc a) b
  | .param name => (acc.1, insertMax name offset acc.2)

/-- Decompose a level into `max(constPart, { pᵢ + offᵢ })`. -/
def decompose (l : Level) : Nat × List (String × Nat) :=
  collect 0 (0, []) l

/-- Canonical decomposition eliminating redundant constant terms. -/
def canonicalDecompose (l : Level) : Nat × List (String × Nat) :=
  let (c, ps) := l.decompose
  let maxOff := ps.foldl (fun acc (_, off) => Nat.max acc off) 0
  let effC := if ps.isEmpty || c > maxOff then c else 0
  (effC, ps)

/-- Exact algebraic order: `a ≤ b` under every assignment `σ : String → Nat`. -/
def leq (a b : Level) : Bool :=
  let (c1, p1) := a.decompose
  let (c2, p2) := b.decompose
  let minOther := p2.foldl (fun acc (_, off) => Nat.max acc off) c2
  if c1 > minOther then false
  else p1.all fun (name, off1) =>
    match lookupOpt name p2 with
    | some off2 => off1 <= off2
    | none => false

/-- Algebraic equality: `a == b` iff `a ≤ b ∧ b ≤ a`. -/
def eqv (a b : Level) : Bool :=
  a.leq b && b.leq a

instance : BEq Level where
  beq := Level.eqv

/-- Sound three-valued equality decision across all `String → Nat` assignments. -/
def decideEq (a b : Level) : LevelEq :=
  if a.eqv b then .equal
  else if (Level.succ a).leq b || (Level.succ b).leq a then .disjoint
  else .unknown

def fromNat : Nat → Level
  | 0 => .zero
  | n + 1 => .succ (fromNat n)

def normalize (l : Level) : Level :=
  let (c, ps) := l.decompose
  let maxOff := ps.foldl (fun acc (_, off) => Nat.max acc off) 0
  let cTerms : List Level :=
    if c > maxOff || ps.isEmpty then [fromNat c] else []
  let pTerms : List Level :=
    ps.map fun (p, off) =>
      let rec addSucc : Nat → Level → Level
        | 0, t => t
        | k + 1, t => .succ (addSucc k t)
      addSucc off (.param p)
  match cTerms ++ pTerms with
  | [] => .zero
  | t :: ts => ts.foldl Level.max t

def mkMax (a b : Level) : Level :=
  if a.leq b then b
  else if b.leq a then a
  else (Level.max a b).normalize

def subst (env : List (String × Level)) : Level → Level
  | .zero => .zero
  | .succ l => .succ (subst env l)
  | .max a b => mkMax (subst env a) (subst env b)
  | .param u =>
    match env.find? (fun (k, _) => k == u) with
    | some (_, l) => l
    | none => .param u

def collectParams : Level → List String
  | .zero => []
  | .succ l => collectParams l
  | .max a b => collectParams a ++ collectParams b
  | .param u => [u]

def toString (l : Level) : String :=
  let (c, ps) := l.decompose
  let maxOff := ps.foldl (fun acc (_, off) => Nat.max acc off) 0
  let cParts := if c > maxOff || ps.isEmpty then [s!"{c}"] else []
  let pParts := ps.map fun (p, off) => if off == 0 then p else s!"{p}+{off}"
  match cParts ++ pParts with
  | [single] => single
  | parts => s!"max({String.intercalate ", " parts})"

instance : ToString Level where
  toString := Level.toString

end Level

/-- Sorts of Aletheia: strict proof-irrelevant `SProp` and cumulative predicative `Type ℓ`. -/
inductive USort where
  | sprop
  | type (l : Level)
  deriving Repr, Inhabited

namespace USort

def type0 : USort := .type .zero

def isSProp : USort → Bool
  | .sprop => true
  | .type _ => false

def eqv : USort → USort → Bool
  | .sprop, .sprop => true
  | .type u, .type v => u.eqv v
  | _, _ => false

instance : BEq USort where
  beq := USort.eqv

def sortOf : USort → USort
  | .sprop => .type .zero
  | .type u => .type (.succ u)

def leq : USort → USort → Bool
  | .sprop, .sprop => true
  | .type u, .type v => u.leq v
  | _, _ => false

def piSort : USort → USort → USort
  | _, .sprop => .sprop
  | .sprop, .type v => .type v
  | .type u, .type v => .type (Level.mkMax u v)

def sigmaSort : USort → USort → USort
  | .sprop, .sprop => .sprop
  | .type u, .sprop => .type u
  | .sprop, .type v => .type v
  | .type u, .type v => .type (Level.mkMax u v)

def join : USort → USort → Option USort
  | .sprop, .sprop => some .sprop
  | .type u, .type v => some (.type (Level.mkMax u v))
  | _, _ => none

def decideEq : USort → USort → LevelEq
  | .sprop, .sprop => .equal
  | .sprop, .type _ => .disjoint
  | .type _, .sprop => .disjoint
  | .type u, .type v => Level.decideEq u v

def subst (env : List (String × Level)) : USort → USort
  | .sprop => .sprop
  | .type u => .type (u.subst env)

def collectParams : USort → List String
  | .sprop => []
  | .type u => u.collectParams

def toString : USort → String
  | .sprop => "SProp"
  | .type u => if u.eqv .zero then "Type" else s!"Type {u}"

instance : ToString USort where
  toString := USort.toString

end USort

end Aletheia
