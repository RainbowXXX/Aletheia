import Aletheia.Level

namespace Aletheia

/-- De Bruijn index (`0` = innermost bound variable). -/
abbrev Ix := Nat

/-- Core calculus terms of Aletheia-Reset.
    Every constructor has fixed arity (no nested `List Term`), enabling clean structural induction
    and a 1-to-1 mirror in Rust without `InductiveDecl` or implicit cumulativity. -/
inductive Term where
  -- Core lambda calculus & universes
  | var (ix : Ix)
  | const (name : String) (levels : List Level)
  | sort (s : USort)
  -- Explicit universe lifting: `A : Type u ⊢ ULift u v A : Type (max u v)`
  | ulift (u v : Level) (ty : Term)
  | uliftMk (u v : Level) (ty val : Term)
  | uliftDown (u v : Level) (ty val : Term)
  -- Dependent functions (Π)
  | pi (name : String) (domSort codSort : USort) (dom cod : Term)
  | lam (name : String) (dom body : Term)
  | app (f a : Term)
  -- Dependent pairs (Σ)
  | sigma (name : String) (fstSort sndSort : USort) (fst snd : Term)
  | pair (fst snd sigTy : Term)
  | fst (p : Term)
  | snd (p : Term)
  -- Strict proof-irrelevant propositions (`SProp`)
  | unitS
  | ttS
  | emptyS
  | exfalso (targetTy proof : Term)
  -- Finite base types in `Type 0` (lifted to higher universes via `ULift`)
  | unit
  | tt
  | unitRec (ms : USort) (motive onTt scrut : Term)
  | empty
  | emptyRec (ms : USort) (motive scrut : Term)
  | bool
  | btrue
  | bfalse
  | boolRec (ms : USort) (motive onTrue onFalse scrut : Term)
  -- Well-founded trees (`W`-types in `Type u`)
  | wType (u : Level) (aTy bTy : Term)
  | sup (u : Level) (aTy bTy a f : Term)
  | wRec (u : Level) (aTy bTy : Term) (ms : USort) (motive step scrut : Term)
  -- Native effective quotients (`Quot` in `Type u`)
  | quot (u : Level) (ty rel equiv : Term)
  | quotMk (u : Level) (ty rel equiv val : Term)
  | quotRec (u : Level) (ty rel equiv : Term) (ms : USort) (motive onMk resp scrut : Term)
  -- Full structural Observational Type Theory (`ObsEq` + `Cast` + `CastRefl`)
  | obsEq (s : USort) (ty lhs rhs : Term)
  | refl (s : USort) (ty val : Term)
  | substS (s : USort) (ty motive lhs rhs eq proof : Term)
  | cast (u : Level) (fromTy toTy eq val : Term)
  | castRefl (u : Level) (ty eq val : Term)
  deriving DecidableEq, Repr, Inhabited

/-- Structured kernel errors (mirrored 1-to-1 in Rust). -/
inductive KernelError where
  | fuelExhausted
  | unboundVar (ix : Nat)
  | unknownConst (name : String)
  | redefinition (name : String)
  | duplicateUnivParam (name : String)
  | unboundUnivParam (name : String)
  | univArityMismatch (name : String) (expected got : Nat)
  | expectedSort (term : Term)
  | expectedPi (ty : Term)
  | expectedSigma (ty : Term)
  | expectedULift (ty : Term)
  | expectedUnit (ty : Term)
  | expectedEmpty (ty : Term)
  | expectedBool (ty : Term)
  | expectedW (ty : Term)
  | expectedQuot (ty : Term)
  | expectedSProp (got : USort)
  | expectedTypeSort (got : USort)
  | sortMismatch (expected got : USort)
  | typeMismatch (expected got : Term)
  | theoremNotSProp (name : String) (got : USort)
  | noncomputableTaint (name : String) (dep : String)
  | invalidSyntax (msg : String)
  deriving Repr

abbrev KResult (α : Type) := Except KernelError α

namespace Term

def mapSort (onLevel : Level → Level) : USort → USort
  | .sprop => .sprop
  | .type l => .type (onLevel l)

def foldSort {α : Type} (onLevel : Level → α → α) (s : USort) (a : α) : α :=
  match s with
  | .sprop => a
  | .type l => onLevel l a

/-- Total structural equality on `Term` (using semantic `Level`/`USort` equality, ignoring binder names?
    No: binder names are checked for exact AST equality; definitional equality ignores binder names). -/
def beq : Term → Term → Bool
  | .var i, .var j => i == j
  | .const n1 ls1, .const n2 ls2 => n1 == n2 && ls1 == ls2
  | .sort s1, .sort s2 => s1 == s2
  | .ulift u1 v1 t1, .ulift u2 v2 t2 => u1 == u2 && v1 == v2 && beq t1 t2
  | .uliftMk u1 v1 t1 x1, .uliftMk u2 v2 t2 x2 => u1 == u2 && v1 == v2 && beq t1 t2 && beq x1 x2
  | .uliftDown u1 v1 t1 x1, .uliftDown u2 v2 t2 x2 => u1 == u2 && v1 == v2 && beq t1 t2 && beq x1 x2
  | .pi n1 ds1 cs1 d1 c1, .pi n2 ds2 cs2 d2 c2 =>
    n1 == n2 && ds1 == ds2 && cs1 == cs2 && beq d1 d2 && beq c1 c2
  | .lam n1 d1 b1, .lam n2 d2 b2 => n1 == n2 && beq d1 d2 && beq b1 b2
  | .app f1 a1, .app f2 a2 => beq f1 f2 && beq a1 a2
  | .sigma n1 fs1 ss1 f1 s1, .sigma n2 fs2 ss2 f2 s2 =>
    n1 == n2 && fs1 == fs2 && ss1 == ss2 && beq f1 f2 && beq s1 s2
  | .pair a1 b1 s1, .pair a2 b2 s2 => beq a1 a2 && beq b1 b2 && beq s1 s2
  | .fst p1, .fst p2 => beq p1 p2
  | .snd p1, .snd p2 => beq p1 p2
  | .unitS, .unitS => true
  | .ttS, .ttS => true
  | .emptyS, .emptyS => true
  | .exfalso t1 p1, .exfalso t2 p2 => beq t1 t2 && beq p1 p2
  | .unit, .unit => true
  | .tt, .tt => true
  | .unitRec ms1 m1 o1 sc1, .unitRec ms2 m2 o2 sc2 =>
    ms1 == ms2 && beq m1 m2 && beq o1 o2 && beq sc1 sc2
  | .empty, .empty => true
  | .emptyRec ms1 m1 sc1, .emptyRec ms2 m2 sc2 =>
    ms1 == ms2 && beq m1 m2 && beq sc1 sc2
  | .bool, .bool => true
  | .btrue, .btrue => true
  | .bfalse, .bfalse => true
  | .boolRec ms1 m1 t1 f1 sc1, .boolRec ms2 m2 t2 f2 sc2 =>
    ms1 == ms2 && beq m1 m2 && beq t1 t2 && beq f1 f2 && beq sc1 sc2
  | .wType u1 a1 b1, .wType u2 a2 b2 => u1 == u2 && beq a1 a2 && beq b1 b2
  | .sup u1 a1 b1 x1 f1, .sup u2 a2 b2 x2 f2 =>
    u1 == u2 && beq a1 a2 && beq b1 b2 && beq x1 x2 && beq f1 f2
  | .wRec u1 a1 b1 ms1 m1 st1 sc1, .wRec u2 a2 b2 ms2 m2 st2 sc2 =>
    u1 == u2 && beq a1 a2 && beq b1 b2 && ms1 == ms2 && beq m1 m2 && beq st1 st2 && beq sc1 sc2
  | .quot u1 t1 r1 e1, .quot u2 t2 r2 e2 =>
    u1 == u2 && beq t1 t2 && beq r1 r2 && beq e1 e2
  | .quotMk u1 t1 r1 e1 v1, .quotMk u2 t2 r2 e2 v2 =>
    u1 == u2 && beq t1 t2 && beq r1 r2 && beq e1 e2 && beq v1 v2
  | .quotRec u1 t1 r1 e1 ms1 m1 o1 rp1 sc1, .quotRec u2 t2 r2 e2 ms2 m2 o2 rp2 sc2 =>
    u1 == u2 && beq t1 t2 && beq r1 r2 && beq e1 e2 && ms1 == ms2 &&
    beq m1 m2 && beq o1 o2 && beq rp1 rp2 && beq sc1 sc2
  | .obsEq s1 t1 l1 r1, .obsEq s2 t2 l2 r2 =>
    s1 == s2 && beq t1 t2 && beq l1 l2 && beq r1 r2
  | .refl s1 t1 v1, .refl s2 t2 v2 => s1 == s2 && beq t1 t2 && beq v1 v2
  | .substS s1 t1 m1 l1 r1 e1 p1, .substS s2 t2 m2 l2 r2 e2 p2 =>
    s1 == s2 && beq t1 t2 && beq m1 m2 && beq l1 l2 && beq r1 r2 && beq e1 e2 && beq p1 p2
  | .cast u1 f1 t1 e1 v1, .cast u2 f2 t2 e2 v2 =>
    u1 == u2 && beq f1 f2 && beq t1 t2 && beq e1 e2 && beq v1 v2
  | .castRefl u1 t1 e1 v1, .castRefl u2 t2 e2 v2 =>
    u1 == u2 && beq t1 t2 && beq e1 e2 && beq v1 v2
  | _, _ => false

instance : BEq Term where
  beq := Term.beq

/-- Single canonical binder-aware map over variables and universe levels/sorts (non-mutual!). -/
def mapTerm (onVar : Ix → Nat → Term) (onLevel : Level → Level) (depth : Nat) : Term → Term
  | .var i => onVar i depth
  | .const n ls => .const n (ls.map onLevel)
  | .sort s => .sort (mapSort onLevel s)
  | .ulift u v t => .ulift (onLevel u) (onLevel v) (mapTerm onVar onLevel depth t)
  | .uliftMk u v t x =>
    .uliftMk (onLevel u) (onLevel v) (mapTerm onVar onLevel depth t) (mapTerm onVar onLevel depth x)
  | .uliftDown u v t x =>
    .uliftDown (onLevel u) (onLevel v) (mapTerm onVar onLevel depth t) (mapTerm onVar onLevel depth x)
  | .pi n ds cs d c =>
    .pi n (mapSort onLevel ds) (mapSort onLevel cs)
      (mapTerm onVar onLevel depth d) (mapTerm onVar onLevel (depth + 1) c)
  | .lam n d b =>
    .lam n (mapTerm onVar onLevel depth d) (mapTerm onVar onLevel (depth + 1) b)
  | .app f a => .app (mapTerm onVar onLevel depth f) (mapTerm onVar onLevel depth a)
  | .sigma n fs ss a b =>
    .sigma n (mapSort onLevel fs) (mapSort onLevel ss)
      (mapTerm onVar onLevel depth a) (mapTerm onVar onLevel (depth + 1) b)
  | .pair a b s =>
    .pair (mapTerm onVar onLevel depth a) (mapTerm onVar onLevel depth b) (mapTerm onVar onLevel depth s)
  | .fst p => .fst (mapTerm onVar onLevel depth p)
  | .snd p => .snd (mapTerm onVar onLevel depth p)
  | .unitS => .unitS
  | .ttS => .ttS
  | .emptyS => .emptyS
  | .exfalso t p => .exfalso (mapTerm onVar onLevel depth t) (mapTerm onVar onLevel depth p)
  | .unit => .unit
  | .tt => .tt
  | .unitRec ms m o sc =>
    .unitRec (mapSort onLevel ms) (mapTerm onVar onLevel depth m)
      (mapTerm onVar onLevel depth o) (mapTerm onVar onLevel depth sc)
  | .empty => .empty
  | .emptyRec ms m sc =>
    .emptyRec (mapSort onLevel ms) (mapTerm onVar onLevel depth m) (mapTerm onVar onLevel depth sc)
  | .bool => .bool
  | .btrue => .btrue
  | .bfalse => .bfalse
  | .boolRec ms m t f sc =>
    .boolRec (mapSort onLevel ms) (mapTerm onVar onLevel depth m)
      (mapTerm onVar onLevel depth t) (mapTerm onVar onLevel depth f) (mapTerm onVar onLevel depth sc)
  | .wType u a b =>
    .wType (onLevel u) (mapTerm onVar onLevel depth a) (mapTerm onVar onLevel depth b)
  | .sup u a b x f =>
    .sup (onLevel u) (mapTerm onVar onLevel depth a) (mapTerm onVar onLevel depth b)
      (mapTerm onVar onLevel depth x) (mapTerm onVar onLevel depth f)
  | .wRec u a b ms m st sc =>
    .wRec (onLevel u) (mapTerm onVar onLevel depth a) (mapTerm onVar onLevel depth b)
      (mapSort onLevel ms) (mapTerm onVar onLevel depth m)
      (mapTerm onVar onLevel depth st) (mapTerm onVar onLevel depth sc)
  | .quot u t r e =>
    .quot (onLevel u) (mapTerm onVar onLevel depth t)
      (mapTerm onVar onLevel depth r) (mapTerm onVar onLevel depth e)
  | .quotMk u t r e v =>
    .quotMk (onLevel u) (mapTerm onVar onLevel depth t) (mapTerm onVar onLevel depth r)
      (mapTerm onVar onLevel depth e) (mapTerm onVar onLevel depth v)
  | .quotRec u t r e ms m o rp sc =>
    .quotRec (onLevel u) (mapTerm onVar onLevel depth t) (mapTerm onVar onLevel depth r)
      (mapTerm onVar onLevel depth e) (mapSort onLevel ms)
      (mapTerm onVar onLevel depth m) (mapTerm onVar onLevel depth o)
      (mapTerm onVar onLevel depth rp) (mapTerm onVar onLevel depth sc)
  | .obsEq s t l r =>
    .obsEq (mapSort onLevel s) (mapTerm onVar onLevel depth t)
      (mapTerm onVar onLevel depth l) (mapTerm onVar onLevel depth r)
  | .refl s t v =>
    .refl (mapSort onLevel s) (mapTerm onVar onLevel depth t) (mapTerm onVar onLevel depth v)
  | .substS s t m l r e p =>
    .substS (mapSort onLevel s) (mapTerm onVar onLevel depth t) (mapTerm onVar onLevel depth m)
      (mapTerm onVar onLevel depth l) (mapTerm onVar onLevel depth r)
      (mapTerm onVar onLevel depth e) (mapTerm onVar onLevel depth p)
  | .cast u f t e v =>
    .cast (onLevel u) (mapTerm onVar onLevel depth f) (mapTerm onVar onLevel depth t)
      (mapTerm onVar onLevel depth e) (mapTerm onVar onLevel depth v)
  | .castRefl u t e v =>
    .castRefl (onLevel u) (mapTerm onVar onLevel depth t)
      (mapTerm onVar onLevel depth e) (mapTerm onVar onLevel depth v)

/-- Shift free De Bruijn variables `≥ cutoff` by `k : Nat` (always non-negative shift). -/
def shift (t : Term) (k : Nat) (cutoff : Nat := 0) : Term :=
  if k == 0 then t
  else mapTerm (fun i d => if i >= cutoff + d then .var (i + k) else .var i) id 0 t

/-- Substitute `val` for De Bruijn index `ix`, shifting `val` under binders and decrementing `> ix`. -/
def subst (t : Term) (ix : Nat) (val : Term) : Term :=
  mapTerm (fun i d =>
    let target := ix + d
    if i == target then val.shift d 0
    else if i > target then .var (i - 1)
    else .var i) id 0 t

/-- Substitute universe parameters across the entire term. -/
def substLevels (env : List (String × Level)) (t : Term) : Term :=
  if env.isEmpty then t
  else mapTerm (fun i _ => .var i) (Level.subst env) 0 t

/-- Collect all universe parameter names appearing in a term. -/
def collectUnivParams : Term → List String
  | .var _ => []
  | .const _ ls => ls.flatMap Level.collectParams
  | .sort s => s.collectParams
  | .ulift u v t => u.collectParams ++ v.collectParams ++ t.collectUnivParams
  | .uliftMk u v t x => u.collectParams ++ v.collectParams ++ t.collectUnivParams ++ x.collectUnivParams
  | .uliftDown u v t x => u.collectParams ++ v.collectParams ++ t.collectUnivParams ++ x.collectUnivParams
  | .pi _ ds cs d c => ds.collectParams ++ cs.collectParams ++ d.collectUnivParams ++ c.collectUnivParams
  | .lam _ d b => d.collectUnivParams ++ b.collectUnivParams
  | .app f a => f.collectUnivParams ++ a.collectUnivParams
  | .sigma _ fs ss a b => fs.collectParams ++ ss.collectParams ++ a.collectUnivParams ++ b.collectUnivParams
  | .pair a b s => a.collectUnivParams ++ b.collectUnivParams ++ s.collectUnivParams
  | .fst p => p.collectUnivParams
  | .snd p => p.collectUnivParams
  | .unitS | .ttS | .emptyS | .unit | .tt | .empty | .bool | .btrue | .bfalse => []
  | .exfalso t p => t.collectUnivParams ++ p.collectUnivParams
  | .unitRec ms m o sc => ms.collectParams ++ m.collectUnivParams ++ o.collectUnivParams ++ sc.collectUnivParams
  | .emptyRec ms m sc => ms.collectParams ++ m.collectUnivParams ++ sc.collectUnivParams
  | .boolRec ms m t f sc =>
    ms.collectParams ++ m.collectUnivParams ++ t.collectUnivParams ++ f.collectUnivParams ++ sc.collectUnivParams
  | .wType u a b => u.collectParams ++ a.collectUnivParams ++ b.collectUnivParams
  | .sup u a b x f => u.collectParams ++ a.collectUnivParams ++ b.collectUnivParams ++ x.collectUnivParams ++ f.collectUnivParams
  | .wRec u a b ms m st sc =>
    u.collectParams ++ a.collectUnivParams ++ b.collectUnivParams ++ ms.collectParams ++
    m.collectUnivParams ++ st.collectUnivParams ++ sc.collectUnivParams
  | .quot u t r e => u.collectParams ++ t.collectUnivParams ++ r.collectUnivParams ++ e.collectUnivParams
  | .quotMk u t r e v => u.collectParams ++ t.collectUnivParams ++ r.collectUnivParams ++ e.collectUnivParams ++ v.collectUnivParams
  | .quotRec u t r e ms m o rp sc =>
    u.collectParams ++ t.collectUnivParams ++ r.collectUnivParams ++ e.collectUnivParams ++
    ms.collectParams ++ m.collectUnivParams ++ o.collectUnivParams ++ rp.collectUnivParams ++ sc.collectUnivParams
  | .obsEq s t l r => s.collectParams ++ t.collectUnivParams ++ l.collectUnivParams ++ r.collectUnivParams
  | .refl s t v => s.collectParams ++ t.collectUnivParams ++ v.collectUnivParams
  | .substS s t m l r e p =>
    s.collectParams ++ t.collectUnivParams ++ m.collectUnivParams ++ l.collectUnivParams ++
    r.collectUnivParams ++ e.collectUnivParams ++ p.collectUnivParams
  | .cast u f t e v =>
    u.collectParams ++ f.collectUnivParams ++ t.collectUnivParams ++ e.collectUnivParams ++ v.collectUnivParams
  | .castRefl u t e v =>
    u.collectParams ++ t.collectUnivParams ++ e.collectUnivParams ++ v.collectUnivParams

/-- Collect all constant names referenced by a term. -/
def collectConsts : Term → List String
  | .var _ | .sort _ | .unitS | .ttS | .emptyS | .unit | .tt | .empty | .bool | .btrue | .bfalse => []
  | .const n _ => [n]
  | .ulift _ _ t => t.collectConsts
  | .uliftMk _ _ t x => t.collectConsts ++ x.collectConsts
  | .uliftDown _ _ t x => t.collectConsts ++ x.collectConsts
  | .pi _ _ _ d c => d.collectConsts ++ c.collectConsts
  | .lam _ d b => d.collectConsts ++ b.collectConsts
  | .app f a => f.collectConsts ++ a.collectConsts
  | .sigma _ _ _ a b => a.collectConsts ++ b.collectConsts
  | .pair a b s => a.collectConsts ++ b.collectConsts ++ s.collectConsts
  | .fst p => p.collectConsts
  | .snd p => p.collectConsts
  | .exfalso t p => t.collectConsts ++ p.collectConsts
  | .unitRec _ m o sc => m.collectConsts ++ o.collectConsts ++ sc.collectConsts
  | .emptyRec _ m sc => m.collectConsts ++ sc.collectConsts
  | .boolRec _ m t f sc => m.collectConsts ++ t.collectConsts ++ f.collectConsts ++ sc.collectConsts
  | .wType _ a b => a.collectConsts ++ b.collectConsts
  | .sup _ a b x f => a.collectConsts ++ b.collectConsts ++ x.collectConsts ++ f.collectConsts
  | .wRec _ a b _ m st sc => a.collectConsts ++ b.collectConsts ++ m.collectConsts ++ st.collectConsts ++ sc.collectConsts
  | .quot _ t r e => t.collectConsts ++ r.collectConsts ++ e.collectConsts
  | .quotMk _ t r e v => t.collectConsts ++ r.collectConsts ++ e.collectConsts ++ v.collectConsts
  | .quotRec _ t r e _ m o rp sc =>
    t.collectConsts ++ r.collectConsts ++ e.collectConsts ++ m.collectConsts ++
    o.collectConsts ++ rp.collectConsts ++ sc.collectConsts
  | .obsEq _ t l r => t.collectConsts ++ l.collectConsts ++ r.collectConsts
  | .refl _ t v => t.collectConsts ++ v.collectConsts
  | .substS _ t m l r e p =>
    t.collectConsts ++ m.collectConsts ++ l.collectConsts ++ r.collectConsts ++ e.collectConsts ++ p.collectConsts
  | .cast _ f t e v => f.collectConsts ++ t.collectConsts ++ e.collectConsts ++ v.collectConsts
  | .castRefl _ t e v => t.collectConsts ++ e.collectConsts ++ v.collectConsts

-- ==================== Canonical Derived Term Macros (Pure Syntax Macros) ====================

/-- Non-dependent `SProp` conjunction: `P ∧_S Q := Σ (_ : P), Q` in `SProp`. -/
def andS (p q : Term) : Term :=
  .sigma "_" .sprop .sprop p (q.shift 1 0)

/-- Non-dependent `SProp` implication: `P →_S Q := Π (_ : P), Q` in `SProp`. -/
def impS (p q : Term) : Term :=
  .pi "_" .sprop .sprop p (q.shift 1 0)

/-- Observational symmetry macro:
    given `e : ObsEq s ty lhs rhs`, builds a proof of `ObsEq s ty rhs lhs` via `substS` and `refl`. -/
def obsSymm (s : USort) (ty lhs rhs eq : Term) : Term :=
  let motive := .lam "z" ty (.obsEq s (ty.shift 1 0) (.var 0) (lhs.shift 1 0))
  .substS s ty motive lhs rhs eq (.refl s ty lhs)

/-- Observational transitivity macro:
    given `e1 : ObsEq s ty a b` and `e2 : ObsEq s ty b c`, builds `ObsEq s ty a c`. -/
def obsTrans (s : USort) (ty a b c e1 e2 : Term) : Term :=
  let motive := .lam "z" ty (.obsEq s (ty.shift 1 0) (a.shift 1 0) (.var 0))
  .substS s ty motive b c e2 e1

/-- Dependent congruence (`ap`) for a type family `B` open in variable `0 : A`:
    given `e : ObsEq ds A a1 a2`, builds `ObsEq cs.sortOf (Sort cs) (B.subst 0 a1) (B.subst 0 a2)`. -/
def obsCongFam (ds cs : USort) (A B a1 a2 e : Term) : Term :=
  let sortCs := .sort cs
  let sortOfCs := cs.sortOf
  let b1 := B.subst 0 a1
  let motive := .lam "z" A (.obsEq sortOfCs sortCs (b1.shift 1 0) B)
  .substS ds A motive a1 a2 e (.refl sortOfCs sortCs b1)

/-- Transport along `eq : A1 ~ A2` where `s` is the sort of `A1, A2`:
    - if `s = .sprop`, uses `(fst eq) val` (since `ObsEq (Type 0) SProp A1 A2 ↦ (A1 → A2) ∧ (A2 → A1)`);
    - if `s = .type u`, uses `cast u A1 A2 eq val`. -/
def transportSort (s : USort) (fromTy toTy eq val : Term) : Term :=
  match s with
  | .sprop => .app (.fst eq) val
  | .type u => .cast u fromTy toTy eq val

/-- Canonical type-former tag for structural OTT type-equality discrimination in `Type u`. -/
inductive TypeHeadTag where
  | sort
  | ulift
  | pi
  | sigma
  | unit
  | empty
  | bool
  | wType
  | quot
  deriving DecidableEq, Repr, BEq

def typeHeadTag? : Term → Option TypeHeadTag
  | .sort _ => some .sort
  | .ulift _ _ _ => some .ulift
  | .pi _ _ _ _ _ => some .pi
  | .sigma _ _ _ _ _ => some .sigma
  | .unit => some .unit
  | .empty => some .empty
  | .bool => some .bool
  | .wType _ _ _ => some .wType
  | .quot _ _ _ _ => some .quot
  | _ => none

-- ==================== Canonical OTT Reduction RHS Builders (Shared by Spec & Check) ====================

/-- RHS of `ObsEq (.type lu) (.pi nm ds cs A B) f g` (FunExt). -/
def obsEqPiValRHS (nm : String) (ds cs : USort) (A B f g : Term) : Term :=
  .pi nm ds .sprop A (.obsEq cs B (.app (f.shift 1 0) (.var 0)) (.app (g.shift 1 0) (.var 0)))

/-- RHS of `ObsEq (.type lu) (.sigma nm fs ss A B) p q`. -/
def obsEqSigmaValRHS (fs ss : USort) (A B p q : Term) : Term :=
  let e1 := .obsEq fs A (.fst p) (.fst q)
  match ss with
  | .sprop => e1
  | .type su =>
    let b1 := B.subst 0 (.fst p)
    let b2 := B.subst 0 (.fst q)
    let tyEq := obsCongFam fs (.type su) (A.shift 1 0) (B.shift 1 1)
      ((Term.fst p).shift 1 0) ((Term.fst q).shift 1 0) (.var 0)
    let e2 := .obsEq (.type su) (b2.shift 1 0)
      (.cast su (b1.shift 1 0) (b2.shift 1 0) tyEq ((Term.snd p).shift 1 0))
      ((Term.snd q).shift 1 0)
    .sigma "e" .sprop .sprop e1 e2

/-- RHS of `ObsEq (.type lu) (.wType u A B) (.sup _ _ _ a1 f1) (.sup _ _ _ a2 f2)`. -/
def obsEqWValRHS (u : Level) (A B a1 f1 a2 f2 : Term) : Term :=
  let su := USort.type u
  let eA := .obsEq su A a1 a2
  let tyEq := obsCongFam su su (A.shift 1 0) (.app (B.shift 2 0) (.var 0))
    (a1.shift 1 0) (a2.shift 1 0) (.var 0)
  let wSh := (Term.wType u A B).shift 2 0
  let fEq :=
    .pi "b1" su .sprop (.app (B.shift 1 0) (a1.shift 1 0))
      (.obsEq su wSh
        (.app (f1.shift 2 0) (.var 0))
        (.app (f2.shift 2 0)
          (.cast u (.app (B.shift 2 0) (a1.shift 2 0)) (.app (B.shift 2 0) (a2.shift 2 0))
            (tyEq.shift 1 0) (.var 0))))
  .sigma "e" .sprop .sprop eA fEq

/-- RHS of `ObsEq (Type (u+1)) (Type u) (Π ds cs A1 B1) (Π ds cs A2 B2)` (contravariant `eA : A2 ~ A1`). -/
def obsEqPiTyRHS (ds cs : USort) (A1 B1 A2 B2 : Term) : Term :=
  let eA := .obsEq ds.sortOf (.sort ds) A2 A1
  let x1 := transportSort ds (A2.shift 2 0) (A1.shift 2 0) (.var 1) (.var 0)
  let eB :=
    .pi "x2" ds .sprop (A2.shift 1 0)
      (.obsEq cs.sortOf (.sort cs) ((B1.shift 2 1).subst 0 x1) (B2.shift 1 1))
  .sigma "e" .sprop .sprop eA eB

/-- RHS of `ObsEq (Type (u+1)) (Type u) (Σ fs ss A1 B1) (Σ fs ss A2 B2)` (covariant `eA : A1 ~ A2`). -/
def obsEqSigmaTyRHS (fs ss : USort) (A1 B1 A2 B2 : Term) : Term :=
  let eA := .obsEq fs.sortOf (.sort fs) A1 A2
  let x2 := transportSort fs (A1.shift 2 0) (A2.shift 2 0) (.var 1) (.var 0)
  let eB :=
    .pi "x1" fs .sprop (A1.shift 1 0)
      (.obsEq ss.sortOf (.sort ss) (B1.shift 1 1) ((B2.shift 2 1).subst 0 x2))
  .sigma "e" .sprop .sprop eA eB

/-- RHS of `ObsEq (Type (u+1)) (Type u) (W u1 A1 B1) (W u1 A2 B2)` (covariant `A1 ~ A2`, contravariant `B2 ~ B1`). -/
def obsEqWTyRHS (u1 : Level) (A1 B1 A2 B2 : Term) : Term :=
  let s1 := USort.type u1
  let s1' := USort.type (.succ u1)
  let eA := .obsEq s1' (.sort s1) A1 A2
  let a2 := .cast u1 (A1.shift 2 0) (A2.shift 2 0) (.var 1) (.var 0)
  let eB :=
    .pi "a1" s1 .sprop (A1.shift 1 0)
      (.obsEq s1' (.sort s1) (.app (B2.shift 2 0) a2) (.app (B1.shift 2 0) (.var 0)))
  .sigma "e" .sprop .sprop eA eB

/-- RHS of `ObsEq (Type (u+1)) (Type u) (Quot u1 A1 R1 E1) (Quot u1 A2 R2 E2)`. -/
def obsEqQuotTyRHS (u1 : Level) (A1 R1 A2 R2 : Term) : Term :=
  let s1 := USort.type u1
  let s1' := USort.type (.succ u1)
  let eA := .obsEq s1' (.sort s1) A1 A2
  let x2 := .cast u1 (A1.shift 3 0) (A2.shift 3 0) (.var 2) (.var 1)
  let y2 := .cast u1 (A1.shift 3 0) (A2.shift 3 0) (.var 2) (.var 0)
  let eR :=
    .pi "x1" s1 .sprop (A1.shift 1 0)
      (.pi "y1" s1 .sprop (A1.shift 2 0)
        (.obsEq (.type .zero) (.sort .sprop)
          (.app (.app (R1.shift 3 0) (.var 1)) (.var 0))
          (.app (.app (R2.shift 3 0) x2) y2)))
  .sigma "e" .sprop .sprop eA eR

/-- RHS of `Cast u (Π nm ds cs A1 B1) (Π _ ds cs A2 B2) eq f`. -/
def castPiRHS (nm : String) (ds cs : USort) (A1 B1 A2 B2 eq f : Term) : Term :=
  let x1 := transportSort ds (A2.shift 1 0) (A1.shift 1 0) (.fst (eq.shift 1 0)) (.var 0)
  let b1x1 := (B1.shift 1 1).subst 0 x1
  let b2x2 := B2
  let eBx := .app (.snd (eq.shift 1 0)) (.var 0)
  .lam nm A2 (transportSort cs b1x1 b2x2 eBx (.app (f.shift 1 0) x1))

/-- RHS of `Cast u (Σ nm fs ss A1 B1) (Σ _ fs ss A2 B2) eq p`. -/
def castSigmaRHS (nm : String) (fs ss : USort) (A1 B1 A2 B2 eq p : Term) : Term :=
  let a2 := transportSort fs A1 A2 (.fst eq) (.fst p)
  let b1a1 := B1.subst 0 (.fst p)
  let b2a2 := B2.subst 0 a2
  let eBa := .app (.snd eq) (.fst p)
  let b2 := transportSort ss b1a1 b2a2 eBa (.snd p)
  .pair a2 b2 (.sigma nm fs ss A2 B2)

/-- RHS of `Cast u (W u1 A1 B1) (W u2 A2 B2) eq (sup u3 A3 B3 a f)`. -/
def castWRHS (u u1 u2 : Level) (A1 B1 A2 B2 eq a f : Term) : Term :=
  let a2 := .cast u1 A1 A2 (.fst eq) a
  let b1 := .cast u1 (.app (B2.shift 1 0) (a2.shift 1 0)) (.app (B1.shift 1 0) (a.shift 1 0))
    (.app (.snd (eq.shift 1 0)) (a.shift 1 0)) (.var 0)
  let recVal := .cast u (.wType u1 (A1.shift 1 0) (B1.shift 1 0))
    (.wType u2 (A2.shift 1 0) (B2.shift 1 0)) (eq.shift 1 0) (.app (f.shift 1 0) b1)
  .sup u2 A2 B2 a2 (.lam "b2" (.app B2 a2) recVal)

/-- RHS of `Cast u (Quot u1 A1 R1 E1) (Quot u2 A2 R2 E2) eq (quotMk _ _ _ _ a)`. -/
def castQuotRHS (u1 u2 : Level) (A1 A2 R2 E2 eq a : Term) : Term :=
  .quotMk u2 A2 R2 E2 (.cast u1 A1 A2 (.fst eq) a)

/-- RHS of `wRec u A B ms motive step (sup _ _ _ a f)`. -/
def wRecSupRHS (u : Level) (A B : Term) (ms : USort) (motive step a f : Term) : Term :=
  let ih :=
    .lam "b" (.app B a)
      (.wRec u (A.shift 1 0) (B.shift 1 0) ms (motive.shift 1 0) (step.shift 1 0)
        (.app (f.shift 1 0) (.var 0)))
  .app (.app (.app step a) f) ih

/-- Type of equivalence-relation witness `IsEquiv u A R : SProp` for `A : Type u` and `R : A → A → SProp`. -/
def isEquivType (u : Level) (A R : Term) : Term :=
  let su := USort.type u
  let reflP :=
    .pi "x" su .sprop A
      (.app (.app (R.shift 1 0) (.var 0)) (.var 0))
  let symmP :=
    .pi "x" su .sprop A
      (.pi "y" su .sprop (A.shift 1 0)
        (.pi "_" .sprop .sprop (.app (.app (R.shift 2 0) (.var 1)) (.var 0))
          (.app (.app (R.shift 3 0) (.var 1)) (.var 2))))
  let transP :=
    .pi "x" su .sprop A
      (.pi "y" su .sprop (A.shift 1 0)
        (.pi "z" su .sprop (A.shift 2 0)
          (.pi "_" .sprop .sprop (.app (.app (R.shift 3 0) (.var 2)) (.var 1))
            (.pi "_" .sprop .sprop (.app (.app (R.shift 4 0) (.var 2)) (.var 1))
              (.app (.app (R.shift 5 0) (.var 4)) (.var 2))))))
  andS reflP (andS symmP transP)

/-- Type of `W`-recursor step function:
    `∀ (a : A) (f : B a → W u A B) (ih : ∀ (b : B a), motive (f b)), motive (sup u A B a f)`. -/
def wStepType (u : Level) (A B : Term) (ms : USort) (motive : Term) : Term :=
  let su := USort.type u
  let w0 := Term.wType u A B
  let w1 := w0.shift 1 0
  let fDom := Term.pi "b" su su (.app (B.shift 1 0) (.var 0)) (w1.shift 1 0)
  let ihDom :=
    Term.pi "b" su ms (.app (B.shift 2 0) (.var 1))
      (.app (motive.shift 3 0) (.app (.var 1) (.var 0)))
  let ret :=
    Term.app (motive.shift 3 0)
      (.sup u (A.shift 3 0) (B.shift 3 0) (.var 2) (.var 1))
  .pi "a" su (USort.piSort su (USort.piSort (USort.piSort su ms) ms)) A
    (.pi "f" su (USort.piSort (USort.piSort su ms) ms) fDom
      (.pi "ih" (USort.piSort su ms) ms ihDom ret))

/-- Type of `QuotRec` `onMk` branch: `∀ (x : A), motive (quotMk u A R E x)`. -/
def quotOnMkType (u : Level) (A R E : Term) (ms : USort) (motive : Term) : Term :=
  .pi "x" (.type u) ms A
    (.app (motive.shift 1 0)
      (.quotMk u (A.shift 1 0) (R.shift 1 0) (E.shift 1 0) (.var 0)))

/-- Type of `QuotRec` `resp` proof:
    - if `ms = .sprop`, `UnitS` (trivial by proof irrelevance);
    - if `ms = .type ml`,
      `∀ (x y : A) (r : R x y), ObsEq (Type ml) (motive (quotMk y)) (cast ml (motive (quotMk x)) (motive (quotMk y)) (ap motive r) (onMk x)) (onMk y)`. -/
def quotRespType (u : Level) (A R E : Term) (ms : USort) (motive onMk : Term) : Term :=
  match ms with
  | .sprop => .unitS
  | .type ml =>
    let su := USort.type u
    let q3 := Term.quot u (A.shift 3 0) (R.shift 3 0) (E.shift 3 0)
    let qx := Term.quotMk u (A.shift 3 0) (R.shift 3 0) (E.shift 3 0) (.var 2)
    let qy := Term.quotMk u (A.shift 3 0) (R.shift 3 0) (E.shift 3 0) (.var 1)
    let mx := Term.app (motive.shift 3 0) qx
    let my := Term.app (motive.shift 3 0) qy
    -- Since `ObsEq (Type u) (Quot u A R E) (quotMk x) (quotMk y)` reduces to `R x y`,
    -- `var 0 : R x y` has type convertible to `ObsEq (Type u) q3 qx qy`!
    let eqTyMotive :=
      Term.lam "q" q3
        (.obsEq (.type (.succ ml)) (.sort (.type ml)) (mx.shift 1 0) (.app (motive.shift 4 0) (.var 0)))
    let tyEq :=
      Term.substS su q3 eqTyMotive qx qy (.var 0)
        (.refl (.type (.succ ml)) (.sort (.type ml)) mx)
    let body :=
      Term.obsEq (.type ml) my
        (.cast ml mx my tyEq (.app (onMk.shift 3 0) (.var 2)))
        (.app (onMk.shift 3 0) (.var 1))
    .pi "x" su .sprop A
      (.pi "y" su .sprop (A.shift 1 0)
        (.pi "r" .sprop .sprop (.app (.app (R.shift 2 0) (.var 1)) (.var 0)) body))

end Term

-- ==================== Global Environment (Minimal Append-Only: Axioms + Defs/Theorems) ====================

/-- A validated top-level declaration in `Env`. No `InductiveDecl` in kernel! -/
inductive Decl where
  | axiomDecl (univParams : List String) (ty : Term) (isNoncomp : Bool)
  | defDecl (univParams : List String) (ty body : Term) (isTheorem isNoncomp : Bool)
  deriving Repr

/-- Raw top-level declaration before validation (parsed from `.alecore`). -/
inductive RawDecl where
  | axiomDecl (name : String) (univParams : List String) (ty : Term) (isNoncomp : Bool)
  | defDecl (name : String) (univParams : List String) (ty body : Term) (isTheorem isNoncomp : Bool)
  deriving Repr

abbrev Env := List (String × Decl)

namespace Env

def empty : Env := []

def lookup (env : Env) (name : String) : Option Decl :=
  match env.find? (fun (k, _) => k == name) with
  | some (_, d) => some d
  | none => none

def isNoncomputable (env : Env) (name : String) : Bool :=
  match env.lookup name with
  | some (.axiomDecl _ _ nc) => nc
  | some (.defDecl _ _ _ _ nc) => nc
  | none => false

def declUnivParams : Decl → List String
  | .axiomDecl ups _ _ => ups
  | .defDecl ups _ _ _ _ => ups

def declType : Decl → Term
  | .axiomDecl _ ty _ => ty
  | .defDecl _ ty _ _ _ => ty

def levelMap (ups : List String) (ls : List Level) : List (String × Level) :=
  ups.zip ls

end Env

end Aletheia
