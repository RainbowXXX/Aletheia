import Aletheia.Proofs.OTTConsistency

namespace Aletheia.Proofs.ExecutableConsistency

open Aletheia
open Aletheia.Proofs
open Aletheia.Proofs.OTTModel

/-!
# Executable Consistency Bridge (`ExecutableConsistency.lean`)

Directly bridges the **executable** type checker (`Check.check`, `Check.infer`, `Check.checkType`,
`Check.isDefEq`, `Check.isDefEqNeu`, `Check.checkDecl`, `Check.checkDecls`) over both `Env.empty`
and monomorphic, axiom-free declaration sequences (`isSmallDecls`) into `HasTypeSmall` and therefore
into the real-term Tarski-OTT consistency and disjointness theorems of `OTTConsistency.lean`.

## Independent Computable Fragment Predicates (`isSmallTermIn`, `isSmallTerm`, `isSmallDecls`)
All fragment predicates are purely syntactic, total, and computable — they never reference
`HasTypeSmall`, `Check`, `WfEnv`, or consistency:
- `isSmallTermIn (names : List String) : Term → Bool` admits all closed-universe terms in the
  `{SProp, Type 0}` + `Type 0 : Type 1` core calculus whose constant references `.const c ls`
  are monomorphic (`ls = []`) and refer only to names in `names`.
- `isSmallTerm := isSmallTermIn []` is the empty-environment single-term fragment.
- `isSmallDecls : List RawDecl → Bool` admits monomorphic (`ups = []`), axiom-free declaration
  sequences with distinct names where every declaration's type (`isSmallTyIn`) and body
  (`isSmallTermIn`) only reference strictly earlier definitions.

Currently excluded from this fragment (tracked separately):
- user axioms (`.axiomDecl`),
- universe-polymorphic definitions (`ups ≠ []`),
- `ULift 0 1` and universes `Type u` with `u ≥ 1` as standalone terms,
- large `Σ` (e.g. `Σ (A : Type 0), A`),
- large elimination `boolRec` with `ms = Type 1` (proved separately on concrete `natTy`/`natZero` in `OTTConsistency.lean`).
-/

-- ==================== 1. Purely Syntactic Computable Fragment Predicates ====================

def isLevel0 (l : Level) : Bool :=
  level0 l == 0

def isLevel1 (l : Level) : Bool :=
  level0 l == 1

def isSmallSort0 : USort → Bool
  | .sprop => true
  | .type l => level0 l == 0

def isSmallSort1 : USort → Bool
  | .sprop => true
  | .type l => decide (level0 l ≤ 1)

def isSortType0 : Term → Bool
  | .sort (.type l) => level0 l == 0
  | _ => false

def isSortType1 : Term → Bool
  | .sort (.type l) => level0 l == 1
  | _ => false

/-- Purely syntactic, computable fragment predicate on `Aletheia.Term` allowing monomorphic
    references `.const name []` to previously declared definition names in `names`. -/
def isSmallTermIn (names : List String) : Term → Bool
  | .var _ => true
  | .const c ls => ls.isEmpty && names.contains c
  | .sort .sprop => true
  | .sort (.type _) => false
  | .ulift u v A => isLevel0 u && isLevel0 v && isSmallTermIn names A
  | .uliftMk u v A x => isLevel0 u && isLevel0 v && isSmallTermIn names A && isSmallTermIn names x
  | .uliftDown u v A x => isLevel0 u && isLevel0 v && isSmallTermIn names A && isSmallTermIn names x
  | .pi _ ds cs A B => isSmallSort0 ds && isSmallSort0 cs && isSmallTermIn names A && isSmallTermIn names B
  | .lam _ A body => (isSmallTermIn names A || isSortType0 A) && isSmallTermIn names body
  | .app f a => isSmallTermIn names f && isSmallTermIn names a
  | .sigma _ fs ss A B => isSmallSort0 fs && isSmallSort0 ss && isSmallTermIn names A && isSmallTermIn names B
  | .pair a b s => isSmallTermIn names a && isSmallTermIn names b && isSmallTermIn names s
  | .fst p => isSmallTermIn names p
  | .snd p => isSmallTermIn names p
  | .unitS | .ttS | .emptyS | .unit | .tt | .empty | .bool | .btrue | .bfalse => true
  | .exfalso A p => isSmallTermIn names A && isSmallTermIn names p
  | .unitRec ms m o sc => isSmallSort0 ms && isSmallTermIn names m && isSmallTermIn names o && isSmallTermIn names sc
  | .emptyRec ms m sc => isSmallSort0 ms && isSmallTermIn names m && isSmallTermIn names sc
  | .boolRec ms m onT onF sc =>
    isSmallSort0 ms && isSmallTermIn names m && isSmallTermIn names onT && isSmallTermIn names onF && isSmallTermIn names sc
  | .wType u A B => isLevel0 u && isSmallTermIn names A && isSmallTermIn names B
  | .sup u A B a f => isLevel0 u && isSmallTermIn names A && isSmallTermIn names B && isSmallTermIn names a && isSmallTermIn names f
  | .wRec u A B ms m st sc =>
    isLevel0 u && isSmallSort0 ms && isSmallTermIn names A && isSmallTermIn names B &&
    isSmallTermIn names m && isSmallTermIn names st && isSmallTermIn names sc
  | .quot u A R E => isLevel0 u && isSmallTermIn names A && isSmallTermIn names R && isSmallTermIn names E
  | .quotMk u A R E a =>
    isLevel0 u && isSmallTermIn names A && isSmallTermIn names R && isSmallTermIn names E && isSmallTermIn names a
  | .quotRec u A R E ms m o rp sc =>
    isLevel0 u && isSmallSort0 ms && isSmallTermIn names A && isSmallTermIn names R && isSmallTermIn names E &&
    isSmallTermIn names m && isSmallTermIn names o && isSmallTermIn names rp && isSmallTermIn names sc
  | .obsEq s A l r =>
    ((isSmallSort0 s && isSmallTermIn names A) ||
     (match s with | .type l1 => isLevel1 l1 && isSortType0 A | .sprop => false)) &&
    isSmallTermIn names l && isSmallTermIn names r
  | .refl s A a =>
    ((isSmallSort0 s && isSmallTermIn names A) ||
     (match s with | .type l1 => isLevel1 l1 && isSortType0 A | .sprop => false)) &&
    isSmallTermIn names a
  | .substS s A P a b e p =>
    ((isSmallSort0 s && isSmallTermIn names A) ||
     (match s with | .type l1 => isLevel1 l1 && isSortType0 A | .sprop => false)) &&
    isSmallTermIn names P && isSmallTermIn names a && isSmallTermIn names b && isSmallTermIn names e && isSmallTermIn names p
  | .cast u A B e v => isLevel0 u && isSmallTermIn names A && isSmallTermIn names B && isSmallTermIn names e && isSmallTermIn names v
  | .castRefl u A e v => isLevel0 u && isSmallTermIn names A && isSmallTermIn names e && isSmallTermIn names v

/-- Valid binder domain in the small fragment relative to `names`. -/
def isSmallDomIn (names : List String) (A : Term) : Bool :=
  isSmallTermIn names A || isSortType0 A

/-- Types synthesizable from `isSmallTermIn names` (including `Type 0` and type families `A → Type 0`). -/
def isSmallTyIn (names : List String) : Term → Bool
  | .sort (.type l) => isLevel0 l
  | .pi _ ds cs A B =>
    ((isSmallSort0 ds && isSmallTermIn names A) ||
     (match ds with | .type l => isLevel1 l && isSortType0 A | .sprop => false)) &&
    isSmallSort1 cs && isSmallTyIn names B
  | t => isSmallTermIn names t

/-- Types allowed as the `A` argument to `Check.isDefEq` / `Check.check` (includes `Type 1`). -/
def isSmallDefEqTyIn (names : List String) (A : Term) : Bool :=
  isSmallTyIn names A || isSortType1 A

/-- Context well-formedness in the syntactic fragment relative to `names`. -/
def isSmallCtxIn (names : List String) (Γ : Ctx) : Bool :=
  Γ.all (isSmallDomIn names)

/-- Empty-environment specialization: purely syntactic fragment predicate with no `.const` references. -/
def isSmallTerm (t : Term) : Bool := isSmallTermIn [] t

/-- Empty-environment specialization of `isSmallDomIn`. -/
def isSmallDom (A : Term) : Bool := isSmallDomIn [] A

/-- Empty-environment specialization of `isSmallTyIn`. -/
def isSmallTy (t : Term) : Bool := isSmallTyIn [] t

/-- Empty-environment specialization of `isSmallDefEqTyIn`. -/
def isSmallDefEqTy (A : Term) : Bool := isSmallDefEqTyIn [] A

/-- Empty-environment specialization of `isSmallCtxIn`. -/
def isSmallCtx (Γ : Ctx) : Bool := isSmallCtxIn [] Γ

/-- List of declaration names currently defined in a global environment `env`. -/
def envNames (env : Env) : List String :=
  env.map Prod.fst

/-- Purely syntactic, computable admission predicate for a single monomorphic, axiom-free
    definition referencing only previously declared names in `allowed`. -/
def isSmallDecl (allowed : List String) : RawDecl → Bool
  | .axiomDecl _ _ _ _ => false
  | .defDecl name ups ty body _ _ =>
    !allowed.contains name &&
    ups.isEmpty &&
    isSmallTyIn allowed ty &&
    isSmallTermIn allowed body

/-- Left-to-right syntactic check of a monomorphic, axiom-free declaration list with
    strictly forward-scoped constant references. -/
def isSmallDeclsAux (allowed : List String) : List RawDecl → Bool
  | [] => true
  | d :: ds =>
    match d with
    | .axiomDecl _ _ _ _ => false
    | .defDecl name ups ty body _ _ =>
      !allowed.contains name &&
      ups.isEmpty &&
      isSmallTyIn allowed ty &&
      isSmallTermIn allowed body &&
      isSmallDeclsAux (name :: allowed) ds

/-- Purely syntactic, computable fragment predicate for multi-declaration `Check.checkDecls`
    inputs starting from the empty global scope `[]`. -/
def isSmallDecls (ds : List RawDecl) : Bool :=
  isSmallDeclsAux [] ds

-- ==================== 2. Basic Bridges Between Bool & Prop Predicates ====================

private theorem level0_succ (l : Level) : level0 (.succ l) = level0 l + 1 := rfl

private theorem isSmallSort0_sprop : isSmallSort0 .sprop = true := rfl

private theorem isSmallSort0_type0 : isSmallSort0 .type0 = true := rfl

private theorem isSmallSort1_type0 : isSmallSort1 (.type .zero) = true := rfl

private theorem isSmallSort0_of_isLevel0 {u : Level} (h : isLevel0 u = true) :
    isSmallSort0 (.type u) = true := by
  simpa [isSmallSort0, isLevel0] using h

section WithNames

variable {names : List String}

private theorem isSmallCtx_cons {D : Term} {Γ : Ctx}
    (hD : isSmallDomIn names D = true) (hΓ : isSmallCtxIn names Γ = true) : isSmallCtxIn names (D :: Γ) = true := by
  simp only [isSmallCtxIn, List.all_cons, Bool.and_eq_true]
  exact ⟨hD, hΓ⟩

private theorem isLevel0_iff (l : Level) : isLevel0 l = true ↔ level0 l = 0 := by
  simp [isLevel0]

private theorem isLevel1_iff (l : Level) : isLevel1 l = true ↔ level0 l = 1 := by
  simp [isLevel1]

private theorem isSmallSort0_iff (s : USort) : isSmallSort0 s = true ↔ SmallSort0 s := by
  cases s with
  | sprop => simp [isSmallSort0, SmallSort0]
  | type l => simp [isSmallSort0, SmallSort0]

private theorem isSmallSort1_iff (s : USort) : isSmallSort1 s = true ↔ SmallSort1 s := by
  cases s with
  | sprop => simp [isSmallSort1, SmallSort1]
  | type l => simp [isSmallSort1, SmallSort1]

private theorem isSmallSort0_to_1 {s : USort} (h : isSmallSort0 s = true) : isSmallSort1 s = true := by
  cases s with
  | sprop => rfl
  | type l =>
    simp [isSmallSort0] at h
    simp [isSmallSort1, h]

private theorem isSmallSort0_sortOf_is1 {s : USort} (h : isSmallSort0 s = true) :
    isSmallSort1 s.sortOf = true := by
  cases s with
  | sprop => simp [USort.sortOf, isSmallSort1, level0, Level.eval]
  | type l =>
    simp [isSmallSort0] at h
    simp [USort.sortOf, isSmallSort1, level0, Level.eval] at *
    omega

private theorem isSmallSort1_piSort {ds cs : USort}
    (hds : isSmallSort1 ds = true) (hcs : isSmallSort1 cs = true) :
    isSmallSort1 (USort.piSort ds cs) = true := by
  cases ds <;> cases cs
  · rfl
  · exact hcs
  · rfl
  · simp only [USort.piSort, isSmallSort1, decide_eq_true_eq, level0_mkMax, Nat.max_def] at *
    split <;> omega

private theorem isSmallSort0_piSort {ds cs : USort}
    (hds : isSmallSort0 ds = true) (hcs : isSmallSort0 cs = true) :
    isSmallSort0 (USort.piSort ds cs) = true := by
  cases ds <;> cases cs
  · rfl
  · exact hcs
  · rfl
  · simp only [USort.piSort, isSmallSort0, beq_iff_eq, level0_mkMax, Nat.max_def] at *
    split <;> omega

private theorem isSmallSort0_sigmaSort {fs ss : USort}
    (hfs : isSmallSort0 fs = true) (hss : isSmallSort0 ss = true) :
    isSmallSort0 (USort.sigmaSort fs ss) = true := by
  cases fs <;> cases ss
  · rfl
  · exact hss
  · exact hfs
  · simp only [USort.sigmaSort, isSmallSort0, beq_iff_eq, level0_mkMax, Nat.max_def] at *
    split <;> omega

private theorem isSmallTerm_to_dom {t : Term} (h : isSmallTermIn names t = true) : isSmallDomIn names t = true := by
  simp [isSmallDomIn, h]

private theorem isSortType0_to_dom {t : Term} (h : isSortType0 t = true) : isSmallDomIn names t = true := by
  simp [isSmallDomIn, h]

private theorem isSmallTerm_to_ty {t : Term} (h : isSmallTermIn names t = true) : isSmallTyIn names t = true := by
  cases t with
  | sort s =>
    cases s with
    | sprop => exact h
    | type _ => simp [isSmallTermIn] at h
  | pi nm ds cs A B =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h
    simp only [isSmallTyIn, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨⟨Or.inl ⟨h.1.1.1, h.1.2⟩, isSmallSort0_to_1 h.1.1.2⟩, isSmallTerm_to_ty h.2⟩
  | _ => exact h

private theorem isSmallDom_to_ty {t : Term} (h : isSmallDomIn names t = true) : isSmallTyIn names t = true := by
  simp only [isSmallDomIn, Bool.or_eq_true] at h
  rcases h with h | h
  · exact isSmallTerm_to_ty h
  · cases t with
    | sort s =>
      cases s with
      | sprop => simp [isSortType0] at h
      | type l => simpa [isSortType0, isSmallTyIn, isLevel0] using h
    | _ => simp [isSortType0] at h

private theorem isSmallTy_to_defEqTy {t : Term} (h : isSmallTyIn names t = true) : isSmallDefEqTyIn names t = true := by
  simp [isSmallDefEqTyIn, h]

private theorem isSmallSort1_defEqTy_sort {s : USort} (h : isSmallSort1 s = true) :
    isSmallDefEqTyIn names (.sort s) = true := by
  cases s with
  | sprop => rfl
  | type l =>
    simp only [isSmallSort1, decide_eq_true_eq] at h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
    · simp [isSmallDefEqTyIn, isSmallTyIn, isLevel0, h0]
    · simp [isSmallDefEqTyIn, isSortType1, h1]

private theorem isSmallSort0_ty_sort {s : USort} (h : isSmallSort0 s = true) :
    isSmallTyIn names (.sort s) = true := by
  cases s with
  | sprop => rfl
  | type l => simpa [isSmallSort0, isSmallTyIn, isLevel0] using h

private theorem isSmallSort0_eqv {s1 s2 : USort} (h1 : isSmallSort0 s1 = true)
    (heq : s1.eqv s2 = true) : isSmallSort0 s2 = true := by
  cases s1 <;> cases s2
  · rfl
  · simp [USort.eqv] at heq
  · simp [USort.eqv] at heq
  · simp only [USort.eqv] at heq
    simp only [isSmallSort0, beq_iff_eq] at *
    rw [← level0_eq_of_eqv heq]; exact h1

private theorem isSmallSort1_eqv {s1 s2 : USort} (h1 : isSmallSort1 s1 = true)
    (heq : s1.eqv s2 = true) : isSmallSort1 s2 = true := by
  cases s1 <;> cases s2
  · rfl
  · simp [USort.eqv] at heq
  · simp [USort.eqv] at heq
  · simp only [USort.eqv] at heq
    simp only [isSmallSort1, decide_eq_true_eq] at *
    rw [← level0_eq_of_eqv heq]; exact h1

private theorem isSmallCtx_lookup {Γ : Ctx} {ix : Ix} {A : Term}
    (hΓ : isSmallCtxIn names Γ = true) (hlk : Γ[ix]? = some A) : isSmallDomIn names A = true := by
  induction Γ generalizing ix with
  | nil => simp at hlk
  | cons B rest ih =>
    simp only [isSmallCtxIn, List.all_cons, Bool.and_eq_true] at hΓ
    cases ix with
    | zero => simp at hlk; subst hlk; exact hΓ.1
    | succ k => simp at hlk; exact ih hΓ.2 hlk

-- ==================== 3. Closure Under `mapTerm`, `shift`, `subst`, and Macros ====================

private theorem isSortType0_mapTerm_id {onVar : Ix → Nat → Term} {d : Nat} {t : Term}
    (ht : isSortType0 t = true) : isSortType0 (Term.mapTerm onVar id d t) = true := by
  cases t with
  | sort s => cases s with | sprop => simp [isSortType0] at ht | type l => simpa [Term.mapTerm, Term.mapSort] using ht
  | _ => simp [isSortType0] at ht

private theorem isSmallTerm_mapTerm_id {onVar : Ix → Nat → Term}
    (hVar : ∀ i d, isSmallTermIn names (onVar i d) = true) :
    ∀ {d : Nat} {t : Term}, isSmallTermIn names t = true → isSmallTermIn names (Term.mapTerm onVar id d t) = true := by
  intro d t
  induction t generalizing d with
  | var i => intro _; exact hVar i d
  | const _ _ => intro h; simpa [Term.mapTerm] using h
  | sort s =>
    cases s with
    | sprop => intro _; rfl
    | type _ => intro h; cases h
  | ulift u v A ih =>
    intro h; simp only [isSmallTermIn, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩
  | uliftMk u v A x ihA ihx =>
    intro h; simp only [isSmallTermIn, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, ihA h.1.2⟩, ihx h.2⟩
  | uliftDown u v A x ihA ihx =>
    intro h; simp only [isSmallTermIn, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, ihA h.1.2⟩, ihx h.2⟩
  | pi nm ds cs A B ihA ihB =>
    intro h; simp only [isSmallTermIn, Term.mapTerm, Bool.and_eq_true] at h ⊢
    have hds : Term.mapSort id ds = ds := by cases ds <;> rfl
    have hcs : Term.mapSort id cs = cs := by cases cs <;> rfl
    rw [hds, hcs]; exact ⟨⟨h.1.1, ihA h.1.2⟩, ihB h.2⟩
  | lam nm A body ihA ihB =>
    intro h; simp only [isSmallTermIn, Term.mapTerm, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨?_, ihB h.2⟩
    rcases h.1 with hA | hA
    · exact Or.inl (ihA hA)
    · exact Or.inr (isSortType0_mapTerm_id hA)
  | app f a ihf iha =>
    intro h; simp only [isSmallTermIn, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨ihf h.1, iha h.2⟩
  | sigma nm fs ss A B ihA ihB =>
    intro h; simp only [isSmallTermIn, Term.mapTerm, Bool.and_eq_true] at h ⊢
    have hfs : Term.mapSort id fs = fs := by cases fs <;> rfl
    have hss : Term.mapSort id ss = ss := by cases ss <;> rfl
    rw [hfs, hss]; exact ⟨⟨h.1.1, ihA h.1.2⟩, ihB h.2⟩
  | pair a b s iha ihb ihs =>
    intro h; simp only [isSmallTermIn, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iha h.1.1, ihb h.1.2⟩, ihs h.2⟩
  | fst p ih => intro h; exact ih h
  | snd p ih => intro h; exact ih h
  | unitS | ttS | emptyS | unit | tt | empty | bool | btrue | bfalse => intro _; rfl
  | exfalso A p ihA ihp =>
    intro h; simp only [isSmallTermIn, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨ihA h.1, ihp h.2⟩
  | unitRec ms m o sc ihm iho ihsc =>
    intro h; simp only [isSmallTermIn, Term.mapTerm, Bool.and_eq_true] at h ⊢
    have hms : Term.mapSort id ms = ms := by cases ms <;> rfl
    rw [hms]; exact ⟨⟨⟨h.1.1.1, ihm h.1.1.2⟩, iho h.1.2⟩, ihsc h.2⟩
  | emptyRec ms m sc ihm ihsc =>
    intro h; simp only [isSmallTermIn, Term.mapTerm, Bool.and_eq_true] at h ⊢
    have hms : Term.mapSort id ms = ms := by cases ms <;> rfl
    rw [hms]; exact ⟨⟨h.1.1, ihm h.1.2⟩, ihsc h.2⟩
  | boolRec ms m t f sc ihm iht ihf ihsc =>
    intro h; simp only [isSmallTermIn, Term.mapTerm, Bool.and_eq_true] at h ⊢
    have hms : Term.mapSort id ms = ms := by cases ms <;> rfl
    rw [hms]; exact ⟨⟨⟨⟨h.1.1.1.1, ihm h.1.1.1.2⟩, iht h.1.1.2⟩, ihf h.1.2⟩, ihsc h.2⟩
  | wType u A B ihA ihB =>
    intro h; simp only [isSmallTermIn, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, ihA h.1.2⟩, ihB h.2⟩
  | sup u A B a f ihA ihB iha ihf =>
    intro h; simp only [isSmallTermIn, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨h.1.1.1.1, ihA h.1.1.1.2⟩, ihB h.1.1.2⟩, iha h.1.2⟩, ihf h.2⟩
  | wRec u A B ms m st sc ihA ihB ihm ihst ihsc =>
    intro h; simp only [isSmallTermIn, Term.mapTerm, Bool.and_eq_true] at h ⊢
    have hms : Term.mapSort id ms = ms := by cases ms <;> rfl
    rw [hms]; exact ⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2⟩, ihA h.1.1.1.1.2⟩, ihB h.1.1.1.2⟩, ihm h.1.1.2⟩, ihst h.1.2⟩, ihsc h.2⟩
  | quot u A R E ihA ihR ihE =>
    intro h; simp only [isSmallTermIn, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.1, ihA h.1.1.2⟩, ihR h.1.2⟩, ihE h.2⟩
  | quotMk u A R E a ihA ihR ihE iha =>
    intro h; simp only [isSmallTermIn, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨h.1.1.1.1, ihA h.1.1.1.2⟩, ihR h.1.1.2⟩, ihE h.1.2⟩, iha h.2⟩
  | quotRec u A R E ms m o rp sc ihA ihR ihE ihm iho ihrp ihsc =>
    intro h; simp only [isSmallTermIn, Term.mapTerm, Bool.and_eq_true] at h ⊢
    have hms : Term.mapSort id ms = ms := by cases ms <;> rfl
    rw [hms]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2⟩, ihA h.1.1.1.1.1.1.2⟩, ihR h.1.1.1.1.1.2⟩,
      ihE h.1.1.1.1.2⟩, ihm h.1.1.1.2⟩, iho h.1.1.2⟩, ihrp h.1.2⟩, ihsc h.2⟩
  | obsEq s A l r ihA ihl ihr =>
    intro h; simp only [isSmallTermIn, Term.mapTerm, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    have hs : Term.mapSort id s = s := by cases s <;> rfl
    rw [hs]
    refine ⟨⟨?_, ihl h.1.2⟩, ihr h.2⟩
    rcases h.1.1 with ⟨hs0, hA⟩ | h1
    · exact Or.inl ⟨hs0, ihA hA⟩
    · refine Or.inr ?_
      cases s with
      | sprop => cases h1
      | type l1 =>
        simp only [Bool.and_eq_true] at h1 ⊢
        exact ⟨h1.1, isSortType0_mapTerm_id h1.2⟩
  | refl s A a ihA iha =>
    intro h; simp only [isSmallTermIn, Term.mapTerm, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    have hs : Term.mapSort id s = s := by cases s <;> rfl
    rw [hs]
    refine ⟨?_, iha h.2⟩
    rcases h.1 with ⟨hs0, hA⟩ | h1
    · exact Or.inl ⟨hs0, ihA hA⟩
    · refine Or.inr ?_
      cases s with
      | sprop => cases h1
      | type l1 =>
        simp only [Bool.and_eq_true] at h1 ⊢
        exact ⟨h1.1, isSortType0_mapTerm_id h1.2⟩
  | substS s A P a b e p ihA ihP iha ihb ihe ihp =>
    intro h; simp only [isSmallTermIn, Term.mapTerm, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    have hs : Term.mapSort id s = s := by cases s <;> rfl
    rw [hs]
    refine ⟨⟨⟨⟨⟨?_, ihP h.1.1.1.1.2⟩, iha h.1.1.1.2⟩, ihb h.1.1.2⟩, ihe h.1.2⟩, ihp h.2⟩
    rcases h.1.1.1.1.1 with ⟨hs0, hA⟩ | h1
    · exact Or.inl ⟨hs0, ihA hA⟩
    · refine Or.inr ?_
      cases s with
      | sprop => cases h1
      | type l1 =>
        simp only [Bool.and_eq_true] at h1 ⊢
        exact ⟨h1.1, isSortType0_mapTerm_id h1.2⟩
  | cast u A B e v ihA ihB ihe ihv =>
    intro h; simp only [isSmallTermIn, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨h.1.1.1.1, ihA h.1.1.1.2⟩, ihB h.1.1.2⟩, ihe h.1.2⟩, ihv h.2⟩
  | castRefl u A e v ihA ihe ihv =>
    intro h; simp only [isSmallTermIn, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.1, ihA h.1.1.2⟩, ihe h.1.2⟩, ihv h.2⟩

private theorem isSmallTerm_shift {t : Term} (k c : Nat) (h : isSmallTermIn names t = true) :
    isSmallTermIn names (t.shift k c) = true := by
  unfold Term.shift
  split
  · exact h
  · exact isSmallTerm_mapTerm_id (fun i d => by split <;> rfl) h

private theorem isSmallTerm_subst {t val : Term} (ix : Nat)
    (ht : isSmallTermIn names t = true) (hv : isSmallTermIn names val = true) :
    isSmallTermIn names (t.subst ix val) = true := by
  unfold Term.subst
  exact isSmallTerm_mapTerm_id (fun i d => by
    dsimp only
    split
    · exact isSmallTerm_shift d 0 hv
    · split <;> rfl) ht

private theorem isSmallTy_mapTerm_id {onVar : Ix → Nat → Term}
    (hVar : ∀ i d, isSmallTermIn names (onVar i d) = true) :
    ∀ {d : Nat} {t : Term}, isSmallTyIn names t = true → isSmallTyIn names (Term.mapTerm onVar id d t) = true := by
  intro d t
  induction t generalizing d with
  | sort s =>
    cases s with
    | sprop => intro _; rfl
    | type l => intro h; simpa [Term.mapTerm, Term.mapSort, isSmallTyIn] using h
  | pi nm ds cs A B _ ihB =>
    intro h
    simp only [isSmallTyIn, Term.mapTerm, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    have hds : Term.mapSort id ds = ds := by cases ds <;> rfl
    have hcs : Term.mapSort id cs = cs := by cases cs <;> rfl
    rw [hds, hcs]
    refine ⟨⟨?_, h.1.2⟩, ihB h.2⟩
    rcases h.1.1 with ⟨hs0, hA⟩ | h1
    · exact Or.inl ⟨hs0, isSmallTerm_mapTerm_id hVar hA⟩
    · refine Or.inr ?_
      cases ds with
      | sprop => cases h1
      | type l =>
        simp only [Bool.and_eq_true] at h1 ⊢
        exact ⟨h1.1, isSortType0_mapTerm_id h1.2⟩
  | _ =>
    intro h
    exact isSmallTerm_to_ty (isSmallTerm_mapTerm_id hVar h)

private theorem isSmallTy_shift {t : Term} (k c : Nat) (h : isSmallTyIn names t = true) :
    isSmallTyIn names (t.shift k c) = true := by
  unfold Term.shift
  split
  · exact h
  · exact isSmallTy_mapTerm_id (fun i d => by split <;> rfl) h

private theorem isSmallTy_subst {t val : Term} (ix : Nat)
    (ht : isSmallTyIn names t = true) (hv : isSmallTermIn names val = true) :
    isSmallTyIn names (t.subst ix val) = true := by
  unfold Term.subst
  exact isSmallTy_mapTerm_id (fun i d => by
    dsimp only
    split
    · exact isSmallTerm_shift d 0 hv
    · split <;> rfl) ht

private theorem isSmallDom_shift {t : Term} (k c : Nat) (h : isSmallDomIn names t = true) :
    isSmallDomIn names (t.shift k c) = true := by
  simp only [isSmallDomIn, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact Or.inl (isSmallTerm_shift k c h)
  · cases t with
    | sort s =>
      cases s with
      | sprop => simp [isSortType0] at h
      | type l =>
        unfold Term.shift
        split
        · exact Or.inr h
        · exact Or.inr (isSortType0_mapTerm_id h)
    | _ => simp [isSortType0] at h

-- Canonical macro closure under `isSmallTerm`
private theorem isSmallTerm_andS {p q} (hp : isSmallTermIn names p = true) (hq : isSmallTermIn names q = true) :
    isSmallTermIn names (Term.andS p q) = true := by
  simp [Term.andS, isSmallTermIn, isSmallSort0, hp, isSmallTerm_shift 1 0 hq]

private theorem isSmallTerm_impS {p q} (hp : isSmallTermIn names p = true) (hq : isSmallTermIn names q = true) :
    isSmallTermIn names (Term.impS p q) = true := by
  simp [Term.impS, isSmallTermIn, isSmallSort0, hp, isSmallTerm_shift 1 0 hq]

private theorem isSmallTerm_transportSort {s f t e v}
    (hs : isSmallSort0 s = true) (hf : isSmallTermIn names f = true) (ht : isSmallTermIn names t = true)
    (he : isSmallTermIn names e = true) (hv : isSmallTermIn names v = true) :
    isSmallTermIn names (Term.transportSort s f t e v) = true := by
  cases s with
  | sprop => simp [Term.transportSort, isSmallTermIn, he, hv]
  | type l =>
    simp [isSmallSort0] at hs
    simp [Term.transportSort, isSmallTermIn, isLevel0, hs, hf, ht, he, hv]

private theorem isSmallTerm_obsCongFam {ds cs A B a1 a2 e}
    (hds : isSmallSort0 ds = true) (hcs : isSmallSort0 cs = true)
    (hA : isSmallTermIn names A = true) (hB : isSmallTermIn names B = true)
    (ha1 : isSmallTermIn names a1 = true) (ha2 : isSmallTermIn names a2 = true) (he : isSmallTermIn names e = true) :
    isSmallTermIn names (Term.obsCongFam ds cs A B a1 a2 e) = true := by
  unfold Term.obsCongFam
  have hb1 : isSmallTermIn names (B.subst 0 a1) = true := isSmallTerm_subst 0 hB ha1
  have hArg : ((isSmallSort0 cs.sortOf && isSmallTermIn names (.sort cs)) ||
      (match cs.sortOf with | .type l1 => isLevel1 l1 && isSortType0 (.sort cs) | .sprop => false)) = true := by
    cases cs with
    | sprop => simp [USort.sortOf, isSmallSort0, isSmallTermIn, level0, Level.eval]
    | type l =>
      simp [isSmallSort0] at hcs
      simp [USort.sortOf, isLevel1, isSortType0, level0_succ, hcs]
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hArg
  simp only [isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨Or.inl ⟨hds, hA⟩, ⟨Or.inl hA, ⟨⟨hArg, isSmallTerm_shift 1 0 hb1⟩, hB⟩⟩⟩, ha1⟩, ha2⟩, he⟩, ⟨hArg, hb1⟩⟩

private theorem isSmallTerm_obsEqPiValRHS {nm ds cs A B f g}
    (hds : isSmallSort0 ds = true) (hcs : isSmallSort0 cs = true)
    (hA : isSmallTermIn names A = true) (hB : isSmallTermIn names B = true)
    (hf : isSmallTermIn names f = true) (hg : isSmallTermIn names g = true) :
    isSmallTermIn names (Term.obsEqPiValRHS nm ds cs A B f g) = true := by
  simp [Term.obsEqPiValRHS, isSmallTermIn, isSmallSort0_sprop, hds, hcs, hA, hB,
    isSmallTerm_shift 1 0 hf, isSmallTerm_shift 1 0 hg]

private theorem isSmallTerm_obsEqSigmaValRHS {fs ss A B p q}
    (hfs : isSmallSort0 fs = true) (hss : isSmallSort0 ss = true)
    (hA : isSmallTermIn names A = true) (hB : isSmallTermIn names B = true)
    (hp : isSmallTermIn names p = true) (hq : isSmallTermIn names q = true) :
    isSmallTermIn names (Term.obsEqSigmaValRHS fs ss A B p q) = true := by
  unfold Term.obsEqSigmaValRHS
  cases ss with
  | sprop =>
    simp [isSmallTermIn, hfs, hA, hp, hq]
  | type su =>
    simp only [isSmallSort0, beq_iff_eq] at hss
    have hss0 : isSmallSort0 (.type su) = true := by simp [isSmallSort0, hss]
    have hsu0 : isLevel0 su = true := by simp [isLevel0, hss]
    have hb1 : isSmallTermIn names (B.subst 0 (.fst p)) = true := isSmallTerm_subst 0 hB hp
    have hb2 : isSmallTermIn names (B.subst 0 (.fst q)) = true := isSmallTerm_subst 0 hB hq
    have hCong : isSmallTermIn names (Term.obsCongFam fs (.type su) (A.shift 1 0) (B.shift 1 1)
        ((Term.fst p).shift 1 0) ((Term.fst q).shift 1 0) (.var 0)) = true :=
      isSmallTerm_obsCongFam hfs hss0
        (isSmallTerm_shift 1 0 hA) (isSmallTerm_shift 1 1 hB)
        (isSmallTerm_shift 1 0 hp) (isSmallTerm_shift 1 0 hq) rfl
    have hps : isSmallTermIn names ((Term.snd p).shift 1 0) = true := isSmallTerm_shift 1 0 hp
    have hqs : isSmallTermIn names ((Term.snd q).shift 1 0) = true := isSmallTerm_shift 1 0 hq
    simp [isSmallTermIn, isSmallSort0_sprop, hfs, hss0, hsu0, hA, hp, hq,
      isSmallTerm_shift 1 0 hb1, isSmallTerm_shift 1 0 hb2, hps, hqs, hCong]

private theorem isSmallTerm_obsEqWValRHS {u A B a1 f1 a2 f2}
    (hu : isLevel0 u = true) (hA : isSmallTermIn names A = true) (hB : isSmallTermIn names B = true)
    (ha1 : isSmallTermIn names a1 = true) (hf1 : isSmallTermIn names f1 = true)
    (ha2 : isSmallTermIn names a2 = true) (hf2 : isSmallTermIn names f2 = true) :
    isSmallTermIn names (Term.obsEqWValRHS u A B a1 f1 a2 f2) = true := by
  unfold Term.obsEqWValRHS
  have hu0 : level0 u = 0 := (isLevel0_iff u).mp hu
  have hsu : isSmallSort0 (.type u) = true := by simp [isSmallSort0, hu0]
  have hCong : isSmallTermIn names (Term.obsCongFam (.type u) (.type u) (A.shift 1 0)
      (.app (B.shift 2 0) (.var 0)) (a1.shift 1 0) (a2.shift 1 0) (.var 0)) = true :=
    isSmallTerm_obsCongFam hsu hsu (isSmallTerm_shift 1 0 hA)
      (by simp [isSmallTermIn, isSmallTerm_shift 2 0 hB])
      (isSmallTerm_shift 1 0 ha1) (isSmallTerm_shift 1 0 ha2) rfl
  have hwSh : isSmallTermIn names ((Term.wType u A B).shift 2 0) = true :=
    isSmallTerm_shift 2 0 (by simp [isSmallTermIn, hu, hA, hB])
  simp [isSmallTermIn, isSmallSort0_sprop, hsu, hu, hA, ha1, ha2, hwSh,
    isSmallTerm_shift 1 0 hB, isSmallTerm_shift 1 0 ha1,
    isSmallTerm_shift 2 0 hf1, isSmallTerm_shift 2 0 hf2,
    isSmallTerm_shift 2 0 hB, isSmallTerm_shift 2 0 ha1, isSmallTerm_shift 2 0 ha2,
    isSmallTerm_shift 1 0 hCong]

private theorem isSmallTerm_obsEqPiTyRHS {ds cs A1 B1 A2 B2}
    (hds : isSmallSort0 ds = true) (hcs : isSmallSort0 cs = true)
    (hA1 : isSmallTermIn names A1 = true) (hB1 : isSmallTermIn names B1 = true)
    (hA2 : isSmallTermIn names A2 = true) (hB2 : isSmallTermIn names B2 = true) :
    isSmallTermIn names (Term.obsEqPiTyRHS ds cs A1 B1 A2 B2) = true := by
  unfold Term.obsEqPiTyRHS
  have hArgD : ((isSmallSort0 ds.sortOf && isSmallTermIn names (.sort ds)) ||
      (match ds.sortOf with | .type l1 => isLevel1 l1 && isSortType0 (.sort ds) | .sprop => false)) = true := by
    cases ds with
    | sprop => simp [USort.sortOf, isSmallSort0, isSmallTermIn, level0, Level.eval]
    | type l => simp [isSmallSort0] at hds; simp [USort.sortOf, isLevel1, isSortType0, level0_succ, hds]
  have hArgC : ((isSmallSort0 cs.sortOf && isSmallTermIn names (.sort cs)) ||
      (match cs.sortOf with | .type l1 => isLevel1 l1 && isSortType0 (.sort cs) | .sprop => false)) = true := by
    cases cs with
    | sprop => simp [USort.sortOf, isSmallSort0, isSmallTermIn, level0, Level.eval]
    | type l => simp [isSmallSort0] at hcs; simp [USort.sortOf, isLevel1, isSortType0, level0_succ, hcs]
  have hx1 : isSmallTermIn names (Term.transportSort ds (A2.shift 2 0) (A1.shift 2 0) (.var 1) (.var 0)) = true :=
    isSmallTerm_transportSort hds (isSmallTerm_shift 2 0 hA2) (isSmallTerm_shift 2 0 hA1) rfl rfl
  simp [isSmallTermIn, isSmallSort0_sprop, hds, hA1, hA2, hArgD, hArgC,
    isSmallTerm_shift 1 0 hA2, isSmallTerm_subst 0 (isSmallTerm_shift 2 1 hB1) hx1,
    isSmallTerm_shift 1 1 hB2]

private theorem isSmallTerm_obsEqSigmaTyRHS {fs ss A1 B1 A2 B2}
    (hfs : isSmallSort0 fs = true) (hss : isSmallSort0 ss = true)
    (hA1 : isSmallTermIn names A1 = true) (hB1 : isSmallTermIn names B1 = true)
    (hA2 : isSmallTermIn names A2 = true) (hB2 : isSmallTermIn names B2 = true) :
    isSmallTermIn names (Term.obsEqSigmaTyRHS fs ss A1 B1 A2 B2) = true := by
  unfold Term.obsEqSigmaTyRHS
  have hArgF : ((isSmallSort0 fs.sortOf && isSmallTermIn names (.sort fs)) ||
      (match fs.sortOf with | .type l1 => isLevel1 l1 && isSortType0 (.sort fs) | .sprop => false)) = true := by
    cases fs with
    | sprop => simp [USort.sortOf, isSmallSort0, isSmallTermIn, level0, Level.eval]
    | type l => simp [isSmallSort0] at hfs; simp [USort.sortOf, isLevel1, isSortType0, level0_succ, hfs]
  have hArgS : ((isSmallSort0 ss.sortOf && isSmallTermIn names (.sort ss)) ||
      (match ss.sortOf with | .type l1 => isLevel1 l1 && isSortType0 (.sort ss) | .sprop => false)) = true := by
    cases ss with
    | sprop => simp [USort.sortOf, isSmallSort0, isSmallTermIn, level0, Level.eval]
    | type l => simp [isSmallSort0] at hss; simp [USort.sortOf, isLevel1, isSortType0, level0_succ, hss]
  have hx2 : isSmallTermIn names (Term.transportSort fs (A1.shift 2 0) (A2.shift 2 0) (.var 1) (.var 0)) = true :=
    isSmallTerm_transportSort hfs (isSmallTerm_shift 2 0 hA1) (isSmallTerm_shift 2 0 hA2) rfl rfl
  simp [isSmallTermIn, isSmallSort0_sprop, hfs, hA1, hA2, hArgF, hArgS,
    isSmallTerm_shift 1 0 hA1, isSmallTerm_shift 1 1 hB1,
    isSmallTerm_subst 0 (isSmallTerm_shift 2 1 hB2) hx2]

private theorem isSmallTerm_obsEqWTyRHS {u1 A1 B1 A2 B2}
    (hu1 : isLevel0 u1 = true) (hA1 : isSmallTermIn names A1 = true) (hB1 : isSmallTermIn names B1 = true)
    (hA2 : isSmallTermIn names A2 = true) (hB2 : isSmallTermIn names B2 = true) :
    isSmallTermIn names (Term.obsEqWTyRHS u1 A1 B1 A2 B2) = true := by
  unfold Term.obsEqWTyRHS
  have hu0 : level0 u1 = 0 := (isLevel0_iff u1).mp hu1
  have hu1' : isLevel1 (.succ u1) = true := by simp [isLevel1, level0_succ, hu0]
  have hsu : isSmallSort0 (.type u1) = true := by simp [isSmallSort0, hu0]
  have hst0 : isSortType0 (.sort (.type u1)) = true := by simp [isSortType0, hu0]
  simp [isSmallTermIn, isSmallSort0_sprop, hsu, hu1, hu1', hst0, hA1, hA2,
    isSmallTerm_shift 1 0 hA1, isSmallTerm_shift 2 0 hA1, isSmallTerm_shift 2 0 hA2,
    isSmallTerm_shift 2 0 hB1, isSmallTerm_shift 2 0 hB2]

private theorem isSmallTerm_obsEqQuotTyRHS {u1 A1 R1 A2 R2}
    (hu1 : isLevel0 u1 = true) (hA1 : isSmallTermIn names A1 = true) (hR1 : isSmallTermIn names R1 = true)
    (hA2 : isSmallTermIn names A2 = true) (hR2 : isSmallTermIn names R2 = true) :
    isSmallTermIn names (Term.obsEqQuotTyRHS u1 A1 R1 A2 R2) = true := by
  unfold Term.obsEqQuotTyRHS
  have hu0 : level0 u1 = 0 := (isLevel0_iff u1).mp hu1
  have hu1' : isLevel1 (.succ u1) = true := by simp [isLevel1, level0_succ, hu0]
  have hsu : isSmallSort0 (.type u1) = true := by simp [isSmallSort0, hu0]
  have hst0 : isSortType0 (.sort (.type u1)) = true := by simp [isSortType0, hu0]
  have hsz : isSmallSort0 (.type .zero) = true := rfl
  simp [isSmallTermIn, isSmallSort0_sprop, hsu, hsz, hu1, hu1', hst0, hA1, hA2,
    isSmallTerm_shift 1 0 hA1, isSmallTerm_shift 2 0 hA1, isSmallTerm_shift 3 0 hA1,
    isSmallTerm_shift 3 0 hA2, isSmallTerm_shift 3 0 hR1, isSmallTerm_shift 3 0 hR2]

private theorem isSmallTerm_castPiRHS {nm ds cs A1 B1 A2 B2 eq f}
    (hds : isSmallSort0 ds = true) (hcs : isSmallSort0 cs = true)
    (hA1 : isSmallTermIn names A1 = true) (hB1 : isSmallTermIn names B1 = true)
    (hA2 : isSmallTermIn names A2 = true) (hB2 : isSmallTermIn names B2 = true)
    (heq : isSmallTermIn names eq = true) (hf : isSmallTermIn names f = true) :
    isSmallTermIn names (Term.castPiRHS nm ds cs A1 B1 A2 B2 eq f) = true := by
  unfold Term.castPiRHS
  have hx1 : isSmallTermIn names (Term.transportSort ds (A2.shift 1 0) (A1.shift 1 0) (.fst (eq.shift 1 0)) (.var 0)) = true :=
    isSmallTerm_transportSort hds (isSmallTerm_shift 1 0 hA2) (isSmallTerm_shift 1 0 hA1)
      (isSmallTerm_shift 1 0 heq) rfl
  have hBody : isSmallTermIn names (Term.transportSort cs ((B1.shift 1 1).subst 0
      (Term.transportSort ds (A2.shift 1 0) (A1.shift 1 0) (.fst (eq.shift 1 0)) (.var 0))) B2
      (.app (.snd (eq.shift 1 0)) (.var 0))
      (.app (f.shift 1 0) (Term.transportSort ds (A2.shift 1 0) (A1.shift 1 0) (.fst (eq.shift 1 0)) (.var 0)))) = true :=
    isSmallTerm_transportSort hcs (isSmallTerm_subst 0 (isSmallTerm_shift 1 1 hB1) hx1) hB2
      (by simp [isSmallTermIn, isSmallTerm_shift 1 0 heq])
      (by simp [isSmallTermIn, isSmallTerm_shift 1 0 hf, hx1])
  simp [isSmallTermIn, hA2, hBody]

private theorem isSmallTerm_castSigmaRHS {nm fs ss A1 B1 A2 B2 eq p}
    (hfs : isSmallSort0 fs = true) (hss : isSmallSort0 ss = true)
    (hA1 : isSmallTermIn names A1 = true) (hB1 : isSmallTermIn names B1 = true)
    (hA2 : isSmallTermIn names A2 = true) (hB2 : isSmallTermIn names B2 = true)
    (heq : isSmallTermIn names eq = true) (hp : isSmallTermIn names p = true) :
    isSmallTermIn names (Term.castSigmaRHS nm fs ss A1 B1 A2 B2 eq p) = true := by
  unfold Term.castSigmaRHS
  have ha2 : isSmallTermIn names (Term.transportSort fs A1 A2 (.fst eq) (.fst p)) = true :=
    isSmallTerm_transportSort hfs hA1 hA2 heq hp
  have hb2 : isSmallTermIn names (Term.transportSort ss (B1.subst 0 (.fst p))
      (B2.subst 0 (Term.transportSort fs A1 A2 (.fst eq) (.fst p)))
      (.app (.snd eq) (.fst p)) (.snd p)) = true :=
    isSmallTerm_transportSort hss (isSmallTerm_subst 0 hB1 hp) (isSmallTerm_subst 0 hB2 ha2)
      (by simp [isSmallTermIn, heq, hp]) hp
  simp [isSmallTermIn, hfs, hss, hA2, hB2, ha2, hb2]

private theorem isSmallTerm_castWRHS {u u1 u2 A1 B1 A2 B2 eq a f}
    (hu : isLevel0 u = true) (hu1 : isLevel0 u1 = true) (hu2 : isLevel0 u2 = true)
    (hA1 : isSmallTermIn names A1 = true) (hB1 : isSmallTermIn names B1 = true)
    (hA2 : isSmallTermIn names A2 = true) (hB2 : isSmallTermIn names B2 = true)
    (heq : isSmallTermIn names eq = true) (ha : isSmallTermIn names a = true) (hf : isSmallTermIn names f = true) :
    isSmallTermIn names (Term.castWRHS u u1 u2 A1 B1 A2 B2 eq a f) = true := by
  unfold Term.castWRHS
  have ha2 : isSmallTermIn names (.cast u1 A1 A2 (.fst eq) a) = true := by
    simp [isSmallTermIn, hu1, hA1, hA2, heq, ha]
  simp [isSmallTermIn, hu, hu1, hu2, hA1, hA2, hB2, heq, ha,
    isSmallTerm_shift 1 0 hA1, isSmallTerm_shift 1 0 hB1,
    isSmallTerm_shift 1 0 hA2, isSmallTerm_shift 1 0 hB2,
    isSmallTerm_shift 1 0 heq, isSmallTerm_shift 1 0 ha, isSmallTerm_shift 1 0 hf,
    isSmallTerm_shift 1 0 ha2]

private theorem isSmallTerm_castQuotRHS {u1 u2 A1 A2 R2 E2 eq a}
    (hu1 : isLevel0 u1 = true) (hu2 : isLevel0 u2 = true)
    (hA1 : isSmallTermIn names A1 = true) (hA2 : isSmallTermIn names A2 = true)
    (hR2 : isSmallTermIn names R2 = true) (hE2 : isSmallTermIn names E2 = true)
    (heq : isSmallTermIn names eq = true) (ha : isSmallTermIn names a = true) :
    isSmallTermIn names (Term.castQuotRHS u1 u2 A1 A2 R2 E2 eq a) = true := by
  simp [Term.castQuotRHS, isSmallTermIn, hu1, hu2, hA1, hA2, hR2, hE2, heq, ha]

private theorem isSmallTerm_wRecSupRHS {u A B ms m st a f}
    (hu : isLevel0 u = true) (hms : isSmallSort0 ms = true)
    (hA : isSmallTermIn names A = true) (hB : isSmallTermIn names B = true)
    (hm : isSmallTermIn names m = true) (hst : isSmallTermIn names st = true)
    (ha : isSmallTermIn names a = true) (hf : isSmallTermIn names f = true) :
    isSmallTermIn names (Term.wRecSupRHS u A B ms m st a f) = true := by
  simp [Term.wRecSupRHS, isSmallTermIn, hu, hms, hB, hst, ha, hf,
    isSmallTerm_shift 1 0 hA, isSmallTerm_shift 1 0 hB,
    isSmallTerm_shift 1 0 hm, isSmallTerm_shift 1 0 hst, isSmallTerm_shift 1 0 hf]

private theorem isSmallTerm_isEquivType {u A R}
    (hu : isLevel0 u = true) (hA : isSmallTermIn names A = true) (hR : isSmallTermIn names R = true) :
    isSmallTermIn names (Term.isEquivType u A R) = true := by
  unfold Term.isEquivType
  have hu0 : level0 u = 0 := (isLevel0_iff u).mp hu
  refine isSmallTerm_andS ?_ (isSmallTerm_andS ?_ ?_)
  · simp [isSmallTermIn, isSmallSort0, hu0, hA, isSmallTerm_shift 1 0 hR]
  · simp [isSmallTermIn, isSmallSort0, hu0, hA, isSmallTerm_shift 1 0 hA,
      isSmallTerm_shift 2 0 hR, isSmallTerm_shift 3 0 hR]
  · simp [isSmallTermIn, isSmallSort0, hu0, hA, isSmallTerm_shift 1 0 hA, isSmallTerm_shift 2 0 hA,
      isSmallTerm_shift 3 0 hR, isSmallTerm_shift 4 0 hR, isSmallTerm_shift 5 0 hR]

private theorem isSmallTerm_wStepType {u A B ms m}
    (hu : isLevel0 u = true) (hms : isSmallSort0 ms = true)
    (hA : isSmallTermIn names A = true) (hB : isSmallTermIn names B = true) (hm : isSmallTermIn names m = true) :
    isSmallTermIn names (Term.wStepType u A B ms m) = true := by
  unfold Term.wStepType
  have hsu : isSmallSort0 (.type u) = true := by simpa [isSmallSort0, isLevel0] using hu
  have h1 : isSmallSort0 (USort.piSort (.type u) ms) = true := isSmallSort0_piSort hsu hms
  have h2 : isSmallSort0 (USort.piSort (USort.piSort (.type u) ms) ms) = true := isSmallSort0_piSort h1 hms
  have h3 : isSmallSort0 (USort.piSort (.type u) (USort.piSort (USort.piSort (.type u) ms) ms)) = true :=
    isSmallSort0_piSort hsu h2
  have hw0 : isSmallTermIn names (.wType u A B) = true := by simp [isSmallTermIn, hu, hA, hB]
  simp [isSmallTermIn, hsu, hms, h1, h2, h3, hu, hA,
    isSmallTerm_shift 1 0 hB, isSmallTerm_shift 1 0 (isSmallTerm_shift 1 0 hw0),
    isSmallTerm_shift 2 0 hB, isSmallTerm_shift 3 0 hm,
    isSmallTerm_shift 3 0 hA, isSmallTerm_shift 3 0 hB]

private theorem isSmallTerm_quotOnMkType {u A R E ms m}
    (hu : isLevel0 u = true) (hms : isSmallSort0 ms = true)
    (hA : isSmallTermIn names A = true) (hR : isSmallTermIn names R = true) (hE : isSmallTermIn names E = true)
    (hm : isSmallTermIn names m = true) :
    isSmallTermIn names (Term.quotOnMkType u A R E ms m) = true := by
  unfold Term.quotOnMkType
  have hsu : isSmallSort0 (.type u) = true := by simpa [isSmallSort0, isLevel0] using hu
  simp [isSmallTermIn, hsu, hms, hu, hA,
    isSmallTerm_shift 1 0 hm, isSmallTerm_shift 1 0 hA,
    isSmallTerm_shift 1 0 hR, isSmallTerm_shift 1 0 hE]

private theorem isSmallTerm_quotRespType {u A R E ms m onMk}
    (hu : isLevel0 u = true) (hms : isSmallSort0 ms = true)
    (hA : isSmallTermIn names A = true) (hR : isSmallTermIn names R = true) (hE : isSmallTermIn names E = true)
    (hm : isSmallTermIn names m = true) (ho : isSmallTermIn names onMk = true) :
    isSmallTermIn names (Term.quotRespType u A R E ms m onMk) = true := by
  unfold Term.quotRespType
  cases ms with
  | sprop => rfl
  | type ml =>
    simp only [isSmallSort0, beq_iff_eq] at hms
    have hu0 : level0 u = 0 := (isLevel0_iff u).mp hu
    have hsu : isSmallSort0 (.type u) = true := by simp [isSmallSort0, hu0]
    have hsml : isSmallSort0 (.type ml) = true := by simp [isSmallSort0, hms]
    have hml0 : isLevel0 ml = true := by simp [isLevel0, hms]
    have hml1 : isLevel1 (.succ ml) = true := by simp [isLevel1, level0_succ, hms]
    have hstml : isSortType0 (.sort (.type ml)) = true := by simp [isSortType0, hms]
    have hq3 : isSmallTermIn names (.quot u (A.shift 3 0) (R.shift 3 0) (E.shift 3 0)) = true := by
      simp [isSmallTermIn, hu, isSmallTerm_shift 3 0 hA, isSmallTerm_shift 3 0 hR, isSmallTerm_shift 3 0 hE]
    have hqx : isSmallTermIn names (.quotMk u (A.shift 3 0) (R.shift 3 0) (E.shift 3 0) (.var 2)) = true := by
      simp [isSmallTermIn, hu, isSmallTerm_shift 3 0 hA, isSmallTerm_shift 3 0 hR, isSmallTerm_shift 3 0 hE]
    have hqy : isSmallTermIn names (.quotMk u (A.shift 3 0) (R.shift 3 0) (E.shift 3 0) (.var 1)) = true := by
      simp [isSmallTermIn, hu, isSmallTerm_shift 3 0 hA, isSmallTerm_shift 3 0 hR, isSmallTerm_shift 3 0 hE]
    have hmx : isSmallTermIn names (.app (m.shift 3 0) (.quotMk u (A.shift 3 0) (R.shift 3 0) (E.shift 3 0) (.var 2))) = true := by
      simp [isSmallTermIn, hu, isSmallTerm_shift 3 0 hm, isSmallTerm_shift 3 0 hA, isSmallTerm_shift 3 0 hR, isSmallTerm_shift 3 0 hE]
    have hmy : isSmallTermIn names (.app (m.shift 3 0) (.quotMk u (A.shift 3 0) (R.shift 3 0) (E.shift 3 0) (.var 1))) = true := by
      simp [isSmallTermIn, hu, isSmallTerm_shift 3 0 hm, isSmallTerm_shift 3 0 hA, isSmallTerm_shift 3 0 hR, isSmallTerm_shift 3 0 hE]
    simp [isSmallTermIn, isSmallSort0_sprop, hsu, hsml, hu, hml0, hml1, hstml, hA,
      isSmallTerm_shift 1 0 hA, isSmallTerm_shift 2 0 hR, isSmallTerm_shift 1 0 hmx,
      isSmallTerm_shift 4 0 hm, isSmallTerm_shift 3 0 ho, isSmallTerm_shift 3 0 hm,
      isSmallTerm_shift 3 0 hA, isSmallTerm_shift 3 0 hR, isSmallTerm_shift 3 0 hE]


end WithNames

-- ==================== 3.5. Closedness, Delta-Expansion (`expandEnv`), and `WfSmallEnv` ====================

private theorem isSmallTermIn_mono {n1 n2 : List String}
    (hsub : ∀ c, n1.contains c = true → n2.contains c = true) :
    ∀ {t : Term}, isSmallTermIn n1 t = true → isSmallTermIn n2 t = true := by
  intro t
  induction t with
  | var _ | unitS | ttS | emptyS | unit | tt | empty | bool | btrue | bfalse => intro _; rfl
  | const c ls =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, hsub c h.2⟩
  | sort s => intro h; cases s <;> exact h
  | ulift _ _ _ ih =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih h.2⟩
  | uliftMk _ _ _ _ ihA ihx =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, ihA h.1.2⟩, ihx h.2⟩
  | uliftDown _ _ _ _ ihA ihx =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, ihA h.1.2⟩, ihx h.2⟩
  | pi _ _ _ _ _ ihA ihB =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, ihA h.1.2⟩, ihB h.2⟩
  | lam _ _ _ ihA ihB =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨h.1.elim (fun hA => Or.inl (ihA hA)) Or.inr, ihB h.2⟩
  | app _ _ ihf iha =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨ihf h.1, iha h.2⟩
  | sigma _ _ _ _ _ ihA ihB =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, ihA h.1.2⟩, ihB h.2⟩
  | pair _ _ _ iha ihb ihs =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨⟨iha h.1.1, ihb h.1.2⟩, ihs h.2⟩
  | fst _ ih | snd _ ih => exact ih
  | exfalso _ _ ihA ihp =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨ihA h.1, ihp h.2⟩
  | unitRec _ _ _ _ ihm iho ihsc =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨⟨⟨h.1.1.1, ihm h.1.1.2⟩, iho h.1.2⟩, ihsc h.2⟩
  | emptyRec _ _ _ ihm ihsc =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, ihm h.1.2⟩, ihsc h.2⟩
  | boolRec _ _ _ _ _ ihm iht ihf ihsc =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨h.1.1.1.1, ihm h.1.1.1.2⟩, iht h.1.1.2⟩, ihf h.1.2⟩, ihsc h.2⟩
  | wType _ _ _ ihA ihB =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, ihA h.1.2⟩, ihB h.2⟩
  | sup _ _ _ _ _ ihA ihB iha ihf =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨h.1.1.1.1, ihA h.1.1.1.2⟩, ihB h.1.1.2⟩, iha h.1.2⟩, ihf h.2⟩
  | wRec _ _ _ _ _ _ _ ihA ihB ihm ihst ihsc =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2⟩, ihA h.1.1.1.1.2⟩, ihB h.1.1.1.2⟩, ihm h.1.1.2⟩, ihst h.1.2⟩, ihsc h.2⟩
  | quot _ _ _ _ ihA ihR ihE =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨⟨⟨h.1.1.1, ihA h.1.1.2⟩, ihR h.1.2⟩, ihE h.2⟩
  | quotMk _ _ _ _ _ ihA ihR ihE iha =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨h.1.1.1.1, ihA h.1.1.1.2⟩, ihR h.1.1.2⟩, ihE h.1.2⟩, iha h.2⟩
  | quotRec _ _ _ _ _ _ _ _ _ ihA ihR ihE ihm iho ihrp ihsc =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2⟩, ihA h.1.1.1.1.1.1.2⟩, ihR h.1.1.1.1.1.2⟩,
      ihE h.1.1.1.1.2⟩, ihm h.1.1.1.2⟩, iho h.1.1.2⟩, ihrp h.1.2⟩, ihsc h.2⟩
  | obsEq _ _ _ _ ihA ihl ihr =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨⟨h.1.1.elim (fun ⟨hs0, hA⟩ => Or.inl ⟨hs0, ihA hA⟩) Or.inr, ihl h.1.2⟩, ihr h.2⟩
  | refl _ _ _ ihA iha =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨h.1.elim (fun ⟨hs0, hA⟩ => Or.inl ⟨hs0, ihA hA⟩) Or.inr, iha h.2⟩
  | substS _ _ _ _ _ _ _ ihA ihP iha ihb ihe ihp =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨⟨⟨⟨⟨h.1.1.1.1.1.elim (fun ⟨hs0, hA⟩ => Or.inl ⟨hs0, ihA hA⟩) Or.inr,
      ihP h.1.1.1.1.2⟩, iha h.1.1.1.2⟩, ihb h.1.1.2⟩, ihe h.1.2⟩, ihp h.2⟩
  | cast _ _ _ _ _ ihA ihB ihe ihv =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨h.1.1.1.1, ihA h.1.1.1.2⟩, ihB h.1.1.2⟩, ihe h.1.2⟩, ihv h.2⟩
  | castRefl _ _ _ _ ihA ihe ihv =>
    intro h; simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.1, ihA h.1.1.2⟩, ihe h.1.2⟩, ihv h.2⟩

private theorem isSmallTyIn_mono {n1 n2 : List String}
    (hsub : ∀ c, n1.contains c = true → n2.contains c = true) :
    ∀ {t : Term}, isSmallTyIn n1 t = true → isSmallTyIn n2 t = true := by
  intro t
  induction t with
  | sort s => intro h; cases s <;> exact h
  | pi _ ds _ _ _ _ ihB =>
    intro h; simp only [isSmallTyIn, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨⟨h.1.1.elim (fun ⟨hs0, hA⟩ => Or.inl ⟨hs0, isSmallTermIn_mono hsub hA⟩) Or.inr, h.1.2⟩, ihB h.2⟩
  | _ => intro h; exact isSmallTerm_to_ty (isSmallTermIn_mono hsub h)

/-- Computable check that every de Bruijn variable in `t` is strictly below `k`. -/
def closedAt (k : Nat) : Term → Bool
  | .var i => decide (i < k)
  | .const _ _ | .sort _ | .unitS | .ttS | .emptyS | .unit | .tt | .empty | .bool | .btrue | .bfalse => true
  | .ulift _ _ A => closedAt k A
  | .uliftMk _ _ A x | .uliftDown _ _ A x => closedAt k A && closedAt k x
  | .pi _ _ _ A B | .sigma _ _ _ A B => closedAt k A && closedAt (k + 1) B
  | .lam _ A body => closedAt k A && closedAt (k + 1) body
  | .app f a | .exfalso f a => closedAt k f && closedAt k a
  | .pair a b s => closedAt k a && closedAt k b && closedAt k s
  | .fst p | .snd p => closedAt k p
  | .unitRec _ m o sc => closedAt k m && closedAt k o && closedAt k sc
  | .emptyRec _ m sc => closedAt k m && closedAt k sc
  | .boolRec _ m t f sc => closedAt k m && closedAt k t && closedAt k f && closedAt k sc
  | .wType _ A B => closedAt k A && closedAt k B
  | .sup _ A B a f => closedAt k A && closedAt k B && closedAt k a && closedAt k f
  | .wRec _ A B _ m st sc =>
    closedAt k A && closedAt k B && closedAt k m && closedAt k st && closedAt k sc
  | .quot _ A R E => closedAt k A && closedAt k R && closedAt k E
  | .quotMk _ A R E a => closedAt k A && closedAt k R && closedAt k E && closedAt k a
  | .quotRec _ A R E _ m o rp sc =>
    closedAt k A && closedAt k R && closedAt k E && closedAt k m &&
    closedAt k o && closedAt k rp && closedAt k sc
  | .obsEq _ A l r => closedAt k A && closedAt k l && closedAt k r
  | .refl _ A a => closedAt k A && closedAt k a
  | .substS _ A P a b e p =>
    closedAt k A && closedAt k P && closedAt k a && closedAt k b && closedAt k e && closedAt k p
  | .cast _ A B e v => closedAt k A && closedAt k B && closedAt k e && closedAt k v
  | .castRefl _ A e v => closedAt k A && closedAt k e && closedAt k v

private theorem closedAt_mono {k1 k2 : Nat} (hle : k1 ≤ k2) :
    ∀ {t : Term}, closedAt k1 t = true → closedAt k2 t = true := by
  intro t
  induction t generalizing k1 k2 with
  | var i => intro h; simp only [closedAt, decide_eq_true_eq] at h ⊢; exact Nat.lt_of_lt_of_le h hle
  | const _ _ | sort _ | unitS | ttS | emptyS | unit | tt | empty | bool | btrue | bfalse => intro _; rfl
  | ulift _ _ _ ih => intro h; exact ih hle h
  | uliftMk _ _ _ _ ihA ihx | uliftDown _ _ _ _ ihA ihx =>
    intro h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨ihA hle h.1, ihx hle h.2⟩
  | pi _ _ _ _ _ ihA ihB | sigma _ _ _ _ _ ihA ihB | lam _ _ _ ihA ihB =>
    intro h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨ihA hle h.1, ihB (by omega) h.2⟩
  | app _ _ ih1 ih2 | exfalso _ _ ih1 ih2 | wType _ _ _ ih1 ih2 | emptyRec _ _ _ ih1 ih2 | refl _ _ _ ih1 ih2 =>
    intro h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨ih1 hle h.1, ih2 hle h.2⟩
  | fst _ ih | snd _ ih => intro h; exact ih hle h
  | pair _ _ _ ih1 ih2 ih3 | unitRec _ _ _ _ ih1 ih2 ih3 | quot _ _ _ _ ih1 ih2 ih3 | obsEq _ _ _ _ ih1 ih2 ih3 | castRefl _ _ _ _ ih1 ih2 ih3 =>
    intro h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨⟨ih1 hle h.1.1, ih2 hle h.1.2⟩, ih3 hle h.2⟩
  | boolRec _ _ _ _ _ ih1 ih2 ih3 ih4 | sup _ _ _ _ _ ih1 ih2 ih3 ih4 | quotMk _ _ _ _ _ ih1 ih2 ih3 ih4 | cast _ _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨⟨⟨ih1 hle h.1.1.1, ih2 hle h.1.1.2⟩, ih3 hle h.1.2⟩, ih4 hle h.2⟩
  | wRec _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro h; simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨ih1 hle h.1.1.1.1, ih2 hle h.1.1.1.2⟩, ih3 hle h.1.1.2⟩, ih4 hle h.1.2⟩, ih5 hle h.2⟩
  | quotRec _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro h; simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨ih1 hle h.1.1.1.1.1.1, ih2 hle h.1.1.1.1.1.2⟩, ih3 hle h.1.1.1.1.2⟩, ih4 hle h.1.1.1.2⟩,
      ih5 hle h.1.1.2⟩, ih6 hle h.1.2⟩, ih7 hle h.2⟩
  | substS _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro h; simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨⟨ih1 hle h.1.1.1.1.1, ih2 hle h.1.1.1.1.2⟩, ih3 hle h.1.1.1.2⟩, ih4 hle h.1.1.2⟩, ih5 hle h.1.2⟩, ih6 hle h.2⟩

private theorem mapTerm_closedAt {f : Ix → Nat → Term}
    (hf : ∀ i d, i < d → f i d = .var i) :
    ∀ {c : Nat} {t : Term}, closedAt c t = true → Term.mapTerm f id c t = t := by
  intro c t
  induction t generalizing c with
  | var i => intro h; simp only [closedAt, decide_eq_true_eq] at h; exact hf i c h
  | const _ ls => intro _; simp [Term.mapTerm]
  | sort s => intro _; simp [Term.mapTerm]; cases s <;> rfl
  | unitS | ttS | emptyS | unit | tt | empty | bool | btrue | bfalse => intro _; rfl
  | ulift _ _ _ ih => intro h; simp [Term.mapTerm, ih h]
  | uliftMk _ _ _ _ ihA ihx | uliftDown _ _ _ _ ihA ihx =>
    intro h; simp only [closedAt, Bool.and_eq_true] at h; simp [Term.mapTerm, ihA h.1, ihx h.2]
  | pi _ ds cs _ _ ihA ihB =>
    intro h; simp only [closedAt, Bool.and_eq_true] at h
    have hds : Term.mapSort id ds = ds := by cases ds <;> rfl
    have hcs : Term.mapSort id cs = cs := by cases cs <;> rfl
    simp [Term.mapTerm, hds, hcs, ihA h.1, ihB h.2]
  | sigma _ fs ss _ _ ihA ihB =>
    intro h; simp only [closedAt, Bool.and_eq_true] at h
    have hfs : Term.mapSort id fs = fs := by cases fs <;> rfl
    have hss : Term.mapSort id ss = ss := by cases ss <;> rfl
    simp [Term.mapTerm, hfs, hss, ihA h.1, ihB h.2]
  | lam _ _ _ ihA ihB =>
    intro h; simp only [closedAt, Bool.and_eq_true] at h; simp [Term.mapTerm, ihA h.1, ihB h.2]
  | app _ _ ih1 ih2 | exfalso _ _ ih1 ih2 | wType _ _ _ ih1 ih2 =>
    intro h; simp only [closedAt, Bool.and_eq_true] at h; simp [Term.mapTerm, ih1 h.1, ih2 h.2]
  | fst _ ih | snd _ ih => intro h; simp [Term.mapTerm, ih h]
  | pair _ _ _ ih1 ih2 ih3 | quot _ _ _ _ ih1 ih2 ih3 | castRefl _ _ _ _ ih1 ih2 ih3 =>
    intro h; simp only [closedAt, Bool.and_eq_true] at h; simp [Term.mapTerm, ih1 h.1.1, ih2 h.1.2, ih3 h.2]
  | unitRec ms _ _ _ ih1 ih2 ih3 =>
    intro h; simp only [closedAt, Bool.and_eq_true] at h
    have hms : Term.mapSort id ms = ms := by cases ms <;> rfl
    simp [Term.mapTerm, hms, ih1 h.1.1, ih2 h.1.2, ih3 h.2]
  | emptyRec ms _ _ ih1 ih2 =>
    intro h; simp only [closedAt, Bool.and_eq_true] at h
    have hms : Term.mapSort id ms = ms := by cases ms <;> rfl
    simp [Term.mapTerm, hms, ih1 h.1, ih2 h.2]
  | boolRec ms _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro h; simp only [closedAt, Bool.and_eq_true] at h
    have hms : Term.mapSort id ms = ms := by cases ms <;> rfl
    simp [Term.mapTerm, hms, ih1 h.1.1.1, ih2 h.1.1.2, ih3 h.1.2, ih4 h.2]
  | sup _ _ _ _ _ ih1 ih2 ih3 ih4 | quotMk _ _ _ _ _ ih1 ih2 ih3 ih4 | cast _ _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro h; simp only [closedAt, Bool.and_eq_true] at h
    simp [Term.mapTerm, ih1 h.1.1.1, ih2 h.1.1.2, ih3 h.1.2, ih4 h.2]
  | wRec _ _ _ ms _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro h; simp only [closedAt, Bool.and_eq_true] at h
    have hms : Term.mapSort id ms = ms := by cases ms <;> rfl
    simp [Term.mapTerm, hms, ih1 h.1.1.1.1, ih2 h.1.1.1.2, ih3 h.1.1.2, ih4 h.1.2, ih5 h.2]
  | quotRec _ _ _ _ ms _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro h; simp only [closedAt, Bool.and_eq_true] at h
    have hms : Term.mapSort id ms = ms := by cases ms <;> rfl
    simp [Term.mapTerm, hms, ih1 h.1.1.1.1.1.1, ih2 h.1.1.1.1.1.2, ih3 h.1.1.1.1.2,
      ih4 h.1.1.1.2, ih5 h.1.1.2, ih6 h.1.2, ih7 h.2]
  | obsEq s _ _ _ ih1 ih2 ih3 =>
    intro h; simp only [closedAt, Bool.and_eq_true] at h
    have hs : Term.mapSort id s = s := by cases s <;> rfl
    simp [Term.mapTerm, hs, ih1 h.1.1, ih2 h.1.2, ih3 h.2]
  | refl s _ _ ih1 ih2 =>
    intro h; simp only [closedAt, Bool.and_eq_true] at h
    have hs : Term.mapSort id s = s := by cases s <;> rfl
    simp [Term.mapTerm, hs, ih1 h.1, ih2 h.2]
  | substS s _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro h; simp only [closedAt, Bool.and_eq_true] at h
    have hs : Term.mapSort id s = s := by cases s <;> rfl
    simp [Term.mapTerm, hs, ih1 h.1.1.1.1.1, ih2 h.1.1.1.1.2, ih3 h.1.1.1.2, ih4 h.1.1.2, ih5 h.1.2, ih6 h.2]

private theorem closedAt_shift {t : Term} (h : closedAt 0 t = true) (k c : Nat) :
    t.shift k c = t := by
  unfold Term.shift
  split
  · rfl
  · exact mapTerm_closedAt (fun i d hi => by
      dsimp only [Ix] at i d hi ⊢
      simp [show ¬ i ≥ c + d by omega]) h

private theorem closedAt_subst {t : Term} (h : closedAt 0 t = true) (k : Nat) (v : Term) :
    t.subst k v = t := by
  unfold Term.subst
  exact mapTerm_closedAt (fun i d hi => by
    dsimp only [Ix] at i d hi ⊢
    have hne : (i == k + d) = false := beq_false_of_ne (by omega)
    have hgt : ¬ i > k + d := by omega
    simp [hne, hgt]) h

private theorem hasType_closed {env : Env} {Γ : Ctx} {t A : Term} (h : HasType env Γ t A) :
    closedAt Γ.length t = true :=
  match h with
  | .var hlk => by
    simp only [closedAt, decide_eq_true_eq]
    exact Nat.lt_of_not_ge fun hge => by
      rw [List.getElem?_eq_none hge] at hlk
      cases hlk
  | .const _ _ | .sort _ _ | .unitS _ | .ttS _ | .emptyS _ | .unit _ | .tt _ | .empty _ | .bool _ | .btrue _ | .bfalse _ => rfl
  | .ulift hA => by simp only [closedAt]; exact hasType_closed hA
  | .uliftMk hA hx | .uliftDown hA hx | .app hA hx | .exfalso hA hx | .wType hA hx | .emptyRec hA hx | .refl hA hx => by
    simp only [closedAt, Bool.and_eq_true]; exact ⟨hasType_closed hA, hasType_closed hx⟩
  | .pi hA hB | .lam hA hB _ | .sigma hA hB => by
    have h1 := hasType_closed hA
    have h2 := hasType_closed hB
    simp only [List.length_cons] at h2
    simp only [closedAt, Bool.and_eq_true]
    exact ⟨h1, h2⟩
  | .pair hsig ha hb => by
    have hsc := hasType_closed hsig
    simp only [closedAt, Bool.and_eq_true] at hsc ⊢
    exact ⟨⟨hasType_closed ha, hasType_closed hb⟩, hsc⟩
  | .fst hp => by simp only [closedAt]; exact hasType_closed hp
  | .snd hp => by simp only [closedAt]; exact hasType_closed hp
  | .unitRec hm ho hsc | .quot hm ho hsc | .obsEq hm ho hsc | .castRefl hm ho hsc => by
    simp only [closedAt, Bool.and_eq_true]; exact ⟨⟨hasType_closed hm, hasType_closed ho⟩, hasType_closed hsc⟩
  | .boolRec hm ht hf hsc | .cast hm ht hf hsc => by
    simp only [closedAt, Bool.and_eq_true]
    exact ⟨⟨⟨hasType_closed hm, hasType_closed ht⟩, hasType_closed hf⟩, hasType_closed hsc⟩
  | .sup hw ha hf => by
    have hwc := hasType_closed hw
    simp only [closedAt, Bool.and_eq_true] at hwc ⊢
    exact ⟨⟨⟨hwc.1, hwc.2⟩, hasType_closed ha⟩, hasType_closed hf⟩
  | .wRec hw hm hst hsc => by
    have hwc := hasType_closed hw
    simp only [closedAt, Bool.and_eq_true] at hwc ⊢
    exact ⟨⟨⟨⟨hwc.1, hwc.2⟩, hasType_closed hm⟩, hasType_closed hst⟩, hasType_closed hsc⟩
  | .quotMk hq ha => by
    have hqc := hasType_closed hq
    simp only [closedAt, Bool.and_eq_true] at hqc ⊢
    exact ⟨⟨⟨hqc.1.1, hqc.1.2⟩, hqc.2⟩, hasType_closed ha⟩
  | .quotRec hq hm ho hrp hsc => by
    have hqc := hasType_closed hq
    simp only [closedAt, Bool.and_eq_true] at hqc ⊢
    exact ⟨⟨⟨⟨⟨⟨hqc.1.1, hqc.1.2⟩, hqc.2⟩, hasType_closed hm⟩, hasType_closed ho⟩, hasType_closed hrp⟩, hasType_closed hsc⟩
  | .substS hA hP ha hb he hp => by
    simp only [closedAt, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨hasType_closed hA, hasType_closed hP⟩, hasType_closed ha⟩, hasType_closed hb⟩, hasType_closed he⟩, hasType_closed hp⟩
  | .conv ht _ _ | .convRed ht _ => hasType_closed ht

/-- Replace every monomorphic constant `.const name []` with `rep`. -/
def substConst (name : String) (rep : Term) : Term → Term
  | .var i => .var i
  | .const c ls => if c == name && ls.isEmpty then rep else .const c ls
  | .sort s => .sort s
  | .ulift u v A => .ulift u v (substConst name rep A)
  | .uliftMk u v A x => .uliftMk u v (substConst name rep A) (substConst name rep x)
  | .uliftDown u v A x => .uliftDown u v (substConst name rep A) (substConst name rep x)
  | .pi nm ds cs A B => .pi nm ds cs (substConst name rep A) (substConst name rep B)
  | .lam nm A body => .lam nm (substConst name rep A) (substConst name rep body)
  | .app f a => .app (substConst name rep f) (substConst name rep a)
  | .sigma nm fs ss A B => .sigma nm fs ss (substConst name rep A) (substConst name rep B)
  | .pair a b s => .pair (substConst name rep a) (substConst name rep b) (substConst name rep s)
  | .fst p => .fst (substConst name rep p)
  | .snd p => .snd (substConst name rep p)
  | .unitS => .unitS
  | .ttS => .ttS
  | .emptyS => .emptyS
  | .exfalso A p => .exfalso (substConst name rep A) (substConst name rep p)
  | .unit => .unit
  | .tt => .tt
  | .unitRec ms m o sc => .unitRec ms (substConst name rep m) (substConst name rep o) (substConst name rep sc)
  | .empty => .empty
  | .emptyRec ms m sc => .emptyRec ms (substConst name rep m) (substConst name rep sc)
  | .bool => .bool
  | .btrue => .btrue
  | .bfalse => .bfalse
  | .boolRec ms m t f sc =>
    .boolRec ms (substConst name rep m) (substConst name rep t) (substConst name rep f) (substConst name rep sc)
  | .wType u A B => .wType u (substConst name rep A) (substConst name rep B)
  | .sup u A B a f =>
    .sup u (substConst name rep A) (substConst name rep B) (substConst name rep a) (substConst name rep f)
  | .wRec u A B ms m st sc =>
    .wRec u (substConst name rep A) (substConst name rep B) ms
      (substConst name rep m) (substConst name rep st) (substConst name rep sc)
  | .quot u A R E => .quot u (substConst name rep A) (substConst name rep R) (substConst name rep E)
  | .quotMk u A R E a =>
    .quotMk u (substConst name rep A) (substConst name rep R) (substConst name rep E) (substConst name rep a)
  | .quotRec u A R E ms m o rp sc =>
    .quotRec u (substConst name rep A) (substConst name rep R) (substConst name rep E) ms
      (substConst name rep m) (substConst name rep o) (substConst name rep rp) (substConst name rep sc)
  | .obsEq s A l r => .obsEq s (substConst name rep A) (substConst name rep l) (substConst name rep r)
  | .refl s A a => .refl s (substConst name rep A) (substConst name rep a)
  | .substS s A P a b e p =>
    .substS s (substConst name rep A) (substConst name rep P) (substConst name rep a)
      (substConst name rep b) (substConst name rep e) (substConst name rep p)
  | .cast u A B e v =>
    .cast u (substConst name rep A) (substConst name rep B) (substConst name rep e) (substConst name rep v)
  | .castRefl u A e v =>
    .castRefl u (substConst name rep A) (substConst name rep e) (substConst name rep v)

/-- Total bottom-up delta-expansion of all monomorphic definitions in `env` into `t`. -/
def expandEnv : Env → Term → Term
  | [], t => t
  | (name, .defDecl [] _ body _ _) :: rest, t =>
    substConst name (expandEnv rest body) (expandEnv rest t)
  | _ :: rest, t => expandEnv rest t

/-- Well-formedness invariant for a validated monomorphic, axiom-free small environment:
    every entry has a fresh name, small type/body referencing only strictly earlier entries,
    and a closed, type-preserving delta-expansion in `HasTypeSmall []`. -/
inductive WfSmallEnv : Env → Prop where
  | empty : WfSmallEnv Env.empty
  | cons {env : Env} {name : String} {ty body : Term} {isThm isNc : Bool} :
      WfSmallEnv env →
      env.lookup name = none →
      isSmallTyIn (envNames env) ty = true →
      isSmallTermIn (envNames env) body = true →
      closedAt 0 (expandEnv env ty) = true →
      closedAt 0 (expandEnv env body) = true →
      HasTypeSmall [] (expandEnv env body) (expandEnv env ty) →
      WfSmallEnv ((name, .defDecl [] ty body isThm isNc) :: env)

private theorem mapSort_id (s : USort) : Term.mapSort id s = s := by
  cases s <;> rfl

private theorem substConst_mapTerm {name : String} {rep : Term} (hrep : closedAt 0 rep = true)
    {f1 f2 : Ix → Nat → Term}
    (hf : ∀ i d, f1 i d = substConst name rep (f2 i d))
    (hf1 : ∀ i d, i < d → f1 i d = .var i) :
    ∀ (d : Nat) (t : Term),
      Term.mapTerm f1 id d (substConst name rep t) =
        substConst name rep (Term.mapTerm f2 id d t) := by
  intro d t
  induction t generalizing d with
  | var i => exact hf i d
  | const c0 ls =>
    dsimp only [substConst, Term.mapTerm]
    have hls : ls.map id = ls := List.map_id ls
    split
    · rename_i hc
      simp only [hls, hc, ↓reduceIte]
      exact mapTerm_closedAt hf1 (closedAt_mono (Nat.zero_le d) hrep)
    · rename_i hne
      simp only [Term.mapTerm, hls]
      split
      · contradiction
      · rfl
  | sort s => simp [substConst, Term.mapTerm, mapSort_id]
  | unitS | ttS | emptyS | unit | tt | empty | bool | btrue | bfalse => rfl
  | ulift _ _ _ ih => simp [substConst, Term.mapTerm, ih]
  | uliftMk _ _ _ _ ih1 ih2 | uliftDown _ _ _ _ ih1 ih2 | pi _ _ _ _ _ ih1 ih2 | lam _ _ _ ih1 ih2
  | app _ _ ih1 ih2 | sigma _ _ _ _ _ ih1 ih2 | exfalso _ _ ih1 ih2 | emptyRec _ _ _ ih1 ih2
  | wType _ _ _ ih1 ih2 | refl _ _ _ ih1 ih2 =>
    simp [substConst, Term.mapTerm, mapSort_id, ih1, ih2]
  | fst _ ih | snd _ ih => simp [substConst, Term.mapTerm, ih]
  | pair _ _ _ ih1 ih2 ih3 | unitRec _ _ _ _ ih1 ih2 ih3 | quot _ _ _ _ ih1 ih2 ih3
  | obsEq _ _ _ _ ih1 ih2 ih3 | castRefl _ _ _ _ ih1 ih2 ih3 =>
    simp [substConst, Term.mapTerm, mapSort_id, ih1, ih2, ih3]
  | boolRec _ _ _ _ _ ih1 ih2 ih3 ih4 | sup _ _ _ _ _ ih1 ih2 ih3 ih4
  | quotMk _ _ _ _ _ ih1 ih2 ih3 ih4 | cast _ _ _ _ _ ih1 ih2 ih3 ih4 =>
    simp [substConst, Term.mapTerm, mapSort_id, ih1, ih2, ih3, ih4]
  | wRec _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    simp [substConst, Term.mapTerm, mapSort_id, ih1, ih2, ih3, ih4, ih5]
  | quotRec _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    simp [substConst, Term.mapTerm, mapSort_id, ih1, ih2, ih3, ih4, ih5, ih6, ih7]
  | substS _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    simp [substConst, Term.mapTerm, mapSort_id, ih1, ih2, ih3, ih4, ih5, ih6]

private theorem substConst_shift {name : String} {rep : Term} (hrep : closedAt 0 rep = true)
    (k c : Nat) (t : Term) :
    (substConst name rep t).shift k c = substConst name rep (t.shift k c) := by
  unfold Term.shift
  split
  · rfl
  · exact substConst_mapTerm hrep
      (fun i d => by split <;> rfl)
      (fun i d hi => by
        have hlt : ¬ i ≥ c + d := Nat.not_le_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_add_left d c))
        simp [hlt])
      0 t

private theorem substConst_subst {name : String} {rep : Term} (hrep : closedAt 0 rep = true)
    (k : Nat) (t v : Term) :
    (substConst name rep t).subst k (substConst name rep v) = substConst name rep (t.subst k v) := by
  unfold Term.subst
  exact substConst_mapTerm hrep
    (fun i d => by
      dsimp only
      split
      · exact substConst_shift hrep d 0 v
      · split <;> rfl)
    (fun i d hi => by
      have hlt : i < k + d := Nat.lt_of_lt_of_le hi (Nat.le_add_left d k)
      have hne : (i == k + d) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
      have hgt : ¬ i > k + d := Nat.not_lt_of_ge (Nat.le_of_lt hlt)
      simp [hne, hgt])
    0 t

private theorem substConst_isSortType0 {name : String} {rep t : Term}
    (h : isSortType0 t = true) : isSortType0 (substConst name rep t) = true := by
  cases t with
  | sort s => simpa [substConst] using h
  | _ => simp [isSortType0] at h

private theorem substConst_isSmallTermIn {name : String} {rep : Term} {rest : List String}
    (hrep : isSmallTerm rep = true) :
    ∀ {t : Term}, isSmallTermIn (name :: rest) t = true → isSmallTermIn rest (substConst name rep t) = true := by
  intro t
  induction t with
  | var _ | unitS | ttS | emptyS | unit | tt | empty | bool | btrue | bfalse => intro _; rfl
  | const c ls =>
    intro h
    simp only [isSmallTermIn, List.contains_cons, Bool.and_eq_true, Bool.or_eq_true] at h
    dsimp only [substConst]
    split
    · exact isSmallTermIn_mono (fun _ h' => by simp at h') hrep
    · rename_i hne
      simp only [isSmallTermIn, Bool.and_eq_true]
      refine ⟨h.1, ?_⟩
      rcases h.2 with heq | hmem
      · exact False.elim (hne (by simp [heq, h.1]))
      · exact hmem
  | sort s => intro h; cases s <;> exact h
  | ulift _ _ _ ih => intro h; simp only [isSmallTermIn, substConst, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih h.2⟩
  | uliftMk _ _ _ _ ih1 ih2 | uliftDown _ _ _ _ ih1 ih2 | pi _ _ _ _ _ ih1 ih2 | sigma _ _ _ _ _ ih1 ih2 =>
    intro h; simp only [isSmallTermIn, substConst, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, ih1 h.1.2⟩, ih2 h.2⟩
  | lam _ _ _ ih1 ih2 =>
    intro h; simp only [isSmallTermIn, substConst, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨h.1.elim (fun hA => Or.inl (ih1 hA)) (fun h0 => Or.inr (substConst_isSortType0 h0)), ih2 h.2⟩
  | app _ _ ih1 ih2 | exfalso _ _ ih1 ih2 =>
    intro h; simp only [isSmallTermIn, substConst, Bool.and_eq_true] at h ⊢; exact ⟨ih1 h.1, ih2 h.2⟩
  | pair _ _ _ ih1 ih2 ih3 =>
    intro h; simp only [isSmallTermIn, substConst, Bool.and_eq_true] at h ⊢; exact ⟨⟨ih1 h.1.1, ih2 h.1.2⟩, ih3 h.2⟩
  | fst _ ih | snd _ ih => exact ih
  | unitRec _ _ _ _ ih1 ih2 ih3 =>
    intro h; simp only [isSmallTermIn, substConst, Bool.and_eq_true] at h ⊢; exact ⟨⟨⟨h.1.1.1, ih1 h.1.1.2⟩, ih2 h.1.2⟩, ih3 h.2⟩
  | emptyRec _ _ _ ih1 ih2 | wType _ _ _ ih1 ih2 =>
    intro h; simp only [isSmallTermIn, substConst, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, ih1 h.1.2⟩, ih2 h.2⟩
  | boolRec _ _ _ _ _ ih1 ih2 ih3 ih4 | sup _ _ _ _ _ ih1 ih2 ih3 ih4 | quotMk _ _ _ _ _ ih1 ih2 ih3 ih4 | cast _ _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro h; simp only [isSmallTermIn, substConst, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨h.1.1.1.1, ih1 h.1.1.1.2⟩, ih2 h.1.1.2⟩, ih3 h.1.2⟩, ih4 h.2⟩
  | wRec _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro h; simp only [isSmallTermIn, substConst, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2⟩, ih1 h.1.1.1.1.2⟩, ih2 h.1.1.1.2⟩, ih3 h.1.1.2⟩, ih4 h.1.2⟩, ih5 h.2⟩
  | quot _ _ _ _ ih1 ih2 ih3 | castRefl _ _ _ _ ih1 ih2 ih3 =>
    intro h; simp only [isSmallTermIn, substConst, Bool.and_eq_true] at h ⊢; exact ⟨⟨⟨h.1.1.1, ih1 h.1.1.2⟩, ih2 h.1.2⟩, ih3 h.2⟩
  | quotRec _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro h; simp only [isSmallTermIn, substConst, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2⟩, ih1 h.1.1.1.1.1.1.2⟩, ih2 h.1.1.1.1.1.2⟩,
      ih3 h.1.1.1.1.2⟩, ih4 h.1.1.1.2⟩, ih5 h.1.1.2⟩, ih6 h.1.2⟩, ih7 h.2⟩
  | obsEq s _ _ _ ih1 ih2 ih3 =>
    intro h; simp only [isSmallTermIn, substConst, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨⟨?_, ih2 h.1.2⟩, ih3 h.2⟩
    rcases h.1.1 with ⟨hs0, hA⟩ | h1
    · exact Or.inl ⟨hs0, ih1 hA⟩
    · refine Or.inr ?_; cases s with | sprop => cases h1 | type _ =>
      simp only [Bool.and_eq_true] at h1 ⊢; exact ⟨h1.1, substConst_isSortType0 h1.2⟩
  | refl s _ _ ih1 ih2 =>
    intro h; simp only [isSmallTermIn, substConst, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨?_, ih2 h.2⟩
    rcases h.1 with ⟨hs0, hA⟩ | h1
    · exact Or.inl ⟨hs0, ih1 hA⟩
    · refine Or.inr ?_; cases s with | sprop => cases h1 | type _ =>
      simp only [Bool.and_eq_true] at h1 ⊢; exact ⟨h1.1, substConst_isSortType0 h1.2⟩
  | substS s _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro h; simp only [isSmallTermIn, substConst, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨⟨⟨⟨⟨?_, ih2 h.1.1.1.1.2⟩, ih3 h.1.1.1.2⟩, ih4 h.1.1.2⟩, ih5 h.1.2⟩, ih6 h.2⟩
    rcases h.1.1.1.1.1 with ⟨hs0, hA⟩ | h1
    · exact Or.inl ⟨hs0, ih1 hA⟩
    · refine Or.inr ?_; cases s with | sprop => cases h1 | type _ =>
      simp only [Bool.and_eq_true] at h1 ⊢; exact ⟨h1.1, substConst_isSortType0 h1.2⟩

private theorem substConst_isSmallTyIn {name : String} {rep : Term} {rest : List String}
    (hrep : isSmallTerm rep = true) :
    ∀ {t : Term}, isSmallTyIn (name :: rest) t = true → isSmallTyIn rest (substConst name rep t) = true := by
  intro t
  induction t with
  | sort s => intro h; cases s <;> exact h
  | pi _ ds _ _ _ _ ihB =>
    intro h; simp only [isSmallTyIn, substConst, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨⟨?_, h.1.2⟩, ihB h.2⟩
    rcases h.1.1 with ⟨hs0, hA⟩ | h1
    · exact Or.inl ⟨hs0, substConst_isSmallTermIn hrep hA⟩
    · refine Or.inr ?_; cases ds with | sprop => cases h1 | type _ =>
      simp only [Bool.and_eq_true] at h1 ⊢; exact ⟨h1.1, substConst_isSortType0 h1.2⟩
  | _ => intro h; exact isSmallTerm_to_ty (substConst_isSmallTermIn hrep h)

private theorem substConst_noop_of_isSmallTerm {name : String} {rep : Term} :
    ∀ {t : Term}, isSmallTerm t = true → substConst name rep t = t := by
  intro t
  induction t with
  | var _ | unitS | ttS | emptyS | unit | tt | empty | bool | btrue | bfalse => intro _; rfl
  | const _ _ => intro h; simp [isSmallTerm, isSmallTermIn] at h
  | sort _ => intro _; rfl
  | ulift _ _ _ ih => intro h; simp only [isSmallTerm, isSmallTermIn, Bool.and_eq_true] at h; simp [substConst, ih h.2]
  | uliftMk _ _ _ _ ih1 ih2 | uliftDown _ _ _ _ ih1 ih2 | pi _ _ _ _ _ ih1 ih2 | sigma _ _ _ _ _ ih1 ih2 =>
    intro h; simp only [isSmallTerm, isSmallTermIn, Bool.and_eq_true] at h; simp [substConst, ih1 h.1.2, ih2 h.2]
  | lam _ A _ ih1 ih2 =>
    intro h; simp only [isSmallTerm, isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true] at h
    have h1 : substConst name rep A = A := by
      rcases h.1 with hA | h0
      · exact ih1 hA
      · cases A with | sort _ => rfl | _ => simp [isSortType0] at h0
    simp [substConst, h1, ih2 h.2]
  | app _ _ ih1 ih2 | exfalso _ _ ih1 ih2 =>
    intro h; simp only [isSmallTerm, isSmallTermIn, Bool.and_eq_true] at h; simp [substConst, ih1 h.1, ih2 h.2]
  | pair _ _ _ ih1 ih2 ih3 =>
    intro h; simp only [isSmallTerm, isSmallTermIn, Bool.and_eq_true] at h; simp [substConst, ih1 h.1.1, ih2 h.1.2, ih3 h.2]
  | fst _ ih | snd _ ih => intro h; simp [substConst, ih h]
  | unitRec _ _ _ _ ih1 ih2 ih3 | quot _ _ _ _ ih1 ih2 ih3 | castRefl _ _ _ _ ih1 ih2 ih3 =>
    intro h; simp only [isSmallTerm, isSmallTermIn, Bool.and_eq_true] at h; simp [substConst, ih1 h.1.1.2, ih2 h.1.2, ih3 h.2]
  | emptyRec _ _ _ ih1 ih2 | wType _ _ _ ih1 ih2 =>
    intro h; simp only [isSmallTerm, isSmallTermIn, Bool.and_eq_true] at h; simp [substConst, ih1 h.1.2, ih2 h.2]
  | boolRec _ _ _ _ _ ih1 ih2 ih3 ih4 | sup _ _ _ _ _ ih1 ih2 ih3 ih4 | quotMk _ _ _ _ _ ih1 ih2 ih3 ih4 | cast _ _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro h; simp only [isSmallTerm, isSmallTermIn, Bool.and_eq_true] at h
    simp [substConst, ih1 h.1.1.1.2, ih2 h.1.1.2, ih3 h.1.2, ih4 h.2]
  | wRec _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro h; simp only [isSmallTerm, isSmallTermIn, Bool.and_eq_true] at h
    simp [substConst, ih1 h.1.1.1.1.2, ih2 h.1.1.1.2, ih3 h.1.1.2, ih4 h.1.2, ih5 h.2]
  | quotRec _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro h; simp only [isSmallTerm, isSmallTermIn, Bool.and_eq_true] at h
    simp [substConst, ih1 h.1.1.1.1.1.1.2, ih2 h.1.1.1.1.1.2, ih3 h.1.1.1.1.2,
      ih4 h.1.1.1.2, ih5 h.1.1.2, ih6 h.1.2, ih7 h.2]
  | obsEq s A _ _ ih1 ih2 ih3 =>
    intro h; simp only [isSmallTerm, isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true] at h
    have h1 : substConst name rep A = A := by
      rcases h.1.1 with ⟨_, hA⟩ | h1'
      · exact ih1 hA
      · cases s with | sprop => cases h1' | type _ =>
        have h0 := (Bool.and_eq_true _ _ |>.mp h1').2
        cases A with | sort _ => rfl | _ => simp [isSortType0] at h0
    simp [substConst, h1, ih2 h.1.2, ih3 h.2]
  | refl s A _ ih1 ih2 =>
    intro h; simp only [isSmallTerm, isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true] at h
    have h1 : substConst name rep A = A := by
      rcases h.1 with ⟨_, hA⟩ | h1'
      · exact ih1 hA
      · cases s with | sprop => cases h1' | type _ =>
        have h0 := (Bool.and_eq_true _ _ |>.mp h1').2
        cases A with | sort _ => rfl | _ => simp [isSortType0] at h0
    simp [substConst, h1, ih2 h.2]
  | substS s A _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro h; simp only [isSmallTerm, isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true] at h
    have h1 : substConst name rep A = A := by
      rcases h.1.1.1.1.1 with ⟨_, hA⟩ | h1'
      · exact ih1 hA
      · cases s with | sprop => cases h1' | type _ =>
        have h0 := (Bool.and_eq_true _ _ |>.mp h1').2
        cases A with | sort _ => rfl | _ => simp [isSortType0] at h0
    simp [substConst, h1, ih2 h.1.1.1.1.2, ih3 h.1.1.1.2, ih4 h.1.1.2, ih5 h.1.2, ih6 h.2]

private theorem substConst_noop_of_isSmallTy {name : String} {rep : Term} :
    ∀ {t : Term}, isSmallTy t = true → substConst name rep t = t := by
  intro t
  induction t with
  | sort _ => intro _; rfl
  | pi _ ds _ A _ _ ihB =>
    intro h; simp only [isSmallTy, isSmallTyIn, Bool.and_eq_true, Bool.or_eq_true] at h
    have h1 : substConst name rep A = A := by
      rcases h.1.1 with ⟨_, hA⟩ | h1'
      · exact substConst_noop_of_isSmallTerm hA
      · cases ds with | sprop => cases h1' | type _ =>
        have h0 := (Bool.and_eq_true _ _ |>.mp h1').2
        cases A with | sort _ => rfl | _ => simp [isSortType0] at h0
    simp [substConst, h1, ihB h.2]
  | _ => intro h; exact substConst_noop_of_isSmallTerm h

private theorem expandEnv_ind {P : (Term → Term) → Prop}
    (hId : P id)
    (hComp : ∀ name rep f, P f → P (fun t => substConst name rep (f t))) :
    ∀ env, P (expandEnv env) := by
  intro env
  induction env with
  | nil => exact hId
  | cons hd rest ih =>
    rcases hd with ⟨name, d⟩
    cases d with
    | axiomDecl _ _ _ => exact ih
    | defDecl ups _ body _ _ =>
      cases ups with
      | nil => exact hComp name (expandEnv rest body) (expandEnv rest) ih
      | cons _ _ => exact ih

private theorem wfSmallEnv_expandEnv_ind {P : (Term → Term) → Prop}
    (hId : P id)
    (hComp : ∀ name rep f, closedAt 0 rep = true → P f → P (fun t => substConst name rep (f t))) :
    ∀ {env}, WfSmallEnv env → P (expandEnv env) := by
  intro env henv
  induction henv with
  | empty => exact hId
  | cons _ _ _ _ _ hclB _ ih => exact hComp _ _ _ hclB ih

-- Structural commutation of `expandEnv` over all 36 non-`.const` constructors
private theorem expandEnv_var (env i) : expandEnv env (.var i) = .var i :=
  expandEnv_ind (P := fun f => f (.var i) = .var i) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_sort (env s) : expandEnv env (.sort s) = .sort s :=
  expandEnv_ind (P := fun f => f (.sort s) = .sort s) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_ulift (env u v A) : expandEnv env (.ulift u v A) = .ulift u v (expandEnv env A) :=
  expandEnv_ind (P := fun f => f (.ulift u v A) = .ulift u v (f A)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_uliftMk (env u v A x) :
    expandEnv env (.uliftMk u v A x) = .uliftMk u v (expandEnv env A) (expandEnv env x) :=
  expandEnv_ind (P := fun f => f (.uliftMk u v A x) = .uliftMk u v (f A) (f x)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_uliftDown (env u v A x) :
    expandEnv env (.uliftDown u v A x) = .uliftDown u v (expandEnv env A) (expandEnv env x) :=
  expandEnv_ind (P := fun f => f (.uliftDown u v A x) = .uliftDown u v (f A) (f x)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_pi (env nm ds cs A B) :
    expandEnv env (.pi nm ds cs A B) = .pi nm ds cs (expandEnv env A) (expandEnv env B) :=
  expandEnv_ind (P := fun f => f (.pi nm ds cs A B) = .pi nm ds cs (f A) (f B)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_lam (env nm A b) :
    expandEnv env (.lam nm A b) = .lam nm (expandEnv env A) (expandEnv env b) :=
  expandEnv_ind (P := fun f => f (.lam nm A b) = .lam nm (f A) (f b)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_app (env f a) :
    expandEnv env (.app f a) = .app (expandEnv env f) (expandEnv env a) :=
  expandEnv_ind (P := fun g => g (.app f a) = .app (g f) (g a)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_sigma (env nm fs ss A B) :
    expandEnv env (.sigma nm fs ss A B) = .sigma nm fs ss (expandEnv env A) (expandEnv env B) :=
  expandEnv_ind (P := fun f => f (.sigma nm fs ss A B) = .sigma nm fs ss (f A) (f B)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_pair (env a b s) :
    expandEnv env (.pair a b s) = .pair (expandEnv env a) (expandEnv env b) (expandEnv env s) :=
  expandEnv_ind (P := fun f => f (.pair a b s) = .pair (f a) (f b) (f s)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_fst (env p) : expandEnv env (.fst p) = .fst (expandEnv env p) :=
  expandEnv_ind (P := fun f => f (.fst p) = .fst (f p)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_snd (env p) : expandEnv env (.snd p) = .snd (expandEnv env p) :=
  expandEnv_ind (P := fun f => f (.snd p) = .snd (f p)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_unitS (env) : expandEnv env .unitS = .unitS :=
  expandEnv_ind (P := fun f => f .unitS = .unitS) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_ttS (env) : expandEnv env .ttS = .ttS :=
  expandEnv_ind (P := fun f => f .ttS = .ttS) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_emptyS (env) : expandEnv env .emptyS = .emptyS :=
  expandEnv_ind (P := fun f => f .emptyS = .emptyS) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_exfalso (env A p) :
    expandEnv env (.exfalso A p) = .exfalso (expandEnv env A) (expandEnv env p) :=
  expandEnv_ind (P := fun f => f (.exfalso A p) = .exfalso (f A) (f p)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_unit (env) : expandEnv env .unit = .unit :=
  expandEnv_ind (P := fun f => f .unit = .unit) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_tt (env) : expandEnv env .tt = .tt :=
  expandEnv_ind (P := fun f => f .tt = .tt) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_unitRec (env ms m o sc) :
    expandEnv env (.unitRec ms m o sc) = .unitRec ms (expandEnv env m) (expandEnv env o) (expandEnv env sc) :=
  expandEnv_ind (P := fun f => f (.unitRec ms m o sc) = .unitRec ms (f m) (f o) (f sc)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_empty (env) : expandEnv env .empty = .empty :=
  expandEnv_ind (P := fun f => f .empty = .empty) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_emptyRec (env ms m sc) :
    expandEnv env (.emptyRec ms m sc) = .emptyRec ms (expandEnv env m) (expandEnv env sc) :=
  expandEnv_ind (P := fun f => f (.emptyRec ms m sc) = .emptyRec ms (f m) (f sc)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_bool (env) : expandEnv env .bool = .bool :=
  expandEnv_ind (P := fun f => f .bool = .bool) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_btrue (env) : expandEnv env .btrue = .btrue :=
  expandEnv_ind (P := fun f => f .btrue = .btrue) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_bfalse (env) : expandEnv env .bfalse = .bfalse :=
  expandEnv_ind (P := fun f => f .bfalse = .bfalse) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_boolRec (env ms m t f sc) :
    expandEnv env (.boolRec ms m t f sc) = .boolRec ms (expandEnv env m) (expandEnv env t) (expandEnv env f) (expandEnv env sc) :=
  expandEnv_ind (P := fun g => g (.boolRec ms m t f sc) = .boolRec ms (g m) (g t) (g f) (g sc)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_wType (env u A B) :
    expandEnv env (.wType u A B) = .wType u (expandEnv env A) (expandEnv env B) :=
  expandEnv_ind (P := fun f => f (.wType u A B) = .wType u (f A) (f B)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_sup (env u A B a f) :
    expandEnv env (.sup u A B a f) = .sup u (expandEnv env A) (expandEnv env B) (expandEnv env a) (expandEnv env f) :=
  expandEnv_ind (P := fun g => g (.sup u A B a f) = .sup u (g A) (g B) (g a) (g f)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_wRec (env u A B ms m st sc) :
    expandEnv env (.wRec u A B ms m st sc) =
      .wRec u (expandEnv env A) (expandEnv env B) ms (expandEnv env m) (expandEnv env st) (expandEnv env sc) :=
  expandEnv_ind (P := fun g => g (.wRec u A B ms m st sc) = .wRec u (g A) (g B) ms (g m) (g st) (g sc)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_quot (env u A R E) :
    expandEnv env (.quot u A R E) = .quot u (expandEnv env A) (expandEnv env R) (expandEnv env E) :=
  expandEnv_ind (P := fun g => g (.quot u A R E) = .quot u (g A) (g R) (g E)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_quotMk (env u A R E a) :
    expandEnv env (.quotMk u A R E a) = .quotMk u (expandEnv env A) (expandEnv env R) (expandEnv env E) (expandEnv env a) :=
  expandEnv_ind (P := fun g => g (.quotMk u A R E a) = .quotMk u (g A) (g R) (g E) (g a)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_quotRec (env u A R E ms m o rp sc) :
    expandEnv env (.quotRec u A R E ms m o rp sc) =
      .quotRec u (expandEnv env A) (expandEnv env R) (expandEnv env E) ms
        (expandEnv env m) (expandEnv env o) (expandEnv env rp) (expandEnv env sc) :=
  expandEnv_ind (P := fun g => g (.quotRec u A R E ms m o rp sc) =
    .quotRec u (g A) (g R) (g E) ms (g m) (g o) (g rp) (g sc)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_obsEq (env s A l r) :
    expandEnv env (.obsEq s A l r) = .obsEq s (expandEnv env A) (expandEnv env l) (expandEnv env r) :=
  expandEnv_ind (P := fun g => g (.obsEq s A l r) = .obsEq s (g A) (g l) (g r)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_refl (env s A a) :
    expandEnv env (.refl s A a) = .refl s (expandEnv env A) (expandEnv env a) :=
  expandEnv_ind (P := fun g => g (.refl s A a) = .refl s (g A) (g a)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_substS (env s A P a b e p) :
    expandEnv env (.substS s A P a b e p) =
      .substS s (expandEnv env A) (expandEnv env P) (expandEnv env a) (expandEnv env b) (expandEnv env e) (expandEnv env p) :=
  expandEnv_ind (P := fun g => g (.substS s A P a b e p) = .substS s (g A) (g P) (g a) (g b) (g e) (g p)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_cast (env u A B e v) :
    expandEnv env (.cast u A B e v) = .cast u (expandEnv env A) (expandEnv env B) (expandEnv env e) (expandEnv env v) :=
  expandEnv_ind (P := fun g => g (.cast u A B e v) = .cast u (g A) (g B) (g e) (g v)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env
private theorem expandEnv_castRefl (env u A e v) :
    expandEnv env (.castRefl u A e v) = .castRefl u (expandEnv env A) (expandEnv env e) (expandEnv env v) :=
  expandEnv_ind (P := fun g => g (.castRefl u A e v) = .castRefl u (g A) (g e) (g v)) rfl (fun _ _ _ ih => by simp [ih, substConst]) env

private theorem expandEnv_shift {env : Env} (henv : WfSmallEnv env) (k c : Nat) (t : Term) :
    (expandEnv env t).shift k c = expandEnv env (t.shift k c) :=
  wfSmallEnv_expandEnv_ind (P := fun f => ∀ t, (f t).shift k c = f (t.shift k c))
    (fun _ => rfl) (fun _ _ _ hcl ih t => by rw [substConst_shift hcl, ih]) henv t

private theorem expandEnv_subst {env : Env} (henv : WfSmallEnv env) (k : Nat) (t v : Term) :
    (expandEnv env t).subst k (expandEnv env v) = expandEnv env (t.subst k v) :=
  wfSmallEnv_expandEnv_ind (P := fun f => ∀ t v, (f t).subst k (f v) = f (t.subst k v))
    (fun _ _ => rfl) (fun _ _ _ hcl ih t v => by rw [substConst_subst hcl, ih]) henv t v

private theorem expandEnv_typeHeadTag? {env : Env} {t : Term} {tag : Term.TypeHeadTag}
    (h : t.typeHeadTag? = some tag) : (expandEnv env t).typeHeadTag? = some tag := by
  cases t with
  | sort _ => rw [expandEnv_sort]; exact h
  | ulift _ _ _ => rw [expandEnv_ulift]; exact h
  | pi _ _ _ _ _ => rw [expandEnv_pi]; exact h
  | sigma _ _ _ _ _ => rw [expandEnv_sigma]; exact h
  | unitS => rw [expandEnv_unitS]; exact h
  | emptyS => rw [expandEnv_emptyS]; exact h
  | unit => rw [expandEnv_unit]; exact h
  | empty => rw [expandEnv_empty]; exact h
  | bool => rw [expandEnv_bool]; exact h
  | wType _ _ _ => rw [expandEnv_wType]; exact h
  | quot _ _ _ _ => rw [expandEnv_quot]; exact h
  | _ => cases h

private theorem expandEnv_andS {env : Env} (henv : WfSmallEnv env) (p q : Term) :
    expandEnv env (Term.andS p q) = Term.andS (expandEnv env p) (expandEnv env q) := by
  simp [Term.andS, expandEnv_sigma, ← expandEnv_shift henv]

private theorem expandEnv_impS {env : Env} (henv : WfSmallEnv env) (p q : Term) :
    expandEnv env (Term.impS p q) = Term.impS (expandEnv env p) (expandEnv env q) := by
  simp [Term.impS, expandEnv_pi, ← expandEnv_shift henv]

private theorem expandEnv_transportSort {env : Env} (su : USort) (f t e v : Term) :
    expandEnv env (Term.transportSort su f t e v) =
      Term.transportSort su (expandEnv env f) (expandEnv env t) (expandEnv env e) (expandEnv env v) := by
  cases su <;> simp [Term.transportSort, expandEnv_app, expandEnv_fst, expandEnv_cast]

private theorem expandEnv_obsCongFam {env : Env} (henv : WfSmallEnv env) (ds cs A B a1 a2 e) :
    expandEnv env (Term.obsCongFam ds cs A B a1 a2 e) =
      Term.obsCongFam ds cs (expandEnv env A) (expandEnv env B) (expandEnv env a1) (expandEnv env a2) (expandEnv env e) := by
  simp [Term.obsCongFam, expandEnv_substS, expandEnv_lam, expandEnv_obsEq, expandEnv_sort, expandEnv_refl,
    ← expandEnv_shift henv, ← expandEnv_subst henv]

private theorem expandEnv_obsEqPiValRHS {env : Env} (henv : WfSmallEnv env) (nm ds cs A B f g) :
    expandEnv env (Term.obsEqPiValRHS nm ds cs A B f g) =
      Term.obsEqPiValRHS nm ds cs (expandEnv env A) (expandEnv env B) (expandEnv env f) (expandEnv env g) := by
  simp [Term.obsEqPiValRHS, expandEnv_pi, expandEnv_obsEq, expandEnv_app, expandEnv_var, ← expandEnv_shift henv]

private theorem expandEnv_obsEqSigmaValRHS {env : Env} (henv : WfSmallEnv env) (fs ss A B p q) :
    expandEnv env (Term.obsEqSigmaValRHS fs ss A B p q) =
      Term.obsEqSigmaValRHS fs ss (expandEnv env A) (expandEnv env B) (expandEnv env p) (expandEnv env q) := by
  cases ss with
  | sprop => simp [Term.obsEqSigmaValRHS, expandEnv_obsEq, expandEnv_fst]
  | type _ =>
    simp [Term.obsEqSigmaValRHS, expandEnv_sigma, expandEnv_obsEq, expandEnv_fst, expandEnv_snd,
      expandEnv_cast, expandEnv_var, expandEnv_obsCongFam henv, ← expandEnv_shift henv, ← expandEnv_subst henv]

private theorem expandEnv_obsEqWValRHS {env : Env} (henv : WfSmallEnv env) (u A B a1 f1 a2 f2) :
    expandEnv env (Term.obsEqWValRHS u A B a1 f1 a2 f2) =
      Term.obsEqWValRHS u (expandEnv env A) (expandEnv env B) (expandEnv env a1) (expandEnv env f1)
        (expandEnv env a2) (expandEnv env f2) := by
  simp [Term.obsEqWValRHS, expandEnv_sigma, expandEnv_obsEq, expandEnv_pi, expandEnv_app,
    expandEnv_cast, expandEnv_var, expandEnv_wType, expandEnv_obsCongFam henv, ← expandEnv_shift henv]

private theorem expandEnv_obsEqPiTyRHS {env : Env} (henv : WfSmallEnv env) (ds cs A1 B1 A2 B2) :
    expandEnv env (Term.obsEqPiTyRHS ds cs A1 B1 A2 B2) =
      Term.obsEqPiTyRHS ds cs (expandEnv env A1) (expandEnv env B1) (expandEnv env A2) (expandEnv env B2) := by
  simp [Term.obsEqPiTyRHS, expandEnv_sigma, expandEnv_obsEq, expandEnv_sort, expandEnv_pi, expandEnv_var,
    expandEnv_transportSort, ← expandEnv_shift henv, ← expandEnv_subst henv]

private theorem expandEnv_obsEqSigmaTyRHS {env : Env} (henv : WfSmallEnv env) (fs ss A1 B1 A2 B2) :
    expandEnv env (Term.obsEqSigmaTyRHS fs ss A1 B1 A2 B2) =
      Term.obsEqSigmaTyRHS fs ss (expandEnv env A1) (expandEnv env B1) (expandEnv env A2) (expandEnv env B2) := by
  simp [Term.obsEqSigmaTyRHS, expandEnv_sigma, expandEnv_obsEq, expandEnv_sort, expandEnv_pi, expandEnv_var,
    expandEnv_transportSort, ← expandEnv_shift henv, ← expandEnv_subst henv]

private theorem expandEnv_obsEqWTyRHS {env : Env} (henv : WfSmallEnv env) (u1 A1 B1 A2 B2) :
    expandEnv env (Term.obsEqWTyRHS u1 A1 B1 A2 B2) =
      Term.obsEqWTyRHS u1 (expandEnv env A1) (expandEnv env B1) (expandEnv env A2) (expandEnv env B2) := by
  simp [Term.obsEqWTyRHS, expandEnv_sigma, expandEnv_obsEq, expandEnv_sort, expandEnv_pi,
    expandEnv_app, expandEnv_cast, expandEnv_var, ← expandEnv_shift henv]

private theorem expandEnv_obsEqQuotTyRHS {env : Env} (henv : WfSmallEnv env) (u1 A1 R1 A2 R2) :
    expandEnv env (Term.obsEqQuotTyRHS u1 A1 R1 A2 R2) =
      Term.obsEqQuotTyRHS u1 (expandEnv env A1) (expandEnv env R1) (expandEnv env A2) (expandEnv env R2) := by
  simp [Term.obsEqQuotTyRHS, expandEnv_sigma, expandEnv_obsEq, expandEnv_sort, expandEnv_pi,
    expandEnv_app, expandEnv_cast, expandEnv_var, ← expandEnv_shift henv]

private theorem expandEnv_castPiRHS {env : Env} (henv : WfSmallEnv env) (nm ds cs A1 B1 A2 B2 eq f) :
    expandEnv env (Term.castPiRHS nm ds cs A1 B1 A2 B2 eq f) =
      Term.castPiRHS nm ds cs (expandEnv env A1) (expandEnv env B1) (expandEnv env A2) (expandEnv env B2)
        (expandEnv env eq) (expandEnv env f) := by
  simp [Term.castPiRHS, expandEnv_lam, expandEnv_app, expandEnv_fst, expandEnv_snd, expandEnv_var,
    expandEnv_transportSort, ← expandEnv_shift henv, ← expandEnv_subst henv]

private theorem expandEnv_castSigmaRHS {env : Env} (henv : WfSmallEnv env) (nm fs ss A1 B1 A2 B2 eq p) :
    expandEnv env (Term.castSigmaRHS nm fs ss A1 B1 A2 B2 eq p) =
      Term.castSigmaRHS nm fs ss (expandEnv env A1) (expandEnv env B1) (expandEnv env A2) (expandEnv env B2)
        (expandEnv env eq) (expandEnv env p) := by
  simp [Term.castSigmaRHS, expandEnv_pair, expandEnv_sigma, expandEnv_app, expandEnv_fst, expandEnv_snd,
    expandEnv_transportSort, ← expandEnv_subst henv]

private theorem expandEnv_castWRHS {env : Env} (henv : WfSmallEnv env) (u u1 u2 A1 B1 A2 B2 eq a f) :
    expandEnv env (Term.castWRHS u u1 u2 A1 B1 A2 B2 eq a f) =
      Term.castWRHS u u1 u2 (expandEnv env A1) (expandEnv env B1) (expandEnv env A2) (expandEnv env B2)
        (expandEnv env eq) (expandEnv env a) (expandEnv env f) := by
  simp [Term.castWRHS, expandEnv_sup, expandEnv_cast, expandEnv_fst, expandEnv_lam, expandEnv_app,
    expandEnv_wType, expandEnv_snd, expandEnv_var, ← expandEnv_shift henv]

private theorem expandEnv_castQuotRHS {env : Env} (u1 u2 A1 A2 R2 E2 eq a) :
    expandEnv env (Term.castQuotRHS u1 u2 A1 A2 R2 E2 eq a) =
      Term.castQuotRHS u1 u2 (expandEnv env A1) (expandEnv env A2) (expandEnv env R2) (expandEnv env E2)
        (expandEnv env eq) (expandEnv env a) := by
  simp [Term.castQuotRHS, expandEnv_quotMk, expandEnv_cast, expandEnv_fst]

private theorem expandEnv_wRecSupRHS {env : Env} (henv : WfSmallEnv env) (u A B ms m st a f) :
    expandEnv env (Term.wRecSupRHS u A B ms m st a f) =
      Term.wRecSupRHS u (expandEnv env A) (expandEnv env B) ms (expandEnv env m) (expandEnv env st)
        (expandEnv env a) (expandEnv env f) := by
  simp [Term.wRecSupRHS, expandEnv_app, expandEnv_lam, expandEnv_wRec, expandEnv_var, ← expandEnv_shift henv]

private theorem expandEnv_isEquivType {env : Env} (henv : WfSmallEnv env) (u A R) :
    expandEnv env (Term.isEquivType u A R) =
      Term.isEquivType u (expandEnv env A) (expandEnv env R) := by
  simp [Term.isEquivType, expandEnv_andS henv, expandEnv_pi, expandEnv_app, expandEnv_var, ← expandEnv_shift henv]

private theorem expandEnv_wStepType {env : Env} (henv : WfSmallEnv env) (u A B ms m) :
    expandEnv env (Term.wStepType u A B ms m) =
      Term.wStepType u (expandEnv env A) (expandEnv env B) ms (expandEnv env m) := by
  simp [Term.wStepType, expandEnv_pi, expandEnv_app, expandEnv_wType, expandEnv_sup, expandEnv_var, ← expandEnv_shift henv]

private theorem expandEnv_quotOnMkType {env : Env} (henv : WfSmallEnv env) (u A R E ms m) :
    expandEnv env (Term.quotOnMkType u A R E ms m) =
      Term.quotOnMkType u (expandEnv env A) (expandEnv env R) (expandEnv env E) ms (expandEnv env m) := by
  simp [Term.quotOnMkType, expandEnv_pi, expandEnv_app, expandEnv_quotMk, expandEnv_var, ← expandEnv_shift henv]

private theorem expandEnv_quotRespType {env : Env} (henv : WfSmallEnv env) (u A R E ms m onMk) :
    expandEnv env (Term.quotRespType u A R E ms m onMk) =
      Term.quotRespType u (expandEnv env A) (expandEnv env R) (expandEnv env E) ms (expandEnv env m) (expandEnv env onMk) := by
  cases ms with
  | sprop => exact expandEnv_unitS env
  | type _ =>
    simp [Term.quotRespType, expandEnv_pi, expandEnv_app, expandEnv_quot, expandEnv_quotMk,
      expandEnv_lam, expandEnv_obsEq, expandEnv_sort, expandEnv_substS, expandEnv_refl,
      expandEnv_cast, expandEnv_var, ← expandEnv_shift henv]

private theorem expandEnv_isSmallTermIn_extra {env : Env} (henv : WfSmallEnv env) :
    ∀ {extra : List String} {t : Term},
    isSmallTermIn (extra ++ envNames env) t = true →
    isSmallTermIn extra (expandEnv env t) = true := by
  induction henv with
  | empty => intro _ _ ht; simpa [Env.empty, envNames, expandEnv] using ht
  | cons =>
    next rest name ty body isThm isNc _ _ _ hbody _ _ _ ih =>
    intro extra t ht
    have hrep : isSmallTerm (expandEnv rest body) = true := by
      simpa [isSmallTerm] using ih (extra := []) (by simpa using hbody)
    have hsub : ∀ c, (extra ++ envNames ((name, Decl.defDecl [] ty body isThm isNc) :: rest)).contains c = true →
        ((name :: extra) ++ envNames rest).contains c = true := by
      intro c hc
      simp only [envNames, List.map_cons, List.contains_iff_mem, List.mem_append, List.mem_cons] at hc ⊢
      rcases hc with h1 | h2 | h3
      · exact Or.inl (Or.inr h1)
      · exact Or.inl (Or.inl h2)
      · exact Or.inr h3
    exact substConst_isSmallTermIn hrep (ih (isSmallTermIn_mono hsub ht))

private theorem expandEnv_isSmallTerm {env : Env} (henv : WfSmallEnv env) {t : Term}
    (ht : isSmallTermIn (envNames env) t = true) : isSmallTerm (expandEnv env t) = true :=
  expandEnv_isSmallTermIn_extra henv (extra := []) (by simpa using ht)

private theorem expandEnv_isSmallTyIn_extra {env : Env} (henv : WfSmallEnv env) :
    ∀ {extra : List String} {t : Term},
    isSmallTyIn (extra ++ envNames env) t = true →
    isSmallTyIn extra (expandEnv env t) = true := by
  induction henv with
  | empty => intro _ _ ht; simpa [Env.empty, envNames, expandEnv] using ht
  | cons =>
    next rest name ty body isThm isNc henv' _ _ hbody _ _ _ ih =>
    intro extra t ht
    have hrep : isSmallTerm (expandEnv rest body) = true := expandEnv_isSmallTerm henv' hbody
    have hsub : ∀ c, (extra ++ envNames ((name, Decl.defDecl [] ty body isThm isNc) :: rest)).contains c = true →
        ((name :: extra) ++ envNames rest).contains c = true := by
      intro c hc
      simp only [envNames, List.map_cons, List.contains_iff_mem, List.mem_append, List.mem_cons] at hc ⊢
      rcases hc with h1 | h2 | h3
      · exact Or.inl (Or.inr h1)
      · exact Or.inl (Or.inl h2)
      · exact Or.inr h3
    exact substConst_isSmallTyIn hrep (ih (isSmallTyIn_mono hsub ht))

private theorem expandEnv_isSmallTy {env : Env} (henv : WfSmallEnv env) {t : Term}
    (ht : isSmallTyIn (envNames env) t = true) : isSmallTy (expandEnv env t) = true :=
  expandEnv_isSmallTyIn_extra henv (extra := []) (by simpa using ht)

private theorem expandEnv_const_not_mem {env : Env} (henv : WfSmallEnv env) {c : String}
    (hnone : env.lookup c = none) : expandEnv env (.const c []) = .const c [] := by
  induction henv with
  | empty => rfl
  | cons =>
    next rest name _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [Env.lookup, List.find?] at hnone
    have hne : (name == c) = false := by
      cases h : (name == c)
      · rfl
      · simp [h] at hnone
    have hnone' : rest.lookup c = none := by simpa [Env.lookup, hne] using hnone
    have hne' : (c == name) = false := by
      cases h : (c == name)
      · rfl
      · have heq := beq_iff_eq.mp h; subst heq; simp at hne
    simp [expandEnv, ih hnone', substConst, hne']

private theorem wfSmallEnv_lookup {env : Env} (henv : WfSmallEnv env) {c : String} {d : Decl}
    (hlk : env.lookup c = some d) :
    ∃ ty body isThm isNc,
      d = .defDecl [] ty body isThm isNc ∧
      isSmallTyIn (envNames env) ty = true ∧
      isSmallTermIn (envNames env) body = true ∧
      expandEnv env (.const c []) = expandEnv env body ∧
      closedAt 0 (expandEnv env ty) = true ∧
      closedAt 0 (expandEnv env body) = true ∧
      HasTypeSmall [] (expandEnv env body) (expandEnv env ty) := by
  induction henv with
  | empty => simp [Env.empty, Env.lookup] at hlk
  | cons =>
    next rest name ty0 body0 isThm0 isNc0 henv' hnone hty0 hbody0 hclTy0 hclBody0 hHas0 ih =>
    have hsub : ∀ x, (envNames rest).contains x = true →
        (envNames ((name, Decl.defDecl [] ty0 body0 isThm0 isNc0) :: rest)).contains x = true := by
      intro x hx
      simp only [envNames, List.map_cons, List.contains_cons, Bool.or_eq_true]
      exact Or.inr hx
    simp only [Env.lookup, List.find?] at hlk
    cases heq : (name == c)
    · rw [heq] at hlk
      obtain ⟨ty, body, isThm, isNc, rfl, hty, hbody, hexp, hclTy, hclBody, hHas⟩ := ih hlk
      have htyS : isSmallTy (expandEnv rest ty) = true := expandEnv_isSmallTy henv' hty
      have hbodyS : isSmallTerm (expandEnv rest body) = true := expandEnv_isSmallTerm henv' hbody
      have hNoopTy : expandEnv ((name, .defDecl [] ty0 body0 isThm0 isNc0) :: rest) ty = expandEnv rest ty := by
        simp only [expandEnv]; exact substConst_noop_of_isSmallTy htyS
      have hNoopBody : expandEnv ((name, .defDecl [] ty0 body0 isThm0 isNc0) :: rest) body = expandEnv rest body := by
        simp only [expandEnv]; exact substConst_noop_of_isSmallTerm hbodyS
      have hNoopConst : expandEnv ((name, .defDecl [] ty0 body0 isThm0 isNc0) :: rest) (.const c []) = expandEnv rest body := by
        simp only [expandEnv, hexp]; exact substConst_noop_of_isSmallTerm hbodyS
      exact ⟨ty, body, isThm, isNc, rfl, isSmallTyIn_mono hsub hty, isSmallTermIn_mono hsub hbody,
        by rw [hNoopConst, hNoopBody], by rwa [hNoopTy], by rwa [hNoopBody], by rwa [hNoopTy, hNoopBody]⟩
    · rw [heq] at hlk; dsimp only at hlk; injection hlk with hlk; subst hlk
      have hnc : c = name := (beq_iff_eq.mp heq).symm
      subst hnc
      have htyS : isSmallTy (expandEnv rest ty0) = true := expandEnv_isSmallTy henv' hty0
      have hbodyS : isSmallTerm (expandEnv rest body0) = true := expandEnv_isSmallTerm henv' hbody0
      have hNoopTy : expandEnv ((c, .defDecl [] ty0 body0 isThm0 isNc0) :: rest) ty0 = expandEnv rest ty0 := by
        simp only [expandEnv]; exact substConst_noop_of_isSmallTy htyS
      have hNoopBody : expandEnv ((c, .defDecl [] ty0 body0 isThm0 isNc0) :: rest) body0 = expandEnv rest body0 := by
        simp only [expandEnv]; exact substConst_noop_of_isSmallTerm hbodyS
      have hConst : expandEnv ((c, .defDecl [] ty0 body0 isThm0 isNc0) :: rest) (.const c []) = expandEnv rest body0 := by
        simp only [expandEnv, expandEnv_const_not_mem henv' hnone, substConst, beq_self_eq_true, List.isEmpty_nil,
          Bool.and_self, ↓reduceIte]
      exact ⟨ty0, body0, isThm0, isNc0, rfl, isSmallTyIn_mono hsub hty0, isSmallTermIn_mono hsub hbody0,
        by rw [hConst, hNoopBody], by rwa [hNoopTy], by rwa [hNoopBody], by rwa [hNoopTy, hNoopBody]⟩

private theorem env_lookup_of_contains_envNames {env : Env} {c : String}
    (h : (envNames env).contains c = true) : ∃ d, env.lookup c = some d := by
  induction env with
  | nil => simp [envNames] at h
  | cons hd rest ih =>
    rcases hd with ⟨k, d⟩
    simp only [envNames, List.map_cons, List.contains_cons, Bool.or_eq_true, beq_iff_eq] at h
    simp only [Env.lookup, List.find?]
    cases hk : (k == c)
    · rcases h with rfl | hmem
      · simp at hk
      · exact ih (by simpa [envNames] using hmem)
    · exact ⟨d, rfl⟩

private theorem env_lookup_none_of_not_contains {env : Env} {c : String}
    (h : !(envNames env).contains c = true) : env.lookup c = none := by
  induction env with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k, d⟩
    have hne : (k == c) = false := by
      cases hk : (k == c)
      · rfl
      · have heq := beq_iff_eq.mp hk; subst heq; simp [envNames] at h
    have hrest : !(envNames rest).contains c = true := by
      cases hr : (envNames rest).contains c
      · rfl
      · simp only [envNames, List.map_cons, List.contains_cons] at h hr
        rw [hr] at h; simp at h
    simp only [Env.lookup, List.find?, hne]
    exact ih hrest

private theorem expandEnv_parRed {env : Env} (henv : WfSmallEnv env) {a b : Term}
    (hr : ParRed env a b) : ParRed Env.empty (expandEnv env a) (expandEnv env b) := by
  induction hr with
  | var i => rw [expandEnv_var]; exact .var i
  | const n ls => exact parRed_refl Env.empty _
  | delta hlk hlen =>
    obtain ⟨ty, body, isThm, isNc, hdecl, _, _, hexp, _, _, _⟩ := wfSmallEnv_lookup henv hlk
    injection hdecl with hups _ hbody _ _
    subst hups
    cases ‹List Level› with
    | cons _ _ => cases hlen
    | nil =>
      rw [hbody]
      change ParRed Env.empty (expandEnv env (.const _ [])) (expandEnv env (Term.substLevels [] body))
      have hnil : Term.substLevels [] body = body := rfl
      rw [hnil, hexp]
      exact parRed_refl Env.empty _
  | sort s => rw [expandEnv_sort]; exact .sort s
  | ulift _ ih => rw [expandEnv_ulift, expandEnv_ulift]; exact .ulift ih
  | uliftMk _ _ ih1 ih2 => rw [expandEnv_uliftMk, expandEnv_uliftMk]; exact .uliftMk ih1 ih2
  | uliftDown _ _ ih1 ih2 => rw [expandEnv_uliftDown, expandEnv_uliftDown]; exact .uliftDown ih1 ih2
  | betaULift _ ih => rw [expandEnv_uliftDown, expandEnv_uliftMk]; exact .betaULift ih
  | pi _ _ ih1 ih2 => rw [expandEnv_pi, expandEnv_pi]; exact .pi ih1 ih2
  | lam _ _ ih1 ih2 => rw [expandEnv_lam, expandEnv_lam]; exact .lam ih1 ih2
  | app _ _ ih1 ih2 => rw [expandEnv_app, expandEnv_app]; exact .app ih1 ih2
  | betaPi _ _ ih1 ih2 => rw [expandEnv_app, expandEnv_lam, ← expandEnv_subst henv]; exact .betaPi ih1 ih2
  | sigma _ _ ih1 ih2 => rw [expandEnv_sigma, expandEnv_sigma]; exact .sigma ih1 ih2
  | pair _ _ _ ih1 ih2 ih3 => rw [expandEnv_pair, expandEnv_pair]; exact .pair ih1 ih2 ih3
  | fst _ ih => rw [expandEnv_fst, expandEnv_fst]; exact .fst ih
  | betaFst _ ih => rw [expandEnv_fst, expandEnv_pair]; exact .betaFst ih
  | snd _ ih => rw [expandEnv_snd, expandEnv_snd]; exact .snd ih
  | betaSnd _ ih => rw [expandEnv_snd, expandEnv_pair]; exact .betaSnd ih
  | unitS => rw [expandEnv_unitS]; exact .unitS
  | ttS => rw [expandEnv_ttS]; exact .ttS
  | emptyS => rw [expandEnv_emptyS]; exact .emptyS
  | exfalso _ _ ih1 ih2 => rw [expandEnv_exfalso, expandEnv_exfalso]; exact .exfalso ih1 ih2
  | unit => rw [expandEnv_unit]; exact .unit
  | tt => rw [expandEnv_tt]; exact .tt
  | unitRec _ _ _ ih1 ih2 ih3 => rw [expandEnv_unitRec, expandEnv_unitRec]; exact .unitRec ih1 ih2 ih3
  | betaUnitRec _ ih => rw [expandEnv_unitRec, expandEnv_tt]; exact .betaUnitRec ih
  | empty => rw [expandEnv_empty]; exact .empty
  | emptyRec _ _ ih1 ih2 => rw [expandEnv_emptyRec, expandEnv_emptyRec]; exact .emptyRec ih1 ih2
  | bool => rw [expandEnv_bool]; exact .bool
  | btrue => rw [expandEnv_btrue]; exact .btrue
  | bfalse => rw [expandEnv_bfalse]; exact .bfalse
  | boolRec _ _ _ _ ih1 ih2 ih3 ih4 => rw [expandEnv_boolRec, expandEnv_boolRec]; exact .boolRec ih1 ih2 ih3 ih4
  | betaBoolTrue _ ih => rw [expandEnv_boolRec, expandEnv_btrue]; exact .betaBoolTrue ih
  | betaBoolFalse _ ih => rw [expandEnv_boolRec, expandEnv_bfalse]; exact .betaBoolFalse ih
  | wType _ _ ih1 ih2 => rw [expandEnv_wType, expandEnv_wType]; exact .wType ih1 ih2
  | sup _ _ _ _ ih1 ih2 ih3 ih4 => rw [expandEnv_sup, expandEnv_sup]; exact .sup ih1 ih2 ih3 ih4
  | wRec _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 => rw [expandEnv_wRec, expandEnv_wRec]; exact .wRec ih1 ih2 ih3 ih4 ih5
  | betaWRec _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    rw [expandEnv_wRec, expandEnv_sup, expandEnv_wRecSupRHS henv]; exact .betaWRec ih1 ih2 ih3 ih4 ih5 ih6
  | quot _ _ _ ih1 ih2 ih3 => rw [expandEnv_quot, expandEnv_quot]; exact .quot ih1 ih2 ih3
  | quotMk _ _ _ _ ih1 ih2 ih3 ih4 => rw [expandEnv_quotMk, expandEnv_quotMk]; exact .quotMk ih1 ih2 ih3 ih4
  | quotRec _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    rw [expandEnv_quotRec, expandEnv_quotRec]; exact .quotRec ih1 ih2 ih3 ih4 ih5 ih6 ih7
  | betaQuotRec _ _ ih1 ih2 => rw [expandEnv_quotRec, expandEnv_quotMk, expandEnv_app]; exact .betaQuotRec ih1 ih2
  | obsEq _ _ _ ih1 ih2 ih3 => rw [expandEnv_obsEq, expandEnv_obsEq]; exact .obsEq ih1 ih2 ih3
  | obsEqSProp _ _ _ => rw [expandEnv_obsEq, expandEnv_unitS]; exact .obsEqSProp _ _ _
  | obsEqPropExt hlu _ _ ih1 ih2 =>
    rw [expandEnv_obsEq, expandEnv_sort, expandEnv_andS henv, expandEnv_impS henv, expandEnv_impS henv]
    exact .obsEqPropExt hlu ih1 ih2
  | obsEqULiftVal _ _ _ ih1 ih2 ih3 =>
    rw [expandEnv_obsEq, expandEnv_ulift, expandEnv_obsEq, expandEnv_uliftDown, expandEnv_uliftDown]
    exact .obsEqULiftVal ih1 ih2 ih3
  | obsEqPiVal hcs _ _ _ _ ih1 ih2 ih3 ih4 =>
    rw [expandEnv_obsEq, expandEnv_pi, expandEnv_obsEqPiValRHS henv]
    exact .obsEqPiVal hcs ih1 ih2 ih3 ih4
  | obsEqSigmaVal hss _ _ _ _ ih1 ih2 ih3 ih4 =>
    rw [expandEnv_obsEq, expandEnv_sigma, expandEnv_obsEqSigmaValRHS henv]
    exact .obsEqSigmaVal hss ih1 ih2 ih3 ih4
  | obsEqUnitVal _ _ => rw [expandEnv_obsEq, expandEnv_unit, expandEnv_unitS]; exact .obsEqUnitVal _ _
  | obsEqEmptyVal _ _ => rw [expandEnv_obsEq, expandEnv_empty, expandEnv_unitS]; exact .obsEqEmptyVal _ _
  | obsEqBoolTT => rw [expandEnv_obsEq, expandEnv_bool, expandEnv_btrue, expandEnv_unitS]; exact .obsEqBoolTT
  | obsEqBoolFF => rw [expandEnv_obsEq, expandEnv_bool, expandEnv_bfalse, expandEnv_unitS]; exact .obsEqBoolFF
  | obsEqBoolTF => rw [expandEnv_obsEq, expandEnv_bool, expandEnv_btrue, expandEnv_bfalse, expandEnv_emptyS]; exact .obsEqBoolTF
  | obsEqBoolFT => rw [expandEnv_obsEq, expandEnv_bool, expandEnv_bfalse, expandEnv_btrue, expandEnv_emptyS]; exact .obsEqBoolFT
  | obsEqWVal _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    rw [expandEnv_obsEq, expandEnv_wType, expandEnv_sup, expandEnv_sup, expandEnv_obsEqWValRHS henv]
    exact .obsEqWVal ih1 ih2 ih3 ih4 ih5 ih6
  | obsEqQuotVal _ _ _ ih1 ih2 ih3 =>
    rw [expandEnv_obsEq, expandEnv_quot, expandEnv_quotMk, expandEnv_quotMk, expandEnv_app, expandEnv_app]
    exact .obsEqQuotVal ih1 ih2 ih3
  | obsEqSortEq hlu hdec => rw [expandEnv_obsEq, expandEnv_sort, expandEnv_sort, expandEnv_sort, expandEnv_unitS]; exact .obsEqSortEq hlu hdec
  | obsEqSortDisj hlu hdec => rw [expandEnv_obsEq, expandEnv_sort, expandEnv_sort, expandEnv_sort, expandEnv_emptyS]; exact .obsEqSortDisj hlu hdec
  | obsEqUnitTy hlu => rw [expandEnv_obsEq, expandEnv_sort, expandEnv_unit, expandEnv_unitS]; exact .obsEqUnitTy hlu
  | obsEqEmptyTy hlu => rw [expandEnv_obsEq, expandEnv_sort, expandEnv_empty, expandEnv_unitS]; exact .obsEqEmptyTy hlu
  | obsEqBoolTy hlu => rw [expandEnv_obsEq, expandEnv_sort, expandEnv_bool, expandEnv_unitS]; exact .obsEqBoolTy hlu
  | obsEqULiftTyEq hlu hu hv _ _ ih1 ih2 =>
    rw [expandEnv_obsEq, expandEnv_sort, expandEnv_ulift, expandEnv_ulift, expandEnv_obsEq, expandEnv_sort]
    exact .obsEqULiftTyEq hlu hu hv ih1 ih2
  | obsEqULiftTyDisj hlu hdisj =>
    rw [expandEnv_obsEq, expandEnv_sort, expandEnv_ulift, expandEnv_ulift, expandEnv_emptyS]
    exact .obsEqULiftTyDisj hlu hdisj
  | obsEqPiTyEq hlu hd hc _ _ _ _ ih1 ih2 ih3 ih4 =>
    rw [expandEnv_obsEq, expandEnv_sort, expandEnv_pi, expandEnv_pi, expandEnv_obsEqPiTyRHS henv]
    exact .obsEqPiTyEq hlu hd hc ih1 ih2 ih3 ih4
  | obsEqPiTyDisj hlu hdisj =>
    rw [expandEnv_obsEq, expandEnv_sort, expandEnv_pi, expandEnv_pi, expandEnv_emptyS]
    exact .obsEqPiTyDisj hlu hdisj
  | obsEqSigmaTyEq hlu hf hs _ _ _ _ ih1 ih2 ih3 ih4 =>
    rw [expandEnv_obsEq, expandEnv_sort, expandEnv_sigma, expandEnv_sigma, expandEnv_obsEqSigmaTyRHS henv]
    exact .obsEqSigmaTyEq hlu hf hs ih1 ih2 ih3 ih4
  | obsEqSigmaTyDisj hlu hdisj =>
    rw [expandEnv_obsEq, expandEnv_sort, expandEnv_sigma, expandEnv_sigma, expandEnv_emptyS]
    exact .obsEqSigmaTyDisj hlu hdisj
  | obsEqWTyEq hlu hu _ _ _ _ ih1 ih2 ih3 ih4 =>
    rw [expandEnv_obsEq, expandEnv_sort, expandEnv_wType, expandEnv_wType, expandEnv_obsEqWTyRHS henv]
    exact .obsEqWTyEq hlu hu ih1 ih2 ih3 ih4
  | obsEqWTyDisj hlu hu =>
    rw [expandEnv_obsEq, expandEnv_sort, expandEnv_wType, expandEnv_wType, expandEnv_emptyS]
    exact .obsEqWTyDisj hlu hu
  | obsEqQuotTyEq hlu hu _ _ _ _ ih1 ih2 ih3 ih4 =>
    rw [expandEnv_obsEq, expandEnv_sort, expandEnv_quot, expandEnv_quot, expandEnv_obsEqQuotTyRHS henv]
    exact .obsEqQuotTyEq hlu hu ih1 ih2 ih3 ih4
  | obsEqQuotTyDisj hlu hu =>
    rw [expandEnv_obsEq, expandEnv_sort, expandEnv_quot, expandEnv_quot, expandEnv_emptyS]
    exact .obsEqQuotTyDisj hlu hu
  | obsEqTyDisj hlu ht1 ht2 hne =>
    rw [expandEnv_obsEq, expandEnv_sort, expandEnv_emptyS]
    exact .obsEqTyDisj hlu (expandEnv_typeHeadTag? ht1) (expandEnv_typeHeadTag? ht2) hne
  | refl _ _ ih1 ih2 => rw [expandEnv_refl, expandEnv_refl]; exact .refl ih1 ih2
  | substS _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    rw [expandEnv_substS, expandEnv_substS]; exact .substS ih1 ih2 ih3 ih4 ih5 ih6
  | cast _ _ _ _ ih1 ih2 ih3 ih4 => rw [expandEnv_cast, expandEnv_cast]; exact .cast ih1 ih2 ih3 ih4
  | castSort hs _ ih => rw [expandEnv_cast, expandEnv_sort, expandEnv_sort]; exact .castSort hs ih
  | castUnit _ ih => rw [expandEnv_cast, expandEnv_unit]; exact .castUnit ih
  | castEmpty _ ih => rw [expandEnv_cast, expandEnv_empty]; exact .castEmpty ih
  | castBool _ ih => rw [expandEnv_cast, expandEnv_bool]; exact .castBool ih
  | castULift hu hv _ _ _ _ ih1 ih2 ih3 ih4 =>
    rw [expandEnv_cast, expandEnv_ulift, expandEnv_ulift, expandEnv_uliftMk, expandEnv_cast, expandEnv_uliftDown]
    exact .castULift hu hv ih1 ih2 ih3 ih4
  | castPi hd hc _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    rw [expandEnv_cast, expandEnv_pi, expandEnv_pi, expandEnv_castPiRHS henv]
    exact .castPi hd hc ih1 ih2 ih3 ih4 ih5 ih6
  | castSigma hf hs _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    rw [expandEnv_cast, expandEnv_sigma, expandEnv_sigma, expandEnv_castSigmaRHS henv]
    exact .castSigma hf hs ih1 ih2 ih3 ih4 ih5 ih6
  | castW hu _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    rw [expandEnv_cast, expandEnv_wType, expandEnv_wType, expandEnv_sup, expandEnv_castWRHS henv]
    exact .castW hu ih1 ih2 ih3 ih4 ih5 ih6 ih7
  | castQuot hu _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    rw [expandEnv_cast, expandEnv_quot, expandEnv_quot, expandEnv_quotMk, expandEnv_castQuotRHS]
    exact .castQuot hu ih1 ih2 ih3 ih4 ih5 ih6
  | castRefl _ _ _ ih1 ih2 ih3 => rw [expandEnv_castRefl, expandEnv_castRefl]; exact .castRefl ih1 ih2 ih3

private theorem expandEnv_parRedStar {env : Env} (henv : WfSmallEnv env) {a b : Term}
    (hr : ParRedStar env a b) : ParRedStar Env.empty (expandEnv env a) (expandEnv env b) := by
  induction hr with
  | refl _ => exact .refl _
  | step hab _ ih => exact .step (expandEnv_parRed henv hab) ih

/-- Syntactic predicate ensuring a term's neutral head spine is not a monomorphic defined
    constant in `names`. Automatically satisfied by every output of `Check.whnf`. -/
def noDefHead (names : List String) : Term → Bool
  | .const c ls => !(ls.isEmpty && names.contains c)
  | .app f _ => noDefHead names f
  | .fst p => noDefHead names p
  | .snd p => noDefHead names p
  | .uliftDown _ _ _ x => noDefHead names x
  | _ => true

private theorem bind_ok {α β : Type} {x : KResult α} {f : α → KResult β} {r : β}
    (h : (x >>= f) = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error e => simp [Bind.bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

private theorem whnf_noDefHead {fuel : Nat} {env : Env} (henv : WfSmallEnv env) :
    ∀ {t w : Term}, Check.whnf fuel env t = .ok w → noDefHead (envNames env) w = true := by
  induction fuel with
  | zero => intro _ _ h; cases h
  | succ fuel ih =>
    intro t w h
    unfold Check.whnf at h
    cases t with
    | const c ls =>
      dsimp only at h
      split at h
      · rename_i ups ty body isThm isNc hlk
        split at h
        · exact ih h
        · injection h with h; subst h
          obtain ⟨_, _, _, _, hdecl, _, _, _, _, _, _⟩ := wfSmallEnv_lookup henv hlk
          injection hdecl with hups _ _ _ _
          subst hups
          cases ls with
          | nil => simp at ‹¬ (0 == 0) = true›
          | cons _ _ => rfl
      · rename_i hnot
        injection h with h; subst h
        simp only [noDefHead, Bool.not_eq_true', Bool.and_eq_false_iff]
        cases hmem : (envNames env).contains c
        · exact Or.inr rfl
        · obtain ⟨d, hlk⟩ := env_lookup_of_contains_envNames hmem
          obtain ⟨ty, body, isThm, isNc, rfl, _, _, _, _, _, _⟩ := wfSmallEnv_lookup henv hlk
          exact False.elim (hnot [] ty body isThm isNc hlk)
    | uliftDown u v A x =>
      rcases bind_ok h with ⟨x', hx', h1⟩
      split at h1
      · exact ih h1
      · injection h1 with h1; subst h1; simp only [noDefHead]; exact ih hx'
    | app f a =>
      rcases bind_ok h with ⟨f', hf', h1⟩
      split at h1
      · exact ih h1
      · injection h1 with h1; subst h1; simp only [noDefHead]; exact ih hf'
    | fst p =>
      rcases bind_ok h with ⟨p', hp', h1⟩
      split at h1
      · exact ih h1
      · injection h1 with h1; subst h1; simp only [noDefHead]; exact ih hp'
    | snd p =>
      rcases bind_ok h with ⟨p', hp', h1⟩
      split at h1
      · exact ih h1
      · injection h1 with h1; subst h1; simp only [noDefHead]; exact ih hp'
    | unitRec ms m o sc =>
      rcases bind_ok h with ⟨sc', _, h1⟩
      cases sc' with
      | tt => exact ih h1
      | _ => injection h1 with h1; subst h1; rfl
    | boolRec ms m t f sc =>
      rcases bind_ok h with ⟨sc', _, h1⟩
      cases sc' with
      | btrue => exact ih h1
      | bfalse => exact ih h1
      | _ => injection h1 with h1; subst h1; rfl
    | wRec u A B ms m st sc =>
      rcases bind_ok h with ⟨sc', _, h1⟩
      cases sc' with
      | sup _ _ _ _ _ => exact ih h1
      | _ => injection h1 with h1; subst h1; rfl
    | quotRec u A R E ms m o rp sc =>
      rcases bind_ok h with ⟨sc', _, h1⟩
      cases sc' with
      | quotMk _ _ _ _ _ => exact ih h1
      | _ => injection h1 with h1; subst h1; rfl
    | obsEq s ty l r =>
      cases s with
      | sprop => injection h with h; subst h; rfl
      | type lu =>
        rcases bind_ok h with ⟨ty', _, h1⟩
        cases ty' with
        | sort s0 =>
          cases s0 with
          | sprop =>
            dsimp only at h1
            split at h1
            · exact ih h1
            · injection h1 with h1; subst h1; rfl
          | type u =>
            dsimp only at h1
            split at h1
            · rcases bind_ok h1 with ⟨l', _, h2⟩
              rcases bind_ok h2 with ⟨r', _, h3⟩
              split at h3
              all_goals try (injection h3 with h3; subst h3; rfl)
              all_goals try (split at h3 <;> first | (injection h3 with h3; subst h3; rfl) | exact ih h3)
              all_goals (split at h3 <;> first | (split at h3 <;> (injection h3 with h3; subst h3; rfl)) | (injection h3 with h3; subst h3; rfl))
            · injection h1 with h1; subst h1; rfl
        | ulift _ _ _ => exact ih h1
        | pi _ _ _ _ _ =>
          dsimp only at h1
          split at h1
          · exact ih h1
          · injection h1 with h1; subst h1; rfl
        | sigma _ _ _ _ _ =>
          dsimp only at h1
          split at h1
          · exact ih h1
          · injection h1 with h1; subst h1; rfl
        | unit => injection h1 with h1; subst h1; rfl
        | empty => injection h1 with h1; subst h1; rfl
        | bool =>
          rcases bind_ok h1 with ⟨l', _, h2⟩
          rcases bind_ok h2 with ⟨r', _, h3⟩
          split at h3 <;> (injection h3 with h3; subst h3; rfl)
        | wType _ _ _ =>
          rcases bind_ok h1 with ⟨l', _, h2⟩
          rcases bind_ok h2 with ⟨r', _, h3⟩
          split at h3
          · exact ih h3
          · injection h3 with h3; subst h3; rfl
        | quot _ _ _ _ =>
          rcases bind_ok h1 with ⟨l', _, h2⟩
          rcases bind_ok h2 with ⟨r', _, h3⟩
          split at h3
          · exact ih h3
          · injection h3 with h3; subst h3; rfl
        | _ => injection h1 with h1; subst h1; rfl
    | cast u fTy tTy eq val =>
      rcases bind_ok h with ⟨f', _, h1⟩
      rcases bind_ok h1 with ⟨t', _, h2⟩
      split at h2
      all_goals try (split at h2 <;> first | exact ih h2 | (injection h2 with h2; subst h2; rfl))
      all_goals try exact ih h2
      all_goals try (injection h2 with h2; subst h2; rfl)
      all_goals (
        split at h2
        · rcases bind_ok h2 with ⟨v', _, h3⟩
          split at h3
          · exact ih h3
          · injection h3 with h3; subst h3; rfl
        · injection h2 with h2; subst h2; rfl)
    | _ => injection h with h; subst h; rfl

-- ==================== 4. Closure of `isSmallTerm`, `isSmallTy`, `isSmallDefEqTy` Under `ParRed Env.empty` ====================

private theorem isSortType0_parRed {env : Env} {a b : Term} (hr : ParRed env a b)
    (h : isSortType0 a = true) : isSortType0 b = true := by
  cases a with
  | sort s =>
    cases hr
    exact h
  | _ => simp [isSortType0] at h

private theorem isSortType1_parRed {env : Env} {a b : Term} (hr : ParRed env a b)
    (h : isSortType1 a = true) : isSortType1 b = true := by
  cases a with
  | sort s =>
    cases hr
    exact h
  | _ => simp [isSortType1] at h

private theorem isSmallTerm_parRed {env : Env} (henv : WfSmallEnv env) {a b : Term} (hr : ParRed env a b)
    (h : isSmallTermIn (envNames env) a = true) : isSmallTermIn (envNames env) b = true := by
  induction hr with
  | var _ | sort _ | unitS | ttS | emptyS | unit | tt | empty | bool | btrue | bfalse => exact h
  | const _ _ => exact h
  | delta hlk hlen =>
    obtain ⟨_, body, _, _, hdecl, _, hbody, _, _, _, _⟩ := wfSmallEnv_lookup henv hlk
    injection hdecl with hups _ hbodyEq _ _
    subst hups; subst hbodyEq
    cases ‹List Level› with
    | cons _ _ => cases hlen
    | nil => exact hbody
  | ulift _ ih =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih h.2⟩
  | uliftMk _ _ ihA ihx =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, ihA h.1.2⟩, ihx h.2⟩
  | uliftDown _ _ ihA ihx =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, ihA h.1.2⟩, ihx h.2⟩
  | betaULift _ ihx =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h; exact ihx h.2.2
  | pi _ _ ihA ihB =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, ihA h.1.2⟩, ihB h.2⟩
  | lam hrA _ ihA ihB =>
    simp only [isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨?_, ihB h.2⟩
    rcases h.1 with hA | hA
    · exact Or.inl (ihA hA)
    · exact Or.inr (isSortType0_parRed hrA hA)
  | app _ _ ihf iha =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨ihf h.1, iha h.2⟩
  | betaPi _ _ ihb iha =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h
    exact isSmallTerm_subst 0 (ihb h.1.2) (iha h.2)
  | sigma _ _ ihA ihB =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, ihA h.1.2⟩, ihB h.2⟩
  | pair _ _ _ iha ihb ihs =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨⟨iha h.1.1, ihb h.1.2⟩, ihs h.2⟩
  | fst _ ih => exact ih h
  | betaFst _ iha => simp only [isSmallTermIn, Bool.and_eq_true] at h; exact iha h.1.1
  | snd _ ih => exact ih h
  | betaSnd _ ihb => simp only [isSmallTermIn, Bool.and_eq_true] at h; exact ihb h.1.2
  | exfalso _ _ ihA ihp =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨ihA h.1, ihp h.2⟩
  | unitRec _ _ _ ihm iho ihsc =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨⟨⟨h.1.1.1, ihm h.1.1.2⟩, iho h.1.2⟩, ihsc h.2⟩
  | betaUnitRec _ iho =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h; exact iho h.1.2
  | emptyRec _ _ ihm ihsc =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, ihm h.1.2⟩, ihsc h.2⟩
  | boolRec _ _ _ _ ihm iht ihf ihsc =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨h.1.1.1.1, ihm h.1.1.1.2⟩, iht h.1.1.2⟩, ihf h.1.2⟩, ihsc h.2⟩
  | betaBoolTrue _ iht =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h; exact iht h.1.1.2
  | betaBoolFalse _ ihf =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h; exact ihf h.1.2
  | wType _ _ ihA ihB =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, ihA h.1.2⟩, ihB h.2⟩
  | sup _ _ _ _ ihA ihB iha ihf =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨h.1.1.1.1, ihA h.1.1.1.2⟩, ihB h.1.1.2⟩, iha h.1.2⟩, ihf h.2⟩
  | wRec _ _ _ _ _ ihA ihB ihm ihst ihsc =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2⟩, ihA h.1.1.1.1.2⟩, ihB h.1.1.1.2⟩, ihm h.1.1.2⟩, ihst h.1.2⟩, ihsc h.2⟩
  | betaWRec _ _ _ _ _ _ ihA ihB ihm ihst ihx ihf =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h
    exact isSmallTerm_wRecSupRHS h.1.1.1.1.1.1 h.1.1.1.1.1.2 (ihA h.1.1.1.1.2) (ihB h.1.1.1.2)
      (ihm h.1.1.2) (ihst h.1.2) (ihx h.2.1.2) (ihf h.2.2)
  | quot _ _ _ ihA ihR ihE =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢; exact ⟨⟨⟨h.1.1.1, ihA h.1.1.2⟩, ihR h.1.2⟩, ihE h.2⟩
  | quotMk _ _ _ _ ihA ihR ihE iha =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨h.1.1.1.1, ihA h.1.1.1.2⟩, ihR h.1.1.2⟩, ihE h.1.2⟩, iha h.2⟩
  | quotRec _ _ _ _ _ _ _ ihA ihR ihE ihm iho ihrp ihsc =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2⟩, ihA h.1.1.1.1.1.1.2⟩, ihR h.1.1.1.1.1.2⟩,
      ihE h.1.1.1.1.2⟩, ihm h.1.1.1.2⟩, iho h.1.1.2⟩, ihrp h.1.2⟩, ihsc h.2⟩
  | betaQuotRec _ _ iho ihx =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢
    exact ⟨iho h.1.1.2, ihx h.2.2⟩
  | obsEq hrA _ _ ihA ihl ihr =>
    simp only [isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨⟨?_, ihl h.1.2⟩, ihr h.2⟩
    rcases h.1.1 with ⟨hs0, hA⟩ | h1
    · exact Or.inl ⟨hs0, ihA hA⟩
    · refine Or.inr ?_
      cases ‹USort› with
      | sprop => cases h1
      | type l1 =>
        simp only [Bool.and_eq_true] at h1 ⊢
        exact ⟨h1.1, isSortType0_parRed hrA h1.2⟩
  | obsEqSProp _ _ _ => rfl
  | obsEqPropExt _ _ _ ihP ihQ =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h
    exact isSmallTerm_andS (isSmallTerm_impS (ihP h.1.2) (ihQ h.2)) (isSmallTerm_impS (ihQ h.2) (ihP h.1.2))
  | obsEqULiftVal _ _ _ ihA ihx ihy =>
    simp only [isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.1.1 with ⟨_, hUL⟩ | h1
    · simp only [isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true] at hUL ⊢
      have hsu := isSmallSort0_of_isLevel0 hUL.1.1
      exact ⟨⟨Or.inl ⟨hsu, ihA hUL.2⟩, ⟨⟨hUL.1.1, hUL.1.2⟩, ihA hUL.2⟩, ihx h.1.2⟩,
        ⟨⟨⟨hUL.1.1, hUL.1.2⟩, ihA hUL.2⟩, ihy h.2⟩⟩
    · simp [isSortType0] at h1
  | obsEqPiVal _ _ _ _ _ ihA ihB ihf ihg =>
    simp only [isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.1.1 with ⟨_, hPi⟩ | h1
    · exact isSmallTerm_obsEqPiValRHS hPi.1.1.1 hPi.1.1.2 (ihA hPi.1.2) (ihB hPi.2) (ihf h.1.2) (ihg h.2)
    · simp [isSortType0] at h1
  | obsEqSigmaVal _ _ _ _ _ ihA ihB ihp ihq =>
    simp only [isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.1.1 with ⟨_, hSig⟩ | h1
    · exact isSmallTerm_obsEqSigmaValRHS hSig.1.1.1 hSig.1.1.2 (ihA hSig.1.2) (ihB hSig.2) (ihp h.1.2) (ihq h.2)
    · simp [isSortType0] at h1
  | obsEqUnitVal _ _ | obsEqEmptyVal _ _ | obsEqBoolTT | obsEqBoolFF | obsEqBoolTF | obsEqBoolFT => rfl
  | obsEqWVal _ _ _ _ _ _ ihA ihB iha1 ihf1 iha2 ihf2 =>
    simp only [isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.1.1 with ⟨_, hW⟩ | h1
    · exact isSmallTerm_obsEqWValRHS hW.1.1 (ihA hW.1.2) (ihB hW.2)
        (iha1 h.1.2.1.2) (ihf1 h.1.2.2) (iha2 h.2.1.2) (ihf2 h.2.2)
    · simp [isSortType0] at h1
  | obsEqQuotVal _ _ _ ihR iha ihb =>
    simp only [isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.1.1 with ⟨_, hQ⟩ | h1
    · simp only [isSmallTermIn, Bool.and_eq_true]
      exact ⟨⟨ihR hQ.1.2, iha h.1.2.2⟩, ihb h.2.2⟩
    · simp [isSortType0] at h1
  | obsEqSortEq _ _ | obsEqSortDisj _ _ | obsEqUnitTy _ | obsEqEmptyTy _ | obsEqBoolTy _
  | obsEqULiftTyDisj _ _ | obsEqPiTyDisj _ _ | obsEqSigmaTyDisj _ _
  | obsEqWTyDisj _ _ | obsEqQuotTyDisj _ _ | obsEqTyDisj _ _ _ _ => rfl
  | obsEqULiftTyEq _ _ _ _ _ ihA1 ihA2 =>
    simp only [isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    have hu0 := (isLevel0_iff _).mp h.1.2.1.1
    refine ⟨⟨Or.inr ⟨?_, ?_⟩, ihA1 h.1.2.2⟩, ihA2 h.2.2⟩
    · simp [isLevel1, level0_succ, hu0]
    · simp [isSortType0, hu0]
  | obsEqPiTyEq _ _ _ _ _ _ _ ihA1 ihB1 ihA2 ihB2 =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h
    exact isSmallTerm_obsEqPiTyRHS h.1.2.1.1.1 h.1.2.1.1.2
      (ihA1 h.1.2.1.2) (ihB1 h.1.2.2) (ihA2 h.2.1.2) (ihB2 h.2.2)
  | obsEqSigmaTyEq _ _ _ _ _ _ _ ihA1 ihB1 ihA2 ihB2 =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h
    exact isSmallTerm_obsEqSigmaTyRHS h.1.2.1.1.1 h.1.2.1.1.2
      (ihA1 h.1.2.1.2) (ihB1 h.1.2.2) (ihA2 h.2.1.2) (ihB2 h.2.2)
  | obsEqWTyEq _ _ _ _ _ _ ihA1 ihB1 ihA2 ihB2 =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h
    exact isSmallTerm_obsEqWTyRHS h.1.2.1.1 (ihA1 h.1.2.1.2) (ihB1 h.1.2.2) (ihA2 h.2.1.2) (ihB2 h.2.2)
  | obsEqQuotTyEq _ _ _ _ _ _ ihA1 ihR1 ihA2 ihR2 =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h
    exact isSmallTerm_obsEqQuotTyRHS h.1.2.1.1.1 (ihA1 h.1.2.1.1.2) (ihR1 h.1.2.1.2) (ihA2 h.2.1.1.2) (ihR2 h.2.1.2)
  | refl hrA _ ihA iha =>
    simp only [isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨?_, iha h.2⟩
    rcases h.1 with ⟨hs0, hA⟩ | h1
    · exact Or.inl ⟨hs0, ihA hA⟩
    · refine Or.inr ?_
      cases ‹USort› with
      | sprop => cases h1
      | type l1 =>
        simp only [Bool.and_eq_true] at h1 ⊢
        exact ⟨h1.1, isSortType0_parRed hrA h1.2⟩
  | substS hrA _ _ _ _ _ ihA ihP iha ihb ihe ihp =>
    simp only [isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨⟨⟨⟨⟨?_, ihP h.1.1.1.1.2⟩, iha h.1.1.1.2⟩, ihb h.1.1.2⟩, ihe h.1.2⟩, ihp h.2⟩
    rcases h.1.1.1.1.1 with ⟨hs0, hA⟩ | h1
    · exact Or.inl ⟨hs0, ihA hA⟩
    · refine Or.inr ?_
      cases ‹USort› with
      | sprop => cases h1
      | type l1 =>
        simp only [Bool.and_eq_true] at h1 ⊢
        exact ⟨h1.1, isSortType0_parRed hrA h1.2⟩
  | cast _ _ _ _ ihf iht ihe ihv =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨h.1.1.1.1, ihf h.1.1.1.2⟩, iht h.1.1.2⟩, ihe h.1.2⟩, ihv h.2⟩
  | castSort _ _ ihv | castUnit _ ihv | castEmpty _ ihv | castBool _ ihv =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h; exact ihv h.2
  | castULift _ _ _ _ _ _ ihA1 ihA2 ihe ihv =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.2.1.1, h.1.1.2.1.2⟩, ihA2 h.1.1.2.2⟩,
      ⟨⟨⟨⟨h.1.1.1.2.1.1, ihA1 h.1.1.1.2.2⟩, ihA2 h.1.1.2.2⟩, ihe h.1.2⟩,
       ⟨⟨⟨h.1.1.1.2.1.1, h.1.1.1.2.1.2⟩, ihA1 h.1.1.1.2.2⟩, ihv h.2⟩⟩⟩
  | castPi _ _ _ _ _ _ _ _ ihA1 ihB1 ihA2 ihB2 ihe ihf =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h
    exact isSmallTerm_castPiRHS h.1.1.1.2.1.1.1 h.1.1.1.2.1.1.2
      (ihA1 h.1.1.1.2.1.2) (ihB1 h.1.1.1.2.2) (ihA2 h.1.1.2.1.2) (ihB2 h.1.1.2.2) (ihe h.1.2) (ihf h.2)
  | castSigma _ _ _ _ _ _ _ _ ihA1 ihB1 ihA2 ihB2 ihe ihp =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h
    exact isSmallTerm_castSigmaRHS h.1.1.1.2.1.1.1 h.1.1.1.2.1.1.2
      (ihA1 h.1.1.1.2.1.2) (ihB1 h.1.1.1.2.2) (ihA2 h.1.1.2.1.2) (ihB2 h.1.1.2.2) (ihe h.1.2) (ihp h.2)
  | castW _ _ _ _ _ _ _ _ ihA1 ihB1 ihA2 ihB2 ihe iha ihf =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h
    exact isSmallTerm_castWRHS h.1.1.1.1 h.1.1.1.2.1.1 h.1.1.2.1.1
      (ihA1 h.1.1.1.2.1.2) (ihB1 h.1.1.1.2.2) (ihA2 h.1.1.2.1.2) (ihB2 h.1.1.2.2)
      (ihe h.1.2) (iha h.2.1.2) (ihf h.2.2)
  | castQuot _ _ _ _ _ _ _ ihA1 ihA2 ihR2 ihE2 ihe iha =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h
    exact isSmallTerm_castQuotRHS h.1.1.1.2.1.1.1 h.1.1.2.1.1.1
      (ihA1 h.1.1.1.2.1.1.2) (ihA2 h.1.1.2.1.1.2) (ihR2 h.1.1.2.1.2) (ihE2 h.1.1.2.2)
      (ihe h.1.2) (iha h.2.2)
  | castRefl _ _ _ ihA ihe ihv =>
    simp only [isSmallTermIn, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.1, ihA h.1.1.2⟩, ihe h.1.2⟩, ihv h.2⟩

private theorem isSmallTerm_parRedStar {env : Env} (henv : WfSmallEnv env) {a b : Term} (hr : ParRedStar env a b)
    (h : isSmallTermIn (envNames env) a = true) : isSmallTermIn (envNames env) b = true := by
  induction hr with
  | refl _ => exact h
  | step hab _ ih => exact ih (isSmallTerm_parRed henv hab h)

private theorem isSmallTy_parRed {env : Env} (henv : WfSmallEnv env) {a b : Term} (hr : ParRed env a b)
    (h : isSmallTyIn (envNames env) a = true) : isSmallTyIn (envNames env) b = true := by
  cases a with
  | sort s =>
    cases hr
    exact h
  | pi nm ds cs A B =>
    cases hr with
    | pi hrA hrB =>
      simp only [isSmallTyIn, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
      refine ⟨⟨?_, h.1.2⟩, isSmallTy_parRed henv hrB h.2⟩
      rcases h.1.1 with ⟨hs0, hA⟩ | h1
      · exact Or.inl ⟨hs0, isSmallTerm_parRed henv hrA hA⟩
      · refine Or.inr ?_
        cases ds with
        | sprop => cases h1
        | type l =>
          simp only [Bool.and_eq_true] at h1 ⊢
          exact ⟨h1.1, isSortType0_parRed hrA h1.2⟩
  | _ => exact isSmallTerm_to_ty (isSmallTerm_parRed henv hr h)

private theorem isSmallTy_parRedStar {env : Env} (henv : WfSmallEnv env) {a b : Term} (hr : ParRedStar env a b)
    (h : isSmallTyIn (envNames env) a = true) : isSmallTyIn (envNames env) b = true := by
  induction hr with
  | refl _ => exact h
  | step hab _ ih => exact ih (isSmallTy_parRed henv hab h)

private theorem isSmallDefEqTy_parRedStar {env : Env} (henv : WfSmallEnv env) {a b : Term} (hr : ParRedStar env a b)
    (h : isSmallDefEqTyIn (envNames env) a = true) : isSmallDefEqTyIn (envNames env) b = true := by
  simp only [isSmallDefEqTyIn, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact Or.inl (isSmallTy_parRedStar henv hr h)
  · induction hr with
    | refl _ => exact Or.inr h
    | step hab _ ih => exact ih (isSortType1_parRed hab h)

private theorem isSmallTy_not_sort_type1 {A : Term} (hA : isSmallTy A = true)
    (l : Level) (hl : level0 l = 1) : ¬ ParRedStar Env.empty A (.sort (.type l)) := by
  intro hr
  have hS := isSmallTy_parRedStar .empty hr hA
  simp only [isSmallTyIn, isLevel0, beq_iff_eq] at hS
  omega

-- ==================== 5. Standalone Sort-Conversion & Bind Helpers ====================

private theorem whnf_sort_self (fuel : Nat) (env : Env) (s : USort) :
    ∀ t', Check.whnf fuel env (.sort s) = .ok t' → t' = .sort s := by
  cases fuel with
  | zero => intro _ h; cases h
  | succ _ => intro _ h; injection h with h; exact h.symm

private theorem isDefEqNeu_sort_right_err (fuel : Nat) (env : Env) (Γ : Ctx) (w1 : Term) (s : USort) :
    ∀ T, Check.isDefEqNeu fuel env Γ w1 (.sort s) ≠ .ok T := by
  cases fuel with
  | zero => intro _ h; cases h
  | succ _ =>
    intro _ h
    unfold Check.isDefEqNeu at h
    cases w1 <;> cases h

private theorem isDefEqNeu_sort_left_err (fuel : Nat) (env : Env) (Γ : Ctx) (s : USort) (w2 : Term) :
    ∀ T, Check.isDefEqNeu fuel env Γ (.sort s) w2 ≠ .ok T := by
  cases fuel with
  | zero => intro _ h; cases h
  | succ _ =>
    intro _ h
    unfold Check.isDefEqNeu at h
    cases w2 <;> cases h

private theorem checkType_sort_not_sprop (fuel : Nat) (env : Env) (Γ : Ctx) (s : USort) :
    Check.checkType fuel env Γ (.sort s) ≠ .ok .sprop := by
  cases fuel with
  | zero => intro h; cases h
  | succ fuel' =>
    intro h
    unfold Check.checkType at h
    rcases bind_ok h with ⟨ty, hty, hrest⟩
    rcases bind_ok hrest with ⟨tyW, htyW, hfin⟩
    cases fuel' with
    | zero => cases hty
    | succ _ =>
      unfold Check.infer at hty
      injection hty with hty; subst hty
      have hw := whnf_sort_self _ _ _ _ htyW; subst hw
      injection hfin with hfin
      cases s <;> cases hfin

/-- If `Check.isDefEq` equates `t1` with `.sort s2` at `.sort sTy`, then `t1` reduces to an equivalent sort. -/
private theorem isDefEq_sort_right_inv {fuel : Nat} {env : Env} {Γ : Ctx} {t1 : Term} {s2 sTy : USort}
    (h : Check.isDefEq fuel env Γ t1 (.sort s2) (.sort sTy) = .ok true) :
    ∃ s1, ParRedStar env t1 (.sort s1) ∧ s1.eqv s2 = true := by
  cases fuel with
  | zero => cases h
  | succ fuel' =>
    unfold Check.isDefEq at h
    split at h
    · rename_i heq; subst heq
      refine ⟨s2, .refl _, ?_⟩
      cases s2 with | sprop => rfl | type l => exact (Level.eqv_iff_eval l l).mpr (fun _ => rfl)
    · split at h
      · rename_i hct; exact absurd hct (checkType_sort_not_sprop _ _ _ _)
      · rcases bind_ok h with ⟨tyW, htyW, h1⟩
        have htyEq := whnf_sort_self _ _ _ _ htyW; subst htyEq
        rcases bind_ok h1 with ⟨w1, hw1, h2⟩
        rcases bind_ok h2 with ⟨w2, hw2, h3⟩
        have hw2Eq := whnf_sort_self _ _ _ _ hw2; subst hw2Eq
        split at h3
        · rename_i heq; subst heq
          refine ⟨s2, whnf_sound fuel' env t1 (.sort s2) hw1, ?_⟩
          cases s2 with | sprop => rfl | type l => exact (Level.eqv_iff_eval l l).mpr (fun _ => rfl)
        · cases w1 with
          | sort s1 =>
            injection h3 with h3
            exact ⟨s1, whnf_sound fuel' env t1 (.sort s1) hw1, h3⟩
          | _ =>
            dsimp only at h3
            split at h3
            · rename_i T hneu; exact absurd hneu (isDefEqNeu_sort_right_err _ _ _ _ _ T)
            · cases h3
            · cases h3

/-- If `Check.isDefEq` equates `.sort s1` with `t2` at `.sort sTy`, then `t2` reduces to an equivalent sort. -/
private theorem isDefEq_sort_left_inv {fuel : Nat} {env : Env} {Γ : Ctx} {s1 : USort} {t2 : Term} {sTy : USort}
    (h : Check.isDefEq fuel env Γ (.sort s1) t2 (.sort sTy) = .ok true) :
    ∃ s2, ParRedStar env t2 (.sort s2) ∧ s1.eqv s2 = true := by
  cases fuel with
  | zero => cases h
  | succ fuel' =>
    unfold Check.isDefEq at h
    split at h
    · rename_i heq; subst heq
      refine ⟨s1, .refl _, ?_⟩
      cases s1 with | sprop => rfl | type l => exact (Level.eqv_iff_eval l l).mpr (fun _ => rfl)
    · split at h
      · rename_i hct; exact absurd hct (checkType_sort_not_sprop _ _ _ _)
      · rcases bind_ok h with ⟨tyW, htyW, h1⟩
        have htyEq := whnf_sort_self _ _ _ _ htyW; subst htyEq
        rcases bind_ok h1 with ⟨w1, hw1, h2⟩
        have hw1Eq := whnf_sort_self _ _ _ _ hw1; subst hw1Eq
        rcases bind_ok h2 with ⟨w2, hw2, h3⟩
        split at h3
        · rename_i heq; subst heq
          refine ⟨s1, whnf_sound fuel' env t2 (.sort s1) hw2, ?_⟩
          cases s1 with | sprop => rfl | type l => exact (Level.eqv_iff_eval l l).mpr (fun _ => rfl)
        · cases w2 with
          | sort s2 =>
            injection h3 with h3
            exact ⟨s2, whnf_sound fuel' env t2 (.sort s2) hw2, h3⟩
          | _ =>
            dsimp only at h3
            split at h3
            · rename_i T hneu; exact absurd hneu (isDefEqNeu_sort_left_err _ _ _ _ _ T)
            · cases h3
            · cases h3

private theorem parRedStar_pi_not_sort_ex {nm ds cs A B s}
    (h : ParRedStar Env.empty (.pi nm ds cs A B) (.sort s)) : False := by
  have hc : ∀ x y, ParRed Env.empty x y →
      (∃ n d c a b, x = .pi n d c a b) → (∃ n d c a b, y = .pi n d c a b) := by
    intro x y hr ⟨_, _, _, _, _, hx⟩; subst hx; cases hr; exact ⟨_, _, _, _, _, rfl⟩
  have hstar : ∀ x y, ParRedStar Env.empty x y →
      (∃ n d c a b, x = .pi n d c a b) → (∃ n d c a b, y = .pi n d c a b) := by
    intro x y hr; induction hr with
    | refl _ => exact id
    | step hab _ ih => intro hx; exact ih (hc _ _ hab hx)
  obtain ⟨_, _, _, _, _, heq⟩ := hstar _ _ h ⟨_, _, _, _, _, rfl⟩
  cases heq

private theorem parRedStar_sigma_not_sort_ex {nm fs ss A B s}
    (h : ParRedStar Env.empty (.sigma nm fs ss A B) (.sort s)) : False := by
  have hc : ∀ x y, ParRed Env.empty x y →
      (∃ n d c a b, x = .sigma n d c a b) → (∃ n d c a b, y = .sigma n d c a b) := by
    intro x y hr ⟨_, _, _, _, _, hx⟩; subst hx; cases hr; exact ⟨_, _, _, _, _, rfl⟩
  have hstar : ∀ x y, ParRedStar Env.empty x y →
      (∃ n d c a b, x = .sigma n d c a b) → (∃ n d c a b, y = .sigma n d c a b) := by
    intro x y hr; induction hr with
    | refl _ => exact id
    | step hab _ ih => intro hx; exact ih (hc _ _ hab hx)
  obtain ⟨_, _, _, _, _, heq⟩ := hstar _ _ h ⟨_, _, _, _, _, rfl⟩
  cases heq

private theorem parRedStar_ulift_not_sort_ex {u v A s}
    (h : ParRedStar Env.empty (.ulift u v A) (.sort s)) : False := by
  have hc : ∀ x y, ParRed Env.empty x y →
      (∃ u' v' a', x = .ulift u' v' a') → (∃ u' v' a', y = .ulift u' v' a') := by
    intro x y hr ⟨_, _, _, hx⟩; subst hx; cases hr; exact ⟨_, _, _, rfl⟩
  have hstar : ∀ x y, ParRedStar Env.empty x y →
      (∃ u' v' a', x = .ulift u' v' a') → (∃ u' v' a', y = .ulift u' v' a') := by
    intro x y hr; induction hr with
    | refl _ => exact id
    | step hab _ ih => intro hx; exact ih (hc _ _ hab hx)
  obtain ⟨_, _, _, heq⟩ := hstar _ _ h ⟨_, _, _, rfl⟩
  cases heq

private theorem parRedStar_not_sort_of_whnf_nonSort {A tyW : Term} {s : USort}
    (h1 : ParRedStar Env.empty A tyW) (h2 : ParRedStar Env.empty A (.sort s)) :
    ParRedStar Env.empty tyW (.sort s) := by
  have hcl : ClosedEnv Env.empty := fun _ _ _ _ _ => by simp [Env.empty, Env.lookup]
  obtain ⟨u, hu1, hu2⟩ := parRedStar_confluence hcl h1 h2
  have huEq := parRedStar_sort hu2
  subst huEq
  exact hu1

private theorem isSmallTerm_of_neu_ok {fuel : Nat} {env : Env} {Γ : Ctx} {n1 n2 T : Term}
    (h1 : isSmallTyIn (envNames env) n1 = true) (h2 : isSmallTyIn (envNames env) n2 = true)
    (hneu : Check.isDefEqNeu fuel env Γ n1 n2 = .ok T) :
    isSmallTermIn (envNames env) n1 = true ∧ isSmallTermIn (envNames env) n2 = true := by
  cases fuel with
  | zero => cases hneu
  | succ _ =>
    constructor
    · cases n1 with
      | sort s => cases s with | sprop => rfl | type _ => unfold Check.isDefEqNeu at hneu; cases hneu
      | pi _ _ _ _ _ => unfold Check.isDefEqNeu at hneu; cases hneu
      | _ => exact h1
    · cases n2 with
      | sort s => cases s with | sprop => rfl | type _ => unfold Check.isDefEqNeu at hneu; cases n1 <;> cases hneu
      | pi _ _ _ _ _ => unfold Check.isDefEqNeu at hneu; cases n1 <;> cases hneu
      | _ => exact h2

-- ==================== 6. Main 5-Way Executable Bridge (`Check` → `HasTypeSmall`) ====================

private def IsSmallFor (env : Env) (A t : Term) : Prop :=
  isSmallTermIn (envNames env) t = true ∨
  (∃ s, ParRedStar Env.empty (expandEnv env A) (.sort s) ∧ isSmallTyIn (envNames env) t = true)

private theorem isSmallFor_to_ty {env : Env} {A t : Term} (h : IsSmallFor env A t) :
    isSmallTyIn (envNames env) t = true := by
  rcases h with ht | ⟨_, _, ht⟩
  · exact isSmallTerm_to_ty ht
  · exact ht

private theorem isSmallFor_term {env : Env} {A t : Term} (h : isSmallTermIn (envNames env) t = true) :
    IsSmallFor env A t :=
  Or.inl h

private theorem isSmallFor_sort {env : Env} {s : USort} {t : Term} (h : isSmallTyIn (envNames env) t = true) :
    IsSmallFor env (.sort s) t :=
  Or.inr ⟨s, by rw [expandEnv_sort]; exact .refl _, h⟩

local macro "exp_norm" henv:ident : tactic =>
  `(tactic| simp only [
    expandEnv_var, expandEnv_sort, expandEnv_ulift, expandEnv_uliftMk, expandEnv_uliftDown,
    expandEnv_pi, expandEnv_lam, expandEnv_app, expandEnv_sigma, expandEnv_pair,
    expandEnv_fst, expandEnv_snd, expandEnv_unitS, expandEnv_ttS, expandEnv_emptyS,
    expandEnv_exfalso, expandEnv_unit, expandEnv_tt, expandEnv_unitRec,
    expandEnv_empty, expandEnv_emptyRec, expandEnv_bool, expandEnv_btrue, expandEnv_bfalse,
    expandEnv_boolRec, expandEnv_wType, expandEnv_sup, expandEnv_wRec,
    expandEnv_quot, expandEnv_quotMk, expandEnv_quotRec,
    expandEnv_obsEq, expandEnv_refl, expandEnv_substS, expandEnv_cast, expandEnv_castRefl,
    ← expandEnv_shift $henv, ← expandEnv_subst $henv,
    expandEnv_wStepType $henv, expandEnv_isEquivType $henv,
    expandEnv_quotOnMkType $henv, expandEnv_quotRespType $henv,
    List.map_cons])

local macro "e!" henv:ident t:term : term =>
  `(by
    have __e := $t
    try simp only [
      expandEnv_var, expandEnv_sort, expandEnv_ulift, expandEnv_uliftMk, expandEnv_uliftDown,
      expandEnv_pi, expandEnv_lam, expandEnv_app, expandEnv_sigma, expandEnv_pair,
      expandEnv_fst, expandEnv_snd, expandEnv_unitS, expandEnv_ttS, expandEnv_emptyS,
      expandEnv_exfalso, expandEnv_unit, expandEnv_tt, expandEnv_unitRec,
      expandEnv_empty, expandEnv_emptyRec, expandEnv_bool, expandEnv_btrue, expandEnv_bfalse,
      expandEnv_boolRec, expandEnv_wType, expandEnv_sup, expandEnv_wRec,
      expandEnv_quot, expandEnv_quotMk, expandEnv_quotRec,
      expandEnv_obsEq, expandEnv_refl, expandEnv_substS, expandEnv_cast, expandEnv_castRefl,
      ← expandEnv_shift $henv, ← expandEnv_subst $henv,
      expandEnv_wStepType $henv, expandEnv_isEquivType $henv,
      expandEnv_quotOnMkType $henv, expandEnv_quotRespType $henv,
      List.map_cons] at __e
    exact __e)

/-- **Executable-to-Small-Fragment Soundness (Arbitrary `WfSmallEnv`)**:
    For every validated small environment `env` and every `fuel : Nat`, if `Check` succeeds
    within the computable syntactic fragment (`isSmallTermIn` / `isSmallTyIn` / `isSmallDefEqTyIn`),
    its delta-expansion under `expandEnv env` is derivable in `HasTypeSmall` / `DefEqSmall` / `DefEqNeuSmall`. -/
theorem check_env_to_hasTypeSmall_all (env : Env) (henv : WfSmallEnv env) (fuel : Nat) :
    (∀ Γ t1 t2 A, isSmallCtxIn (envNames env) Γ = true → isSmallDefEqTyIn (envNames env) A = true →
      IsSmallFor env A t1 → IsSmallFor env A t2 →
      Check.isDefEq fuel env Γ t1 t2 A = .ok true →
      DefEqSmall (Γ.map (expandEnv env)) (expandEnv env t1) (expandEnv env t2) (expandEnv env A)) ∧
    (∀ Γ n1 n2 T, isSmallCtxIn (envNames env) Γ = true →
      isSmallTermIn (envNames env) n1 = true → isSmallTermIn (envNames env) n2 = true →
      noDefHead (envNames env) n1 = true →
      Check.isDefEqNeu fuel env Γ n1 n2 = .ok T →
      DefEqNeuSmall (Γ.map (expandEnv env)) (expandEnv env n1) (expandEnv env n2) (expandEnv env T) ∧
      isSmallTyIn (envNames env) T = true) ∧
    (∀ Γ A s, isSmallCtxIn (envNames env) Γ = true → isSmallTyIn (envNames env) A = true →
      Check.checkType fuel env Γ A = .ok s →
      HasTypeSmall (Γ.map (expandEnv env)) (expandEnv env A) (.sort s) ∧
      SmallSort1 s ∧ (isSmallTermIn (envNames env) A = true → SmallSort0 s)) ∧
    (∀ Γ t A, isSmallCtxIn (envNames env) Γ = true → isSmallTyIn (envNames env) t = true →
      isSmallDefEqTyIn (envNames env) A = true →
      Check.check fuel env Γ t A = .ok () →
      HasTypeSmall (Γ.map (expandEnv env)) (expandEnv env t) (expandEnv env A)) ∧
    (∀ Γ t A, isSmallCtxIn (envNames env) Γ = true → isSmallTyIn (envNames env) t = true →
      Check.infer fuel env Γ t = .ok A →
      HasTypeSmall (Γ.map (expandEnv env)) (expandEnv env t) (expandEnv env A) ∧
      isSmallDefEqTyIn (envNames env) A = true ∧
      (isSmallTermIn (envNames env) t = true → isSmallTyIn (envNames env) A = true)) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro _ _ _ <;> simp [Check.isDefEq, Check.isDefEqNeu, Check.checkType, Check.check, Check.infer]
  | succ fuel ih =>
    obtain ⟨ihEq, ihNeu, ihTy, ihChk, ihInf⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- 1. `isDefEq`
      intro Γ t1 t2 A hΓ hA ht1 ht2 h
      unfold Check.isDefEq at h
      split at h
      · rename_i heq; subst heq; exact .refl (Γ.map (expandEnv env)) (expandEnv env t1) (expandEnv env A)
      · split at h
        · rename_i hct
          simp only [isSmallDefEqTyIn, Bool.or_eq_true] at hA
          rcases hA with hAty | hA1
          · exact .spropIrrel (ihTy Γ A .sprop hΓ hAty hct).1
          · cases A with
            | sort s => exact absurd hct (checkType_sort_not_sprop _ _ _ _)
            | _ => simp [isSortType1] at hA1
        · rcases bind_ok h with ⟨tyW, htyW, hrest⟩
          have hrTy := whnf_sound fuel env A tyW htyW
          have hrTyE := expandEnv_parRedStar henv hrTy
          have htyWSmall : isSmallDefEqTyIn (envNames env) tyW = true := isSmallDefEqTy_parRedStar henv hrTy hA
          refine .redTy hrTyE ?_
          split at hrest
          · -- pi
            rename_i nm ds cs D C
            have hPiTy : isSmallTyIn (envNames env) (.pi nm ds cs D C) = true := by
              simpa [isSmallDefEqTyIn, isSortType1] using htyWSmall
            simp only [isSmallTyIn, Bool.and_eq_true, Bool.or_eq_true] at hPiTy
            have hDdom : isSmallDomIn (envNames env) D = true := by
              rcases hPiTy.1.1 with ⟨_, hD⟩ | h1
              · exact isSmallTerm_to_dom hD
              · cases ds with | sprop => cases h1 | type _ => exact isSortType0_to_dom (Bool.and_eq_true _ _ |>.mp h1).2
            have ht1' : isSmallTermIn (envNames env) t1 = true := by
              rcases ht1 with h1 | ⟨s, hs, _⟩
              · exact h1
              · rw [expandEnv_pi] at hrTyE
                exact False.elim (parRedStar_pi_not_sort_ex (parRedStar_not_sort_of_whnf_nonSort hrTyE hs))
            have ht2' : isSmallTermIn (envNames env) t2 = true := by
              rcases ht2 with h2 | ⟨s, hs, _⟩
              · exact h2
              · rw [expandEnv_pi] at hrTyE
                exact False.elim (parRedStar_pi_not_sort_ex (parRedStar_not_sort_of_whnf_nonSort hrTyE hs))
            have hΓ' : isSmallCtxIn (envNames env) (D :: Γ) = true := isSmallCtx_cons hDdom hΓ
            exp_norm henv
            exact .etaPi (e! henv (ihEq (D :: Γ) _ _ C hΓ' (isSmallTy_to_defEqTy hPiTy.2)
              (isSmallFor_term (by simp [isSmallTermIn, isSmallTerm_shift 1 0 ht1']))
              (isSmallFor_term (by simp [isSmallTermIn, isSmallTerm_shift 1 0 ht2'])) hrest))
          · -- sigma
            rename_i nm fs ss F S
            have hSig : isSmallTermIn (envNames env) (.sigma nm fs ss F S) = true := by
              simpa [isSmallDefEqTyIn, isSortType1, isSmallTyIn] using htyWSmall
            simp only [isSmallTermIn, Bool.and_eq_true] at hSig
            have ht1' : isSmallTermIn (envNames env) t1 = true := by
              rcases ht1 with h1 | ⟨s, hs, _⟩
              · exact h1
              · rw [expandEnv_sigma] at hrTyE
                exact False.elim (parRedStar_sigma_not_sort_ex (parRedStar_not_sort_of_whnf_nonSort hrTyE hs))
            have ht2' : isSmallTermIn (envNames env) t2 = true := by
              rcases ht2 with h2 | ⟨s, hs, _⟩
              · exact h2
              · rw [expandEnv_sigma] at hrTyE
                exact False.elim (parRedStar_sigma_not_sort_ex (parRedStar_not_sort_of_whnf_nonSort hrTyE hs))
            rcases bind_ok hrest with ⟨ok1, hok1, hrest2⟩
            cases ok1 with
            | false => simp [Pure.pure, Except.pure] at hrest2
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest2
              exp_norm henv
              exact .etaSigma
                (e! henv (ihEq Γ (.fst t1) (.fst t2) F hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty hSig.1.2))
                  (isSmallFor_term ht1') (isSmallFor_term ht2') hok1))
                (e! henv (ihEq Γ (.snd t1) (.snd t2) (S.subst 0 (.fst t1)) hΓ
                  (isSmallTy_to_defEqTy (isSmallTerm_to_ty (isSmallTerm_subst 0 hSig.2 ht1')))
                  (isSmallFor_term ht1') (isSmallFor_term ht2') hrest2))
          · -- ulift
            rename_i u v U
            have hUL : isSmallTermIn (envNames env) (.ulift u v U) = true := by
              simpa [isSmallDefEqTyIn, isSortType1, isSmallTyIn] using htyWSmall
            simp only [isSmallTermIn, Bool.and_eq_true] at hUL
            have ht1' : isSmallTermIn (envNames env) t1 = true := by
              rcases ht1 with h1 | ⟨s, hs, _⟩
              · exact h1
              · rw [expandEnv_ulift] at hrTyE
                exact False.elim (parRedStar_ulift_not_sort_ex (parRedStar_not_sort_of_whnf_nonSort hrTyE hs))
            have ht2' : isSmallTermIn (envNames env) t2 = true := by
              rcases ht2 with h2 | ⟨s, hs, _⟩
              · exact h2
              · rw [expandEnv_ulift] at hrTyE
                exact False.elim (parRedStar_ulift_not_sort_ex (parRedStar_not_sort_of_whnf_nonSort hrTyE hs))
            exp_norm henv
            exact .etaULift (e! henv (ihEq Γ _ _ U hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty hUL.2))
              (isSmallFor_term (by simp [isSmallTermIn, hUL.1.1, hUL.1.2, hUL.2, ht1']))
              (isSmallFor_term (by simp [isSmallTermIn, hUL.1.1, hUL.1.2, hUL.2, ht2'])) hrest))
          · exp_norm henv; exact .etaUnit _ _
          · exp_norm henv; exact .etaEmpty _ _
          · next hne1 hne2 hne3 hne4 hne5 =>
            clear hne1 hne2 hne3 hne4 hne5
            rcases bind_ok hrest with ⟨w1, hw1, hrest2⟩
            rcases bind_ok hrest2 with ⟨w2, hw2, hrest3⟩
            have hr1 := whnf_sound fuel env t1 w1 hw1
            have hr2 := whnf_sound fuel env t2 w2 hw2
            have hr1E := expandEnv_parRedStar henv hr1
            have hr2E := expandEnv_parRedStar henv hr2
            have hnd1 := whnf_noDefHead henv hw1
            have hw1Ty : isSmallTyIn (envNames env) w1 = true := isSmallTy_parRedStar henv hr1 (isSmallFor_to_ty ht1)
            have hw2Ty : isSmallTyIn (envNames env) w2 = true := isSmallTy_parRedStar henv hr2 (isSmallFor_to_ty ht2)
            refine .redL hr1E (.redR hr2E ?_)
            split at hrest3
            · rename_i heq; subst heq; exact .refl (Γ.map (expandEnv env)) (expandEnv env w1) _
            · rename_i hne_w; clear hne_w
              split at hrest3
              · -- bool
                split at hrest3
                · exp_norm henv; exact .btrueEq _
                · exp_norm henv; exact .bfalseEq _
                · split at hrest3
                  · rename_i T hneu
                    obtain ⟨hn1, hn2⟩ := isSmallTerm_of_neu_ok hw1Ty hw2Ty hneu
                    exact .neu (ihNeu Γ _ _ T hΓ hn1 hn2 hnd1 hneu).1
                  · cases hrest3
                  · cases hrest3
              · -- wType u A0 B0
                next u A0 B0 =>
                have hW : isSmallTermIn (envNames env) (.wType u A0 B0) = true := by
                  simpa [isSmallDefEqTyIn, isSortType1, isSmallTyIn] using htyWSmall
                simp only [isSmallTermIn, Bool.and_eq_true] at hW
                split at hrest3
                · -- sup / sup
                  next u1 aTy1 bTy1 a1 f1 u2 aTy2 bTy2 a2 f2 =>
                  simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at hw1Ty hw2Ty
                  rcases bind_ok hrest3 with ⟨okA, hokA, hrest4⟩
                  cases okA with
                  | false => simp [Pure.pure, Except.pure] at hrest4
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest4
                    have hsu : isSmallSort0 (.type u) = true := by simpa [isSmallSort0, isLevel0] using hW.1.1
                    have hWsh : isSmallTermIn (envNames env) ((Term.wType u A0 B0).shift 1 0) = true :=
                      isSmallTerm_shift 1 0 (by simp [isSmallTermIn, hW.1.1, hW.1.2, hW.2])
                    have hfTy : isSmallTyIn (envNames env) (.pi "_" (.type u) (.type u) (.app B0 a1) ((Term.wType u A0 B0).shift 1 0)) = true := by
                      simp [isSmallTyIn, isSmallTermIn, hsu, isSmallSort0_to_1 hsu, hW.2, hw1Ty.1.2, isSmallTerm_to_ty hWsh]
                    exp_norm henv; exact .supEq
                      (e! henv (ihEq Γ a1 a2 A0 hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty hW.1.2))
                        (isSmallFor_term hw1Ty.1.2) (isSmallFor_term hw2Ty.1.2) hokA))
                      (e! henv (ihEq Γ f1 f2 _ hΓ (isSmallTy_to_defEqTy hfTy)
                        (isSmallFor_term hw1Ty.2) (isSmallFor_term hw2Ty.2) hrest4))
                · split at hrest3
                  · rename_i T hneu
                    obtain ⟨hn1, hn2⟩ := isSmallTerm_of_neu_ok hw1Ty hw2Ty hneu
                    exact .neu (ihNeu Γ _ _ T hΓ hn1 hn2 hnd1 hneu).1
                  · cases hrest3
                  · cases hrest3
              · -- quot _ A0 _ _
                next u A0 R0 E0 =>
                have hQ : isSmallTermIn (envNames env) (.quot u A0 R0 E0) = true := by
                  simpa [isSmallDefEqTyIn, isSortType1, isSmallTyIn] using htyWSmall
                simp only [isSmallTermIn, Bool.and_eq_true] at hQ
                split at hrest3
                · -- quotMk / quotMk
                  next u1 ty1 r1 e1 a1 u2 ty2 r2 e2 a2 =>
                  simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at hw1Ty hw2Ty
                  exp_norm henv; exact .quotMkEq (e! henv (ihEq Γ a1 a2 A0 hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty hQ.1.1.2))
                    (isSmallFor_term hw1Ty.2) (isSmallFor_term hw2Ty.2) hrest3))
                · split at hrest3
                  · rename_i T hneu
                    obtain ⟨hn1, hn2⟩ := isSmallTerm_of_neu_ok hw1Ty hw2Ty hneu
                    exact .neu (ihNeu Γ _ _ T hΓ hn1 hn2 hnd1 hneu).1
                  · cases hrest3
                  · cases hrest3
              · -- sort s
                next sSort =>
                split at hrest3
                · -- sort / sort
                  injection hrest3 with h3; exp_norm henv; exact .sortEq h3
                · -- ulift / ulift
                  next u1 v1 A1 u2 v2 A2 =>
                  simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at hw1Ty hw2Ty
                  split at hrest3
                  · rename_i hc; simp only [Bool.and_eq_true] at hc
                    have hsu : isSmallSort1 (.type u1) = true :=
                      isSmallSort0_to_1 (by simpa [isSmallSort0, isLevel0] using hw1Ty.1.1)
                    exp_norm henv; exact .uliftEq hc.1 hc.2
                      (e! henv (ihEq Γ A1 A2 (.sort (.type u1)) hΓ (isSmallSort1_defEqTy_sort hsu)
                        (isSmallFor_sort (isSmallTerm_to_ty hw1Ty.2))
                        (isSmallFor_sort (isSmallTerm_to_ty hw2Ty.2)) hrest3))
                  · cases hrest3
                · -- pi / pi
                  next nm1 ds1 cs1 A1 B1 nm2 ds2 cs2 A2 B2 =>
                  simp only [isSmallTyIn, Bool.and_eq_true, Bool.or_eq_true] at hw1Ty hw2Ty
                  split at hrest3
                  · rename_i hc; simp only [Bool.and_eq_true] at hc
                    have hds1 : isSmallSort1 ds1 = true := by
                      rcases hw1Ty.1.1 with ⟨h0, _⟩ | h1
                      · exact isSmallSort0_to_1 h0
                      · cases ds1 with | sprop => cases h1 | type l =>
                        have hl : level0 l = 1 := (isLevel1_iff l).mp (Bool.and_eq_true _ _ |>.mp h1).1
                        simp [isSmallSort1, hl]
                    have hA1dom : isSmallDomIn (envNames env) A1 = true := by
                      rcases hw1Ty.1.1 with ⟨_, hA⟩ | h1
                      · exact isSmallTerm_to_dom hA
                      · cases ds1 with | sprop => cases h1 | type _ => exact isSortType0_to_dom (Bool.and_eq_true _ _ |>.mp h1).2
                    have hA2dom : isSmallDomIn (envNames env) A2 = true := by
                      rcases hw2Ty.1.1 with ⟨_, hA⟩ | h1
                      · exact isSmallTerm_to_dom hA
                      · cases ds2 with | sprop => cases h1 | type _ => exact isSortType0_to_dom (Bool.and_eq_true _ _ |>.mp h1).2
                    rcases bind_ok hrest3 with ⟨okA, hokA, hrest4⟩
                    cases okA with
                    | false => simp [Pure.pure, Except.pure] at hrest4
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest4
                      exp_norm henv; exact .piEq hc.1 hc.2
                        (e! henv (ihEq Γ A1 A2 (.sort ds1) hΓ (isSmallSort1_defEqTy_sort hds1)
                          (isSmallFor_sort (isSmallDom_to_ty hA1dom))
                          (isSmallFor_sort (isSmallDom_to_ty hA2dom)) hokA))
                        (e! henv (ihEq (A1 :: Γ) B1 B2 (.sort cs1) (isSmallCtx_cons hA1dom hΓ)
                          (isSmallSort1_defEqTy_sort hw1Ty.1.2)
                          (isSmallFor_sort hw1Ty.2) (isSmallFor_sort hw2Ty.2) hrest4))
                  · cases hrest3
                · -- sigma / sigma
                  next nm1 fs1 ss1 A1 B1 nm2 fs2 ss2 A2 B2 =>
                  simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at hw1Ty hw2Ty
                  split at hrest3
                  · rename_i hc; simp only [Bool.and_eq_true] at hc
                    rcases bind_ok hrest3 with ⟨okA, hokA, hrest4⟩
                    cases okA with
                    | false => simp [Pure.pure, Except.pure] at hrest4
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest4
                      exp_norm henv; exact .sigmaEq hc.1 hc.2
                        (e! henv (ihEq Γ A1 A2 (.sort fs1) hΓ (isSmallSort1_defEqTy_sort (isSmallSort0_to_1 hw1Ty.1.1.1))
                          (isSmallFor_sort (isSmallTerm_to_ty hw1Ty.1.2))
                          (isSmallFor_sort (isSmallTerm_to_ty hw2Ty.1.2)) hokA))
                        (e! henv (ihEq (A1 :: Γ) B1 B2 (.sort ss1) (isSmallCtx_cons (isSmallTerm_to_dom hw1Ty.1.2) hΓ)
                          (isSmallSort1_defEqTy_sort (isSmallSort0_to_1 hw1Ty.1.1.2))
                          (isSmallFor_sort (isSmallTerm_to_ty hw1Ty.2))
                          (isSmallFor_sort (isSmallTerm_to_ty hw2Ty.2)) hrest4))
                  · cases hrest3
                · exp_norm henv; exact .unitSEq _ sSort
                · exp_norm henv; exact .emptySEq _ sSort
                · exp_norm henv; exact .unitEq _ sSort
                · exp_norm henv; exact .emptyEq _ sSort
                · exp_norm henv; exact .boolEq _ sSort
                · -- wType / wType
                  next u1 A1 B1 u2 A2 B2 =>
                  simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at hw1Ty hw2Ty
                  split at hrest3
                  · rename_i hu
                    rcases bind_ok hrest3 with ⟨okA, hokA, hrest4⟩
                    cases okA with
                    | false => simp [Pure.pure, Except.pure] at hrest4
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest4
                      have hu0 : level0 u1 = 0 := (isLevel0_iff u1).mp hw1Ty.1.1
                      have hsu0 : isSmallSort0 (.type u1) = true := by simp [isSmallSort0, hu0]
                      have hsu1 : isSmallSort1 (.type (.succ u1)) = true := by
                        simp [isSmallSort1, level0_succ, hu0]
                      have hBTy : isSmallTyIn (envNames env) (.pi "_" (.type u1) (.type (.succ u1)) A1 (.sort (.type u1))) = true := by
                        simp [isSmallTyIn, hsu0, hw1Ty.1.2, hsu1, hw1Ty.1.1]
                      exp_norm henv; exact .wTypeEq hu
                        (e! henv (ihEq Γ A1 A2 (.sort (.type u1)) hΓ (isSmallSort1_defEqTy_sort (isSmallSort0_to_1 hsu0))
                          (isSmallFor_sort (isSmallTerm_to_ty hw1Ty.1.2))
                          (isSmallFor_sort (isSmallTerm_to_ty hw2Ty.1.2)) hokA))
                        (e! henv (ihEq Γ B1 B2 _ hΓ (isSmallTy_to_defEqTy hBTy)
                          (isSmallFor_term hw1Ty.2) (isSmallFor_term hw2Ty.2) hrest4))
                  · cases hrest3
                · -- quot / quot
                  next u1 A1 R1 E1 u2 A2 R2 E2 =>
                  simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at hw1Ty hw2Ty
                  split at hrest3
                  · rename_i hu
                    rcases bind_ok hrest3 with ⟨okA, hokA, hrest4⟩
                    cases okA with
                    | false => simp [Pure.pure, Except.pure] at hrest4
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest4
                      have hu0 : level0 u1 = 0 := (isLevel0_iff u1).mp hw1Ty.1.1.1
                      have hsu0 : isSmallSort0 (.type u1) = true := by simp [isSmallSort0, hu0]
                      have hRTy : isSmallTyIn (envNames env) (.pi "_" (.type u1) (.type u1) A1
                          (.pi "_" (.type u1) (.type .zero) (A1.shift 1 0) (.sort .sprop))) = true := by
                        simp [isSmallTyIn, isSmallTermIn, hsu0, isSmallSort0_to_1 hsu0, isSmallSort1_type0,
                          hw1Ty.1.1.2, isSmallTerm_shift 1 0 hw1Ty.1.1.2]
                      exp_norm henv; exact .quotEq hu
                        (e! henv (ihEq Γ A1 A2 (.sort (.type u1)) hΓ (isSmallSort1_defEqTy_sort (isSmallSort0_to_1 hsu0))
                          (isSmallFor_sort (isSmallTerm_to_ty hw1Ty.1.1.2))
                          (isSmallFor_sort (isSmallTerm_to_ty hw2Ty.1.1.2)) hokA))
                        (e! henv (ihEq Γ R1 R2 _ hΓ (isSmallTy_to_defEqTy hRTy)
                          (isSmallFor_term hw1Ty.1.2) (isSmallFor_term hw2Ty.1.2) hrest4))
                  · cases hrest3
                · -- obsEq / obsEq
                  next s1 A1 l1 r1 s2 A2 l2 r2 =>
                  simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true] at hw1Ty hw2Ty
                  split at hrest3
                  · rename_i hs
                    have hs1 : isSmallSort1 s1 = true := by
                      rcases hw1Ty.1.1 with ⟨h0, _⟩ | h1
                      · exact isSmallSort0_to_1 h0
                      · cases s1 with | sprop => cases h1 | type l =>
                        have hl : level0 l = 1 := (isLevel1_iff l).mp (Bool.and_eq_true _ _ |>.mp h1).1
                        simp [isSmallSort1, hl]
                    have hA1ty : isSmallTyIn (envNames env) A1 = true := by
                      rcases hw1Ty.1.1 with ⟨_, hA⟩ | h1
                      · exact isSmallTerm_to_ty hA
                      · cases s1 with | sprop => cases h1 | type _ => exact isSmallDom_to_ty (isSortType0_to_dom (Bool.and_eq_true _ _ |>.mp h1).2)
                    have hA2ty : isSmallTyIn (envNames env) A2 = true := by
                      rcases hw2Ty.1.1 with ⟨_, hA⟩ | h1
                      · exact isSmallTerm_to_ty hA
                      · cases s2 with | sprop => cases h1 | type _ => exact isSmallDom_to_ty (isSortType0_to_dom (Bool.and_eq_true _ _ |>.mp h1).2)
                    rcases bind_ok hrest3 with ⟨okA, hokA, hrest4⟩
                    cases okA with
                    | false => simp [Pure.pure, Except.pure] at hrest4
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest4
                      rcases bind_ok hrest4 with ⟨okL, hokL, hrest5⟩
                      cases okL with
                      | false => simp [Pure.pure, Except.pure] at hrest5
                      | true =>
                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest5
                        exp_norm henv; exact .obsEqCong hs
                          (e! henv (ihEq Γ A1 A2 (.sort s1) hΓ (isSmallSort1_defEqTy_sort hs1)
                            (isSmallFor_sort hA1ty) (isSmallFor_sort hA2ty) hokA))
                          (e! henv (ihEq Γ l1 l2 A1 hΓ (isSmallTy_to_defEqTy hA1ty)
                            (isSmallFor_term hw1Ty.1.2) (isSmallFor_term hw2Ty.1.2) hokL))
                          (e! henv (ihEq Γ r1 r2 A1 hΓ (isSmallTy_to_defEqTy hA1ty)
                            (isSmallFor_term hw1Ty.2) (isSmallFor_term hw2Ty.2) hrest5))
                  · cases hrest3
                · -- sort fallback neutral
                  split at hrest3
                  · rename_i T hneu
                    obtain ⟨hn1, hn2⟩ := isSmallTerm_of_neu_ok hw1Ty hw2Ty hneu
                    exact .neu (ihNeu Γ _ _ T hΓ hn1 hn2 hnd1 hneu).1
                  · cases hrest3
                  · cases hrest3
              · -- fallback neutral
                split at hrest3
                · rename_i T hneu
                  obtain ⟨hn1, hn2⟩ := isSmallTerm_of_neu_ok hw1Ty hw2Ty hneu
                  exact .neu (ihNeu Γ _ _ T hΓ hn1 hn2 hnd1 hneu).1
                · cases hrest3
                · cases hrest3
    · -- 2. `isDefEqNeu`
      intro Γ n1 n2 T hΓ hn1 hn2 hnd h
      unfold Check.isDefEqNeu at h
      split at h
      · -- var
        rename_i i1 i2
        split at h
        · rename_i hi; have heq := beq_iff_eq.mp hi; subst heq
          split at h
          · rename_i A hlk; injection h with h; subst h
            have hlk' : (Γ.map (expandEnv env))[i1]? = some (expandEnv env A) := by
              rw [List.getElem?_map, hlk]; rfl
            exp_norm henv
            exact ⟨.var hlk', isSmallDom_to_ty (isSmallDom_shift (i1 + 1) 0 (isSmallCtx_lookup hΓ hlk))⟩
          · cases h
        · cases h
      · -- const (unreachable because `noDefHead` excludes defined constants in WHNF spines!)
        simp only [isSmallTermIn, noDefHead, Bool.not_eq_true'] at hn1 hnd
        rw [hn1] at hnd; cases hnd
      · -- app
        rename_i f1 a1 f2 a2
        simp only [isSmallTermIn, Bool.and_eq_true] at hn1 hn2
        rcases bind_ok h with ⟨fTy, hfTy, h1⟩
        rcases bind_ok h1 with ⟨fTyW, hfTyW, h2⟩
        obtain ⟨hfNeu, hfTySmall⟩ := ihNeu Γ f1 f2 fTy hΓ hn1.1 hn2.1 hnd hfTy
        have hrF := whnf_sound fuel env fTy fTyW hfTyW
        have hfTyWSmall : isSmallTyIn (envNames env) fTyW = true := isSmallTy_parRedStar henv hrF hfTySmall
        cases fTyW with
        | pi nm ds cs D C =>
          simp only [isSmallTyIn, Bool.and_eq_true, Bool.or_eq_true] at hfTyWSmall
          have hDty : isSmallTyIn (envNames env) D = true := by
            rcases hfTyWSmall.1.1 with ⟨_, hD⟩ | h1'
            · exact isSmallTerm_to_ty hD
            · cases ds with | sprop => cases h1' | type _ => exact isSmallDom_to_ty (isSortType0_to_dom (Bool.and_eq_true _ _ |>.mp h1').2)
          rcases bind_ok h2 with ⟨okA, hokA, h3⟩
          cases okA with
          | false => simp at h3
          | true =>
            injection h3 with h3; subst h3
            exp_norm henv; exact ⟨.app hfNeu (e! henv (expandEnv_parRedStar henv hrF)) (e! henv (ihEq Γ a1 a2 D hΓ (isSmallTy_to_defEqTy hDty)
              (isSmallFor_term hn1.2) (isSmallFor_term hn2.2) hokA)),
              isSmallTy_subst 0 hfTyWSmall.2 hn1.2⟩
        | _ => cases h2
      · -- fst
        rename_i p1 p2
        rcases bind_ok h with ⟨pTy, hpTy, h1⟩
        rcases bind_ok h1 with ⟨pTyW, hpTyW, h2⟩
        obtain ⟨hpNeu, hpTySmall⟩ := ihNeu Γ p1 p2 pTy hΓ hn1 hn2 hnd hpTy
        have hrP := whnf_sound fuel env pTy pTyW hpTyW
        have hpTyWSmall : isSmallTyIn (envNames env) pTyW = true := isSmallTy_parRedStar henv hrP hpTySmall
        cases pTyW with
        | sigma nm fs ss F S =>
          simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at hpTyWSmall
          injection h2 with h2; subst h2
          exp_norm henv; exact ⟨.fst hpNeu (e! henv (expandEnv_parRedStar henv hrP)), isSmallTerm_to_ty hpTyWSmall.1.2⟩
        | _ => cases h2
      · -- snd
        rename_i p1 p2
        rcases bind_ok h with ⟨pTy, hpTy, h1⟩
        rcases bind_ok h1 with ⟨pTyW, hpTyW, h2⟩
        obtain ⟨hpNeu, hpTySmall⟩ := ihNeu Γ p1 p2 pTy hΓ hn1 hn2 hnd hpTy
        have hrP := whnf_sound fuel env pTy pTyW hpTyW
        have hpTyWSmall : isSmallTyIn (envNames env) pTyW = true := isSmallTy_parRedStar henv hrP hpTySmall
        cases pTyW with
        | sigma nm fs ss F S =>
          simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at hpTyWSmall
          injection h2 with h2; subst h2
          exp_norm henv; exact ⟨.snd hpNeu (e! henv (expandEnv_parRedStar henv hrP)), isSmallTerm_to_ty (isSmallTerm_subst 0 hpTyWSmall.2 hn1)⟩
        | _ => cases h2
      · -- uliftDown
        rename_i u1 v1 A1 x1 u2 v2 A2 x2
        simp only [isSmallTermIn, Bool.and_eq_true] at hn1 hn2
        split at h
        · rename_i hc; simp only [Bool.and_eq_true] at hc
          rcases bind_ok h with ⟨okA, hokA, h1⟩
          cases okA with
          | false => simp at h1
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
            rcases bind_ok h1 with ⟨xTy, hx, h2⟩
            injection h2 with h2; subst h2
            have hsu : isSmallSort1 (.type u1) = true :=
              isSmallSort0_to_1 (by simpa [isSmallSort0, isLevel0] using hn1.1.1.1)
            exp_norm henv; exact ⟨.uliftDown hc.1 hc.2
              (e! henv (ihEq Γ A1 A2 (.sort (.type u1)) hΓ (isSmallSort1_defEqTy_sort hsu)
                (isSmallFor_sort (isSmallTerm_to_ty hn1.1.2))
                (isSmallFor_sort (isSmallTerm_to_ty hn2.1.2)) hokA))
              (.neu (ihNeu Γ x1 x2 xTy hΓ hn1.2 hn2.2 hnd hx).1),
              isSmallTerm_to_ty hn1.1.2⟩
        · cases h
      · -- exfalso
        rename_i A1 p1 A2 p2
        simp only [isSmallTermIn, Bool.and_eq_true] at hn1 hn2
        rcases bind_ok h with ⟨s, hs, h1⟩
        rcases bind_ok h1 with ⟨okA, hokA, h2⟩
        cases okA with
        | false => simp at h2
        | true =>
          injection h2 with h2; subst h2
          obtain ⟨hA1, hs1, _⟩ := ihTy Γ A1 s hΓ (isSmallTerm_to_ty hn1.1) hs
          exp_norm henv; exact ⟨.exfalso hA1 (e! henv (ihEq Γ A1 A2 (.sort s) hΓ
            (isSmallSort1_defEqTy_sort ((isSmallSort1_iff s).mpr hs1))
            (isSmallFor_sort (isSmallTerm_to_ty hn1.1))
            (isSmallFor_sort (isSmallTerm_to_ty hn2.1)) hokA)),
            isSmallTerm_to_ty hn1.1⟩
      · -- unitRec
        rename_i ms1 m1 o1 s1 ms2 m2 o2 s2
        simp only [isSmallTermIn, Bool.and_eq_true] at hn1 hn2
        split at h
        · rename_i hms
          rcases bind_ok h with ⟨okM, hokM, h1⟩
          cases okM with | false => simp at h1 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
          rcases bind_ok h1 with ⟨okO, hokO, h2⟩
          cases okO with | false => simp at h2 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
          rcases bind_ok h2 with ⟨okS, hokS, h3⟩
          cases okS with | false => simp at h3 | true =>
          injection h3 with h3; subst h3
          have hmTy : isSmallTyIn (envNames env) (.pi "_" .type0 ms1.sortOf .unit (.sort ms1)) = true := by
            simp [isSmallTyIn, isSmallTermIn, isSmallSort0_type0,
              isSmallSort0_sortOf_is1 hn1.1.1.1, isSmallSort0_ty_sort hn1.1.1.1]
          exp_norm henv; exact ⟨.unitRec hms
            (e! henv (ihEq Γ m1 m2 _ hΓ (isSmallTy_to_defEqTy hmTy) (isSmallFor_term hn1.1.1.2) (isSmallFor_term hn2.1.1.2) hokM))
            (e! henv (ihEq Γ o1 o2 _ hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty (by simp [isSmallTermIn, hn1.1.1.2])))
              (isSmallFor_term hn1.1.2) (isSmallFor_term hn2.1.2) hokO))
            (e! henv (ihEq Γ s1 s2 .unit hΓ rfl (isSmallFor_term hn1.2) (isSmallFor_term hn2.2) hokS)),
            isSmallTerm_to_ty (by simp [isSmallTermIn, hn1.1.1.2, hn1.2])⟩
        · cases h
      · -- emptyRec
        rename_i ms1 m1 s1 ms2 m2 s2
        simp only [isSmallTermIn, Bool.and_eq_true] at hn1 hn2
        split at h
        · rename_i hms
          rcases bind_ok h with ⟨okM, hokM, h1⟩
          cases okM with | false => simp at h1 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
          rcases bind_ok h1 with ⟨okS, hokS, h2⟩
          cases okS with | false => simp at h2 | true =>
          injection h2 with h2; subst h2
          have hmTy : isSmallTyIn (envNames env) (.pi "_" .type0 ms1.sortOf .empty (.sort ms1)) = true := by
            simp [isSmallTyIn, isSmallTermIn, isSmallSort0_type0,
              isSmallSort0_sortOf_is1 hn1.1.1, isSmallSort0_ty_sort hn1.1.1]
          exp_norm henv; exact ⟨.emptyRec hms
            (e! henv (ihEq Γ m1 m2 _ hΓ (isSmallTy_to_defEqTy hmTy) (isSmallFor_term hn1.1.2) (isSmallFor_term hn2.1.2) hokM))
            (e! henv (ihEq Γ s1 s2 .empty hΓ rfl (isSmallFor_term hn1.2) (isSmallFor_term hn2.2) hokS)),
            isSmallTerm_to_ty (by simp [isSmallTermIn, hn1.1.2, hn1.2])⟩
        · cases h
      · -- boolRec
        rename_i ms1 m1 t1' f1' s1 ms2 m2 t2' f2' s2
        simp only [isSmallTermIn, Bool.and_eq_true] at hn1 hn2
        split at h
        · rename_i hms
          rcases bind_ok h with ⟨okM, hokM, h1⟩
          cases okM with | false => simp at h1 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
          rcases bind_ok h1 with ⟨okT, hokT, h2⟩
          cases okT with | false => simp at h2 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
          rcases bind_ok h2 with ⟨okF, hokF, h3⟩
          cases okF with | false => simp at h3 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
          rcases bind_ok h3 with ⟨okS, hokS, h4⟩
          cases okS with | false => simp at h4 | true =>
          injection h4 with h4; subst h4
          have hmTy : isSmallTyIn (envNames env) (.pi "_" .type0 ms1.sortOf .bool (.sort ms1)) = true := by
            simp [isSmallTyIn, isSmallTermIn, isSmallSort0_type0,
              isSmallSort0_sortOf_is1 hn1.1.1.1.1, isSmallSort0_ty_sort hn1.1.1.1.1]
          exp_norm henv; exact ⟨.boolRec ((isSmallSort0_iff ms1).mp hn1.1.1.1.1) hms
            (e! henv (ihEq Γ m1 m2 _ hΓ (isSmallTy_to_defEqTy hmTy) (isSmallFor_term hn1.1.1.1.2) (isSmallFor_term hn2.1.1.1.2) hokM))
            (e! henv (ihEq Γ t1' t2' _ hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty (by simp [isSmallTermIn, hn1.1.1.1.2])))
              (isSmallFor_term hn1.1.1.2) (isSmallFor_term hn2.1.1.2) hokT))
            (e! henv (ihEq Γ f1' f2' _ hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty (by simp [isSmallTermIn, hn1.1.1.1.2])))
              (isSmallFor_term hn1.1.2) (isSmallFor_term hn2.1.2) hokF))
            (e! henv (ihEq Γ s1 s2 .bool hΓ rfl (isSmallFor_term hn1.2) (isSmallFor_term hn2.2) hokS)),
            isSmallTerm_to_ty (by simp [isSmallTermIn, hn1.1.1.1.2, hn1.2])⟩
        · cases h
      · -- wRec
        rename_i u1 A1 B1 ms1 m1 st1 sc1 u2 A2 B2 ms2 m2 st2 sc2
        simp only [isSmallTermIn, Bool.and_eq_true] at hn1 hn2
        split at h
        · rename_i hc; simp only [Bool.and_eq_true] at hc
          rcases bind_ok h with ⟨okA, hokA, h1⟩
          cases okA with | false => simp at h1 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
          rcases bind_ok h1 with ⟨okB, hokB, h2⟩
          cases okB with | false => simp at h2 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
          rcases bind_ok h2 with ⟨okM, hokM, h3⟩
          cases okM with | false => simp at h3 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
          rcases bind_ok h3 with ⟨okSt, hokSt, h4⟩
          cases okSt with | false => simp at h4 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
          rcases bind_ok h4 with ⟨okSc, hokSc, h5⟩
          cases okSc with | false => simp at h5 | true =>
          injection h5 with h5; subst h5
          have hu0 : level0 u1 = 0 := (isLevel0_iff u1).mp hn1.1.1.1.1.1.1
          have hsu0 : isSmallSort0 (.type u1) = true := by simp [isSmallSort0, hu0]
          have hsu1 : isSmallSort1 (.type (.succ u1)) = true := by simp [isSmallSort1, level0_succ, hu0]
          have hBTy : isSmallTyIn (envNames env) (.pi "_" (.type u1) (.type (.succ u1)) A1 (.sort (.type u1))) = true := by
            simp [isSmallTyIn, hsu0, hn1.1.1.1.1.2, hsu1, hn1.1.1.1.1.1.1]
          have hW1 : isSmallTermIn (envNames env) (.wType u1 A1 B1) = true := by
            simp [isSmallTermIn, hn1.1.1.1.1.1.1, hn1.1.1.1.1.2, hn1.1.1.1.2]
          have hmTy : isSmallTyIn (envNames env) (.pi "_" (.type u1) ms1.sortOf (.wType u1 A1 B1) (.sort ms1)) = true := by
            simp [isSmallTyIn, hsu0, hW1, isSmallSort0_sortOf_is1 hn1.1.1.1.1.1.2, isSmallSort0_ty_sort hn1.1.1.1.1.1.2]
          have hStTy : isSmallTermIn (envNames env) (Term.wStepType u1 A1 B1 ms1 m1) = true :=
            isSmallTerm_wStepType hn1.1.1.1.1.1.1 hn1.1.1.1.1.1.2 hn1.1.1.1.1.2 hn1.1.1.1.2 hn1.1.1.2
          exp_norm henv; exact ⟨.wRec hc.1 hc.2
            (e! henv (ihEq Γ A1 A2 (.sort (.type u1)) hΓ (isSmallSort1_defEqTy_sort (isSmallSort0_to_1 hsu0))
              (isSmallFor_sort (isSmallTerm_to_ty hn1.1.1.1.1.2))
              (isSmallFor_sort (isSmallTerm_to_ty hn2.1.1.1.1.2)) hokA))
            (e! henv (ihEq Γ B1 B2 _ hΓ (isSmallTy_to_defEqTy hBTy) (isSmallFor_term hn1.1.1.1.2) (isSmallFor_term hn2.1.1.1.2) hokB))
            (e! henv (ihEq Γ m1 m2 _ hΓ (isSmallTy_to_defEqTy hmTy) (isSmallFor_term hn1.1.1.2) (isSmallFor_term hn2.1.1.2) hokM))
            (e! henv (ihEq Γ st1 st2 _ hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty hStTy)) (isSmallFor_term hn1.1.2) (isSmallFor_term hn2.1.2) hokSt))
            (e! henv (ihEq Γ sc1 sc2 _ hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty hW1)) (isSmallFor_term hn1.2) (isSmallFor_term hn2.2) hokSc)),
            isSmallTerm_to_ty (by simp [isSmallTermIn, hn1.1.1.2, hn1.2])⟩
        · cases h
      · -- quotRec
        rename_i u1 A1 R1 E1 ms1 m1 o1 rp1 sc1 u2 A2 R2 E2 ms2 m2 o2 rp2 sc2
        simp only [isSmallTermIn, Bool.and_eq_true] at hn1 hn2
        split at h
        · rename_i hc; simp only [Bool.and_eq_true] at hc
          rcases bind_ok h with ⟨okA, hokA, h1⟩
          cases okA with | false => simp at h1 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
          rcases bind_ok h1 with ⟨okR, hokR, h2⟩
          cases okR with | false => simp at h2 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
          rcases bind_ok h2 with ⟨okM, hokM, h3⟩
          cases okM with | false => simp at h3 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
          rcases bind_ok h3 with ⟨okO, hokO, h4⟩
          cases okO with | false => simp at h4 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
          rcases bind_ok h4 with ⟨okSc, hokSc, h5⟩
          cases okSc with | false => simp at h5 | true =>
          injection h5 with h5; subst h5
          have hu0 : level0 u1 = 0 := (isLevel0_iff u1).mp hn1.1.1.1.1.1.1.1.1
          have hsu0 : isSmallSort0 (.type u1) = true := by simp [isSmallSort0, hu0]
          have hRTy : isSmallTyIn (envNames env) (.pi "_" (.type u1) (.type u1) A1
              (.pi "_" (.type u1) (.type .zero) (A1.shift 1 0) (.sort .sprop))) = true := by
            simp [isSmallTyIn, isSmallTermIn, hsu0, isSmallSort0_to_1 hsu0, isSmallSort1_type0,
              hn1.1.1.1.1.1.1.2, isSmallTerm_shift 1 0 hn1.1.1.1.1.1.1.2]
          have hQ1 : isSmallTermIn (envNames env) (.quot u1 A1 R1 E1) = true := by
            simp [isSmallTermIn, hn1.1.1.1.1.1.1.1.1, hn1.1.1.1.1.1.1.2, hn1.1.1.1.1.1.2, hn1.1.1.1.1.2]
          have hmTy : isSmallTyIn (envNames env) (.pi "_" (.type u1) ms1.sortOf (.quot u1 A1 R1 E1) (.sort ms1)) = true := by
            simp [isSmallTyIn, hsu0, hQ1, isSmallSort0_sortOf_is1 hn1.1.1.1.1.1.1.1.2,
              isSmallSort0_ty_sort hn1.1.1.1.1.1.1.1.2]
          have hOTy : isSmallTermIn (envNames env) (Term.quotOnMkType u1 A1 R1 E1 ms1 m1) = true :=
            isSmallTerm_quotOnMkType hn1.1.1.1.1.1.1.1.1 hn1.1.1.1.1.1.1.1.2
              hn1.1.1.1.1.1.1.2 hn1.1.1.1.1.1.2 hn1.1.1.1.1.2 hn1.1.1.1.2
          exp_norm henv; exact ⟨.quotRec hc.1 hc.2
            (e! henv (ihEq Γ A1 A2 (.sort (.type u1)) hΓ (isSmallSort1_defEqTy_sort (isSmallSort0_to_1 hsu0))
              (isSmallFor_sort (isSmallTerm_to_ty hn1.1.1.1.1.1.1.2))
              (isSmallFor_sort (isSmallTerm_to_ty hn2.1.1.1.1.1.1.2)) hokA))
            (e! henv (ihEq Γ R1 R2 _ hΓ (isSmallTy_to_defEqTy hRTy)
              (isSmallFor_term hn1.1.1.1.1.1.2) (isSmallFor_term hn2.1.1.1.1.1.2) hokR))
            (e! henv (ihEq Γ m1 m2 _ hΓ (isSmallTy_to_defEqTy hmTy)
              (isSmallFor_term hn1.1.1.1.2) (isSmallFor_term hn2.1.1.1.2) hokM))
            (e! henv (ihEq Γ o1 o2 _ hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty hOTy))
              (isSmallFor_term hn1.1.1.2) (isSmallFor_term hn2.1.1.2) hokO))
            (e! henv (ihEq Γ sc1 sc2 _ hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty hQ1))
              (isSmallFor_term hn1.2) (isSmallFor_term hn2.2) hokSc)),
            isSmallTerm_to_ty (by simp [isSmallTermIn, hn1.1.1.1.2, hn1.2])⟩
        · cases h
      · -- cast
        rename_i u1 F1 T1 eq1 v1 u2 F2 T2 eq2 v2
        simp only [isSmallTermIn, Bool.and_eq_true] at hn1 hn2
        split at h
        · rename_i hu
          rcases bind_ok h with ⟨okF, hokF, h1⟩
          cases okF with | false => simp at h1 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
          rcases bind_ok h1 with ⟨okT, hokT, h2⟩
          cases okT with | false => simp at h2 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
          rcases bind_ok h2 with ⟨okV, hokV, h3⟩
          cases okV with | false => simp at h3 | true =>
          injection h3 with h3; subst h3
          have hsu : isSmallSort1 (.type u1) = true :=
            isSmallSort0_to_1 (by simpa [isSmallSort0, isLevel0] using hn1.1.1.1.1)
          exp_norm henv; exact ⟨.cast hu
            (e! henv (ihEq Γ F1 F2 (.sort (.type u1)) hΓ (isSmallSort1_defEqTy_sort hsu)
              (isSmallFor_sort (isSmallTerm_to_ty hn1.1.1.1.2))
              (isSmallFor_sort (isSmallTerm_to_ty hn2.1.1.1.2)) hokF))
            (e! henv (ihEq Γ T1 T2 (.sort (.type u1)) hΓ (isSmallSort1_defEqTy_sort hsu)
              (isSmallFor_sort (isSmallTerm_to_ty hn1.1.1.2))
              (isSmallFor_sort (isSmallTerm_to_ty hn2.1.1.2)) hokT))
            (e! henv (ihEq Γ v1 v2 F1 hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty hn1.1.1.1.2))
              (isSmallFor_term hn1.2) (isSmallFor_term hn2.2) hokV)),
            isSmallTerm_to_ty hn1.1.1.2⟩
        · cases h
      · -- fallback error
        cases h
    · -- 3. `checkType`
      intro Γ A s hΓ hA h
      unfold Check.checkType at h
      rcases bind_ok h with ⟨ty, hty, h1⟩
      rcases bind_ok h1 with ⟨tyW, htyW, h2⟩
      obtain ⟨hInf, htyDefEq, htySmallOfTerm⟩ := ihInf Γ A ty hΓ hA hty
      have hr := whnf_sound fuel env ty tyW htyW
      have hrE := expandEnv_parRedStar henv hr
      cases tyW with
      | sort s' =>
        injection h2 with h2; subst h2
        rw [expandEnv_sort] at hrE
        have hSmallS : isSmallDefEqTyIn (envNames env) (.sort s') = true := isSmallDefEqTy_parRedStar henv hr htyDefEq
        have hs1 : SmallSort1 s' := by
          cases s' with
          | sprop => exact Or.inl rfl
          | type l =>
            simp only [isSmallDefEqTyIn, isSmallTyIn, isSortType1, isLevel0,
              Bool.or_eq_true, beq_iff_eq] at hSmallS
            rcases hSmallS with h0 | h1
            · exact Or.inr ⟨l, rfl, by omega⟩
            · exact Or.inr ⟨l, rfl, by omega⟩
        refine ⟨.convRed hInf hrE, hs1, fun hAt => ?_⟩
        have hTyS : isSmallTyIn (envNames env) (.sort s') = true := isSmallTy_parRedStar henv hr (htySmallOfTerm hAt)
        cases s' with
        | sprop => exact Or.inl rfl
        | type l =>
          simp only [isSmallTyIn, isLevel0, beq_iff_eq] at hTyS
          exact Or.inr ⟨l, rfl, hTyS⟩
      | _ => cases h2
    · -- 4. `check`
      intro Γ t A hΓ ht hA h
      unfold Check.check at h
      rcases bind_ok h with ⟨inferred, hinf, h1⟩
      rcases bind_ok h1 with ⟨s, hs, h2⟩
      rcases bind_ok h2 with ⟨ok, hok, h3⟩
      cases ok with
      | false => simp at h3
      | true =>
        obtain ⟨hInf, hInfDefEq, hInfTyOfTerm⟩ := ihInf Γ t inferred hΓ ht hinf
        simp only [isSmallDefEqTyIn, Bool.or_eq_true] at hA
        rcases hA with hAty | hA1
        · obtain ⟨hATy, hs1, _⟩ := ihTy Γ A s hΓ hAty hs
          simp only [isSmallDefEqTyIn, Bool.or_eq_true] at hInfDefEq
          rcases hInfDefEq with hInfTy | hInf1
          · have hDefEq : DefEqSmall (Γ.map (expandEnv env)) (expandEnv env inferred) (expandEnv env A) (.sort s) := by
              have hd := ihEq Γ inferred A (.sort s) hΓ (isSmallSort1_defEqTy_sort ((isSmallSort1_iff s).mpr hs1))
                (isSmallFor_sort hInfTy) (isSmallFor_sort hAty) hok
              rwa [expandEnv_sort] at hd
            exact HasTypeSmall.convSmall hs1 (isSmallTy_not_sort_type1 (expandEnv_isSmallTy henv hInfTy)) hInf hATy hDefEq
          · cases inferred with
            | sort sInf =>
              cases sInf with
              | sprop => simp [isSortType1] at hInf1
              | type l1 =>
                have hl1 : level0 l1 = 1 := (isLevel1_iff l1).mp hInf1
                obtain ⟨s2, hr2, heq2⟩ := isDefEq_sort_left_inv hok
                have hr2E := expandEnv_parRedStar henv hr2
                rw [expandEnv_sort] at hr2E
                cases s2 with
                | sprop => simp [USort.eqv] at heq2
                | type l2 =>
                  have hl2 : level0 l2 = 1 := by
                    have hlv := (Level.eqv_iff_eval l1 l2).mp heq2 (fun _ => 0)
                    simp only [level0] at hl1 ⊢
                    omega
                  exact absurd hr2E (isSmallTy_not_sort_type1 (expandEnv_isSmallTy henv hAty) l2 hl2)
            | _ => simp [isSortType1] at hInf1
        · -- `A = .sort (.type l1)` with `level0 l1 = 1`
          cases A with
          | sort sA =>
            cases sA with
            | sprop => simp [isSortType1] at hA1
            | type l1 =>
              obtain ⟨s1, hr1, heq1⟩ := isDefEq_sort_right_inv hok
              have hr1E := expandEnv_parRedStar henv hr1
              rw [expandEnv_sort] at hr1E
              have hSmallS1 : isSmallDefEqTyIn (envNames env) (.sort s1) = true := isSmallDefEqTy_parRedStar henv hr1 hInfDefEq
              have hs1 : SmallSort1 s1 := by
                cases s1 with
                | sprop => exact Or.inl rfl
                | type l =>
                  simp only [isSmallDefEqTyIn, isSmallTyIn, isSortType1, isLevel0,
                    Bool.or_eq_true, beq_iff_eq] at hSmallS1
                  rcases hSmallS1 with h0 | h1' <;> exact Or.inr ⟨l, rfl, by omega⟩
              rw [expandEnv_sort]
              exact .convSortEqv hs1 heq1 (.convRed hInf hr1E)
          | _ => simp [isSortType1] at hA1
    · -- 5. `infer`
      intro Γ t A hΓ ht h
      unfold Check.infer at h
      cases t with
      | var ix =>
        dsimp only at h
        split at h
        · rename_i D hlk; injection h with h; subst h
          have hlk' : (Γ.map (expandEnv env))[ix]? = some (expandEnv env D) := by
            rw [List.getElem?_map, hlk]; rfl
          have hD := isSmallDom_to_ty (isSmallDom_shift (ix + 1) 0 (isSmallCtx_lookup hΓ hlk))
          exp_norm henv
          exact ⟨.var hlk', isSmallTy_to_defEqTy hD, fun _ => hD⟩
        · cases h
      | const name ls =>
        simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at ht
        cases ls with
        | cons _ _ => simp at ht
        | nil =>
          obtain ⟨d, hlk⟩ := env_lookup_of_contains_envNames ht.2
          obtain ⟨ty, body, isThm, isNc, rfl, htyS, _, hexp, hclTy, hclBody, hHas⟩ := wfSmallEnv_lookup henv hlk
          simp only [hlk, Env.declUnivParams, Env.declType, Env.levelMap, List.zip_nil_right,
            List.length_nil, beq_self_eq_true, ↓reduceIte] at h
          injection h with h; subst h
          have hnil : Term.substLevels [] ty = ty := rfl
          rw [hnil, hexp]
          exact ⟨.weakenClosed hHas (closedAt_shift hclBody 1 0) (closedAt_shift hclTy 1 0),
            isSmallTy_to_defEqTy htyS, fun _ => htyS⟩
      | sort s =>
        dsimp only at h; injection h with h; subst h
        cases s with
        | sprop => exp_norm henv; exact ⟨.sort _ (Or.inl rfl), rfl, fun _ => rfl⟩
        | type l =>
          have hl0 : level0 l = 0 := (isLevel0_iff l).mp ht
          have h1 : isSortType1 (.sort (.type (.succ l))) = true := by
            simp [isSortType1, level0_succ, hl0]
          exp_norm henv; exact ⟨.sort _ (Or.inr ⟨l, rfl, hl0⟩), by simp [USort.sortOf, isSmallDefEqTyIn, h1], fun hst => by cases hst⟩
      | ulift u v U =>
        simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hU, hres⟩
        injection hres with hres; subst hres
        have hu0 : level0 u = 0 := (isLevel0_iff u).mp ht.1.1
        have hv0 : level0 v = 0 := (isLevel0_iff v).mp ht.1.2
        have hmx0 : level0 (Level.mkMax u v) = 0 := by simp [level0_mkMax, hu0, hv0]
        have hT : isSmallTyIn (envNames env) (.sort (.type (Level.mkMax u v))) = true := by
          simp [isSmallTyIn, isLevel0, hmx0]
        exp_norm henv; exact ⟨.ulift hu0 (by omega)
          (e! henv (ihChk Γ U (.sort (.type u)) hΓ (isSmallTerm_to_ty ht.2)
            (isSmallTy_to_defEqTy (by simp [isSmallTyIn, ht.1.1])) hU)),
          isSmallTy_to_defEqTy hT, fun _ => hT⟩
      | uliftMk u v U x =>
        simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hU, h1⟩
        rcases bind_ok h1 with ⟨_, hx, hres⟩
        injection hres with hres; subst hres
        have hu0 : level0 u = 0 := (isLevel0_iff u).mp ht.1.1.1
        have hv0 : level0 v = 0 := (isLevel0_iff v).mp ht.1.1.2
        have hT : isSmallTyIn (envNames env) (.ulift u v U) = true := by
          simp [isSmallTyIn, isSmallTermIn, ht.1.1.1, ht.1.1.2, ht.1.2]
        exp_norm henv; exact ⟨.uliftMk hu0 (by omega)
          (e! henv (ihChk Γ U (.sort (.type u)) hΓ (isSmallTerm_to_ty ht.1.2)
            (isSmallTy_to_defEqTy (by simp [isSmallTyIn, ht.1.1.1])) hU))
          (e! henv (ihChk Γ x U hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty ht.1.2)) hx)),
          isSmallTy_to_defEqTy hT, fun _ => hT⟩
      | uliftDown u v U x =>
        simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hU, h1⟩
        rcases bind_ok h1 with ⟨_, hx, hres⟩
        injection hres with hres; subst hres
        have hu0 : level0 u = 0 := (isLevel0_iff u).mp ht.1.1.1
        have hv0 : level0 v = 0 := (isLevel0_iff v).mp ht.1.1.2
        have hUL : isSmallTyIn (envNames env) (.ulift u v U) = true := by
          simp [isSmallTyIn, isSmallTermIn, ht.1.1.1, ht.1.1.2, ht.1.2]
        exp_norm henv; exact ⟨.uliftDown hu0 (by omega)
          (e! henv (ihChk Γ U (.sort (.type u)) hΓ (isSmallTerm_to_ty ht.1.2)
            (isSmallTy_to_defEqTy (by simp [isSmallTyIn, ht.1.1.1])) hU))
          (e! henv (ihChk Γ x (.ulift u v U) hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy hUL) hx)),
          isSmallTy_to_defEqTy (isSmallTerm_to_ty ht.1.2), fun _ => isSmallTerm_to_ty ht.1.2⟩
      | pi nm ds cs D C =>
        simp only [isSmallTyIn, Bool.and_eq_true, Bool.or_eq_true] at ht
        rcases bind_ok h with ⟨_, hD, h1⟩
        rcases bind_ok h1 with ⟨_, hC, hres⟩
        injection hres with hres; subst hres
        have hds1 : isSmallSort1 ds = true := by
          rcases ht.1.1 with ⟨h0, _⟩ | h1'
          · exact isSmallSort0_to_1 h0
          · cases ds with | sprop => cases h1' | type l =>
            have hl : level0 l = 1 := (isLevel1_iff l).mp (Bool.and_eq_true _ _ |>.mp h1').1
            simp [isSmallSort1, hl]
        have hDdom : isSmallDomIn (envNames env) D = true := by
          rcases ht.1.1 with ⟨_, hD0⟩ | h1'
          · exact isSmallTerm_to_dom hD0
          · cases ds with | sprop => cases h1' | type _ => exact isSortType0_to_dom (Bool.and_eq_true _ _ |>.mp h1').2
        have hDomPi : SmallPiDom ds (expandEnv env D) := by
          rcases ht.1.1 with ⟨h0, _⟩ | h1'
          · exact Or.inl ((isSmallSort0_iff ds).mp h0)
          · cases ds with
            | sprop => cases h1'
            | type l =>
              simp only [Bool.and_eq_true] at h1'
              cases D with
              | sort sD =>
                cases sD with
                | sprop => simp [isSortType0] at h1'
                | type l0 =>
                  rw [expandEnv_sort]
                  exact Or.inr ⟨l, rfl, (isLevel1_iff l).mp h1'.1, Or.inl ⟨l0, .refl _, (isLevel0_iff l0).mp h1'.2⟩⟩
              | _ => simp [isSortType0] at h1'
        exp_norm henv; refine ⟨.pi hDomPi ((isSmallSort1_iff cs).mp ht.1.2)
          (e! henv (ihChk Γ D (.sort ds) hΓ (isSmallDom_to_ty hDdom) (isSmallSort1_defEqTy_sort hds1) hD))
          (e! henv (ihChk (D :: Γ) C (.sort cs) (isSmallCtx_cons hDdom hΓ) ht.2 (isSmallSort1_defEqTy_sort ht.1.2) hC)),
          isSmallSort1_defEqTy_sort (isSmallSort1_piSort hds1 ht.1.2), fun hst => ?_⟩
        simp only [isSmallTermIn, Bool.and_eq_true] at hst
        exact isSmallSort0_ty_sort (isSmallSort0_piSort hst.1.1.1 hst.1.1.2)
      | lam nm D body =>
        simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨ds, hds, h1⟩
        rcases bind_ok h1 with ⟨B, hB, h2⟩
        rcases bind_ok h2 with ⟨cs, hcs, hres⟩
        injection hres with hres; subst hres
        have hDdom : isSmallDomIn (envNames env) D = true := ht.1
        obtain ⟨hDT, hds1, hds0OfTerm⟩ := ihTy Γ D ds hΓ (isSmallDom_to_ty hDdom) hds
        have hΓ' : isSmallCtxIn (envNames env) (D :: Γ) = true := isSmallCtx_cons hDdom hΓ
        obtain ⟨hBodyT, _, hBTy⟩ := ihInf (D :: Γ) body B hΓ' (isSmallTerm_to_ty ht.2) hB
        have hBSmallTy : isSmallTyIn (envNames env) B = true := hBTy ht.2
        obtain ⟨hBT, hcs1, _⟩ := ihTy (D :: Γ) B cs hΓ' hBSmallTy hcs
        have hDomPi : SmallPiDom ds (expandEnv env D) := by
          simp only [isSmallDomIn, Bool.or_eq_true] at hDdom
          rcases hDdom with hDt | hD0
          · exact Or.inl (hds0OfTerm hDt)
          · cases D with
            | sort sD =>
              cases sD with
              | sprop => simp [isSortType0] at hD0
              | type l0 =>
                -- `checkType (.sort (.type l0))` MUST return `.type (.succ l0)`!
                cases fuel with
                | zero => cases hds
                | succ f' =>
                  unfold Check.checkType at hds
                  rcases bind_ok hds with ⟨t', ht', hr'⟩
                  rcases bind_ok hr' with ⟨tw', htw', hf'⟩
                  cases f' with
                  | zero => cases ht'
                  | succ _ =>
                    unfold Check.infer at ht'; injection ht' with ht'; subst ht'
                    have hw := whnf_sort_self _ _ _ _ htw'; subst hw
                    injection hf' with hf'; subst hf'
                    have hl0 : level0 l0 = 0 := (isLevel0_iff l0).mp hD0
                    rw [expandEnv_sort]
                    exact Or.inr ⟨.succ l0, rfl, by simp [level0_succ, hl0], Or.inl ⟨l0, .refl _, hl0⟩⟩
            | _ => simp [isSortType0] at hD0
        have hPiTy : isSmallTyIn (envNames env) (.pi nm ds cs D B) = true := by
          simp only [isSmallTyIn, Bool.and_eq_true, Bool.or_eq_true]
          refine ⟨⟨?_, (isSmallSort1_iff cs).mpr hcs1⟩, hBSmallTy⟩
          simp only [isSmallDomIn, Bool.or_eq_true] at hDdom
          rcases hDdom with hDt | hD0
          · exact Or.inl ⟨(isSmallSort0_iff ds).mpr (hds0OfTerm hDt), hDt⟩
          · refine Or.inr ?_
            rcases hDomPi with h0 | ⟨l, rfl, hl1, _⟩
            · cases ds with
              | sprop => exact False.elim (by
                  cases D with
                  | sort sD => exact checkType_sort_not_sprop _ _ _ _ hds
                  | _ => simp [isSortType0] at hD0)
              | type l =>
                cases D with
                | sort sD =>
                  cases sD with
                  | sprop => simp [isSortType0] at hD0
                  | type l0 =>
                    cases fuel with
                    | zero => cases hds
                    | succ f' =>
                      unfold Check.checkType at hds
                      rcases bind_ok hds with ⟨t', ht', hr'⟩
                      rcases bind_ok hr' with ⟨tw', htw', hf'⟩
                      cases f' with
                      | zero => cases ht'
                      | succ _ =>
                        unfold Check.infer at ht'; injection ht' with ht'; subst ht'
                        have hw := whnf_sort_self _ _ _ _ htw'; subst hw
                        injection hf' with hf'; cases hf'
                        rcases h0 with hcontra | ⟨l', hEq', h0'⟩
                        · cases hcontra
                        · cases hEq'; simp [isSortType0] at hD0; simp [level0_succ, hD0] at h0'
                | _ => simp [isSortType0] at hD0
            · exact by simp [isLevel1, hl1, hD0]
        exp_norm henv; exact ⟨.lam hDomPi hcs1 hDT hBodyT hBT, isSmallTy_to_defEqTy hPiTy, fun _ => hPiTy⟩
      | app f a =>
        simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨fTy, hfTy, h1⟩
        rcases bind_ok h1 with ⟨fTyW, hfTyW, h2⟩
        obtain ⟨hfT, _, hfTyOfTerm⟩ := ihInf Γ f fTy hΓ (isSmallTerm_to_ty ht.1) hfTy
        have hrF := whnf_sound fuel env fTy fTyW hfTyW
        have hfTyWSmall : isSmallTyIn (envNames env) fTyW = true := isSmallTy_parRedStar henv hrF (hfTyOfTerm ht.1)
        cases fTyW with
        | pi nm ds cs D C =>
          simp only [isSmallTyIn, Bool.and_eq_true, Bool.or_eq_true] at hfTyWSmall
          have hDty : isSmallTyIn (envNames env) D = true := by
            rcases hfTyWSmall.1.1 with ⟨_, hD⟩ | h1'
            · exact isSmallTerm_to_ty hD
            · cases ds with | sprop => cases h1' | type _ => exact isSmallDom_to_ty (isSortType0_to_dom (Bool.and_eq_true _ _ |>.mp h1').2)
          rcases bind_ok h2 with ⟨_, ha, hres⟩
          injection hres with hres; subst hres
          have hResTy : isSmallTyIn (envNames env) (C.subst 0 a) = true := isSmallTy_subst 0 hfTyWSmall.2 ht.2
          exp_norm henv; exact ⟨.app (.convRed hfT (e! henv (expandEnv_parRedStar henv hrF))) (e! henv (ihChk Γ a D hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy hDty) ha)),
            isSmallTy_to_defEqTy hResTy, fun _ => hResTy⟩
        | _ => cases h2
      | sigma nm fs ss F S =>
        simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hF, h1⟩
        rcases bind_ok h1 with ⟨_, hS, hres⟩
        injection hres with hres; subst hres
        have hSigSort0 : isSmallSort0 (USort.sigmaSort fs ss) = true := isSmallSort0_sigmaSort ht.1.1.1 ht.1.1.2
        have hResTy : isSmallTyIn (envNames env) (.sort (USort.sigmaSort fs ss)) = true := isSmallSort0_ty_sort hSigSort0
        exp_norm henv; exact ⟨.sigma ((isSmallSort0_iff fs).mp ht.1.1.1) ((isSmallSort0_iff ss).mp ht.1.1.2)
          (e! henv (ihChk Γ F (.sort fs) hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy (isSmallSort0_ty_sort ht.1.1.1)) hF))
          (e! henv (ihChk (F :: Γ) S (.sort ss) (isSmallCtx_cons (isSmallTerm_to_dom ht.1.2) hΓ)
            (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy (isSmallSort0_ty_sort ht.1.1.2)) hS)),
          isSmallTy_to_defEqTy hResTy, fun _ => hResTy⟩
      | pair a b sigTy =>
        simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at ht
        cases sigTy with
        | sigma nm fs ss F S =>
          have hSig := ht.2
          simp only [isSmallTermIn, Bool.and_eq_true] at hSig
          rcases bind_ok h with ⟨_, hsig, h1⟩
          rcases bind_ok h1 with ⟨_, ha, h2⟩
          rcases bind_ok h2 with ⟨_, hb, hres⟩
          injection hres with hres; subst hres
          have hSigSort0 : isSmallSort0 (USort.sigmaSort fs ss) = true := isSmallSort0_sigmaSort hSig.1.1.1 hSig.1.1.2
          exp_norm henv; exact ⟨.pair ((isSmallSort0_iff fs).mp hSig.1.1.1) ((isSmallSort0_iff ss).mp hSig.1.1.2)
            (e! henv (ihChk Γ _ _ hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy (isSmallSort0_ty_sort hSigSort0)) hsig))
            (e! henv (ihChk Γ a F hΓ (isSmallTerm_to_ty ht.1.1) (isSmallTy_to_defEqTy (isSmallTerm_to_ty hSig.1.2)) ha))
            (e! henv (ihChk Γ b (S.subst 0 a) hΓ (isSmallTerm_to_ty ht.1.2)
              (isSmallTy_to_defEqTy (isSmallTerm_to_ty (isSmallTerm_subst 0 hSig.2 ht.1.1))) hb)),
            isSmallTy_to_defEqTy (isSmallTerm_to_ty ht.2), fun _ => isSmallTerm_to_ty ht.2⟩
        | _ => cases h
      | fst p =>
        rcases bind_ok h with ⟨pTy, hpTy, h1⟩
        rcases bind_ok h1 with ⟨pTyW, hpTyW, h2⟩
        obtain ⟨hpT, _, hpTyOfTerm⟩ := ihInf Γ p pTy hΓ (isSmallTerm_to_ty ht) hpTy
        have hrP := whnf_sound fuel env pTy pTyW hpTyW
        have hpTyWSmall : isSmallTyIn (envNames env) pTyW = true := isSmallTy_parRedStar henv hrP (hpTyOfTerm ht)
        cases pTyW with
        | sigma nm fs ss F S =>
          simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at hpTyWSmall
          injection h2 with h2; subst h2
          exp_norm henv; exact ⟨.fst (.convRed hpT (e! henv (expandEnv_parRedStar henv hrP))), isSmallTy_to_defEqTy (isSmallTerm_to_ty hpTyWSmall.1.2),
            fun _ => isSmallTerm_to_ty hpTyWSmall.1.2⟩
        | _ => cases h2
      | snd p =>
        rcases bind_ok h with ⟨pTy, hpTy, h1⟩
        rcases bind_ok h1 with ⟨pTyW, hpTyW, h2⟩
        obtain ⟨hpT, _, hpTyOfTerm⟩ := ihInf Γ p pTy hΓ (isSmallTerm_to_ty ht) hpTy
        have hrP := whnf_sound fuel env pTy pTyW hpTyW
        have hpTyWSmall : isSmallTyIn (envNames env) pTyW = true := isSmallTy_parRedStar henv hrP (hpTyOfTerm ht)
        cases pTyW with
        | sigma nm fs ss F S =>
          simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at hpTyWSmall
          injection h2 with h2; subst h2
          have hSTy := isSmallTerm_to_ty (isSmallTerm_subst 0 hpTyWSmall.2 (show isSmallTermIn (envNames env) (.fst p) = true from ht))
          exp_norm henv; exact ⟨.snd (.convRed hpT (e! henv (expandEnv_parRedStar henv hrP))), isSmallTy_to_defEqTy hSTy, fun _ => hSTy⟩
        | _ => cases h2
      | unitS => injection h with h; subst h; exp_norm henv; exact ⟨.unitS _, rfl, fun _ => rfl⟩
      | ttS => injection h with h; subst h; exp_norm henv; exact ⟨.ttS _, rfl, fun _ => rfl⟩
      | emptyS => injection h with h; subst h; exp_norm henv; exact ⟨.emptyS _, rfl, fun _ => rfl⟩
      | exfalso T p =>
        simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨s, hs, h1⟩
        rcases bind_ok h1 with ⟨_, hp, hres⟩
        injection hres with hres; subst hres
        obtain ⟨hTT, hs1, _⟩ := ihTy Γ T s hΓ (isSmallTerm_to_ty ht.1) hs
        exp_norm henv; exact ⟨.exfalso hs1 hTT (e! henv (ihChk Γ p .emptyS hΓ (isSmallTerm_to_ty ht.2) rfl hp)),
          isSmallTy_to_defEqTy (isSmallTerm_to_ty ht.1), fun _ => isSmallTerm_to_ty ht.1⟩
      | unit => injection h with h; subst h; exp_norm henv; exact ⟨.unit _, rfl, fun _ => rfl⟩
      | tt => injection h with h; subst h; exp_norm henv; exact ⟨.tt _, rfl, fun _ => rfl⟩
      | unitRec ms m o sc =>
        simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hm, h1⟩
        rcases bind_ok h1 with ⟨_, ho, h2⟩
        rcases bind_ok h2 with ⟨_, hsc, hres⟩
        injection hres with hres; subst hres
        have hmTy : isSmallTyIn (envNames env) (.pi "_" .type0 ms.sortOf .unit (.sort ms)) = true := by
          simp [isSmallTyIn, isSmallTermIn, isSmallSort0_type0,
            isSmallSort0_sortOf_is1 ht.1.1.1, isSmallSort0_ty_sort ht.1.1.1]
        have hRes : isSmallTyIn (envNames env) (.app m sc) = true := isSmallTerm_to_ty (by simp [isSmallTermIn, ht.1.1.2, ht.2])
        exp_norm henv; exact ⟨.unitRec ((isSmallSort0_iff ms).mp ht.1.1.1)
          (e! henv (ihChk Γ m _ hΓ (isSmallTerm_to_ty ht.1.1.2) (isSmallTy_to_defEqTy hmTy) hm))
          (e! henv (ihChk Γ o _ hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty (by simp [isSmallTermIn, ht.1.1.2]))) ho))
          (e! henv (ihChk Γ sc .unit hΓ (isSmallTerm_to_ty ht.2) rfl hsc)),
          isSmallTy_to_defEqTy hRes, fun _ => hRes⟩
      | empty => injection h with h; subst h; exp_norm henv; exact ⟨.empty _, rfl, fun _ => rfl⟩
      | emptyRec ms m sc =>
        simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hm, h1⟩
        rcases bind_ok h1 with ⟨_, hsc, hres⟩
        injection hres with hres; subst hres
        have hmTy : isSmallTyIn (envNames env) (.pi "_" .type0 ms.sortOf .empty (.sort ms)) = true := by
          simp [isSmallTyIn, isSmallTermIn, isSmallSort0_type0,
            isSmallSort0_sortOf_is1 ht.1.1, isSmallSort0_ty_sort ht.1.1]
        have hRes : isSmallTyIn (envNames env) (.app m sc) = true := isSmallTerm_to_ty (by simp [isSmallTermIn, ht.1.2, ht.2])
        exp_norm henv; exact ⟨.emptyRec ((isSmallSort0_iff ms).mp ht.1.1)
          (e! henv (ihChk Γ m _ hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy hmTy) hm))
          (e! henv (ihChk Γ sc .empty hΓ (isSmallTerm_to_ty ht.2) rfl hsc)),
          isSmallTy_to_defEqTy hRes, fun _ => hRes⟩
      | bool => injection h with h; subst h; exp_norm henv; exact ⟨.bool _, rfl, fun _ => rfl⟩
      | btrue => injection h with h; subst h; exp_norm henv; exact ⟨.btrue _, rfl, fun _ => rfl⟩
      | bfalse => injection h with h; subst h; exp_norm henv; exact ⟨.bfalse _, rfl, fun _ => rfl⟩
      | boolRec ms m onT onF sc =>
        simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hm, h1⟩
        rcases bind_ok h1 with ⟨_, honT, h2⟩
        rcases bind_ok h2 with ⟨_, honF, h3⟩
        rcases bind_ok h3 with ⟨_, hsc, hres⟩
        injection hres with hres; subst hres
        have hmTy : isSmallTyIn (envNames env) (.pi "_" .type0 ms.sortOf .bool (.sort ms)) = true := by
          simp [isSmallTyIn, isSmallTermIn, isSmallSort0_type0,
            isSmallSort0_sortOf_is1 ht.1.1.1.1, isSmallSort0_ty_sort ht.1.1.1.1]
        have hRes : isSmallTyIn (envNames env) (.app m sc) = true := isSmallTerm_to_ty (by simp [isSmallTermIn, ht.1.1.1.2, ht.2])
        exp_norm henv; exact ⟨.boolRec ((isSmallSort0_iff ms).mp ht.1.1.1.1)
          (e! henv (ihChk Γ m _ hΓ (isSmallTerm_to_ty ht.1.1.1.2) (isSmallTy_to_defEqTy hmTy) hm))
          (e! henv (ihChk Γ onT _ hΓ (isSmallTerm_to_ty ht.1.1.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty (by simp [isSmallTermIn, ht.1.1.1.2]))) honT))
          (e! henv (ihChk Γ onF _ hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty (by simp [isSmallTermIn, ht.1.1.1.2]))) honF))
          (e! henv (ihChk Γ sc .bool hΓ (isSmallTerm_to_ty ht.2) rfl hsc)),
          isSmallTy_to_defEqTy hRes, fun _ => hRes⟩
      | wType u aTy bTy =>
        simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, ha, h1⟩
        rcases bind_ok h1 with ⟨_, hb, hres⟩
        injection hres with hres; subst hres
        have hu0 : level0 u = 0 := (isLevel0_iff u).mp ht.1.1
        have hsu0 : isSmallSort0 (.type u) = true := by simp [isSmallSort0, hu0]
        have hsu1 : isSmallSort1 (.type (.succ u)) = true := by simp [isSmallSort1, level0_succ, hu0]
        have hBTy : isSmallTyIn (envNames env) (.pi "_" (.type u) (.type (.succ u)) aTy (.sort (.type u))) = true := by
          simp [isSmallTyIn, hsu0, ht.1.2, hsu1, ht.1.1]
        have hRes : isSmallTyIn (envNames env) (.sort (.type u)) = true := by simp [isSmallTyIn, ht.1.1]
        exp_norm henv; exact ⟨.wType hu0
          (e! henv (ihChk Γ aTy (.sort (.type u)) hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy hRes) ha))
          (e! henv (ihChk Γ bTy _ hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy hBTy) hb)),
          isSmallTy_to_defEqTy hRes, fun _ => hRes⟩
      | sup u aTy bTy a f =>
        simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hw, h1⟩
        rcases bind_ok h1 with ⟨_, ha, h2⟩
        rcases bind_ok h2 with ⟨_, hf, hres⟩
        injection hres with hres; subst hres
        have hu0 : level0 u = 0 := (isLevel0_iff u).mp ht.1.1.1.1
        have hsu0 : isSmallSort0 (.type u) = true := by simp [isSmallSort0, hu0]
        have hW : isSmallTermIn (envNames env) (.wType u aTy bTy) = true := by simp [isSmallTermIn, ht.1.1.1.1, ht.1.1.1.2, ht.1.1.2]
        have hfTy : isSmallTyIn (envNames env) (.pi "_" (.type u) (.type u) (.app bTy a) ((Term.wType u aTy bTy).shift 1 0)) = true := by
          simp [isSmallTyIn, isSmallTermIn, hsu0, isSmallSort0_to_1 hsu0, ht.1.1.2, ht.1.2,
            isSmallTerm_to_ty (isSmallTerm_shift 1 0 hW)]
        exp_norm henv; exact ⟨.sup hu0
          (e! henv (ihChk Γ (.wType u aTy bTy) (.sort (.type u)) hΓ (isSmallTerm_to_ty hW)
            (isSmallTy_to_defEqTy (by simp [isSmallTyIn, ht.1.1.1.1])) hw))
          (e! henv (ihChk Γ a aTy hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty ht.1.1.1.2)) ha))
          (e! henv (ihChk Γ f _ hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy hfTy) hf)),
          isSmallTy_to_defEqTy (isSmallTerm_to_ty hW), fun _ => isSmallTerm_to_ty hW⟩
      | wRec u aTy bTy ms m st sc =>
        simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hw, h1⟩
        rcases bind_ok h1 with ⟨_, hm, h2⟩
        rcases bind_ok h2 with ⟨_, hst, h3⟩
        rcases bind_ok h3 with ⟨_, hsc, hres⟩
        injection hres with hres; subst hres
        have hu0 : level0 u = 0 := (isLevel0_iff u).mp ht.1.1.1.1.1.1
        have hsu0 : isSmallSort0 (.type u) = true := by simp [isSmallSort0, hu0]
        have hW : isSmallTermIn (envNames env) (.wType u aTy bTy) = true := by
          simp [isSmallTermIn, ht.1.1.1.1.1.1, ht.1.1.1.1.2, ht.1.1.1.2]
        have hmTy : isSmallTyIn (envNames env) (.pi "_" (.type u) ms.sortOf (.wType u aTy bTy) (.sort ms)) = true := by
          simp [isSmallTyIn, hsu0, hW, isSmallSort0_sortOf_is1 ht.1.1.1.1.1.2, isSmallSort0_ty_sort ht.1.1.1.1.1.2]
        have hStTy : isSmallTermIn (envNames env) (Term.wStepType u aTy bTy ms m) = true :=
          isSmallTerm_wStepType ht.1.1.1.1.1.1 ht.1.1.1.1.1.2 ht.1.1.1.1.2 ht.1.1.1.2 ht.1.1.2
        have hRes : isSmallTyIn (envNames env) (.app m sc) = true := isSmallTerm_to_ty (by simp [isSmallTermIn, ht.1.1.2, ht.2])
        exp_norm henv; exact ⟨.wRec hu0 ((isSmallSort0_iff ms).mp ht.1.1.1.1.1.2)
          (e! henv (ihChk Γ (.wType u aTy bTy) (.sort (.type u)) hΓ (isSmallTerm_to_ty hW)
            (isSmallTy_to_defEqTy (by simp [isSmallTyIn, ht.1.1.1.1.1.1])) hw))
          (e! henv (ihChk Γ m _ hΓ (isSmallTerm_to_ty ht.1.1.2) (isSmallTy_to_defEqTy hmTy) hm))
          (e! henv (ihChk Γ st _ hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty hStTy)) hst))
          (e! henv (ihChk Γ sc _ hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty hW)) hsc)),
          isSmallTy_to_defEqTy hRes, fun _ => hRes⟩
      | quot u ty rel eqv =>
        simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hty, h1⟩
        rcases bind_ok h1 with ⟨_, hrel, h2⟩
        rcases bind_ok h2 with ⟨_, heqv, hres⟩
        injection hres with hres; subst hres
        have hu0 : level0 u = 0 := (isLevel0_iff u).mp ht.1.1.1
        have hsu0 : isSmallSort0 (.type u) = true := by simp [isSmallSort0, hu0]
        have hRTy : isSmallTyIn (envNames env) (.pi "_" (.type u) (.type u) ty
            (.pi "_" (.type u) (.type .zero) (ty.shift 1 0) (.sort .sprop))) = true := by
          simp [isSmallTyIn, isSmallTermIn, hsu0, isSmallSort0_to_1 hsu0, isSmallSort1_type0,
            ht.1.1.2, isSmallTerm_shift 1 0 ht.1.1.2]
        have hEqTy := isSmallTerm_isEquivType ht.1.1.1 ht.1.1.2 ht.1.2
        have hRes : isSmallTyIn (envNames env) (.sort (.type u)) = true := by simp [isSmallTyIn, ht.1.1.1]
        exp_norm henv; exact ⟨.quot hu0
          (e! henv (ihChk Γ ty (.sort (.type u)) hΓ (isSmallTerm_to_ty ht.1.1.2) (isSmallTy_to_defEqTy hRes) hty))
          (e! henv (ihChk Γ rel _ hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy hRTy) hrel))
          (e! henv (ihChk Γ eqv _ hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty hEqTy)) heqv)),
          isSmallTy_to_defEqTy hRes, fun _ => hRes⟩
      | quotMk u ty rel eqv a =>
        simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hq, h1⟩
        rcases bind_ok h1 with ⟨_, ha, hres⟩
        injection hres with hres; subst hres
        have hu0 : level0 u = 0 := (isLevel0_iff u).mp ht.1.1.1.1
        have hQ : isSmallTermIn (envNames env) (.quot u ty rel eqv) = true := by
          simp [isSmallTermIn, ht.1.1.1.1, ht.1.1.1.2, ht.1.1.2, ht.1.2]
        exp_norm henv; exact ⟨.quotMk hu0
          (e! henv (ihChk Γ (.quot u ty rel eqv) (.sort (.type u)) hΓ (isSmallTerm_to_ty hQ)
            (isSmallTy_to_defEqTy (by simp [isSmallTyIn, ht.1.1.1.1])) hq))
          (e! henv (ihChk Γ a ty hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty ht.1.1.1.2)) ha)),
          isSmallTy_to_defEqTy (isSmallTerm_to_ty hQ), fun _ => isSmallTerm_to_ty hQ⟩
      | quotRec u ty rel eqv ms m onMk resp sc =>
        simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hq, h1⟩
        rcases bind_ok h1 with ⟨_, hm, h2⟩
        rcases bind_ok h2 with ⟨_, ho, h3⟩
        rcases bind_ok h3 with ⟨_, hrp, h4⟩
        rcases bind_ok h4 with ⟨_, hsc, hres⟩
        injection hres with hres; subst hres
        have hu0 : level0 u = 0 := (isLevel0_iff u).mp ht.1.1.1.1.1.1.1.1
        have hsu0 : isSmallSort0 (.type u) = true := by simp [isSmallSort0, hu0]
        have hQ : isSmallTermIn (envNames env) (.quot u ty rel eqv) = true := by
          simp [isSmallTermIn, ht.1.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2]
        have hmTy : isSmallTyIn (envNames env) (.pi "_" (.type u) ms.sortOf (.quot u ty rel eqv) (.sort ms)) = true := by
          simp [isSmallTyIn, hsu0, hQ, isSmallSort0_sortOf_is1 ht.1.1.1.1.1.1.1.2,
            isSmallSort0_ty_sort ht.1.1.1.1.1.1.1.2]
        have hOTy := isSmallTerm_quotOnMkType ht.1.1.1.1.1.1.1.1 ht.1.1.1.1.1.1.1.2
          ht.1.1.1.1.1.1.2 ht.1.1.1.1.1.2 ht.1.1.1.1.2 ht.1.1.1.2
        have hRpTy := isSmallTerm_quotRespType ht.1.1.1.1.1.1.1.1 ht.1.1.1.1.1.1.1.2
          ht.1.1.1.1.1.1.2 ht.1.1.1.1.1.2 ht.1.1.1.1.2 ht.1.1.1.2 ht.1.1.2
        have hRes : isSmallTyIn (envNames env) (.app m sc) = true := isSmallTerm_to_ty (by simp [isSmallTermIn, ht.1.1.1.2, ht.2])
        exp_norm henv; exact ⟨.quotRec hu0 ((isSmallSort0_iff ms).mp ht.1.1.1.1.1.1.1.2)
          (e! henv (ihChk Γ (.quot u ty rel eqv) (.sort (.type u)) hΓ (isSmallTerm_to_ty hQ)
            (isSmallTy_to_defEqTy (by simp [isSmallTyIn, ht.1.1.1.1.1.1.1.1])) hq))
          (e! henv (ihChk Γ m _ hΓ (isSmallTerm_to_ty ht.1.1.1.2) (isSmallTy_to_defEqTy hmTy) hm))
          (e! henv (ihChk Γ onMk _ hΓ (isSmallTerm_to_ty ht.1.1.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty hOTy)) ho))
          (e! henv (ihChk Γ resp _ hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty hRpTy)) hrp))
          (e! henv (ihChk Γ sc _ hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty hQ)) hsc)),
          isSmallTy_to_defEqTy hRes, fun _ => hRes⟩
      | obsEq s ty l r =>
        simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true] at ht
        rcases bind_ok h with ⟨_, hty, h1⟩
        rcases bind_ok h1 with ⟨_, hl, h2⟩
        rcases bind_ok h2 with ⟨_, hr, hres⟩
        injection hres with hres; subst hres
        have hs1 : isSmallSort1 s = true := by
          rcases ht.1.1 with ⟨h0, _⟩ | h1'
          · exact isSmallSort0_to_1 h0
          · cases s with | sprop => cases h1' | type l1 =>
            have hl1 : level0 l1 = 1 := (isLevel1_iff l1).mp (Bool.and_eq_true _ _ |>.mp h1').1
            simp [isSmallSort1, hl1]
        have hTySmall : isSmallTyIn (envNames env) ty = true := by
          rcases ht.1.1 with ⟨_, hA⟩ | h1'
          · exact isSmallTerm_to_ty hA
          · cases s with | sprop => cases h1' | type _ => exact isSmallDom_to_ty (isSortType0_to_dom (Bool.and_eq_true _ _ |>.mp h1').2)
        exp_norm henv; exact ⟨.obsEq ((isSmallSort1_iff s).mp hs1)
          (e! henv (ihChk Γ ty (.sort s) hΓ hTySmall (isSmallSort1_defEqTy_sort hs1) hty))
          (e! henv (ihChk Γ l ty hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy hTySmall) hl))
          (e! henv (ihChk Γ r ty hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy hTySmall) hr)),
          rfl, fun _ => rfl⟩
      | refl s ty a =>
        simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true] at ht
        rcases bind_ok h with ⟨_, hty, h1⟩
        rcases bind_ok h1 with ⟨_, ha, hres⟩
        injection hres with hres; subst hres
        have hs1 : isSmallSort1 s = true := by
          rcases ht.1 with ⟨h0, _⟩ | h1'
          · exact isSmallSort0_to_1 h0
          · cases s with | sprop => cases h1' | type l1 =>
            have hl1 : level0 l1 = 1 := (isLevel1_iff l1).mp (Bool.and_eq_true _ _ |>.mp h1').1
            simp [isSmallSort1, hl1]
        have hTySmall : isSmallTyIn (envNames env) ty = true := by
          rcases ht.1 with ⟨_, hA⟩ | h1'
          · exact isSmallTerm_to_ty hA
          · cases s with | sprop => cases h1' | type _ => exact isSmallDom_to_ty (isSortType0_to_dom (Bool.and_eq_true _ _ |>.mp h1').2)
        have hRes : isSmallTyIn (envNames env) (.obsEq s ty a a) = true := by
          simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true]
          exact ⟨⟨ht.1, ht.2⟩, ht.2⟩
        exp_norm henv; exact ⟨.refl ((isSmallSort1_iff s).mp hs1)
          (e! henv (ihChk Γ ty (.sort s) hΓ hTySmall (isSmallSort1_defEqTy_sort hs1) hty))
          (e! henv (ihChk Γ a ty hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy hTySmall) ha)),
          isSmallTy_to_defEqTy hRes, fun _ => hRes⟩
      | substS s ty P a b e p =>
        simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true] at ht
        rcases bind_ok h with ⟨_, hty, h1⟩
        rcases bind_ok h1 with ⟨_, hP, h2⟩
        rcases bind_ok h2 with ⟨_, ha, h3⟩
        rcases bind_ok h3 with ⟨_, hb, h4⟩
        rcases bind_ok h4 with ⟨_, he, h5⟩
        rcases bind_ok h5 with ⟨_, hp, hres⟩
        injection hres with hres; subst hres
        have hs1 : isSmallSort1 s = true := by
          rcases ht.1.1.1.1.1 with ⟨h0, _⟩ | h1'
          · exact isSmallSort0_to_1 h0
          · cases s with | sprop => cases h1' | type l1 =>
            have hl1 : level0 l1 = 1 := (isLevel1_iff l1).mp (Bool.and_eq_true _ _ |>.mp h1').1
            simp [isSmallSort1, hl1]
        have hTySmall : isSmallTyIn (envNames env) ty = true := by
          rcases ht.1.1.1.1.1 with ⟨_, hA⟩ | h1'
          · exact isSmallTerm_to_ty hA
          · cases s with | sprop => cases h1' | type _ => exact isSmallDom_to_ty (isSortType0_to_dom (Bool.and_eq_true _ _ |>.mp h1').2)
        have hPTy : isSmallTyIn (envNames env) (.pi "_" s (.type .zero) ty (.sort .sprop)) = true := by
          simp only [isSmallTyIn, isSmallTermIn, isSmallSort1, level0, Level.eval, Bool.and_eq_true, Bool.or_eq_true]
          exact ⟨⟨ht.1.1.1.1.1, by decide⟩, trivial⟩
        have hETy : isSmallTyIn (envNames env) (.obsEq s ty a b) = true := by
          simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true, Bool.or_eq_true]
          exact ⟨⟨ht.1.1.1.1.1, ht.1.1.1.2⟩, ht.1.1.2⟩
        have hRes : isSmallTyIn (envNames env) (.app P b) = true := isSmallTerm_to_ty (by simp [isSmallTermIn, ht.1.1.1.1.2, ht.1.1.2])
        exp_norm henv; exact ⟨.substS ((isSmallSort1_iff s).mp hs1)
          (e! henv (ihChk Γ ty (.sort s) hΓ hTySmall (isSmallSort1_defEqTy_sort hs1) hty))
          (e! henv (ihChk Γ P _ hΓ (isSmallTerm_to_ty ht.1.1.1.1.2) (isSmallTy_to_defEqTy hPTy) hP))
          (e! henv (ihChk Γ a ty hΓ (isSmallTerm_to_ty ht.1.1.1.2) (isSmallTy_to_defEqTy hTySmall) ha))
          (e! henv (ihChk Γ b ty hΓ (isSmallTerm_to_ty ht.1.1.2) (isSmallTy_to_defEqTy hTySmall) hb))
          (e! henv (ihChk Γ e _ hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy hETy) he))
          (e! henv (ihChk Γ p _ hΓ (isSmallTerm_to_ty ht.2)
            (isSmallTy_to_defEqTy (isSmallTerm_to_ty (by simp [isSmallTermIn, ht.1.1.1.1.2, ht.1.1.1.2]))) hp)),
          isSmallTy_to_defEqTy hRes, fun _ => hRes⟩
      | cast u fTy tTy eq val =>
        simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hf, h1⟩
        rcases bind_ok h1 with ⟨_, ht', h2⟩
        rcases bind_ok h2 with ⟨_, he, h3⟩
        rcases bind_ok h3 with ⟨_, hv, hres⟩
        injection hres with hres; subst hres
        have hu0 : level0 u = 0 := (isLevel0_iff u).mp ht.1.1.1.1
        have hETy : isSmallTyIn (envNames env) (.obsEq (.type (.succ u)) (.sort (.type u)) fTy tTy) = true := by
          simp [isSmallTyIn, isSmallTermIn, isLevel1, isSortType0, level0_succ, hu0, ht.1.1.1.2, ht.1.1.2]
        exp_norm henv; exact ⟨.cast hu0
          (e! henv (ihChk Γ fTy (.sort (.type u)) hΓ (isSmallTerm_to_ty ht.1.1.1.2)
            (isSmallTy_to_defEqTy (by simp [isSmallTyIn, ht.1.1.1.1])) hf))
          (e! henv (ihChk Γ tTy (.sort (.type u)) hΓ (isSmallTerm_to_ty ht.1.1.2)
            (isSmallTy_to_defEqTy (by simp [isSmallTyIn, ht.1.1.1.1])) ht'))
          (e! henv (ihChk Γ eq _ hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy hETy) he))
          (e! henv (ihChk Γ val fTy hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty ht.1.1.1.2)) hv)),
          isSmallTy_to_defEqTy (isSmallTerm_to_ty ht.1.1.2), fun _ => isSmallTerm_to_ty ht.1.1.2⟩
      | castRefl u ty eq val =>
        simp only [isSmallTyIn, isSmallTermIn, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hty, h1⟩
        rcases bind_ok h1 with ⟨_, he, h2⟩
        rcases bind_ok h2 with ⟨_, hv, hres⟩
        injection hres with hres; subst hres
        have hu0 : level0 u = 0 := (isLevel0_iff u).mp ht.1.1.1
        have hETy : isSmallTyIn (envNames env) (.obsEq (.type (.succ u)) (.sort (.type u)) ty ty) = true := by
          simp [isSmallTyIn, isSmallTermIn, isLevel1, isSortType0, level0_succ, hu0, ht.1.1.2]
        have hRes : isSmallTyIn (envNames env) (.obsEq (.type u) ty (.cast u ty ty eq val) val) = true := by
          simp [isSmallTyIn, isSmallTermIn, isSmallSort0, isLevel0, hu0, ht.1.1.2, ht.1.2, ht.2]
        exp_norm henv; exact ⟨.castRefl hu0
          (e! henv (ihChk Γ ty (.sort (.type u)) hΓ (isSmallTerm_to_ty ht.1.1.2)
            (isSmallTy_to_defEqTy (by simp [isSmallTyIn, ht.1.1.1])) hty))
          (e! henv (ihChk Γ eq _ hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy hETy) he))
          (e! henv (ihChk Γ val ty hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty ht.1.1.2)) hv)),
          isSmallTy_to_defEqTy hRes, fun _ => hRes⟩

/-- Specialization of `check_env_to_hasTypeSmall_all` to the empty environment `Env.empty`. -/
theorem check_to_hasTypeSmall_all (fuel : Nat) :
    (∀ Γ t1 t2 A, isSmallCtx Γ = true → isSmallDefEqTy A = true →
      IsSmallFor Env.empty A t1 → IsSmallFor Env.empty A t2 →
      Check.isDefEq fuel Env.empty Γ t1 t2 A = .ok true → DefEqSmall Γ t1 t2 A) ∧
    (∀ Γ n1 n2 T, isSmallCtx Γ = true → isSmallTerm n1 = true → isSmallTerm n2 = true →
      Check.isDefEqNeu fuel Env.empty Γ n1 n2 = .ok T →
      DefEqNeuSmall Γ n1 n2 T ∧ isSmallTy T = true) ∧
    (∀ Γ A s, isSmallCtx Γ = true → isSmallTy A = true →
      Check.checkType fuel Env.empty Γ A = .ok s →
      HasTypeSmall Γ A (.sort s) ∧ SmallSort1 s ∧ (isSmallTerm A = true → SmallSort0 s)) ∧
    (∀ Γ t A, isSmallCtx Γ = true → isSmallTy t = true → isSmallDefEqTy A = true →
      Check.check fuel Env.empty Γ t A = .ok () → HasTypeSmall Γ t A) ∧
    (∀ Γ t A, isSmallCtx Γ = true → isSmallTy t = true →
      Check.infer fuel Env.empty Γ t = .ok A →
      HasTypeSmall Γ t A ∧ isSmallDefEqTy A = true ∧ (isSmallTerm t = true → isSmallTy A = true)) := by
  have h := check_env_to_hasTypeSmall_all Env.empty .empty fuel
  have hExp : ∀ t : Term, expandEnv Env.empty t = t := fun _ => rfl
  have hNames : envNames Env.empty = [] := rfl
  have hMap : ∀ Γ : Ctx, Γ.map (expandEnv Env.empty) = Γ := fun Γ => by
    induction Γ with | nil => rfl | cons _ _ ih => simp [hExp, ih]
  refine ⟨fun Γ t1 t2 A hΓ hA ht1 ht2 hEq => ?_,
    fun Γ n1 n2 T hΓ hn1 hn2 hNeu => ?_,
    fun Γ A s hΓ hA hTy => ?_,
    fun Γ t A hΓ ht hA hChk => ?_,
    fun Γ t A hΓ ht hInf => ?_⟩
  · simpa [hMap, hExp] using h.1 Γ t1 t2 A hΓ hA ht1 ht2 hEq
  · have hndAll : ∀ t : Term, noDefHead (envNames Env.empty) t = true := by
      intro t
      induction t with
      | const _ _ => simp [envNames, Env.empty, noDefHead]
      | app _ _ ihf _ => exact ihf
      | fst _ ihp => exact ihp
      | snd _ ihp => exact ihp
      | uliftDown _ _ _ _ _ ihx => exact ihx
      | _ => rfl
    simpa [hMap, hExp, hNames, isSmallTy] using h.2.1 Γ n1 n2 T hΓ hn1 hn2 (hndAll n1) hNeu
  · simpa [hMap, hExp, hNames, isSmallTerm] using h.2.2.1 Γ A s hΓ hA hTy
  · simpa [hMap, hExp] using h.2.2.2.1 Γ t A hΓ ht hA hChk
  · simpa [hMap, hExp, hNames, isSmallDefEqTy, isSmallTerm, isSmallTy] using h.2.2.2.2 Γ t A hΓ ht hInf

-- ==================== 7. Executable Consistency & Disjointness Corollaries ====================

/-- **Executable Small-Fragment Soundness**: any `Check.check` acceptance in the computable
    syntactic fragment `isSmallTerm` / `isSmallTy` directly yields a `HasTypeSmall` derivation. -/
theorem executable_check_small_sound {fuel : Nat} {t A : Term}
    (ht : isSmallTerm t = true) (hA : isSmallTy A = true)
    (h : Check.check fuel Env.empty [] t A = .ok ()) : HasTypeSmall [] t A :=
  (check_to_hasTypeSmall_all fuel).2.2.2.1 [] t A rfl (isSmallTerm_to_ty ht) (isSmallTy_to_defEqTy hA) h

/-- **Executable OTT Consistency (`EmptyS`)**: for every `fuel` and every closed term `t` in the
    computable syntactic fragment `isSmallTerm`, `Check.check fuel Env.empty [] t .emptyS` NEVER succeeds. -/
theorem executable_ott_consistency (fuel : Nat) (t : Term) (ht : isSmallTerm t = true) :
    Check.check fuel Env.empty [] t .emptyS ≠ .ok () := fun h =>
  ott_real_term_consistency t (executable_check_small_sound ht rfl h)

/-- **Executable Uninhabitation of `Empty` (`Type 0`)**. -/
theorem executable_ott_empty_uninhabited (fuel : Nat) (t : Term) (ht : isSmallTerm t = true) :
    Check.check fuel Env.empty [] t .empty ≠ .ok () := fun h =>
  ott_real_term_empty_uninhabited t (executable_check_small_sound ht rfl h)

/-- **Executable Boolean Disjointness (`true ≠ false`)**. -/
theorem executable_ott_bool_disj (fuel : Nat) (t : Term) (ht : isSmallTerm t = true) :
    Check.check fuel Env.empty [] t (.obsEq .type0 .bool .btrue .bfalse) ≠ .ok () := fun h =>
  ott_real_term_bool_disj t (executable_check_small_sound ht rfl h)

/-- **Executable Type-Level OTT Disjointness (`Bool ≠ Unit` in `Type 0`)**. -/
theorem executable_ott_ty_disj (fuel : Nat) (t : Term) (ht : isSmallTerm t = true) :
    Check.check fuel Env.empty [] t (.obsEq (.type (.succ .zero)) (.sort .type0) .bool .unit) ≠ .ok () := fun h =>
  ott_real_term_ty_disj t (executable_check_small_sound ht rfl h)

/-- **Executable Universe/Type Disjointness (`SProp ≠ Bool` in `Type 0`)**. -/
theorem executable_ott_sprop_bool_disj (fuel : Nat) (t : Term) (ht : isSmallTerm t = true) :
    Check.check fuel Env.empty [] t (.obsEq (.type (.succ .zero)) (.sort .type0) (.sort .sprop) .bool) ≠ .ok () := fun h =>
  ott_real_term_sprop_bool_disj t (executable_check_small_sound ht rfl h)

/-- **Executable Type-Former Disjointness (`(Bool → Bool) ≠ (Bool × Bool)` in `Type 0`)**. -/
theorem executable_ott_pi_sigma_disj (fuel : Nat) (t : Term) (ht : isSmallTerm t = true) :
    Check.check fuel Env.empty [] t
      (.obsEq (.type (.succ .zero)) (.sort .type0)
        (.pi "_" .type0 .type0 .bool .bool) (.sigma "_" .type0 .type0 .bool .bool)) ≠ .ok () := fun h =>
  ott_real_term_pi_sigma_disj t (executable_check_small_sound ht rfl h)

-- ==================== 8. Non-Vacuousness Witnesses (Positive & Candidate `.emptyS` Inputs) ====================

/-- Positive witness 1: polymorphic identity on `Type 0` is inside `isSmallTerm` and accepted by `Check.check`. -/
def exPolyId : Term :=
  .lam "A" (.sort .type0) (.lam "x" (.var 0) (.var 0))

def exPolyIdTy : Term :=
  .pi "A" (.type (.succ .zero)) .type0 (.sort .type0) (.pi "x" .type0 .type0 (.var 0) (.var 1))

theorem exPolyId_in_fragment : isSmallTerm exPolyId = true ∧ isSmallTy exPolyIdTy = true := ⟨rfl, rfl⟩

theorem exPolyId_check_ok : Check.check 64 Env.empty [] exPolyId exPolyIdTy = .ok () := rfl

/-- Positive witness 2: OTT proof of `¬ (Bool ~ Unit)` in `Type 0` is inside `isSmallTerm` and accepted. -/
def exBoolNeqUnitTy : Term :=
  .pi "e" .sprop .sprop (.obsEq (.type (.succ .zero)) (.sort .type0) .bool .unit) .emptyS

def exBoolNeqUnitProof : Term :=
  .lam "e" .emptyS (.var 0)

theorem exBoolNeqUnit_in_fragment :
    isSmallTerm exBoolNeqUnitProof = true ∧ isSmallTy exBoolNeqUnitTy = true := ⟨rfl, rfl⟩

theorem exBoolNeqUnit_check_ok :
    Check.check 64 Env.empty [] exBoolNeqUnitProof exBoolNeqUnitTy = .ok () := rfl

/-- Positive witness 3: structural `cast` + `castRefl` on `Bool` is inside `isSmallTerm` and accepted. -/
def exCastReflTerm : Term :=
  .castRefl .zero .bool (.refl (.type (.succ .zero)) (.sort .type0) .bool) .btrue

def exCastReflTy : Term :=
  .obsEq .type0 .bool (.cast .zero .bool .bool (.refl (.type (.succ .zero)) (.sort .type0) .bool) .btrue) .btrue

theorem exCastRefl_in_fragment :
    isSmallTerm exCastReflTerm = true ∧ isSmallTy exCastReflTy = true := ⟨rfl, rfl⟩

theorem exCastRefl_check_ok :
    Check.check 64 Env.empty [] exCastReflTerm exCastReflTy = .ok () := rfl

/-- Candidate `.emptyS` attack inputs ARE inside `isSmallTerm` (proving consistency is NOT vacuous). -/
theorem exEmptyS_candidates_in_fragment :
    isSmallTerm .ttS = true ∧
    isSmallTerm (.exfalso .emptyS .ttS) = true ∧
    isSmallTerm (.app (.lam "x" .unitS .emptyS) .ttS) = true := ⟨rfl, rfl, rfl⟩

-- ==================== 9. Multi-Declaration `Check.checkDecls` Consistency Bridge & `valid_08` ====================

/-- Checking a single admissible small definition preserves `WfSmallEnv` and extends the
    environment with a closed, type-preserving delta-expansion in `HasTypeSmall []`. -/
theorem checkDecl_wfSmallEnv {fuel : Nat} {env env' : Env} {d : RawDecl}
    (henv : WfSmallEnv env) (hd : isSmallDecl (envNames env) d = true)
    (h : Check.checkDecl fuel env d = .ok env') :
    WfSmallEnv env' ∧
    (∃ name ty body isThm isNc,
      d = .defDecl name [] ty body isThm isNc ∧
      env' = (name, .defDecl [] ty body isThm isNc) :: env) := by
  cases d with
  | axiomDecl _ _ _ _ => simp [isSmallDecl] at hd
  | defDecl name ups ty body isThm isNc =>
    simp only [isSmallDecl, Bool.and_eq_true] at hd
    cases ups with
    | cons _ _ => simp at hd
    | nil =>
      have hnone : env.lookup name = none := env_lookup_none_of_not_contains hd.1.1.1
      unfold Check.checkDecl at h
      simp only [hnone] at h
      rcases bind_ok h with ⟨_, _, h1⟩
      rcases bind_ok h1 with ⟨_, _, h2⟩
      rcases bind_ok h2 with ⟨_, _, h3⟩
      rcases bind_ok h3 with ⟨s, hs, h4⟩
      split at h4
      · cases h4
      · have hChkOk : Check.check fuel env [] body ty = .ok () ∧
            env' = (name, .defDecl [] ty body isThm isNc) :: env := by
          split at h4
          · rcases bind_ok h4 with ⟨_, _, h5⟩
            rcases bind_ok h5 with ⟨_, hchk, h6⟩
            injection h6 with h6
            exact ⟨hchk, h6.symm⟩
          · rcases bind_ok h4 with ⟨_, hchk, h6⟩
            injection h6 with h6
            exact ⟨hchk, h6.symm⟩
        rcases hChkOk with ⟨hchk, rfl⟩
        have hAll := check_env_to_hasTypeSmall_all env henv fuel
        have hTySmall : HasTypeSmall [] (expandEnv env ty) (.sort s) :=
          (hAll.2.2.1 [] ty s rfl hd.1.2 hs).1
        have hBodySmall : HasTypeSmall [] (expandEnv env body) (expandEnv env ty) :=
          hAll.2.2.2.1 [] body ty rfl (isSmallTerm_to_ty hd.2) (isSmallTy_to_defEqTy hd.1.2) hchk
        have hclTy : closedAt 0 (expandEnv env ty) = true :=
          hasType_closed (hasTypeSmall_to_hasType hTySmall)
        have hclBody : closedAt 0 (expandEnv env body) = true :=
          hasType_closed (hasTypeSmall_to_hasType hBodySmall)
        exact ⟨.cons henv hnone hd.1.2 hd.2 hclTy hclBody hBodySmall,
          ⟨name, ty, body, isThm, isNc, rfl, rfl⟩⟩

private theorem checkDeclsAux_wfSmallEnv {fuel : Nat} {ds : List RawDecl} :
    ∀ {env env' : Env}, WfSmallEnv env →
    isSmallDeclsAux (envNames env) ds = true →
    Check.checkDeclsAux fuel env ds = .ok env' →
    WfSmallEnv env' := by
  induction ds with
  | nil =>
    intro env env' henv _ h
    unfold Check.checkDeclsAux at h
    injection h with h; subst h
    exact henv
  | cons d rest ih =>
    intro env env' henv hds h
    unfold Check.checkDeclsAux at h
    rcases bind_ok h with ⟨env1, hdOk, hrestOk⟩
    cases d with
    | axiomDecl _ _ _ _ => simp [isSmallDeclsAux] at hds
    | defDecl name ups ty body isThm isNc =>
      simp only [isSmallDeclsAux, Bool.and_eq_true] at hds
      have hdSmall : isSmallDecl (envNames env) (.defDecl name ups ty body isThm isNc) = true := by
        simp only [isSmallDecl, Bool.and_eq_true]
        exact hds.1
      obtain ⟨henv1, ⟨_, _, _, _, _, hEqD, hEqEnv1⟩⟩ := checkDecl_wfSmallEnv henv hdSmall hdOk
      injection hEqD with hnm hups hty hbody hthm hnc
      subst hnm; subst hups; subst hty; subst hbody; subst hthm; subst hnc
      subst hEqEnv1
      exact ih henv1 (by simpa [envNames] using hds.2) hrestOk

/-- **Executable `Check.checkDecls` Well-Formedness Bridge**:
    For every `fuel` and every declaration sequence `ds` in the computable, axiom-free,
    monomorphic, forward-scoped syntactic fragment `isSmallDecls`, accepting `Check.checkDecls fuel ds`
    yields a validated `WfSmallEnv env`. -/
theorem checkDecls_wfSmallEnv {fuel : Nat} {ds : List RawDecl} {env : Env}
    (hds : isSmallDecls ds = true) (h : Check.checkDecls fuel ds = .ok env) :
    WfSmallEnv env :=
  checkDeclsAux_wfSmallEnv .empty hds h

/-- **Per-Declaration Type-Preserving Expansion & Semantic Interpretation**:
    Whenever `Check.checkDecls fuel ds = .ok env` succeeds on `isSmallDecls ds = true`,
    every declared definition `(name, d)` in `env` expands via `expandEnv env` into the
    verified empty-environment fragment `HasTypeSmall []` AND admits a direct semantic
    interpretation `SemHasType` in the Tarski-OTT model. -/
theorem executable_checkDecls_sound {fuel : Nat} {ds : List RawDecl} {env : Env}
    (hds : isSmallDecls ds = true) (hok : Check.checkDecls fuel ds = .ok env)
    {name : String} {d : Decl} (hlk : env.lookup name = some d) :
    ∃ ty body isThm isNc,
      d = .defDecl [] ty body isThm isNc ∧
      isSmallTy (expandEnv env ty) = true ∧
      isSmallTerm (expandEnv env body) = true ∧
      HasTypeSmall [] (expandEnv env body) (expandEnv env ty) ∧
      (∀ ρ, SemHasType ρ (expandEnv env body) (expandEnv env ty)) := by
  have henv := checkDecls_wfSmallEnv hds hok
  obtain ⟨ty, body, isThm, isNc, rfl, hty, hbody, _, _, _, hHas⟩ := wfSmallEnv_lookup henv hlk
  exact ⟨ty, body, isThm, isNc, rfl,
    expandEnv_isSmallTy henv hty, expandEnv_isSmallTerm henv hbody,
    hHas, fun ρ => hasTypeSmall_sound hHas ρ (fun _ _ h => by cases h)⟩

/-- **General Multi-Declaration Consistency**:
    No declaration accepted by `Check.checkDecls` inside `isSmallDecls` can have a type
    that reduces (including via δ-unfolding of earlier definitions!) to `EmptyS`. -/
theorem executable_checkDecls_no_false_decl (fuel : Nat) (ds : List RawDecl) (env : Env)
    (hds : isSmallDecls ds = true) (hok : Check.checkDecls fuel ds = .ok env)
    (name : String) (d : Decl) (hlk : env.lookup name = some d) :
    ¬ ParRedStar env (Env.declType d) .emptyS := by
  intro hr
  have henv := checkDecls_wfSmallEnv hds hok
  obtain ⟨ty, body, _, _, rfl, _, _, _, _, _, hHas⟩ := wfSmallEnv_lookup henv hlk
  have hrE : ParRedStar Env.empty (expandEnv env ty) .emptyS := by
    simpa [Env.declType, expandEnv_emptyS] using expandEnv_parRedStar henv hr
  exact ott_real_term_consistency (expandEnv env body) (.convRed hHas hrE)

private theorem checkDeclsAux_mem_lookup {fuel : Nat} {ds : List RawDecl} :
    ∀ {env env' : Env} {name : String} {ups : List String} {ty body : Term} {isThm isNc : Bool},
    Check.checkDeclsAux fuel env ds = .ok env' →
    RawDecl.defDecl name ups ty body isThm isNc ∈ ds →
    env'.lookup name = some (.defDecl ups ty body isThm isNc) := by
  have hExt : ∀ {ds' : List RawDecl} {e0 e1 : Env} {nm : String} {d0 : Decl},
      Check.checkDeclsAux fuel e0 ds' = .ok e1 →
      e0.lookup nm = some d0 →
      e1.lookup nm = some d0 := by
    intro ds'
    induction ds' with
    | nil =>
      intro e0 e1 nm d0 h hlk
      unfold Check.checkDeclsAux at h; injection h with h; subst h; exact hlk
    | cons d' rest ih =>
      intro e0 e1 nm d0 h hlk
      unfold Check.checkDeclsAux at h
      rcases bind_ok h with ⟨eMid, hdOk, hrestOk⟩
      have hMid : eMid.lookup nm = some d0 := by
        cases d' with
        | axiomDecl k _ _ _ =>
          unfold Check.checkDecl at hdOk
          dsimp only at hdOk
          split at hdOk
          · cases hdOk
          · rename_i hnone
            rcases bind_ok hdOk with ⟨_, _, h1⟩
            rcases bind_ok h1 with ⟨_, _, h2⟩
            rcases bind_ok h2 with ⟨_, _, h3⟩
            injection h3 with h3; subst h3
            have hne : (k == nm) = false := by
              cases hk : (k == nm)
              · rfl
              · have heq := beq_iff_eq.mp hk; subst heq; rw [hnone] at hlk; cases hlk
            simpa [Env.lookup, List.find?, hne] using hlk
        | defDecl k ups' ty' body' isThm' isNc' =>
          unfold Check.checkDecl at hdOk
          dsimp only at hdOk
          split at hdOk
          · cases hdOk
          · rename_i hnone
            rcases bind_ok hdOk with ⟨_, _, h1⟩
            rcases bind_ok h1 with ⟨_, _, h2⟩
            rcases bind_ok h2 with ⟨_, _, h3⟩
            rcases bind_ok h3 with ⟨_, _, h4⟩
            split at h4
            · cases h4
            · have hEqMid : eMid = (k, Decl.defDecl ups' ty' body' isThm' isNc') :: e0 := by
                split at h4
                · rcases bind_ok h4 with ⟨_, _, h5⟩
                  rcases bind_ok h5 with ⟨_, _, h6⟩
                  injection h6 with h6; exact h6.symm
                · rcases bind_ok h4 with ⟨_, _, h6⟩
                  injection h6 with h6; exact h6.symm
              subst hEqMid
              have hne : (k == nm) = false := by
                cases hk : (k == nm)
                · rfl
                · have heq := beq_iff_eq.mp hk; subst heq; rw [hnone] at hlk; cases hlk
              simpa [Env.lookup, List.find?, hne] using hlk
      exact ih hrestOk hMid
  induction ds with
  | nil => intro _ _ _ _ _ _ _ _ _ hmem; cases hmem
  | cons d rest ih =>
    intro env env' name ups ty body isThm isNc h hmem
    unfold Check.checkDeclsAux at h
    rcases bind_ok h with ⟨env1, hdOk, hrestOk⟩
    cases hmem with
    | head _ =>
      unfold Check.checkDecl at hdOk
      dsimp only at hdOk
      split at hdOk
      · cases hdOk
      · rcases bind_ok hdOk with ⟨_, _, h1⟩
        rcases bind_ok h1 with ⟨_, _, h2⟩
        rcases bind_ok h2 with ⟨_, _, h3⟩
        rcases bind_ok h3 with ⟨_, _, h4⟩
        split at h4
        · cases h4
        · have hEq1 : env1 = (name, Decl.defDecl ups ty body isThm isNc) :: env := by
            split at h4
            · rcases bind_ok h4 with ⟨_, _, h5⟩
              rcases bind_ok h5 with ⟨_, _, h6⟩
              injection h6 with h6; exact h6.symm
            · rcases bind_ok h4 with ⟨_, _, h6⟩
              injection h6 with h6; exact h6.symm
          subst hEq1
          have hlk1 : Env.lookup ((name, Decl.defDecl ups ty body isThm isNc) :: env) name =
              some (.defDecl ups ty body isThm isNc) := by
            simp [Env.lookup, List.find?]
          exact hExt hrestOk hlk1
    | tail _ hmem' => exact ih hrestOk hmem'

/-- **Multi-Declaration `EmptyS` Consistency**:
    No declaration list `ds` in `isSmallDecls` containing a definition/theorem of type `.emptyS`
    can EVER be accepted by `Check.checkDecls fuel ds`. -/
theorem executable_checkDecls_no_emptyS_decl (fuel : Nat) (ds : List RawDecl)
    (hds : isSmallDecls ds = true)
    (hHas : ds.any (fun d => match d with
      | .defDecl _ _ .emptyS _ _ _ => true
      | _ => false) = true) :
    ∀ env, Check.checkDecls fuel ds ≠ .ok env := by
  intro env hok
  obtain ⟨d, hmem, hpred⟩ := List.any_eq_true.mp hHas
  cases d with
  | axiomDecl _ _ _ _ => cases hpred
  | defDecl name ups ty body isThm isNc =>
    cases ty with
    | emptyS =>
      have hlk := checkDeclsAux_mem_lookup hok hmem
      exact executable_checkDecls_no_false_decl fuel ds env hds hok name _ hlk (.refl _)
    | _ => cases hpred

/-- **Multi-Declaration `Empty` Uninhabitation**:
    No declaration list `ds` in `isSmallDecls` containing a definition of type `.empty` can succeed. -/
theorem executable_checkDecls_no_empty_decl (fuel : Nat) (ds : List RawDecl)
    (hds : isSmallDecls ds = true)
    (hHas : ds.any (fun d => match d with
      | .defDecl _ _ .empty _ _ _ => true
      | _ => false) = true) :
    ∀ env, Check.checkDecls fuel ds ≠ .ok env := by
  intro env hok
  obtain ⟨d, hmem, hpred⟩ := List.any_eq_true.mp hHas
  cases d with
  | axiomDecl _ _ _ _ => cases hpred
  | defDecl name ups ty body isThm isNc =>
    cases ty with
    | empty =>
      have hlk := checkDeclsAux_mem_lookup hok hmem
      obtain ⟨ty', body', _, _, hEq, _, _, hHasSmall, _⟩ := executable_checkDecls_sound hds hok hlk
      injection hEq with _ hty' _ _ _
      subst hty'
      rw [expandEnv_empty] at hHasSmall
      exact ott_real_term_empty_uninhabited (expandEnv env body') hHasSmall
    | _ => cases hpred

/-- **Multi-Declaration Boolean Disjointness**:
    No declaration accepted by `Check.checkDecls` inside `isSmallDecls` can have a type
    reducing (even via earlier definitions!) to `ObsEq (Type 0) Bool btrue bfalse`. -/
theorem executable_checkDecls_no_bool_disj_decl (fuel : Nat) (ds : List RawDecl) (env : Env)
    (hds : isSmallDecls ds = true) (hok : Check.checkDecls fuel ds = .ok env)
    (name : String) (d : Decl) (hlk : env.lookup name = some d) :
    ¬ ParRedStar env (Env.declType d) (.obsEq .type0 .bool .btrue .bfalse) := by
  intro hr
  exact executable_checkDecls_no_false_decl fuel ds env hds hok name d hlk
    (parRedStar_trans hr (.step .obsEqBoolTF (.refl _)))

-- ==================== 10. Concrete `valid_08` (`id_bool → id_true`) Machine-Checked Witnesses ====================

/-- Exact declaration 1 from `tests/differential.rs` (`diff_valid_08_cli_binary_parity`):
    `def id_bool : Bool → Bool := λ x : Bool. x`. -/
def valid08IdBool : RawDecl :=
  .defDecl "id_bool" []
    (.pi "x" .type0 .type0 .bool .bool)
    (.lam "x" .bool (.var 0))
    false false

/-- Exact declaration 2 from `tests/differential.rs` (`diff_valid_08_cli_binary_parity`):
    `theorem id_true : ObsEq (Type 0) Bool (id_bool true) true := ttS`
    (preserving the real `.const "id_bool" []` reference!). -/
def valid08IdTrueTy : Term :=
  .obsEq .type0 .bool (.app (.const "id_bool" []) .btrue) .btrue

def valid08IdTrue : RawDecl :=
  .defDecl "id_true" [] valid08IdTrueTy .ttS true false

def valid08Decls : List RawDecl :=
  [valid08IdBool, valid08IdTrue]

/-- The exact environment produced by `Check.checkDecls 64 valid08Decls`. -/
def valid08Env : Env :=
  [ ("id_true", .defDecl [] valid08IdTrueTy .ttS true false)
  , ("id_bool", .defDecl [] (.pi "x" .type0 .type0 .bool .bool) (.lam "x" .bool (.var 0)) false false) ]

/-- `valid08IdTrueTy` genuinely lies outside the empty-env fragment `isSmallTy` because of `.const "id_bool" []`. -/
theorem valid08_idTrue_outside_empty_fragment : isSmallTy valid08IdTrueTy = false := rfl

/-- Both `valid_08` declarations together are admitted by the purely syntactic predicate `isSmallDecls`. -/
theorem valid08_in_fragment : isSmallDecls valid08Decls = true := rfl

/-- Real `Check.checkDecls` succeeds on `valid08Decls` from `Env.empty` with concrete fuel 64 (by `rfl`, zero `native_decide`). -/
theorem valid08_checkDecls_ok : Check.checkDecls 64 valid08Decls = .ok valid08Env := rfl

/-- Applying the general theorem to `valid08Decls` gives `WfSmallEnv valid08Env` and a verified
    type-preserving delta-expansion for `id_true`. -/
theorem valid08_wfSmallEnv : WfSmallEnv valid08Env :=
  checkDecls_wfSmallEnv valid08_in_fragment valid08_checkDecls_ok

/-- Non-vacuousness: candidate false multi-declaration programs referencing `id_bool` ARE admitted
    by `isSmallDecls` (and therefore proved uncheckable by `executable_checkDecls_no_emptyS_decl` /
    `executable_checkDecls_no_false_decl`). -/
def valid08FalseCandidateEmptyS : List RawDecl :=
  [valid08IdBool, .defDecl "boom" [] .emptyS .ttS true false]

def valid08FalseCandidateIdBool : List RawDecl :=
  [ valid08IdBool
  , .defDecl "boom_eq" [] (.obsEq .type0 .bool (.app (.const "id_bool" []) .btrue) .bfalse) .ttS true false ]

theorem valid08_false_candidates_in_fragment :
    isSmallDecls valid08FalseCandidateEmptyS = true ∧
    isSmallDecls valid08FalseCandidateIdBool = true := ⟨rfl, rfl⟩

/-- Concrete corollary: `valid08FalseCandidateIdBool` can NEVER be accepted by `Check.checkDecls` for any `fuel`. -/
theorem valid08_false_candidate_id_bool_rejected (fuel : Nat) (env : Env) :
    Check.checkDecls fuel valid08FalseCandidateIdBool ≠ .ok env := by
  intro hok
  have hmem : RawDecl.defDecl "boom_eq" []
      (.obsEq .type0 .bool (.app (.const "id_bool" []) .btrue) .bfalse) .ttS true false ∈
      valid08FalseCandidateIdBool := by simp [valid08FalseCandidateIdBool]
  have hlk := checkDeclsAux_mem_lookup hok hmem
  have hmem1 : RawDecl.defDecl "id_bool" []
      (.pi "x" .type0 .type0 .bool .bool) (.lam "x" .bool (.var 0)) false false ∈
      valid08FalseCandidateIdBool := by simp [valid08FalseCandidateIdBool, valid08IdBool]
  have hIdLk := checkDeclsAux_mem_lookup hok hmem1
  have hr : ParRedStar env
      (Env.declType (.defDecl [] (.obsEq .type0 .bool (.app (.const "id_bool" []) .btrue) .bfalse) .ttS true false))
      (.obsEq .type0 .bool .btrue .bfalse) := by
    dsimp only [Env.declType]
    refine .step (.obsEq .bool (.app (.delta hIdLk rfl) .btrue) .bfalse) ?_
    exact .step (.obsEq .bool (.betaPi (.var 0) .btrue) .bfalse) (.refl _)
  exact executable_checkDecls_no_bool_disj_decl fuel valid08FalseCandidateIdBool env
    valid08_false_candidates_in_fragment.2 hok "boom_eq" _ hlk hr

end Aletheia.Proofs.ExecutableConsistency
