import Aletheia.Proofs.OTTConsistency

namespace Aletheia.Proofs.ExecutableConsistency

open Aletheia
open Aletheia.Proofs
open Aletheia.Proofs.OTTModel

/-!
# Executable Consistency Bridge (`ExecutableConsistency.lean`)

Directly bridges the **executable** type checker (`Check.check`, `Check.infer`, `Check.checkType`,
`Check.isDefEq`, `Check.isDefEqNeu`) on `Env.empty` into `HasTypeSmall` and therefore into the
real-term Tarski-OTT consistency and disjointness theorems of `OTTConsistency.lean`.

## Independent Computable Fragment Predicate (`isSmallTerm : Term → Bool`)
The fragment predicate `isSmallTerm : Term → Bool` is purely syntactic, total, and computable —
it never references `HasTypeSmall`, `Check`, or consistency. It covers all closed terms in the
`{SProp, Type 0}` + `Type 0 : Type 1` core calculus:
- `var`, `SProp`, `ULift 0 0` (`ulift`/`uliftMk`/`uliftDown`)
- `Π` (`ds, cs ∈ {SProp, Type 0}`), `λ` (including polymorphic `λ (A : Type 0), ...`), `app`
- `Σ` (`fs, ss ∈ {SProp, Type 0}`), `pair`, `fst`, `snd`
- `UnitS`/`ttS`/`EmptyS`/`exfalso`, `Unit`/`tt`/`unitRec`, `Empty`/`emptyRec`, `Bool`/`btrue`/`bfalse`/`boolRec` (`ms ∈ {SProp, Type 0}`)
- `W`-types (`u = 0`, `ms ∈ {SProp, Type 0}`), effective `Quot` (`u = 0`, `ms ∈ {SProp, Type 0}`)
- Full OTT: `ObsEq`, `Refl`, `SubstS` (both value-level in `{SProp, Type 0}` and type-level at `Type 0 : Type 1`),
  plus `Cast` and `CastRefl` at `u = 0`.

Currently excluded from `isSmallTerm` (tracked separately):
- global constants (`.const`, empty environment `Env.empty`),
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

/-- Purely syntactic, computable fragment predicate on `Aletheia.Term`. -/
def isSmallTerm : Term → Bool
  | .var _ => true
  | .const _ _ => false
  | .sort .sprop => true
  | .sort (.type _) => false
  | .ulift u v A => isLevel0 u && isLevel0 v && isSmallTerm A
  | .uliftMk u v A x => isLevel0 u && isLevel0 v && isSmallTerm A && isSmallTerm x
  | .uliftDown u v A x => isLevel0 u && isLevel0 v && isSmallTerm A && isSmallTerm x
  | .pi _ ds cs A B => isSmallSort0 ds && isSmallSort0 cs && isSmallTerm A && isSmallTerm B
  | .lam _ A body => (isSmallTerm A || isSortType0 A) && isSmallTerm body
  | .app f a => isSmallTerm f && isSmallTerm a
  | .sigma _ fs ss A B => isSmallSort0 fs && isSmallSort0 ss && isSmallTerm A && isSmallTerm B
  | .pair a b s => isSmallTerm a && isSmallTerm b && isSmallTerm s
  | .fst p => isSmallTerm p
  | .snd p => isSmallTerm p
  | .unitS | .ttS | .emptyS | .unit | .tt | .empty | .bool | .btrue | .bfalse => true
  | .exfalso A p => isSmallTerm A && isSmallTerm p
  | .unitRec ms m o sc => isSmallSort0 ms && isSmallTerm m && isSmallTerm o && isSmallTerm sc
  | .emptyRec ms m sc => isSmallSort0 ms && isSmallTerm m && isSmallTerm sc
  | .boolRec ms m onT onF sc =>
    isSmallSort0 ms && isSmallTerm m && isSmallTerm onT && isSmallTerm onF && isSmallTerm sc
  | .wType u A B => isLevel0 u && isSmallTerm A && isSmallTerm B
  | .sup u A B a f => isLevel0 u && isSmallTerm A && isSmallTerm B && isSmallTerm a && isSmallTerm f
  | .wRec u A B ms m st sc =>
    isLevel0 u && isSmallSort0 ms && isSmallTerm A && isSmallTerm B &&
    isSmallTerm m && isSmallTerm st && isSmallTerm sc
  | .quot u A R E => isLevel0 u && isSmallTerm A && isSmallTerm R && isSmallTerm E
  | .quotMk u A R E a =>
    isLevel0 u && isSmallTerm A && isSmallTerm R && isSmallTerm E && isSmallTerm a
  | .quotRec u A R E ms m o rp sc =>
    isLevel0 u && isSmallSort0 ms && isSmallTerm A && isSmallTerm R && isSmallTerm E &&
    isSmallTerm m && isSmallTerm o && isSmallTerm rp && isSmallTerm sc
  | .obsEq s A l r =>
    ((isSmallSort0 s && isSmallTerm A) ||
     (match s with | .type l1 => isLevel1 l1 && isSortType0 A | .sprop => false)) &&
    isSmallTerm l && isSmallTerm r
  | .refl s A a =>
    ((isSmallSort0 s && isSmallTerm A) ||
     (match s with | .type l1 => isLevel1 l1 && isSortType0 A | .sprop => false)) &&
    isSmallTerm a
  | .substS s A P a b e p =>
    ((isSmallSort0 s && isSmallTerm A) ||
     (match s with | .type l1 => isLevel1 l1 && isSortType0 A | .sprop => false)) &&
    isSmallTerm P && isSmallTerm a && isSmallTerm b && isSmallTerm e && isSmallTerm p
  | .cast u A B e v => isLevel0 u && isSmallTerm A && isSmallTerm B && isSmallTerm e && isSmallTerm v
  | .castRefl u A e v => isLevel0 u && isSmallTerm A && isSmallTerm e && isSmallTerm v

/-- Valid binder domain in the small fragment: either a small term or `Type 0`. -/
def isSmallDom (A : Term) : Bool :=
  isSmallTerm A || isSortType0 A

/-- Types synthesizable from `isSmallTerm` (including `Type 0` and type families `A → Type 0`). -/
def isSmallTy : Term → Bool
  | .sort (.type l) => isLevel0 l
  | .pi _ ds cs A B =>
    ((isSmallSort0 ds && isSmallTerm A) ||
     (match ds with | .type l => isLevel1 l && isSortType0 A | .sprop => false)) &&
    isSmallSort1 cs && isSmallTy B
  | t => isSmallTerm t

/-- Types allowed as the `A` argument to `Check.isDefEq` / `Check.check` (includes `Type 1`). -/
def isSmallDefEqTy (A : Term) : Bool :=
  isSmallTy A || isSortType1 A

/-- Context well-formedness in the syntactic fragment. -/
def isSmallCtx (Γ : Ctx) : Bool :=
  Γ.all isSmallDom

-- ==================== 2. Basic Bridges Between Bool & Prop Predicates ====================

private theorem level0_succ (l : Level) : level0 (.succ l) = level0 l + 1 := rfl

private theorem isSmallSort0_sprop : isSmallSort0 .sprop = true := rfl

private theorem isSmallSort0_type0 : isSmallSort0 .type0 = true := rfl

private theorem isSmallSort1_type0 : isSmallSort1 (.type .zero) = true := rfl

private theorem isSmallSort0_of_isLevel0 {u : Level} (h : isLevel0 u = true) :
    isSmallSort0 (.type u) = true := by
  simpa [isSmallSort0, isLevel0] using h

private theorem isSmallCtx_cons {D : Term} {Γ : Ctx}
    (hD : isSmallDom D = true) (hΓ : isSmallCtx Γ = true) : isSmallCtx (D :: Γ) = true := by
  simp only [isSmallCtx, List.all_cons, Bool.and_eq_true]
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

private theorem isSmallTerm_to_dom {t : Term} (h : isSmallTerm t = true) : isSmallDom t = true := by
  simp [isSmallDom, h]

private theorem isSortType0_to_dom {t : Term} (h : isSortType0 t = true) : isSmallDom t = true := by
  simp [isSmallDom, h]

private theorem isSmallTerm_to_ty {t : Term} (h : isSmallTerm t = true) : isSmallTy t = true := by
  cases t with
  | sort s =>
    cases s with
    | sprop => exact h
    | type _ => simp [isSmallTerm] at h
  | pi nm ds cs A B =>
    simp only [isSmallTerm, Bool.and_eq_true] at h
    simp only [isSmallTy, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨⟨Or.inl ⟨h.1.1.1, h.1.2⟩, isSmallSort0_to_1 h.1.1.2⟩, isSmallTerm_to_ty h.2⟩
  | _ => exact h

private theorem isSmallDom_to_ty {t : Term} (h : isSmallDom t = true) : isSmallTy t = true := by
  simp only [isSmallDom, Bool.or_eq_true] at h
  rcases h with h | h
  · exact isSmallTerm_to_ty h
  · cases t with
    | sort s =>
      cases s with
      | sprop => simp [isSortType0] at h
      | type l => simpa [isSortType0, isSmallTy, isLevel0] using h
    | _ => simp [isSortType0] at h

private theorem isSmallTy_to_defEqTy {t : Term} (h : isSmallTy t = true) : isSmallDefEqTy t = true := by
  simp [isSmallDefEqTy, h]

private theorem isSmallSort1_defEqTy_sort {s : USort} (h : isSmallSort1 s = true) :
    isSmallDefEqTy (.sort s) = true := by
  cases s with
  | sprop => rfl
  | type l =>
    simp only [isSmallSort1, decide_eq_true_eq] at h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
    · simp [isSmallDefEqTy, isSmallTy, isLevel0, h0]
    · simp [isSmallDefEqTy, isSortType1, h1]

private theorem isSmallSort0_ty_sort {s : USort} (h : isSmallSort0 s = true) :
    isSmallTy (.sort s) = true := by
  cases s with
  | sprop => rfl
  | type l => simpa [isSmallSort0, isSmallTy, isLevel0] using h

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
    (hΓ : isSmallCtx Γ = true) (hlk : Γ[ix]? = some A) : isSmallDom A = true := by
  induction Γ generalizing ix with
  | nil => simp at hlk
  | cons B rest ih =>
    simp only [isSmallCtx, List.all_cons, Bool.and_eq_true] at hΓ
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
    (hVar : ∀ i d, isSmallTerm (onVar i d) = true) :
    ∀ {d : Nat} {t : Term}, isSmallTerm t = true → isSmallTerm (Term.mapTerm onVar id d t) = true := by
  intro d t
  induction t generalizing d with
  | var i => intro _; exact hVar i d
  | const _ _ => intro h; cases h
  | sort s =>
    cases s with
    | sprop => intro _; rfl
    | type _ => intro h; cases h
  | ulift u v A ih =>
    intro h; simp only [isSmallTerm, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩
  | uliftMk u v A x ihA ihx =>
    intro h; simp only [isSmallTerm, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, ihA h.1.2⟩, ihx h.2⟩
  | uliftDown u v A x ihA ihx =>
    intro h; simp only [isSmallTerm, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, ihA h.1.2⟩, ihx h.2⟩
  | pi nm ds cs A B ihA ihB =>
    intro h; simp only [isSmallTerm, Term.mapTerm, Bool.and_eq_true] at h ⊢
    have hds : Term.mapSort id ds = ds := by cases ds <;> rfl
    have hcs : Term.mapSort id cs = cs := by cases cs <;> rfl
    rw [hds, hcs]; exact ⟨⟨h.1.1, ihA h.1.2⟩, ihB h.2⟩
  | lam nm A body ihA ihB =>
    intro h; simp only [isSmallTerm, Term.mapTerm, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨?_, ihB h.2⟩
    rcases h.1 with hA | hA
    · exact Or.inl (ihA hA)
    · exact Or.inr (isSortType0_mapTerm_id hA)
  | app f a ihf iha =>
    intro h; simp only [isSmallTerm, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨ihf h.1, iha h.2⟩
  | sigma nm fs ss A B ihA ihB =>
    intro h; simp only [isSmallTerm, Term.mapTerm, Bool.and_eq_true] at h ⊢
    have hfs : Term.mapSort id fs = fs := by cases fs <;> rfl
    have hss : Term.mapSort id ss = ss := by cases ss <;> rfl
    rw [hfs, hss]; exact ⟨⟨h.1.1, ihA h.1.2⟩, ihB h.2⟩
  | pair a b s iha ihb ihs =>
    intro h; simp only [isSmallTerm, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iha h.1.1, ihb h.1.2⟩, ihs h.2⟩
  | fst p ih => intro h; exact ih h
  | snd p ih => intro h; exact ih h
  | unitS | ttS | emptyS | unit | tt | empty | bool | btrue | bfalse => intro _; rfl
  | exfalso A p ihA ihp =>
    intro h; simp only [isSmallTerm, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨ihA h.1, ihp h.2⟩
  | unitRec ms m o sc ihm iho ihsc =>
    intro h; simp only [isSmallTerm, Term.mapTerm, Bool.and_eq_true] at h ⊢
    have hms : Term.mapSort id ms = ms := by cases ms <;> rfl
    rw [hms]; exact ⟨⟨⟨h.1.1.1, ihm h.1.1.2⟩, iho h.1.2⟩, ihsc h.2⟩
  | emptyRec ms m sc ihm ihsc =>
    intro h; simp only [isSmallTerm, Term.mapTerm, Bool.and_eq_true] at h ⊢
    have hms : Term.mapSort id ms = ms := by cases ms <;> rfl
    rw [hms]; exact ⟨⟨h.1.1, ihm h.1.2⟩, ihsc h.2⟩
  | boolRec ms m t f sc ihm iht ihf ihsc =>
    intro h; simp only [isSmallTerm, Term.mapTerm, Bool.and_eq_true] at h ⊢
    have hms : Term.mapSort id ms = ms := by cases ms <;> rfl
    rw [hms]; exact ⟨⟨⟨⟨h.1.1.1.1, ihm h.1.1.1.2⟩, iht h.1.1.2⟩, ihf h.1.2⟩, ihsc h.2⟩
  | wType u A B ihA ihB =>
    intro h; simp only [isSmallTerm, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, ihA h.1.2⟩, ihB h.2⟩
  | sup u A B a f ihA ihB iha ihf =>
    intro h; simp only [isSmallTerm, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨h.1.1.1.1, ihA h.1.1.1.2⟩, ihB h.1.1.2⟩, iha h.1.2⟩, ihf h.2⟩
  | wRec u A B ms m st sc ihA ihB ihm ihst ihsc =>
    intro h; simp only [isSmallTerm, Term.mapTerm, Bool.and_eq_true] at h ⊢
    have hms : Term.mapSort id ms = ms := by cases ms <;> rfl
    rw [hms]; exact ⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2⟩, ihA h.1.1.1.1.2⟩, ihB h.1.1.1.2⟩, ihm h.1.1.2⟩, ihst h.1.2⟩, ihsc h.2⟩
  | quot u A R E ihA ihR ihE =>
    intro h; simp only [isSmallTerm, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.1, ihA h.1.1.2⟩, ihR h.1.2⟩, ihE h.2⟩
  | quotMk u A R E a ihA ihR ihE iha =>
    intro h; simp only [isSmallTerm, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨h.1.1.1.1, ihA h.1.1.1.2⟩, ihR h.1.1.2⟩, ihE h.1.2⟩, iha h.2⟩
  | quotRec u A R E ms m o rp sc ihA ihR ihE ihm iho ihrp ihsc =>
    intro h; simp only [isSmallTerm, Term.mapTerm, Bool.and_eq_true] at h ⊢
    have hms : Term.mapSort id ms = ms := by cases ms <;> rfl
    rw [hms]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2⟩, ihA h.1.1.1.1.1.1.2⟩, ihR h.1.1.1.1.1.2⟩,
      ihE h.1.1.1.1.2⟩, ihm h.1.1.1.2⟩, iho h.1.1.2⟩, ihrp h.1.2⟩, ihsc h.2⟩
  | obsEq s A l r ihA ihl ihr =>
    intro h; simp only [isSmallTerm, Term.mapTerm, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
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
    intro h; simp only [isSmallTerm, Term.mapTerm, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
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
    intro h; simp only [isSmallTerm, Term.mapTerm, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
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
    intro h; simp only [isSmallTerm, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨h.1.1.1.1, ihA h.1.1.1.2⟩, ihB h.1.1.2⟩, ihe h.1.2⟩, ihv h.2⟩
  | castRefl u A e v ihA ihe ihv =>
    intro h; simp only [isSmallTerm, Term.mapTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.1, ihA h.1.1.2⟩, ihe h.1.2⟩, ihv h.2⟩

private theorem isSmallTerm_shift {t : Term} (k c : Nat) (h : isSmallTerm t = true) :
    isSmallTerm (t.shift k c) = true := by
  unfold Term.shift
  split
  · exact h
  · exact isSmallTerm_mapTerm_id (fun i d => by split <;> rfl) h

private theorem isSmallTerm_subst {t val : Term} (ix : Nat)
    (ht : isSmallTerm t = true) (hv : isSmallTerm val = true) :
    isSmallTerm (t.subst ix val) = true := by
  unfold Term.subst
  exact isSmallTerm_mapTerm_id (fun i d => by
    dsimp only
    split
    · exact isSmallTerm_shift d 0 hv
    · split <;> rfl) ht

private theorem isSmallTy_mapTerm_id {onVar : Ix → Nat → Term}
    (hVar : ∀ i d, isSmallTerm (onVar i d) = true) :
    ∀ {d : Nat} {t : Term}, isSmallTy t = true → isSmallTy (Term.mapTerm onVar id d t) = true := by
  intro d t
  induction t generalizing d with
  | sort s =>
    cases s with
    | sprop => intro _; rfl
    | type l => intro h; simpa [Term.mapTerm, Term.mapSort, isSmallTy] using h
  | pi nm ds cs A B _ ihB =>
    intro h
    simp only [isSmallTy, Term.mapTerm, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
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

private theorem isSmallTy_shift {t : Term} (k c : Nat) (h : isSmallTy t = true) :
    isSmallTy (t.shift k c) = true := by
  unfold Term.shift
  split
  · exact h
  · exact isSmallTy_mapTerm_id (fun i d => by split <;> rfl) h

private theorem isSmallTy_subst {t val : Term} (ix : Nat)
    (ht : isSmallTy t = true) (hv : isSmallTerm val = true) :
    isSmallTy (t.subst ix val) = true := by
  unfold Term.subst
  exact isSmallTy_mapTerm_id (fun i d => by
    dsimp only
    split
    · exact isSmallTerm_shift d 0 hv
    · split <;> rfl) ht

private theorem isSmallDom_shift {t : Term} (k c : Nat) (h : isSmallDom t = true) :
    isSmallDom (t.shift k c) = true := by
  simp only [isSmallDom, Bool.or_eq_true] at h ⊢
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
private theorem isSmallTerm_andS {p q} (hp : isSmallTerm p = true) (hq : isSmallTerm q = true) :
    isSmallTerm (Term.andS p q) = true := by
  simp [Term.andS, isSmallTerm, isSmallSort0, hp, isSmallTerm_shift 1 0 hq]

private theorem isSmallTerm_impS {p q} (hp : isSmallTerm p = true) (hq : isSmallTerm q = true) :
    isSmallTerm (Term.impS p q) = true := by
  simp [Term.impS, isSmallTerm, isSmallSort0, hp, isSmallTerm_shift 1 0 hq]

private theorem isSmallTerm_transportSort {s f t e v}
    (hs : isSmallSort0 s = true) (hf : isSmallTerm f = true) (ht : isSmallTerm t = true)
    (he : isSmallTerm e = true) (hv : isSmallTerm v = true) :
    isSmallTerm (Term.transportSort s f t e v) = true := by
  cases s with
  | sprop => simp [Term.transportSort, isSmallTerm, he, hv]
  | type l =>
    simp [isSmallSort0] at hs
    simp [Term.transportSort, isSmallTerm, isLevel0, hs, hf, ht, he, hv]

private theorem isSmallTerm_obsCongFam {ds cs A B a1 a2 e}
    (hds : isSmallSort0 ds = true) (hcs : isSmallSort0 cs = true)
    (hA : isSmallTerm A = true) (hB : isSmallTerm B = true)
    (ha1 : isSmallTerm a1 = true) (ha2 : isSmallTerm a2 = true) (he : isSmallTerm e = true) :
    isSmallTerm (Term.obsCongFam ds cs A B a1 a2 e) = true := by
  unfold Term.obsCongFam
  have hb1 : isSmallTerm (B.subst 0 a1) = true := isSmallTerm_subst 0 hB ha1
  have hArg : ((isSmallSort0 cs.sortOf && isSmallTerm (.sort cs)) ||
      (match cs.sortOf with | .type l1 => isLevel1 l1 && isSortType0 (.sort cs) | .sprop => false)) = true := by
    cases cs with
    | sprop => simp [USort.sortOf, isSmallSort0, isSmallTerm, level0, Level.eval]
    | type l =>
      simp [isSmallSort0] at hcs
      simp [USort.sortOf, isLevel1, isSortType0, level0_succ, hcs]
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hArg
  simp only [isSmallTerm, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨Or.inl ⟨hds, hA⟩, ⟨Or.inl hA, ⟨⟨hArg, isSmallTerm_shift 1 0 hb1⟩, hB⟩⟩⟩, ha1⟩, ha2⟩, he⟩, ⟨hArg, hb1⟩⟩

private theorem isSmallTerm_obsEqPiValRHS {nm ds cs A B f g}
    (hds : isSmallSort0 ds = true) (hcs : isSmallSort0 cs = true)
    (hA : isSmallTerm A = true) (hB : isSmallTerm B = true)
    (hf : isSmallTerm f = true) (hg : isSmallTerm g = true) :
    isSmallTerm (Term.obsEqPiValRHS nm ds cs A B f g) = true := by
  simp [Term.obsEqPiValRHS, isSmallTerm, isSmallSort0_sprop, hds, hcs, hA, hB,
    isSmallTerm_shift 1 0 hf, isSmallTerm_shift 1 0 hg]

private theorem isSmallTerm_obsEqSigmaValRHS {fs ss A B p q}
    (hfs : isSmallSort0 fs = true) (hss : isSmallSort0 ss = true)
    (hA : isSmallTerm A = true) (hB : isSmallTerm B = true)
    (hp : isSmallTerm p = true) (hq : isSmallTerm q = true) :
    isSmallTerm (Term.obsEqSigmaValRHS fs ss A B p q) = true := by
  unfold Term.obsEqSigmaValRHS
  cases ss with
  | sprop =>
    simp [isSmallTerm, hfs, hA, hp, hq]
  | type su =>
    simp only [isSmallSort0, beq_iff_eq] at hss
    have hss0 : isSmallSort0 (.type su) = true := by simp [isSmallSort0, hss]
    have hsu0 : isLevel0 su = true := by simp [isLevel0, hss]
    have hb1 : isSmallTerm (B.subst 0 (.fst p)) = true := isSmallTerm_subst 0 hB hp
    have hb2 : isSmallTerm (B.subst 0 (.fst q)) = true := isSmallTerm_subst 0 hB hq
    have hCong : isSmallTerm (Term.obsCongFam fs (.type su) (A.shift 1 0) (B.shift 1 1)
        ((Term.fst p).shift 1 0) ((Term.fst q).shift 1 0) (.var 0)) = true :=
      isSmallTerm_obsCongFam hfs hss0
        (isSmallTerm_shift 1 0 hA) (isSmallTerm_shift 1 1 hB)
        (isSmallTerm_shift 1 0 hp) (isSmallTerm_shift 1 0 hq) rfl
    have hps : isSmallTerm ((Term.snd p).shift 1 0) = true := isSmallTerm_shift 1 0 hp
    have hqs : isSmallTerm ((Term.snd q).shift 1 0) = true := isSmallTerm_shift 1 0 hq
    simp [isSmallTerm, isSmallSort0_sprop, hfs, hss0, hsu0, hA, hp, hq,
      isSmallTerm_shift 1 0 hb1, isSmallTerm_shift 1 0 hb2, hps, hqs, hCong]

private theorem isSmallTerm_obsEqWValRHS {u A B a1 f1 a2 f2}
    (hu : isLevel0 u = true) (hA : isSmallTerm A = true) (hB : isSmallTerm B = true)
    (ha1 : isSmallTerm a1 = true) (hf1 : isSmallTerm f1 = true)
    (ha2 : isSmallTerm a2 = true) (hf2 : isSmallTerm f2 = true) :
    isSmallTerm (Term.obsEqWValRHS u A B a1 f1 a2 f2) = true := by
  unfold Term.obsEqWValRHS
  have hu0 : level0 u = 0 := (isLevel0_iff u).mp hu
  have hsu : isSmallSort0 (.type u) = true := by simp [isSmallSort0, hu0]
  have hCong : isSmallTerm (Term.obsCongFam (.type u) (.type u) (A.shift 1 0)
      (.app (B.shift 2 0) (.var 0)) (a1.shift 1 0) (a2.shift 1 0) (.var 0)) = true :=
    isSmallTerm_obsCongFam hsu hsu (isSmallTerm_shift 1 0 hA)
      (by simp [isSmallTerm, isSmallTerm_shift 2 0 hB])
      (isSmallTerm_shift 1 0 ha1) (isSmallTerm_shift 1 0 ha2) rfl
  have hwSh : isSmallTerm ((Term.wType u A B).shift 2 0) = true :=
    isSmallTerm_shift 2 0 (by simp [isSmallTerm, hu, hA, hB])
  simp [isSmallTerm, isSmallSort0_sprop, hsu, hu, hA, ha1, ha2, hwSh,
    isSmallTerm_shift 1 0 hB, isSmallTerm_shift 1 0 ha1,
    isSmallTerm_shift 2 0 hf1, isSmallTerm_shift 2 0 hf2,
    isSmallTerm_shift 2 0 hB, isSmallTerm_shift 2 0 ha1, isSmallTerm_shift 2 0 ha2,
    isSmallTerm_shift 1 0 hCong]

private theorem isSmallTerm_obsEqPiTyRHS {ds cs A1 B1 A2 B2}
    (hds : isSmallSort0 ds = true) (hcs : isSmallSort0 cs = true)
    (hA1 : isSmallTerm A1 = true) (hB1 : isSmallTerm B1 = true)
    (hA2 : isSmallTerm A2 = true) (hB2 : isSmallTerm B2 = true) :
    isSmallTerm (Term.obsEqPiTyRHS ds cs A1 B1 A2 B2) = true := by
  unfold Term.obsEqPiTyRHS
  have hArgD : ((isSmallSort0 ds.sortOf && isSmallTerm (.sort ds)) ||
      (match ds.sortOf with | .type l1 => isLevel1 l1 && isSortType0 (.sort ds) | .sprop => false)) = true := by
    cases ds with
    | sprop => simp [USort.sortOf, isSmallSort0, isSmallTerm, level0, Level.eval]
    | type l => simp [isSmallSort0] at hds; simp [USort.sortOf, isLevel1, isSortType0, level0_succ, hds]
  have hArgC : ((isSmallSort0 cs.sortOf && isSmallTerm (.sort cs)) ||
      (match cs.sortOf with | .type l1 => isLevel1 l1 && isSortType0 (.sort cs) | .sprop => false)) = true := by
    cases cs with
    | sprop => simp [USort.sortOf, isSmallSort0, isSmallTerm, level0, Level.eval]
    | type l => simp [isSmallSort0] at hcs; simp [USort.sortOf, isLevel1, isSortType0, level0_succ, hcs]
  have hx1 : isSmallTerm (Term.transportSort ds (A2.shift 2 0) (A1.shift 2 0) (.var 1) (.var 0)) = true :=
    isSmallTerm_transportSort hds (isSmallTerm_shift 2 0 hA2) (isSmallTerm_shift 2 0 hA1) rfl rfl
  simp [isSmallTerm, isSmallSort0_sprop, hds, hA1, hA2, hArgD, hArgC,
    isSmallTerm_shift 1 0 hA2, isSmallTerm_subst 0 (isSmallTerm_shift 2 1 hB1) hx1,
    isSmallTerm_shift 1 1 hB2]

private theorem isSmallTerm_obsEqSigmaTyRHS {fs ss A1 B1 A2 B2}
    (hfs : isSmallSort0 fs = true) (hss : isSmallSort0 ss = true)
    (hA1 : isSmallTerm A1 = true) (hB1 : isSmallTerm B1 = true)
    (hA2 : isSmallTerm A2 = true) (hB2 : isSmallTerm B2 = true) :
    isSmallTerm (Term.obsEqSigmaTyRHS fs ss A1 B1 A2 B2) = true := by
  unfold Term.obsEqSigmaTyRHS
  have hArgF : ((isSmallSort0 fs.sortOf && isSmallTerm (.sort fs)) ||
      (match fs.sortOf with | .type l1 => isLevel1 l1 && isSortType0 (.sort fs) | .sprop => false)) = true := by
    cases fs with
    | sprop => simp [USort.sortOf, isSmallSort0, isSmallTerm, level0, Level.eval]
    | type l => simp [isSmallSort0] at hfs; simp [USort.sortOf, isLevel1, isSortType0, level0_succ, hfs]
  have hArgS : ((isSmallSort0 ss.sortOf && isSmallTerm (.sort ss)) ||
      (match ss.sortOf with | .type l1 => isLevel1 l1 && isSortType0 (.sort ss) | .sprop => false)) = true := by
    cases ss with
    | sprop => simp [USort.sortOf, isSmallSort0, isSmallTerm, level0, Level.eval]
    | type l => simp [isSmallSort0] at hss; simp [USort.sortOf, isLevel1, isSortType0, level0_succ, hss]
  have hx2 : isSmallTerm (Term.transportSort fs (A1.shift 2 0) (A2.shift 2 0) (.var 1) (.var 0)) = true :=
    isSmallTerm_transportSort hfs (isSmallTerm_shift 2 0 hA1) (isSmallTerm_shift 2 0 hA2) rfl rfl
  simp [isSmallTerm, isSmallSort0_sprop, hfs, hA1, hA2, hArgF, hArgS,
    isSmallTerm_shift 1 0 hA1, isSmallTerm_shift 1 1 hB1,
    isSmallTerm_subst 0 (isSmallTerm_shift 2 1 hB2) hx2]

private theorem isSmallTerm_obsEqWTyRHS {u1 A1 B1 A2 B2}
    (hu1 : isLevel0 u1 = true) (hA1 : isSmallTerm A1 = true) (hB1 : isSmallTerm B1 = true)
    (hA2 : isSmallTerm A2 = true) (hB2 : isSmallTerm B2 = true) :
    isSmallTerm (Term.obsEqWTyRHS u1 A1 B1 A2 B2) = true := by
  unfold Term.obsEqWTyRHS
  have hu0 : level0 u1 = 0 := (isLevel0_iff u1).mp hu1
  have hu1' : isLevel1 (.succ u1) = true := by simp [isLevel1, level0_succ, hu0]
  have hsu : isSmallSort0 (.type u1) = true := by simp [isSmallSort0, hu0]
  have hst0 : isSortType0 (.sort (.type u1)) = true := by simp [isSortType0, hu0]
  simp [isSmallTerm, isSmallSort0_sprop, hsu, hu1, hu1', hst0, hA1, hA2,
    isSmallTerm_shift 1 0 hA1, isSmallTerm_shift 2 0 hA1, isSmallTerm_shift 2 0 hA2,
    isSmallTerm_shift 2 0 hB1, isSmallTerm_shift 2 0 hB2]

private theorem isSmallTerm_obsEqQuotTyRHS {u1 A1 R1 A2 R2}
    (hu1 : isLevel0 u1 = true) (hA1 : isSmallTerm A1 = true) (hR1 : isSmallTerm R1 = true)
    (hA2 : isSmallTerm A2 = true) (hR2 : isSmallTerm R2 = true) :
    isSmallTerm (Term.obsEqQuotTyRHS u1 A1 R1 A2 R2) = true := by
  unfold Term.obsEqQuotTyRHS
  have hu0 : level0 u1 = 0 := (isLevel0_iff u1).mp hu1
  have hu1' : isLevel1 (.succ u1) = true := by simp [isLevel1, level0_succ, hu0]
  have hsu : isSmallSort0 (.type u1) = true := by simp [isSmallSort0, hu0]
  have hst0 : isSortType0 (.sort (.type u1)) = true := by simp [isSortType0, hu0]
  have hsz : isSmallSort0 (.type .zero) = true := rfl
  simp [isSmallTerm, isSmallSort0_sprop, hsu, hsz, hu1, hu1', hst0, hA1, hA2,
    isSmallTerm_shift 1 0 hA1, isSmallTerm_shift 2 0 hA1, isSmallTerm_shift 3 0 hA1,
    isSmallTerm_shift 3 0 hA2, isSmallTerm_shift 3 0 hR1, isSmallTerm_shift 3 0 hR2]

private theorem isSmallTerm_castPiRHS {nm ds cs A1 B1 A2 B2 eq f}
    (hds : isSmallSort0 ds = true) (hcs : isSmallSort0 cs = true)
    (hA1 : isSmallTerm A1 = true) (hB1 : isSmallTerm B1 = true)
    (hA2 : isSmallTerm A2 = true) (hB2 : isSmallTerm B2 = true)
    (heq : isSmallTerm eq = true) (hf : isSmallTerm f = true) :
    isSmallTerm (Term.castPiRHS nm ds cs A1 B1 A2 B2 eq f) = true := by
  unfold Term.castPiRHS
  have hx1 : isSmallTerm (Term.transportSort ds (A2.shift 1 0) (A1.shift 1 0) (.fst (eq.shift 1 0)) (.var 0)) = true :=
    isSmallTerm_transportSort hds (isSmallTerm_shift 1 0 hA2) (isSmallTerm_shift 1 0 hA1)
      (isSmallTerm_shift 1 0 heq) rfl
  have hBody : isSmallTerm (Term.transportSort cs ((B1.shift 1 1).subst 0
      (Term.transportSort ds (A2.shift 1 0) (A1.shift 1 0) (.fst (eq.shift 1 0)) (.var 0))) B2
      (.app (.snd (eq.shift 1 0)) (.var 0))
      (.app (f.shift 1 0) (Term.transportSort ds (A2.shift 1 0) (A1.shift 1 0) (.fst (eq.shift 1 0)) (.var 0)))) = true :=
    isSmallTerm_transportSort hcs (isSmallTerm_subst 0 (isSmallTerm_shift 1 1 hB1) hx1) hB2
      (by simp [isSmallTerm, isSmallTerm_shift 1 0 heq])
      (by simp [isSmallTerm, isSmallTerm_shift 1 0 hf, hx1])
  simp [isSmallTerm, hA2, hBody]

private theorem isSmallTerm_castSigmaRHS {nm fs ss A1 B1 A2 B2 eq p}
    (hfs : isSmallSort0 fs = true) (hss : isSmallSort0 ss = true)
    (hA1 : isSmallTerm A1 = true) (hB1 : isSmallTerm B1 = true)
    (hA2 : isSmallTerm A2 = true) (hB2 : isSmallTerm B2 = true)
    (heq : isSmallTerm eq = true) (hp : isSmallTerm p = true) :
    isSmallTerm (Term.castSigmaRHS nm fs ss A1 B1 A2 B2 eq p) = true := by
  unfold Term.castSigmaRHS
  have ha2 : isSmallTerm (Term.transportSort fs A1 A2 (.fst eq) (.fst p)) = true :=
    isSmallTerm_transportSort hfs hA1 hA2 heq hp
  have hb2 : isSmallTerm (Term.transportSort ss (B1.subst 0 (.fst p))
      (B2.subst 0 (Term.transportSort fs A1 A2 (.fst eq) (.fst p)))
      (.app (.snd eq) (.fst p)) (.snd p)) = true :=
    isSmallTerm_transportSort hss (isSmallTerm_subst 0 hB1 hp) (isSmallTerm_subst 0 hB2 ha2)
      (by simp [isSmallTerm, heq, hp]) hp
  simp [isSmallTerm, hfs, hss, hA2, hB2, ha2, hb2]

private theorem isSmallTerm_castWRHS {u u1 u2 A1 B1 A2 B2 eq a f}
    (hu : isLevel0 u = true) (hu1 : isLevel0 u1 = true) (hu2 : isLevel0 u2 = true)
    (hA1 : isSmallTerm A1 = true) (hB1 : isSmallTerm B1 = true)
    (hA2 : isSmallTerm A2 = true) (hB2 : isSmallTerm B2 = true)
    (heq : isSmallTerm eq = true) (ha : isSmallTerm a = true) (hf : isSmallTerm f = true) :
    isSmallTerm (Term.castWRHS u u1 u2 A1 B1 A2 B2 eq a f) = true := by
  unfold Term.castWRHS
  have ha2 : isSmallTerm (.cast u1 A1 A2 (.fst eq) a) = true := by
    simp [isSmallTerm, hu1, hA1, hA2, heq, ha]
  simp [isSmallTerm, hu, hu1, hu2, hA1, hA2, hB2, heq, ha,
    isSmallTerm_shift 1 0 hA1, isSmallTerm_shift 1 0 hB1,
    isSmallTerm_shift 1 0 hA2, isSmallTerm_shift 1 0 hB2,
    isSmallTerm_shift 1 0 heq, isSmallTerm_shift 1 0 ha, isSmallTerm_shift 1 0 hf,
    isSmallTerm_shift 1 0 ha2]

private theorem isSmallTerm_castQuotRHS {u1 u2 A1 A2 R2 E2 eq a}
    (hu1 : isLevel0 u1 = true) (hu2 : isLevel0 u2 = true)
    (hA1 : isSmallTerm A1 = true) (hA2 : isSmallTerm A2 = true)
    (hR2 : isSmallTerm R2 = true) (hE2 : isSmallTerm E2 = true)
    (heq : isSmallTerm eq = true) (ha : isSmallTerm a = true) :
    isSmallTerm (Term.castQuotRHS u1 u2 A1 A2 R2 E2 eq a) = true := by
  simp [Term.castQuotRHS, isSmallTerm, hu1, hu2, hA1, hA2, hR2, hE2, heq, ha]

private theorem isSmallTerm_wRecSupRHS {u A B ms m st a f}
    (hu : isLevel0 u = true) (hms : isSmallSort0 ms = true)
    (hA : isSmallTerm A = true) (hB : isSmallTerm B = true)
    (hm : isSmallTerm m = true) (hst : isSmallTerm st = true)
    (ha : isSmallTerm a = true) (hf : isSmallTerm f = true) :
    isSmallTerm (Term.wRecSupRHS u A B ms m st a f) = true := by
  simp [Term.wRecSupRHS, isSmallTerm, hu, hms, hB, hst, ha, hf,
    isSmallTerm_shift 1 0 hA, isSmallTerm_shift 1 0 hB,
    isSmallTerm_shift 1 0 hm, isSmallTerm_shift 1 0 hst, isSmallTerm_shift 1 0 hf]

private theorem isSmallTerm_isEquivType {u A R}
    (hu : isLevel0 u = true) (hA : isSmallTerm A = true) (hR : isSmallTerm R = true) :
    isSmallTerm (Term.isEquivType u A R) = true := by
  unfold Term.isEquivType
  have hu0 : level0 u = 0 := (isLevel0_iff u).mp hu
  refine isSmallTerm_andS ?_ (isSmallTerm_andS ?_ ?_)
  · simp [isSmallTerm, isSmallSort0, hu0, hA, isSmallTerm_shift 1 0 hR]
  · simp [isSmallTerm, isSmallSort0, hu0, hA, isSmallTerm_shift 1 0 hA,
      isSmallTerm_shift 2 0 hR, isSmallTerm_shift 3 0 hR]
  · simp [isSmallTerm, isSmallSort0, hu0, hA, isSmallTerm_shift 1 0 hA, isSmallTerm_shift 2 0 hA,
      isSmallTerm_shift 3 0 hR, isSmallTerm_shift 4 0 hR, isSmallTerm_shift 5 0 hR]

private theorem isSmallTerm_wStepType {u A B ms m}
    (hu : isLevel0 u = true) (hms : isSmallSort0 ms = true)
    (hA : isSmallTerm A = true) (hB : isSmallTerm B = true) (hm : isSmallTerm m = true) :
    isSmallTerm (Term.wStepType u A B ms m) = true := by
  unfold Term.wStepType
  have hsu : isSmallSort0 (.type u) = true := by simpa [isSmallSort0, isLevel0] using hu
  have h1 : isSmallSort0 (USort.piSort (.type u) ms) = true := isSmallSort0_piSort hsu hms
  have h2 : isSmallSort0 (USort.piSort (USort.piSort (.type u) ms) ms) = true := isSmallSort0_piSort h1 hms
  have h3 : isSmallSort0 (USort.piSort (.type u) (USort.piSort (USort.piSort (.type u) ms) ms)) = true :=
    isSmallSort0_piSort hsu h2
  have hw0 : isSmallTerm (.wType u A B) = true := by simp [isSmallTerm, hu, hA, hB]
  simp [isSmallTerm, hsu, hms, h1, h2, h3, hu, hA,
    isSmallTerm_shift 1 0 hB, isSmallTerm_shift 1 0 (isSmallTerm_shift 1 0 hw0),
    isSmallTerm_shift 2 0 hB, isSmallTerm_shift 3 0 hm,
    isSmallTerm_shift 3 0 hA, isSmallTerm_shift 3 0 hB]

private theorem isSmallTerm_quotOnMkType {u A R E ms m}
    (hu : isLevel0 u = true) (hms : isSmallSort0 ms = true)
    (hA : isSmallTerm A = true) (hR : isSmallTerm R = true) (hE : isSmallTerm E = true)
    (hm : isSmallTerm m = true) :
    isSmallTerm (Term.quotOnMkType u A R E ms m) = true := by
  unfold Term.quotOnMkType
  have hsu : isSmallSort0 (.type u) = true := by simpa [isSmallSort0, isLevel0] using hu
  simp [isSmallTerm, hsu, hms, hu, hA,
    isSmallTerm_shift 1 0 hm, isSmallTerm_shift 1 0 hA,
    isSmallTerm_shift 1 0 hR, isSmallTerm_shift 1 0 hE]

private theorem isSmallTerm_quotRespType {u A R E ms m onMk}
    (hu : isLevel0 u = true) (hms : isSmallSort0 ms = true)
    (hA : isSmallTerm A = true) (hR : isSmallTerm R = true) (hE : isSmallTerm E = true)
    (hm : isSmallTerm m = true) (ho : isSmallTerm onMk = true) :
    isSmallTerm (Term.quotRespType u A R E ms m onMk) = true := by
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
    have hq3 : isSmallTerm (.quot u (A.shift 3 0) (R.shift 3 0) (E.shift 3 0)) = true := by
      simp [isSmallTerm, hu, isSmallTerm_shift 3 0 hA, isSmallTerm_shift 3 0 hR, isSmallTerm_shift 3 0 hE]
    have hqx : isSmallTerm (.quotMk u (A.shift 3 0) (R.shift 3 0) (E.shift 3 0) (.var 2)) = true := by
      simp [isSmallTerm, hu, isSmallTerm_shift 3 0 hA, isSmallTerm_shift 3 0 hR, isSmallTerm_shift 3 0 hE]
    have hqy : isSmallTerm (.quotMk u (A.shift 3 0) (R.shift 3 0) (E.shift 3 0) (.var 1)) = true := by
      simp [isSmallTerm, hu, isSmallTerm_shift 3 0 hA, isSmallTerm_shift 3 0 hR, isSmallTerm_shift 3 0 hE]
    have hmx : isSmallTerm (.app (m.shift 3 0) (.quotMk u (A.shift 3 0) (R.shift 3 0) (E.shift 3 0) (.var 2))) = true := by
      simp [isSmallTerm, hu, isSmallTerm_shift 3 0 hm, isSmallTerm_shift 3 0 hA, isSmallTerm_shift 3 0 hR, isSmallTerm_shift 3 0 hE]
    have hmy : isSmallTerm (.app (m.shift 3 0) (.quotMk u (A.shift 3 0) (R.shift 3 0) (E.shift 3 0) (.var 1))) = true := by
      simp [isSmallTerm, hu, isSmallTerm_shift 3 0 hm, isSmallTerm_shift 3 0 hA, isSmallTerm_shift 3 0 hR, isSmallTerm_shift 3 0 hE]
    simp [isSmallTerm, isSmallSort0_sprop, hsu, hsml, hu, hml0, hml1, hstml, hA,
      isSmallTerm_shift 1 0 hA, isSmallTerm_shift 2 0 hR, isSmallTerm_shift 1 0 hmx,
      isSmallTerm_shift 4 0 hm, isSmallTerm_shift 3 0 ho, isSmallTerm_shift 3 0 hm,
      isSmallTerm_shift 3 0 hA, isSmallTerm_shift 3 0 hR, isSmallTerm_shift 3 0 hE]

-- ==================== 4. Closure of `isSmallTerm`, `isSmallTy`, `isSmallDefEqTy` Under `ParRed Env.empty` ====================

private theorem isSortType0_parRed {a b : Term} (hr : ParRed Env.empty a b)
    (h : isSortType0 a = true) : isSortType0 b = true := by
  cases a with
  | sort s =>
    cases hr
    exact h
  | _ => simp [isSortType0] at h

private theorem isSortType1_parRed {a b : Term} (hr : ParRed Env.empty a b)
    (h : isSortType1 a = true) : isSortType1 b = true := by
  cases a with
  | sort s =>
    cases hr
    exact h
  | _ => simp [isSortType1] at h

private theorem isSmallTerm_parRed {a b : Term} (hr : ParRed Env.empty a b)
    (h : isSmallTerm a = true) : isSmallTerm b = true := by
  induction hr with
  | var _ | sort _ | unitS | ttS | emptyS | unit | tt | empty | bool | btrue | bfalse => exact h
  | const _ _ => cases h
  | delta hlk _ => simp [Env.empty, Env.lookup] at hlk
  | ulift _ ih =>
    simp only [isSmallTerm, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih h.2⟩
  | uliftMk _ _ ihA ihx =>
    simp only [isSmallTerm, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, ihA h.1.2⟩, ihx h.2⟩
  | uliftDown _ _ ihA ihx =>
    simp only [isSmallTerm, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, ihA h.1.2⟩, ihx h.2⟩
  | betaULift _ ihx =>
    simp only [isSmallTerm, Bool.and_eq_true] at h; exact ihx h.2.2
  | pi _ _ ihA ihB =>
    simp only [isSmallTerm, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, ihA h.1.2⟩, ihB h.2⟩
  | lam hrA _ ihA ihB =>
    simp only [isSmallTerm, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨?_, ihB h.2⟩
    rcases h.1 with hA | hA
    · exact Or.inl (ihA hA)
    · exact Or.inr (isSortType0_parRed hrA hA)
  | app _ _ ihf iha =>
    simp only [isSmallTerm, Bool.and_eq_true] at h ⊢; exact ⟨ihf h.1, iha h.2⟩
  | betaPi _ _ ihb iha =>
    simp only [isSmallTerm, Bool.and_eq_true] at h
    exact isSmallTerm_subst 0 (ihb h.1.2) (iha h.2)
  | sigma _ _ ihA ihB =>
    simp only [isSmallTerm, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, ihA h.1.2⟩, ihB h.2⟩
  | pair _ _ _ iha ihb ihs =>
    simp only [isSmallTerm, Bool.and_eq_true] at h ⊢; exact ⟨⟨iha h.1.1, ihb h.1.2⟩, ihs h.2⟩
  | fst _ ih => exact ih h
  | betaFst _ iha => simp only [isSmallTerm, Bool.and_eq_true] at h; exact iha h.1.1
  | snd _ ih => exact ih h
  | betaSnd _ ihb => simp only [isSmallTerm, Bool.and_eq_true] at h; exact ihb h.1.2
  | exfalso _ _ ihA ihp =>
    simp only [isSmallTerm, Bool.and_eq_true] at h ⊢; exact ⟨ihA h.1, ihp h.2⟩
  | unitRec _ _ _ ihm iho ihsc =>
    simp only [isSmallTerm, Bool.and_eq_true] at h ⊢; exact ⟨⟨⟨h.1.1.1, ihm h.1.1.2⟩, iho h.1.2⟩, ihsc h.2⟩
  | betaUnitRec _ iho =>
    simp only [isSmallTerm, Bool.and_eq_true] at h; exact iho h.1.2
  | emptyRec _ _ ihm ihsc =>
    simp only [isSmallTerm, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, ihm h.1.2⟩, ihsc h.2⟩
  | boolRec _ _ _ _ ihm iht ihf ihsc =>
    simp only [isSmallTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨h.1.1.1.1, ihm h.1.1.1.2⟩, iht h.1.1.2⟩, ihf h.1.2⟩, ihsc h.2⟩
  | betaBoolTrue _ iht =>
    simp only [isSmallTerm, Bool.and_eq_true] at h; exact iht h.1.1.2
  | betaBoolFalse _ ihf =>
    simp only [isSmallTerm, Bool.and_eq_true] at h; exact ihf h.1.2
  | wType _ _ ihA ihB =>
    simp only [isSmallTerm, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, ihA h.1.2⟩, ihB h.2⟩
  | sup _ _ _ _ ihA ihB iha ihf =>
    simp only [isSmallTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨h.1.1.1.1, ihA h.1.1.1.2⟩, ihB h.1.1.2⟩, iha h.1.2⟩, ihf h.2⟩
  | wRec _ _ _ _ _ ihA ihB ihm ihst ihsc =>
    simp only [isSmallTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2⟩, ihA h.1.1.1.1.2⟩, ihB h.1.1.1.2⟩, ihm h.1.1.2⟩, ihst h.1.2⟩, ihsc h.2⟩
  | betaWRec _ _ _ _ _ _ ihA ihB ihm ihst ihx ihf =>
    simp only [isSmallTerm, Bool.and_eq_true] at h
    exact isSmallTerm_wRecSupRHS h.1.1.1.1.1.1 h.1.1.1.1.1.2 (ihA h.1.1.1.1.2) (ihB h.1.1.1.2)
      (ihm h.1.1.2) (ihst h.1.2) (ihx h.2.1.2) (ihf h.2.2)
  | quot _ _ _ ihA ihR ihE =>
    simp only [isSmallTerm, Bool.and_eq_true] at h ⊢; exact ⟨⟨⟨h.1.1.1, ihA h.1.1.2⟩, ihR h.1.2⟩, ihE h.2⟩
  | quotMk _ _ _ _ ihA ihR ihE iha =>
    simp only [isSmallTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨h.1.1.1.1, ihA h.1.1.1.2⟩, ihR h.1.1.2⟩, ihE h.1.2⟩, iha h.2⟩
  | quotRec _ _ _ _ _ _ _ ihA ihR ihE ihm iho ihrp ihsc =>
    simp only [isSmallTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2⟩, ihA h.1.1.1.1.1.1.2⟩, ihR h.1.1.1.1.1.2⟩,
      ihE h.1.1.1.1.2⟩, ihm h.1.1.1.2⟩, iho h.1.1.2⟩, ihrp h.1.2⟩, ihsc h.2⟩
  | betaQuotRec _ _ iho ihx =>
    simp only [isSmallTerm, Bool.and_eq_true] at h ⊢
    exact ⟨iho h.1.1.2, ihx h.2.2⟩
  | obsEq hrA _ _ ihA ihl ihr =>
    simp only [isSmallTerm, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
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
    simp only [isSmallTerm, Bool.and_eq_true] at h
    exact isSmallTerm_andS (isSmallTerm_impS (ihP h.1.2) (ihQ h.2)) (isSmallTerm_impS (ihQ h.2) (ihP h.1.2))
  | obsEqULiftVal _ _ _ ihA ihx ihy =>
    simp only [isSmallTerm, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.1.1 with ⟨_, hUL⟩ | h1
    · simp only [isSmallTerm, Bool.and_eq_true, Bool.or_eq_true] at hUL ⊢
      have hsu := isSmallSort0_of_isLevel0 hUL.1.1
      exact ⟨⟨Or.inl ⟨hsu, ihA hUL.2⟩, ⟨⟨hUL.1.1, hUL.1.2⟩, ihA hUL.2⟩, ihx h.1.2⟩,
        ⟨⟨⟨hUL.1.1, hUL.1.2⟩, ihA hUL.2⟩, ihy h.2⟩⟩
    · simp [isSortType0] at h1
  | obsEqPiVal _ _ _ _ _ ihA ihB ihf ihg =>
    simp only [isSmallTerm, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.1.1 with ⟨_, hPi⟩ | h1
    · exact isSmallTerm_obsEqPiValRHS hPi.1.1.1 hPi.1.1.2 (ihA hPi.1.2) (ihB hPi.2) (ihf h.1.2) (ihg h.2)
    · simp [isSortType0] at h1
  | obsEqSigmaVal _ _ _ _ _ ihA ihB ihp ihq =>
    simp only [isSmallTerm, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.1.1 with ⟨_, hSig⟩ | h1
    · exact isSmallTerm_obsEqSigmaValRHS hSig.1.1.1 hSig.1.1.2 (ihA hSig.1.2) (ihB hSig.2) (ihp h.1.2) (ihq h.2)
    · simp [isSortType0] at h1
  | obsEqUnitVal _ _ | obsEqEmptyVal _ _ | obsEqBoolTT | obsEqBoolFF | obsEqBoolTF | obsEqBoolFT => rfl
  | obsEqWVal _ _ _ _ _ _ ihA ihB iha1 ihf1 iha2 ihf2 =>
    simp only [isSmallTerm, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.1.1 with ⟨_, hW⟩ | h1
    · exact isSmallTerm_obsEqWValRHS hW.1.1 (ihA hW.1.2) (ihB hW.2)
        (iha1 h.1.2.1.2) (ihf1 h.1.2.2) (iha2 h.2.1.2) (ihf2 h.2.2)
    · simp [isSortType0] at h1
  | obsEqQuotVal _ _ _ ihR iha ihb =>
    simp only [isSmallTerm, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.1.1 with ⟨_, hQ⟩ | h1
    · simp only [isSmallTerm, Bool.and_eq_true]
      exact ⟨⟨ihR hQ.1.2, iha h.1.2.2⟩, ihb h.2.2⟩
    · simp [isSortType0] at h1
  | obsEqSortEq _ _ | obsEqSortDisj _ _ | obsEqUnitTy _ | obsEqEmptyTy _ | obsEqBoolTy _
  | obsEqULiftTyDisj _ _ | obsEqPiTyDisj _ _ | obsEqSigmaTyDisj _ _
  | obsEqWTyDisj _ _ | obsEqQuotTyDisj _ _ | obsEqTyDisj _ _ _ _ => rfl
  | obsEqULiftTyEq _ _ _ _ _ ihA1 ihA2 =>
    simp only [isSmallTerm, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    have hu0 := (isLevel0_iff _).mp h.1.2.1.1
    refine ⟨⟨Or.inr ⟨?_, ?_⟩, ihA1 h.1.2.2⟩, ihA2 h.2.2⟩
    · simp [isLevel1, level0_succ, hu0]
    · simp [isSortType0, hu0]
  | obsEqPiTyEq _ _ _ _ _ _ _ ihA1 ihB1 ihA2 ihB2 =>
    simp only [isSmallTerm, Bool.and_eq_true] at h
    exact isSmallTerm_obsEqPiTyRHS h.1.2.1.1.1 h.1.2.1.1.2
      (ihA1 h.1.2.1.2) (ihB1 h.1.2.2) (ihA2 h.2.1.2) (ihB2 h.2.2)
  | obsEqSigmaTyEq _ _ _ _ _ _ _ ihA1 ihB1 ihA2 ihB2 =>
    simp only [isSmallTerm, Bool.and_eq_true] at h
    exact isSmallTerm_obsEqSigmaTyRHS h.1.2.1.1.1 h.1.2.1.1.2
      (ihA1 h.1.2.1.2) (ihB1 h.1.2.2) (ihA2 h.2.1.2) (ihB2 h.2.2)
  | obsEqWTyEq _ _ _ _ _ _ ihA1 ihB1 ihA2 ihB2 =>
    simp only [isSmallTerm, Bool.and_eq_true] at h
    exact isSmallTerm_obsEqWTyRHS h.1.2.1.1 (ihA1 h.1.2.1.2) (ihB1 h.1.2.2) (ihA2 h.2.1.2) (ihB2 h.2.2)
  | obsEqQuotTyEq _ _ _ _ _ _ ihA1 ihR1 ihA2 ihR2 =>
    simp only [isSmallTerm, Bool.and_eq_true] at h
    exact isSmallTerm_obsEqQuotTyRHS h.1.2.1.1.1 (ihA1 h.1.2.1.1.2) (ihR1 h.1.2.1.2) (ihA2 h.2.1.1.2) (ihR2 h.2.1.2)
  | refl hrA _ ihA iha =>
    simp only [isSmallTerm, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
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
    simp only [isSmallTerm, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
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
    simp only [isSmallTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨h.1.1.1.1, ihf h.1.1.1.2⟩, iht h.1.1.2⟩, ihe h.1.2⟩, ihv h.2⟩
  | castSort _ _ ihv | castUnit _ ihv | castEmpty _ ihv | castBool _ ihv =>
    simp only [isSmallTerm, Bool.and_eq_true] at h; exact ihv h.2
  | castULift _ _ _ _ _ _ ihA1 ihA2 ihe ihv =>
    simp only [isSmallTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.2.1.1, h.1.1.2.1.2⟩, ihA2 h.1.1.2.2⟩,
      ⟨⟨⟨⟨h.1.1.1.2.1.1, ihA1 h.1.1.1.2.2⟩, ihA2 h.1.1.2.2⟩, ihe h.1.2⟩,
       ⟨⟨⟨h.1.1.1.2.1.1, h.1.1.1.2.1.2⟩, ihA1 h.1.1.1.2.2⟩, ihv h.2⟩⟩⟩
  | castPi _ _ _ _ _ _ _ _ ihA1 ihB1 ihA2 ihB2 ihe ihf =>
    simp only [isSmallTerm, Bool.and_eq_true] at h
    exact isSmallTerm_castPiRHS h.1.1.1.2.1.1.1 h.1.1.1.2.1.1.2
      (ihA1 h.1.1.1.2.1.2) (ihB1 h.1.1.1.2.2) (ihA2 h.1.1.2.1.2) (ihB2 h.1.1.2.2) (ihe h.1.2) (ihf h.2)
  | castSigma _ _ _ _ _ _ _ _ ihA1 ihB1 ihA2 ihB2 ihe ihp =>
    simp only [isSmallTerm, Bool.and_eq_true] at h
    exact isSmallTerm_castSigmaRHS h.1.1.1.2.1.1.1 h.1.1.1.2.1.1.2
      (ihA1 h.1.1.1.2.1.2) (ihB1 h.1.1.1.2.2) (ihA2 h.1.1.2.1.2) (ihB2 h.1.1.2.2) (ihe h.1.2) (ihp h.2)
  | castW _ _ _ _ _ _ _ _ ihA1 ihB1 ihA2 ihB2 ihe iha ihf =>
    simp only [isSmallTerm, Bool.and_eq_true] at h
    exact isSmallTerm_castWRHS h.1.1.1.1 h.1.1.1.2.1.1 h.1.1.2.1.1
      (ihA1 h.1.1.1.2.1.2) (ihB1 h.1.1.1.2.2) (ihA2 h.1.1.2.1.2) (ihB2 h.1.1.2.2)
      (ihe h.1.2) (iha h.2.1.2) (ihf h.2.2)
  | castQuot _ _ _ _ _ _ _ ihA1 ihA2 ihR2 ihE2 ihe iha =>
    simp only [isSmallTerm, Bool.and_eq_true] at h
    exact isSmallTerm_castQuotRHS h.1.1.1.2.1.1.1 h.1.1.2.1.1.1
      (ihA1 h.1.1.1.2.1.1.2) (ihA2 h.1.1.2.1.1.2) (ihR2 h.1.1.2.1.2) (ihE2 h.1.1.2.2)
      (ihe h.1.2) (iha h.2.2)
  | castRefl _ _ _ ihA ihe ihv =>
    simp only [isSmallTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.1, ihA h.1.1.2⟩, ihe h.1.2⟩, ihv h.2⟩

private theorem isSmallTerm_parRedStar {a b : Term} (hr : ParRedStar Env.empty a b)
    (h : isSmallTerm a = true) : isSmallTerm b = true := by
  induction hr with
  | refl _ => exact h
  | step hab _ ih => exact ih (isSmallTerm_parRed hab h)

private theorem isSmallTy_parRed {a b : Term} (hr : ParRed Env.empty a b)
    (h : isSmallTy a = true) : isSmallTy b = true := by
  cases a with
  | sort s =>
    cases hr
    exact h
  | pi nm ds cs A B =>
    cases hr with
    | pi hrA hrB =>
      simp only [isSmallTy, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
      refine ⟨⟨?_, h.1.2⟩, isSmallTy_parRed hrB h.2⟩
      rcases h.1.1 with ⟨hs0, hA⟩ | h1
      · exact Or.inl ⟨hs0, isSmallTerm_parRed hrA hA⟩
      · refine Or.inr ?_
        cases ds with
        | sprop => cases h1
        | type l =>
          simp only [Bool.and_eq_true] at h1 ⊢
          exact ⟨h1.1, isSortType0_parRed hrA h1.2⟩
  | _ => exact isSmallTerm_to_ty (isSmallTerm_parRed hr h)

private theorem isSmallTy_parRedStar {a b : Term} (hr : ParRedStar Env.empty a b)
    (h : isSmallTy a = true) : isSmallTy b = true := by
  induction hr with
  | refl _ => exact h
  | step hab _ ih => exact ih (isSmallTy_parRed hab h)

private theorem isSmallDefEqTy_parRedStar {a b : Term} (hr : ParRedStar Env.empty a b)
    (h : isSmallDefEqTy a = true) : isSmallDefEqTy b = true := by
  simp only [isSmallDefEqTy, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact Or.inl (isSmallTy_parRedStar hr h)
  · induction hr with
    | refl _ => exact Or.inr h
    | step hab _ ih => exact ih (isSortType1_parRed hab h)

private theorem isSmallTy_not_sort_type1 {A : Term} (hA : isSmallTy A = true)
    (l : Level) (hl : level0 l = 1) : ¬ ParRedStar Env.empty A (.sort (.type l)) := by
  intro hr
  have hS := isSmallTy_parRedStar hr hA
  simp only [isSmallTy, isLevel0, beq_iff_eq] at hS
  omega

-- ==================== 5. Standalone Sort-Conversion & Bind Helpers ====================

private theorem bind_ok {α β : Type} {x : KResult α} {f : α → KResult β} {r : β}
    (h : (x >>= f) = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error e => simp [Bind.bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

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

private theorem isSmallTerm_of_neu_ok {fuel : Nat} {Γ : Ctx} {n1 n2 T : Term}
    (h1 : isSmallTy n1 = true) (h2 : isSmallTy n2 = true)
    (hneu : Check.isDefEqNeu fuel Env.empty Γ n1 n2 = .ok T) :
    isSmallTerm n1 = true ∧ isSmallTerm n2 = true := by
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

private def IsSmallFor (A t : Term) : Prop :=
  isSmallTerm t = true ∨ (∃ s, ParRedStar Env.empty A (.sort s) ∧ isSmallTy t = true)

private theorem isSmallFor_to_ty {A t : Term} (h : IsSmallFor A t) : isSmallTy t = true := by
  rcases h with ht | ⟨_, _, ht⟩
  · exact isSmallTerm_to_ty ht
  · exact ht

private theorem isSmallFor_term {A t : Term} (h : isSmallTerm t = true) : IsSmallFor A t :=
  Or.inl h

private theorem isSmallFor_sort {s : USort} {t : Term} (h : isSmallTy t = true) :
    IsSmallFor (.sort s) t :=
  Or.inr ⟨s, .refl _, h⟩

private theorem isSmallFor_parRedStar_term {A t w : Term}
    (h : IsSmallFor A t) (hr : ParRedStar Env.empty t w) : IsSmallFor A w := by
  rcases h with ht | ⟨s, hs, ht⟩
  · exact Or.inl (isSmallTerm_parRedStar hr ht)
  · exact Or.inr ⟨s, hs, isSmallTy_parRedStar hr ht⟩

/-- **Executable-to-Small-Fragment Soundness**:
    For every `fuel : Nat`, if `Check` succeeds on `Env.empty` within the computable syntactic
    fragment (`isSmallTerm` / `isSmallTy` / `isSmallDefEqTy`), the result is derivable in
    `HasTypeSmall` / `DefEqSmall` / `DefEqNeuSmall`. -/
theorem check_to_hasTypeSmall_all (fuel : Nat) :
    (∀ Γ t1 t2 A, isSmallCtx Γ = true → isSmallDefEqTy A = true →
      IsSmallFor A t1 → IsSmallFor A t2 →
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
      · rename_i heq; subst heq; exact .refl Γ t1 A
      · split at h
        · rename_i hct
          simp only [isSmallDefEqTy, Bool.or_eq_true] at hA
          rcases hA with hAty | hA1
          · exact .spropIrrel (ihTy Γ A .sprop hΓ hAty hct).1
          · cases A with
            | sort s => exact absurd hct (checkType_sort_not_sprop _ _ _ _)
            | _ => simp [isSortType1] at hA1
        · rcases bind_ok h with ⟨tyW, htyW, hrest⟩
          have hrTy := whnf_sound fuel Env.empty A tyW htyW
          have htyWSmall : isSmallDefEqTy tyW = true := isSmallDefEqTy_parRedStar hrTy hA
          refine .redTy hrTy ?_
          split at hrest
          · -- pi
            rename_i nm ds cs D C
            have hPiTy : isSmallTy (.pi nm ds cs D C) = true := by
              simpa [isSmallDefEqTy, isSortType1] using htyWSmall
            simp only [isSmallTy, Bool.and_eq_true, Bool.or_eq_true] at hPiTy
            have hDdom : isSmallDom D = true := by
              rcases hPiTy.1.1 with ⟨_, hD⟩ | h1
              · exact isSmallTerm_to_dom hD
              · cases ds with | sprop => cases h1 | type _ => exact isSortType0_to_dom (Bool.and_eq_true _ _ |>.mp h1).2
            have ht1' : isSmallTerm t1 = true := by
              rcases ht1 with h1 | ⟨s, hs, _⟩
              · exact h1
              · exact False.elim (parRedStar_pi_not_sort_ex (parRedStar_not_sort_of_whnf_nonSort hrTy hs))
            have ht2' : isSmallTerm t2 = true := by
              rcases ht2 with h2 | ⟨s, hs, _⟩
              · exact h2
              · exact False.elim (parRedStar_pi_not_sort_ex (parRedStar_not_sort_of_whnf_nonSort hrTy hs))
            have hΓ' : isSmallCtx (D :: Γ) = true := isSmallCtx_cons hDdom hΓ
            exact .etaPi (ihEq (D :: Γ) _ _ C hΓ' (isSmallTy_to_defEqTy hPiTy.2)
              (isSmallFor_term (by simp [isSmallTerm, isSmallTerm_shift 1 0 ht1']))
              (isSmallFor_term (by simp [isSmallTerm, isSmallTerm_shift 1 0 ht2'])) hrest)
          · -- sigma
            rename_i nm fs ss F S
            have hSig : isSmallTerm (.sigma nm fs ss F S) = true := by
              simpa [isSmallDefEqTy, isSortType1, isSmallTy] using htyWSmall
            simp only [isSmallTerm, Bool.and_eq_true] at hSig
            have ht1' : isSmallTerm t1 = true := by
              rcases ht1 with h1 | ⟨s, hs, _⟩
              · exact h1
              · exact False.elim (parRedStar_sigma_not_sort_ex (parRedStar_not_sort_of_whnf_nonSort hrTy hs))
            have ht2' : isSmallTerm t2 = true := by
              rcases ht2 with h2 | ⟨s, hs, _⟩
              · exact h2
              · exact False.elim (parRedStar_sigma_not_sort_ex (parRedStar_not_sort_of_whnf_nonSort hrTy hs))
            rcases bind_ok hrest with ⟨ok1, hok1, hrest2⟩
            cases ok1 with
            | false => simp [Pure.pure, Except.pure] at hrest2
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest2
              exact .etaSigma
                (ihEq Γ _ _ F hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty hSig.1.2))
                  (isSmallFor_term ht1') (isSmallFor_term ht2') hok1)
                (ihEq Γ _ _ (S.subst 0 (.fst t1)) hΓ
                  (isSmallTy_to_defEqTy (isSmallTerm_to_ty (isSmallTerm_subst 0 hSig.2 ht1')))
                  (isSmallFor_term ht1') (isSmallFor_term ht2') hrest2)
          · -- ulift
            rename_i u v U
            have hUL : isSmallTerm (.ulift u v U) = true := by
              simpa [isSmallDefEqTy, isSortType1, isSmallTy] using htyWSmall
            simp only [isSmallTerm, Bool.and_eq_true] at hUL
            have ht1' : isSmallTerm t1 = true := by
              rcases ht1 with h1 | ⟨s, hs, _⟩
              · exact h1
              · exact False.elim (parRedStar_ulift_not_sort_ex (parRedStar_not_sort_of_whnf_nonSort hrTy hs))
            have ht2' : isSmallTerm t2 = true := by
              rcases ht2 with h2 | ⟨s, hs, _⟩
              · exact h2
              · exact False.elim (parRedStar_ulift_not_sort_ex (parRedStar_not_sort_of_whnf_nonSort hrTy hs))
            exact .etaULift (ihEq Γ _ _ U hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty hUL.2))
              (isSmallFor_term (by simp [isSmallTerm, hUL.1.1, hUL.1.2, hUL.2, ht1']))
              (isSmallFor_term (by simp [isSmallTerm, hUL.1.1, hUL.1.2, hUL.2, ht2'])) hrest)
          · exact .etaUnit t1 t2
          · exact .etaEmpty t1 t2
          · next hne1 hne2 hne3 hne4 hne5 =>
            clear hne1 hne2 hne3 hne4 hne5
            rcases bind_ok hrest with ⟨w1, hw1, hrest2⟩
            rcases bind_ok hrest2 with ⟨w2, hw2, hrest3⟩
            have hr1 := whnf_sound fuel Env.empty t1 w1 hw1
            have hr2 := whnf_sound fuel Env.empty t2 w2 hw2
            have hw1Ty : isSmallTy w1 = true := isSmallTy_parRedStar hr1 (isSmallFor_to_ty ht1)
            have hw2Ty : isSmallTy w2 = true := isSmallTy_parRedStar hr2 (isSmallFor_to_ty ht2)
            refine .redL hr1 (.redR hr2 ?_)
            split at hrest3
            · rename_i heq; subst heq; exact .refl Γ w1 _
            · rename_i hne_w; clear hne_w
              split at hrest3
              · -- bool
                split at hrest3
                · exact .btrueEq Γ
                · exact .bfalseEq Γ
                · split at hrest3
                  · rename_i T hneu
                    obtain ⟨hn1, hn2⟩ := isSmallTerm_of_neu_ok hw1Ty hw2Ty hneu
                    exact .neu (ihNeu Γ _ _ T hΓ hn1 hn2 hneu).1
                  · cases hrest3
                  · cases hrest3
              · -- wType u A0 B0
                next u A0 B0 =>
                have hW : isSmallTerm (.wType u A0 B0) = true := by
                  simpa [isSmallDefEqTy, isSortType1, isSmallTy] using htyWSmall
                simp only [isSmallTerm, Bool.and_eq_true] at hW
                split at hrest3
                · -- sup / sup
                  next u1 aTy1 bTy1 a1 f1 u2 aTy2 bTy2 a2 f2 =>
                  simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at hw1Ty hw2Ty
                  rcases bind_ok hrest3 with ⟨okA, hokA, hrest4⟩
                  cases okA with
                  | false => simp [Pure.pure, Except.pure] at hrest4
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest4
                    have hsu : isSmallSort0 (.type u) = true := by simpa [isSmallSort0, isLevel0] using hW.1.1
                    have hWsh : isSmallTerm ((Term.wType u A0 B0).shift 1 0) = true :=
                      isSmallTerm_shift 1 0 (by simp [isSmallTerm, hW.1.1, hW.1.2, hW.2])
                    have hfTy : isSmallTy (.pi "_" (.type u) (.type u) (.app B0 a1) ((Term.wType u A0 B0).shift 1 0)) = true := by
                      simp [isSmallTy, isSmallTerm, hsu, isSmallSort0_to_1 hsu, hW.2, hw1Ty.1.2, isSmallTerm_to_ty hWsh]
                    exact .supEq
                      (ihEq Γ a1 a2 A0 hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty hW.1.2))
                        (isSmallFor_term hw1Ty.1.2) (isSmallFor_term hw2Ty.1.2) hokA)
                      (ihEq Γ f1 f2 _ hΓ (isSmallTy_to_defEqTy hfTy)
                        (isSmallFor_term hw1Ty.2) (isSmallFor_term hw2Ty.2) hrest4)
                · split at hrest3
                  · rename_i T hneu
                    obtain ⟨hn1, hn2⟩ := isSmallTerm_of_neu_ok hw1Ty hw2Ty hneu
                    exact .neu (ihNeu Γ _ _ T hΓ hn1 hn2 hneu).1
                  · cases hrest3
                  · cases hrest3
              · -- quot _ A0 _ _
                next u A0 R0 E0 =>
                have hQ : isSmallTerm (.quot u A0 R0 E0) = true := by
                  simpa [isSmallDefEqTy, isSortType1, isSmallTy] using htyWSmall
                simp only [isSmallTerm, Bool.and_eq_true] at hQ
                split at hrest3
                · -- quotMk / quotMk
                  next u1 ty1 r1 e1 a1 u2 ty2 r2 e2 a2 =>
                  simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at hw1Ty hw2Ty
                  exact .quotMkEq (ihEq Γ a1 a2 A0 hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty hQ.1.1.2))
                    (isSmallFor_term hw1Ty.2) (isSmallFor_term hw2Ty.2) hrest3)
                · split at hrest3
                  · rename_i T hneu
                    obtain ⟨hn1, hn2⟩ := isSmallTerm_of_neu_ok hw1Ty hw2Ty hneu
                    exact .neu (ihNeu Γ _ _ T hΓ hn1 hn2 hneu).1
                  · cases hrest3
                  · cases hrest3
              · -- sort s
                next sSort =>
                split at hrest3
                · -- sort / sort
                  injection hrest3 with h3; exact .sortEq h3
                · -- ulift / ulift
                  next u1 v1 A1 u2 v2 A2 =>
                  simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at hw1Ty hw2Ty
                  split at hrest3
                  · rename_i hc; simp only [Bool.and_eq_true] at hc
                    have hsu : isSmallSort1 (.type u1) = true :=
                      isSmallSort0_to_1 (by simpa [isSmallSort0, isLevel0] using hw1Ty.1.1)
                    exact .uliftEq hc.1 hc.2
                      (ihEq Γ A1 A2 (.sort (.type u1)) hΓ (isSmallSort1_defEqTy_sort hsu)
                        (isSmallFor_sort (isSmallTerm_to_ty hw1Ty.2))
                        (isSmallFor_sort (isSmallTerm_to_ty hw2Ty.2)) hrest3)
                  · cases hrest3
                · -- pi / pi
                  next nm1 ds1 cs1 A1 B1 nm2 ds2 cs2 A2 B2 =>
                  simp only [isSmallTy, Bool.and_eq_true, Bool.or_eq_true] at hw1Ty hw2Ty
                  split at hrest3
                  · rename_i hc; simp only [Bool.and_eq_true] at hc
                    have hds1 : isSmallSort1 ds1 = true := by
                      rcases hw1Ty.1.1 with ⟨h0, _⟩ | h1
                      · exact isSmallSort0_to_1 h0
                      · cases ds1 with | sprop => cases h1 | type l =>
                        have hl : level0 l = 1 := (isLevel1_iff l).mp (Bool.and_eq_true _ _ |>.mp h1).1
                        simp [isSmallSort1, hl]
                    have hA1dom : isSmallDom A1 = true := by
                      rcases hw1Ty.1.1 with ⟨_, hA⟩ | h1
                      · exact isSmallTerm_to_dom hA
                      · cases ds1 with | sprop => cases h1 | type _ => exact isSortType0_to_dom (Bool.and_eq_true _ _ |>.mp h1).2
                    have hA2dom : isSmallDom A2 = true := by
                      rcases hw2Ty.1.1 with ⟨_, hA⟩ | h1
                      · exact isSmallTerm_to_dom hA
                      · cases ds2 with | sprop => cases h1 | type _ => exact isSortType0_to_dom (Bool.and_eq_true _ _ |>.mp h1).2
                    rcases bind_ok hrest3 with ⟨okA, hokA, hrest4⟩
                    cases okA with
                    | false => simp [Pure.pure, Except.pure] at hrest4
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest4
                      exact .piEq hc.1 hc.2
                        (ihEq Γ A1 A2 (.sort ds1) hΓ (isSmallSort1_defEqTy_sort hds1)
                          (isSmallFor_sort (isSmallDom_to_ty hA1dom))
                          (isSmallFor_sort (isSmallDom_to_ty hA2dom)) hokA)
                        (ihEq (A1 :: Γ) B1 B2 (.sort cs1) (isSmallCtx_cons hA1dom hΓ)
                          (isSmallSort1_defEqTy_sort hw1Ty.1.2)
                          (isSmallFor_sort hw1Ty.2) (isSmallFor_sort hw2Ty.2) hrest4)
                  · cases hrest3
                · -- sigma / sigma
                  next nm1 fs1 ss1 A1 B1 nm2 fs2 ss2 A2 B2 =>
                  simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at hw1Ty hw2Ty
                  split at hrest3
                  · rename_i hc; simp only [Bool.and_eq_true] at hc
                    rcases bind_ok hrest3 with ⟨okA, hokA, hrest4⟩
                    cases okA with
                    | false => simp [Pure.pure, Except.pure] at hrest4
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest4
                      exact .sigmaEq hc.1 hc.2
                        (ihEq Γ A1 A2 (.sort fs1) hΓ (isSmallSort1_defEqTy_sort (isSmallSort0_to_1 hw1Ty.1.1.1))
                          (isSmallFor_sort (isSmallTerm_to_ty hw1Ty.1.2))
                          (isSmallFor_sort (isSmallTerm_to_ty hw2Ty.1.2)) hokA)
                        (ihEq (A1 :: Γ) B1 B2 (.sort ss1) (isSmallCtx_cons (isSmallTerm_to_dom hw1Ty.1.2) hΓ)
                          (isSmallSort1_defEqTy_sort (isSmallSort0_to_1 hw1Ty.1.1.2))
                          (isSmallFor_sort (isSmallTerm_to_ty hw1Ty.2))
                          (isSmallFor_sort (isSmallTerm_to_ty hw2Ty.2)) hrest4)
                  · cases hrest3
                · exact .unitSEq Γ sSort
                · exact .emptySEq Γ sSort
                · exact .unitEq Γ sSort
                · exact .emptyEq Γ sSort
                · exact .boolEq Γ sSort
                · -- wType / wType
                  next u1 A1 B1 u2 A2 B2 =>
                  simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at hw1Ty hw2Ty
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
                      have hBTy : isSmallTy (.pi "_" (.type u1) (.type (.succ u1)) A1 (.sort (.type u1))) = true := by
                        simp [isSmallTy, hsu0, hw1Ty.1.2, hsu1, hw1Ty.1.1]
                      exact .wTypeEq hu
                        (ihEq Γ A1 A2 (.sort (.type u1)) hΓ (isSmallSort1_defEqTy_sort (isSmallSort0_to_1 hsu0))
                          (isSmallFor_sort (isSmallTerm_to_ty hw1Ty.1.2))
                          (isSmallFor_sort (isSmallTerm_to_ty hw2Ty.1.2)) hokA)
                        (ihEq Γ B1 B2 _ hΓ (isSmallTy_to_defEqTy hBTy)
                          (isSmallFor_term hw1Ty.2) (isSmallFor_term hw2Ty.2) hrest4)
                  · cases hrest3
                · -- quot / quot
                  next u1 A1 R1 E1 u2 A2 R2 E2 =>
                  simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at hw1Ty hw2Ty
                  split at hrest3
                  · rename_i hu
                    rcases bind_ok hrest3 with ⟨okA, hokA, hrest4⟩
                    cases okA with
                    | false => simp [Pure.pure, Except.pure] at hrest4
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest4
                      have hu0 : level0 u1 = 0 := (isLevel0_iff u1).mp hw1Ty.1.1.1
                      have hsu0 : isSmallSort0 (.type u1) = true := by simp [isSmallSort0, hu0]
                      have hRTy : isSmallTy (.pi "_" (.type u1) (.type u1) A1
                          (.pi "_" (.type u1) (.type .zero) (A1.shift 1 0) (.sort .sprop))) = true := by
                        simp [isSmallTy, isSmallTerm, hsu0, isSmallSort0_to_1 hsu0, isSmallSort1_type0,
                          hw1Ty.1.1.2, isSmallTerm_shift 1 0 hw1Ty.1.1.2]
                      exact .quotEq hu
                        (ihEq Γ A1 A2 (.sort (.type u1)) hΓ (isSmallSort1_defEqTy_sort (isSmallSort0_to_1 hsu0))
                          (isSmallFor_sort (isSmallTerm_to_ty hw1Ty.1.1.2))
                          (isSmallFor_sort (isSmallTerm_to_ty hw2Ty.1.1.2)) hokA)
                        (ihEq Γ R1 R2 _ hΓ (isSmallTy_to_defEqTy hRTy)
                          (isSmallFor_term hw1Ty.1.2) (isSmallFor_term hw2Ty.1.2) hrest4)
                  · cases hrest3
                · -- obsEq / obsEq
                  next s1 A1 l1 r1 s2 A2 l2 r2 =>
                  simp only [isSmallTy, isSmallTerm, Bool.and_eq_true, Bool.or_eq_true] at hw1Ty hw2Ty
                  split at hrest3
                  · rename_i hs
                    have hs1 : isSmallSort1 s1 = true := by
                      rcases hw1Ty.1.1 with ⟨h0, _⟩ | h1
                      · exact isSmallSort0_to_1 h0
                      · cases s1 with | sprop => cases h1 | type l =>
                        have hl : level0 l = 1 := (isLevel1_iff l).mp (Bool.and_eq_true _ _ |>.mp h1).1
                        simp [isSmallSort1, hl]
                    have hA1ty : isSmallTy A1 = true := by
                      rcases hw1Ty.1.1 with ⟨_, hA⟩ | h1
                      · exact isSmallTerm_to_ty hA
                      · cases s1 with | sprop => cases h1 | type _ => exact isSmallDom_to_ty (isSortType0_to_dom (Bool.and_eq_true _ _ |>.mp h1).2)
                    have hA2ty : isSmallTy A2 = true := by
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
                        exact .obsEqCong hs
                          (ihEq Γ A1 A2 (.sort s1) hΓ (isSmallSort1_defEqTy_sort hs1)
                            (isSmallFor_sort hA1ty) (isSmallFor_sort hA2ty) hokA)
                          (ihEq Γ l1 l2 A1 hΓ (isSmallTy_to_defEqTy hA1ty)
                            (isSmallFor_term hw1Ty.1.2) (isSmallFor_term hw2Ty.1.2) hokL)
                          (ihEq Γ r1 r2 A1 hΓ (isSmallTy_to_defEqTy hA1ty)
                            (isSmallFor_term hw1Ty.2) (isSmallFor_term hw2Ty.2) hrest5)
                  · cases hrest3
                · -- sort fallback neutral
                  split at hrest3
                  · rename_i T hneu
                    obtain ⟨hn1, hn2⟩ := isSmallTerm_of_neu_ok hw1Ty hw2Ty hneu
                    exact .neu (ihNeu Γ _ _ T hΓ hn1 hn2 hneu).1
                  · cases hrest3
                  · cases hrest3
              · -- fallback neutral
                split at hrest3
                · rename_i T hneu
                  obtain ⟨hn1, hn2⟩ := isSmallTerm_of_neu_ok hw1Ty hw2Ty hneu
                  exact .neu (ihNeu Γ _ _ T hΓ hn1 hn2 hneu).1
                · cases hrest3
                · cases hrest3
    · -- 2. `isDefEqNeu`
      intro Γ n1 n2 T hΓ hn1 hn2 h
      unfold Check.isDefEqNeu at h
      split at h
      · -- var
        rename_i i1 i2
        split at h
        · rename_i hi; have heq := beq_iff_eq.mp hi; subst heq
          split at h
          · rename_i A hlk; injection h with h; subst h
            exact ⟨.var hlk, isSmallDom_to_ty (isSmallDom_shift (i1 + 1) 0 (isSmallCtx_lookup hΓ hlk))⟩
          · cases h
        · cases h
      · -- const
        simp [isSmallTerm] at hn1
      · -- app
        rename_i f1 a1 f2 a2
        simp only [isSmallTerm, Bool.and_eq_true] at hn1 hn2
        rcases bind_ok h with ⟨fTy, hfTy, h1⟩
        rcases bind_ok h1 with ⟨fTyW, hfTyW, h2⟩
        obtain ⟨hfNeu, hfTySmall⟩ := ihNeu Γ f1 f2 fTy hΓ hn1.1 hn2.1 hfTy
        have hrF := whnf_sound fuel Env.empty fTy fTyW hfTyW
        have hfTyWSmall : isSmallTy fTyW = true := isSmallTy_parRedStar hrF hfTySmall
        cases fTyW with
        | pi nm ds cs D C =>
          simp only [isSmallTy, Bool.and_eq_true, Bool.or_eq_true] at hfTyWSmall
          have hDty : isSmallTy D = true := by
            rcases hfTyWSmall.1.1 with ⟨_, hD⟩ | h1'
            · exact isSmallTerm_to_ty hD
            · cases ds with | sprop => cases h1' | type _ => exact isSmallDom_to_ty (isSortType0_to_dom (Bool.and_eq_true _ _ |>.mp h1').2)
          rcases bind_ok h2 with ⟨okA, hokA, h3⟩
          cases okA with
          | false => simp at h3
          | true =>
            injection h3 with h3; subst h3
            exact ⟨.app hfNeu hrF (ihEq Γ a1 a2 D hΓ (isSmallTy_to_defEqTy hDty)
              (isSmallFor_term hn1.2) (isSmallFor_term hn2.2) hokA),
              isSmallTy_subst 0 hfTyWSmall.2 hn1.2⟩
        | _ => cases h2
      · -- fst
        rename_i p1 p2
        rcases bind_ok h with ⟨pTy, hpTy, h1⟩
        rcases bind_ok h1 with ⟨pTyW, hpTyW, h2⟩
        obtain ⟨hpNeu, hpTySmall⟩ := ihNeu Γ p1 p2 pTy hΓ hn1 hn2 hpTy
        have hrP := whnf_sound fuel Env.empty pTy pTyW hpTyW
        have hpTyWSmall : isSmallTy pTyW = true := isSmallTy_parRedStar hrP hpTySmall
        cases pTyW with
        | sigma nm fs ss F S =>
          simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at hpTyWSmall
          injection h2 with h2; subst h2
          exact ⟨.fst hpNeu hrP, isSmallTerm_to_ty hpTyWSmall.1.2⟩
        | _ => cases h2
      · -- snd
        rename_i p1 p2
        rcases bind_ok h with ⟨pTy, hpTy, h1⟩
        rcases bind_ok h1 with ⟨pTyW, hpTyW, h2⟩
        obtain ⟨hpNeu, hpTySmall⟩ := ihNeu Γ p1 p2 pTy hΓ hn1 hn2 hpTy
        have hrP := whnf_sound fuel Env.empty pTy pTyW hpTyW
        have hpTyWSmall : isSmallTy pTyW = true := isSmallTy_parRedStar hrP hpTySmall
        cases pTyW with
        | sigma nm fs ss F S =>
          simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at hpTyWSmall
          injection h2 with h2; subst h2
          exact ⟨.snd hpNeu hrP, isSmallTerm_to_ty (isSmallTerm_subst 0 hpTyWSmall.2 hn1)⟩
        | _ => cases h2
      · -- uliftDown
        rename_i u1 v1 A1 x1 u2 v2 A2 x2
        simp only [isSmallTerm, Bool.and_eq_true] at hn1 hn2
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
            exact ⟨.uliftDown hc.1 hc.2
              (ihEq Γ A1 A2 (.sort (.type u1)) hΓ (isSmallSort1_defEqTy_sort hsu)
                (isSmallFor_sort (isSmallTerm_to_ty hn1.1.2))
                (isSmallFor_sort (isSmallTerm_to_ty hn2.1.2)) hokA)
              (.neu (ihNeu Γ x1 x2 xTy hΓ hn1.2 hn2.2 hx).1),
              isSmallTerm_to_ty hn1.1.2⟩
        · cases h
      · -- exfalso
        rename_i A1 p1 A2 p2
        simp only [isSmallTerm, Bool.and_eq_true] at hn1 hn2
        rcases bind_ok h with ⟨s, hs, h1⟩
        rcases bind_ok h1 with ⟨okA, hokA, h2⟩
        cases okA with
        | false => simp at h2
        | true =>
          injection h2 with h2; subst h2
          obtain ⟨hA1, hs1, _⟩ := ihTy Γ A1 s hΓ (isSmallTerm_to_ty hn1.1) hs
          exact ⟨.exfalso hA1 (ihEq Γ A1 A2 (.sort s) hΓ
            (isSmallSort1_defEqTy_sort ((isSmallSort1_iff s).mpr hs1))
            (isSmallFor_sort (isSmallTerm_to_ty hn1.1))
            (isSmallFor_sort (isSmallTerm_to_ty hn2.1)) hokA),
            isSmallTerm_to_ty hn1.1⟩
      · -- unitRec
        rename_i ms1 m1 o1 s1 ms2 m2 o2 s2
        simp only [isSmallTerm, Bool.and_eq_true] at hn1 hn2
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
          have hmTy : isSmallTy (.pi "_" .type0 ms1.sortOf .unit (.sort ms1)) = true := by
            simp [isSmallTy, isSmallTerm, isSmallSort0_type0,
              isSmallSort0_sortOf_is1 hn1.1.1.1, isSmallSort0_ty_sort hn1.1.1.1]
          exact ⟨.unitRec hms
            (ihEq Γ m1 m2 _ hΓ (isSmallTy_to_defEqTy hmTy) (isSmallFor_term hn1.1.1.2) (isSmallFor_term hn2.1.1.2) hokM)
            (ihEq Γ o1 o2 _ hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty (by simp [isSmallTerm, hn1.1.1.2])))
              (isSmallFor_term hn1.1.2) (isSmallFor_term hn2.1.2) hokO)
            (ihEq Γ s1 s2 .unit hΓ rfl (isSmallFor_term hn1.2) (isSmallFor_term hn2.2) hokS),
            isSmallTerm_to_ty (by simp [isSmallTerm, hn1.1.1.2, hn1.2])⟩
        · cases h
      · -- emptyRec
        rename_i ms1 m1 s1 ms2 m2 s2
        simp only [isSmallTerm, Bool.and_eq_true] at hn1 hn2
        split at h
        · rename_i hms
          rcases bind_ok h with ⟨okM, hokM, h1⟩
          cases okM with | false => simp at h1 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
          rcases bind_ok h1 with ⟨okS, hokS, h2⟩
          cases okS with | false => simp at h2 | true =>
          injection h2 with h2; subst h2
          have hmTy : isSmallTy (.pi "_" .type0 ms1.sortOf .empty (.sort ms1)) = true := by
            simp [isSmallTy, isSmallTerm, isSmallSort0_type0,
              isSmallSort0_sortOf_is1 hn1.1.1, isSmallSort0_ty_sort hn1.1.1]
          exact ⟨.emptyRec hms
            (ihEq Γ m1 m2 _ hΓ (isSmallTy_to_defEqTy hmTy) (isSmallFor_term hn1.1.2) (isSmallFor_term hn2.1.2) hokM)
            (ihEq Γ s1 s2 .empty hΓ rfl (isSmallFor_term hn1.2) (isSmallFor_term hn2.2) hokS),
            isSmallTerm_to_ty (by simp [isSmallTerm, hn1.1.2, hn1.2])⟩
        · cases h
      · -- boolRec
        rename_i ms1 m1 t1' f1' s1 ms2 m2 t2' f2' s2
        simp only [isSmallTerm, Bool.and_eq_true] at hn1 hn2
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
          have hmTy : isSmallTy (.pi "_" .type0 ms1.sortOf .bool (.sort ms1)) = true := by
            simp [isSmallTy, isSmallTerm, isSmallSort0_type0,
              isSmallSort0_sortOf_is1 hn1.1.1.1.1, isSmallSort0_ty_sort hn1.1.1.1.1]
          exact ⟨.boolRec ((isSmallSort0_iff ms1).mp hn1.1.1.1.1) hms
            (ihEq Γ m1 m2 _ hΓ (isSmallTy_to_defEqTy hmTy) (isSmallFor_term hn1.1.1.1.2) (isSmallFor_term hn2.1.1.1.2) hokM)
            (ihEq Γ t1' t2' _ hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty (by simp [isSmallTerm, hn1.1.1.1.2])))
              (isSmallFor_term hn1.1.1.2) (isSmallFor_term hn2.1.1.2) hokT)
            (ihEq Γ f1' f2' _ hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty (by simp [isSmallTerm, hn1.1.1.1.2])))
              (isSmallFor_term hn1.1.2) (isSmallFor_term hn2.1.2) hokF)
            (ihEq Γ s1 s2 .bool hΓ rfl (isSmallFor_term hn1.2) (isSmallFor_term hn2.2) hokS),
            isSmallTerm_to_ty (by simp [isSmallTerm, hn1.1.1.1.2, hn1.2])⟩
        · cases h
      · -- wRec
        rename_i u1 A1 B1 ms1 m1 st1 sc1 u2 A2 B2 ms2 m2 st2 sc2
        simp only [isSmallTerm, Bool.and_eq_true] at hn1 hn2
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
          have hBTy : isSmallTy (.pi "_" (.type u1) (.type (.succ u1)) A1 (.sort (.type u1))) = true := by
            simp [isSmallTy, hsu0, hn1.1.1.1.1.2, hsu1, hn1.1.1.1.1.1.1]
          have hW1 : isSmallTerm (.wType u1 A1 B1) = true := by
            simp [isSmallTerm, hn1.1.1.1.1.1.1, hn1.1.1.1.1.2, hn1.1.1.1.2]
          have hmTy : isSmallTy (.pi "_" (.type u1) ms1.sortOf (.wType u1 A1 B1) (.sort ms1)) = true := by
            simp [isSmallTy, hsu0, hW1, isSmallSort0_sortOf_is1 hn1.1.1.1.1.1.2, isSmallSort0_ty_sort hn1.1.1.1.1.1.2]
          have hStTy : isSmallTerm (Term.wStepType u1 A1 B1 ms1 m1) = true :=
            isSmallTerm_wStepType hn1.1.1.1.1.1.1 hn1.1.1.1.1.1.2 hn1.1.1.1.1.2 hn1.1.1.1.2 hn1.1.1.2
          exact ⟨.wRec hc.1 hc.2
            (ihEq Γ A1 A2 (.sort (.type u1)) hΓ (isSmallSort1_defEqTy_sort (isSmallSort0_to_1 hsu0))
              (isSmallFor_sort (isSmallTerm_to_ty hn1.1.1.1.1.2))
              (isSmallFor_sort (isSmallTerm_to_ty hn2.1.1.1.1.2)) hokA)
            (ihEq Γ B1 B2 _ hΓ (isSmallTy_to_defEqTy hBTy) (isSmallFor_term hn1.1.1.1.2) (isSmallFor_term hn2.1.1.1.2) hokB)
            (ihEq Γ m1 m2 _ hΓ (isSmallTy_to_defEqTy hmTy) (isSmallFor_term hn1.1.1.2) (isSmallFor_term hn2.1.1.2) hokM)
            (ihEq Γ st1 st2 _ hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty hStTy)) (isSmallFor_term hn1.1.2) (isSmallFor_term hn2.1.2) hokSt)
            (ihEq Γ sc1 sc2 _ hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty hW1)) (isSmallFor_term hn1.2) (isSmallFor_term hn2.2) hokSc),
            isSmallTerm_to_ty (by simp [isSmallTerm, hn1.1.1.2, hn1.2])⟩
        · cases h
      · -- quotRec
        rename_i u1 A1 R1 E1 ms1 m1 o1 rp1 sc1 u2 A2 R2 E2 ms2 m2 o2 rp2 sc2
        simp only [isSmallTerm, Bool.and_eq_true] at hn1 hn2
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
          have hRTy : isSmallTy (.pi "_" (.type u1) (.type u1) A1
              (.pi "_" (.type u1) (.type .zero) (A1.shift 1 0) (.sort .sprop))) = true := by
            simp [isSmallTy, isSmallTerm, hsu0, isSmallSort0_to_1 hsu0, isSmallSort1_type0,
              hn1.1.1.1.1.1.1.2, isSmallTerm_shift 1 0 hn1.1.1.1.1.1.1.2]
          have hQ1 : isSmallTerm (.quot u1 A1 R1 E1) = true := by
            simp [isSmallTerm, hn1.1.1.1.1.1.1.1.1, hn1.1.1.1.1.1.1.2, hn1.1.1.1.1.1.2, hn1.1.1.1.1.2]
          have hmTy : isSmallTy (.pi "_" (.type u1) ms1.sortOf (.quot u1 A1 R1 E1) (.sort ms1)) = true := by
            simp [isSmallTy, hsu0, hQ1, isSmallSort0_sortOf_is1 hn1.1.1.1.1.1.1.1.2,
              isSmallSort0_ty_sort hn1.1.1.1.1.1.1.1.2]
          have hOTy : isSmallTerm (Term.quotOnMkType u1 A1 R1 E1 ms1 m1) = true :=
            isSmallTerm_quotOnMkType hn1.1.1.1.1.1.1.1.1 hn1.1.1.1.1.1.1.1.2
              hn1.1.1.1.1.1.1.2 hn1.1.1.1.1.1.2 hn1.1.1.1.1.2 hn1.1.1.1.2
          exact ⟨.quotRec hc.1 hc.2
            (ihEq Γ A1 A2 (.sort (.type u1)) hΓ (isSmallSort1_defEqTy_sort (isSmallSort0_to_1 hsu0))
              (isSmallFor_sort (isSmallTerm_to_ty hn1.1.1.1.1.1.1.2))
              (isSmallFor_sort (isSmallTerm_to_ty hn2.1.1.1.1.1.1.2)) hokA)
            (ihEq Γ R1 R2 _ hΓ (isSmallTy_to_defEqTy hRTy)
              (isSmallFor_term hn1.1.1.1.1.1.2) (isSmallFor_term hn2.1.1.1.1.1.2) hokR)
            (ihEq Γ m1 m2 _ hΓ (isSmallTy_to_defEqTy hmTy)
              (isSmallFor_term hn1.1.1.1.2) (isSmallFor_term hn2.1.1.1.2) hokM)
            (ihEq Γ o1 o2 _ hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty hOTy))
              (isSmallFor_term hn1.1.1.2) (isSmallFor_term hn2.1.1.2) hokO)
            (ihEq Γ sc1 sc2 _ hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty hQ1))
              (isSmallFor_term hn1.2) (isSmallFor_term hn2.2) hokSc),
            isSmallTerm_to_ty (by simp [isSmallTerm, hn1.1.1.1.2, hn1.2])⟩
        · cases h
      · -- cast
        rename_i u1 F1 T1 eq1 v1 u2 F2 T2 eq2 v2
        simp only [isSmallTerm, Bool.and_eq_true] at hn1 hn2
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
          exact ⟨.cast hu
            (ihEq Γ F1 F2 (.sort (.type u1)) hΓ (isSmallSort1_defEqTy_sort hsu)
              (isSmallFor_sort (isSmallTerm_to_ty hn1.1.1.1.2))
              (isSmallFor_sort (isSmallTerm_to_ty hn2.1.1.1.2)) hokF)
            (ihEq Γ T1 T2 (.sort (.type u1)) hΓ (isSmallSort1_defEqTy_sort hsu)
              (isSmallFor_sort (isSmallTerm_to_ty hn1.1.1.2))
              (isSmallFor_sort (isSmallTerm_to_ty hn2.1.1.2)) hokT)
            (ihEq Γ v1 v2 F1 hΓ (isSmallTy_to_defEqTy (isSmallTerm_to_ty hn1.1.1.1.2))
              (isSmallFor_term hn1.2) (isSmallFor_term hn2.2) hokV),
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
      have hr := whnf_sound fuel Env.empty ty tyW htyW
      cases tyW with
      | sort s' =>
        injection h2 with h2; subst h2
        have hSmallS : isSmallDefEqTy (.sort s') = true := isSmallDefEqTy_parRedStar hr htyDefEq
        have hs1 : SmallSort1 s' := by
          cases s' with
          | sprop => exact Or.inl rfl
          | type l =>
            simp only [isSmallDefEqTy, isSmallTy, isSortType1, isLevel0,
              Bool.or_eq_true, beq_iff_eq] at hSmallS
            rcases hSmallS with h0 | h1
            · exact Or.inr ⟨l, rfl, by omega⟩
            · exact Or.inr ⟨l, rfl, by omega⟩
        refine ⟨.convRed hInf hr, hs1, fun hAt => ?_⟩
        have hTyS : isSmallTy (.sort s') = true := isSmallTy_parRedStar hr (htySmallOfTerm hAt)
        cases s' with
        | sprop => exact Or.inl rfl
        | type l =>
          simp only [isSmallTy, isLevel0, beq_iff_eq] at hTyS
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
        simp only [isSmallDefEqTy, Bool.or_eq_true] at hA
        rcases hA with hAty | hA1
        · obtain ⟨hATy, hs1, _⟩ := ihTy Γ A s hΓ hAty hs
          simp only [isSmallDefEqTy, Bool.or_eq_true] at hInfDefEq
          rcases hInfDefEq with hInfTy | hInf1
          · have hDefEq : DefEqSmall Γ inferred A (.sort s) :=
              ihEq Γ inferred A (.sort s) hΓ (isSmallSort1_defEqTy_sort ((isSmallSort1_iff s).mpr hs1))
                (isSmallFor_sort hInfTy) (isSmallFor_sort hAty) hok
            exact HasTypeSmall.convSmall hs1 (isSmallTy_not_sort_type1 hInfTy) hInf hATy hDefEq
          · cases inferred with
            | sort sInf =>
              cases sInf with
              | sprop => simp [isSortType1] at hInf1
              | type l1 =>
                have hl1 : level0 l1 = 1 := (isLevel1_iff l1).mp hInf1
                obtain ⟨s2, hr2, heq2⟩ := isDefEq_sort_left_inv hok
                cases s2 with
                | sprop => simp [USort.eqv] at heq2
                | type l2 =>
                  have hl2 : level0 l2 = 1 := by
                    have hlv := (Level.eqv_iff_eval l1 l2).mp heq2 (fun _ => 0)
                    simp only [level0] at hl1 ⊢
                    omega
                  exact absurd hr2 (isSmallTy_not_sort_type1 hAty l2 hl2)
            | _ => simp [isSortType1] at hInf1
        · -- `A = .sort (.type l1)` with `level0 l1 = 1`
          cases A with
          | sort sA =>
            cases sA with
            | sprop => simp [isSortType1] at hA1
            | type l1 =>
              obtain ⟨s1, hr1, heq1⟩ := isDefEq_sort_right_inv hok
              have hSmallS1 : isSmallDefEqTy (.sort s1) = true := isSmallDefEqTy_parRedStar hr1 hInfDefEq
              have hs1 : SmallSort1 s1 := by
                cases s1 with
                | sprop => exact Or.inl rfl
                | type l =>
                  simp only [isSmallDefEqTy, isSmallTy, isSortType1, isLevel0,
                    Bool.or_eq_true, beq_iff_eq] at hSmallS1
                  rcases hSmallS1 with h0 | h1' <;> exact Or.inr ⟨l, rfl, by omega⟩
              exact .convSortEqv hs1 heq1 (.convRed hInf hr1)
          | _ => simp [isSortType1] at hA1
    · -- 5. `infer`
      intro Γ t A hΓ ht h
      unfold Check.infer at h
      cases t with
      | var ix =>
        dsimp only at h
        split at h
        · rename_i D hlk; injection h with h; subst h
          have hD := isSmallDom_to_ty (isSmallDom_shift (ix + 1) 0 (isSmallCtx_lookup hΓ hlk))
          exact ⟨.var hlk, isSmallTy_to_defEqTy hD, fun _ => hD⟩
        · cases h
      | const _ _ => simp [isSmallTy, isSmallTerm] at ht
      | sort s =>
        dsimp only at h; injection h with h; subst h
        cases s with
        | sprop => exact ⟨.sort Γ (Or.inl rfl), rfl, fun _ => rfl⟩
        | type l =>
          have hl0 : level0 l = 0 := (isLevel0_iff l).mp ht
          have h1 : isSortType1 (.sort (.type (.succ l))) = true := by
            simp [isSortType1, level0_succ, hl0]
          exact ⟨.sort Γ (Or.inr ⟨l, rfl, hl0⟩), by simp [USort.sortOf, isSmallDefEqTy, h1], fun hst => by cases hst⟩
      | ulift u v U =>
        simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hU, hres⟩
        injection hres with hres; subst hres
        have hu0 : level0 u = 0 := (isLevel0_iff u).mp ht.1.1
        have hv0 : level0 v = 0 := (isLevel0_iff v).mp ht.1.2
        have hmx0 : level0 (Level.mkMax u v) = 0 := by simp [level0_mkMax, hu0, hv0]
        have hT : isSmallTy (.sort (.type (Level.mkMax u v))) = true := by
          simp [isSmallTy, isLevel0, hmx0]
        exact ⟨.ulift hu0 (by omega)
          (ihChk Γ U (.sort (.type u)) hΓ (isSmallTerm_to_ty ht.2)
            (isSmallTy_to_defEqTy (by simp [isSmallTy, ht.1.1])) hU),
          isSmallTy_to_defEqTy hT, fun _ => hT⟩
      | uliftMk u v U x =>
        simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hU, h1⟩
        rcases bind_ok h1 with ⟨_, hx, hres⟩
        injection hres with hres; subst hres
        have hu0 : level0 u = 0 := (isLevel0_iff u).mp ht.1.1.1
        have hv0 : level0 v = 0 := (isLevel0_iff v).mp ht.1.1.2
        have hT : isSmallTy (.ulift u v U) = true := by
          simp [isSmallTy, isSmallTerm, ht.1.1.1, ht.1.1.2, ht.1.2]
        exact ⟨.uliftMk hu0 (by omega)
          (ihChk Γ U (.sort (.type u)) hΓ (isSmallTerm_to_ty ht.1.2)
            (isSmallTy_to_defEqTy (by simp [isSmallTy, ht.1.1.1])) hU)
          (ihChk Γ x U hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty ht.1.2)) hx),
          isSmallTy_to_defEqTy hT, fun _ => hT⟩
      | uliftDown u v U x =>
        simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hU, h1⟩
        rcases bind_ok h1 with ⟨_, hx, hres⟩
        injection hres with hres; subst hres
        have hu0 : level0 u = 0 := (isLevel0_iff u).mp ht.1.1.1
        have hv0 : level0 v = 0 := (isLevel0_iff v).mp ht.1.1.2
        have hUL : isSmallTy (.ulift u v U) = true := by
          simp [isSmallTy, isSmallTerm, ht.1.1.1, ht.1.1.2, ht.1.2]
        exact ⟨.uliftDown hu0 (by omega)
          (ihChk Γ U (.sort (.type u)) hΓ (isSmallTerm_to_ty ht.1.2)
            (isSmallTy_to_defEqTy (by simp [isSmallTy, ht.1.1.1])) hU)
          (ihChk Γ x (.ulift u v U) hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy hUL) hx),
          isSmallTy_to_defEqTy (isSmallTerm_to_ty ht.1.2), fun _ => isSmallTerm_to_ty ht.1.2⟩
      | pi nm ds cs D C =>
        simp only [isSmallTy, Bool.and_eq_true, Bool.or_eq_true] at ht
        rcases bind_ok h with ⟨_, hD, h1⟩
        rcases bind_ok h1 with ⟨_, hC, hres⟩
        injection hres with hres; subst hres
        have hds1 : isSmallSort1 ds = true := by
          rcases ht.1.1 with ⟨h0, _⟩ | h1'
          · exact isSmallSort0_to_1 h0
          · cases ds with | sprop => cases h1' | type l =>
            have hl : level0 l = 1 := (isLevel1_iff l).mp (Bool.and_eq_true _ _ |>.mp h1').1
            simp [isSmallSort1, hl]
        have hDdom : isSmallDom D = true := by
          rcases ht.1.1 with ⟨_, hD0⟩ | h1'
          · exact isSmallTerm_to_dom hD0
          · cases ds with | sprop => cases h1' | type _ => exact isSortType0_to_dom (Bool.and_eq_true _ _ |>.mp h1').2
        have hDomPi : SmallPiDom ds D := by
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
                  exact Or.inr ⟨l, rfl, (isLevel1_iff l).mp h1'.1, Or.inl ⟨l0, .refl _, (isLevel0_iff l0).mp h1'.2⟩⟩
              | _ => simp [isSortType0] at h1'
        refine ⟨.pi hDomPi ((isSmallSort1_iff cs).mp ht.1.2)
          (ihChk Γ D (.sort ds) hΓ (isSmallDom_to_ty hDdom) (isSmallSort1_defEqTy_sort hds1) hD)
          (ihChk (D :: Γ) C (.sort cs) (isSmallCtx_cons hDdom hΓ) ht.2 (isSmallSort1_defEqTy_sort ht.1.2) hC),
          isSmallSort1_defEqTy_sort (isSmallSort1_piSort hds1 ht.1.2), fun hst => ?_⟩
        simp only [isSmallTerm, Bool.and_eq_true] at hst
        exact isSmallSort0_ty_sort (isSmallSort0_piSort hst.1.1.1 hst.1.1.2)
      | lam nm D body =>
        simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨ds, hds, h1⟩
        rcases bind_ok h1 with ⟨B, hB, h2⟩
        rcases bind_ok h2 with ⟨cs, hcs, hres⟩
        injection hres with hres; subst hres
        have hDdom : isSmallDom D = true := ht.1
        obtain ⟨hDT, hds1, hds0OfTerm⟩ := ihTy Γ D ds hΓ (isSmallDom_to_ty hDdom) hds
        have hΓ' : isSmallCtx (D :: Γ) = true := isSmallCtx_cons hDdom hΓ
        obtain ⟨hBodyT, _, hBTy⟩ := ihInf (D :: Γ) body B hΓ' (isSmallTerm_to_ty ht.2) hB
        have hBSmallTy : isSmallTy B = true := hBTy ht.2
        obtain ⟨hBT, hcs1, _⟩ := ihTy (D :: Γ) B cs hΓ' hBSmallTy hcs
        have hDomPi : SmallPiDom ds D := by
          simp only [isSmallDom, Bool.or_eq_true] at hDdom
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
                    exact Or.inr ⟨.succ l0, rfl, by simp [level0_succ, hl0], Or.inl ⟨l0, .refl _, hl0⟩⟩
            | _ => simp [isSortType0] at hD0
        have hPiTy : isSmallTy (.pi nm ds cs D B) = true := by
          simp only [isSmallTy, Bool.and_eq_true, Bool.or_eq_true]
          refine ⟨⟨?_, (isSmallSort1_iff cs).mpr hcs1⟩, hBSmallTy⟩
          simp only [isSmallDom, Bool.or_eq_true] at hDdom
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
        exact ⟨.lam hDomPi hcs1 hDT hBodyT hBT, isSmallTy_to_defEqTy hPiTy, fun _ => hPiTy⟩
      | app f a =>
        simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨fTy, hfTy, h1⟩
        rcases bind_ok h1 with ⟨fTyW, hfTyW, h2⟩
        obtain ⟨hfT, _, hfTyOfTerm⟩ := ihInf Γ f fTy hΓ (isSmallTerm_to_ty ht.1) hfTy
        have hrF := whnf_sound fuel Env.empty fTy fTyW hfTyW
        have hfTyWSmall : isSmallTy fTyW = true := isSmallTy_parRedStar hrF (hfTyOfTerm ht.1)
        cases fTyW with
        | pi nm ds cs D C =>
          simp only [isSmallTy, Bool.and_eq_true, Bool.or_eq_true] at hfTyWSmall
          have hDty : isSmallTy D = true := by
            rcases hfTyWSmall.1.1 with ⟨_, hD⟩ | h1'
            · exact isSmallTerm_to_ty hD
            · cases ds with | sprop => cases h1' | type _ => exact isSmallDom_to_ty (isSortType0_to_dom (Bool.and_eq_true _ _ |>.mp h1').2)
          rcases bind_ok h2 with ⟨_, ha, hres⟩
          injection hres with hres; subst hres
          have hResTy : isSmallTy (C.subst 0 a) = true := isSmallTy_subst 0 hfTyWSmall.2 ht.2
          exact ⟨.app (.convRed hfT hrF) (ihChk Γ a D hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy hDty) ha),
            isSmallTy_to_defEqTy hResTy, fun _ => hResTy⟩
        | _ => cases h2
      | sigma nm fs ss F S =>
        simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hF, h1⟩
        rcases bind_ok h1 with ⟨_, hS, hres⟩
        injection hres with hres; subst hres
        have hSigSort0 : isSmallSort0 (USort.sigmaSort fs ss) = true := isSmallSort0_sigmaSort ht.1.1.1 ht.1.1.2
        have hResTy : isSmallTy (.sort (USort.sigmaSort fs ss)) = true := isSmallSort0_ty_sort hSigSort0
        exact ⟨.sigma ((isSmallSort0_iff fs).mp ht.1.1.1) ((isSmallSort0_iff ss).mp ht.1.1.2)
          (ihChk Γ F (.sort fs) hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy (isSmallSort0_ty_sort ht.1.1.1)) hF)
          (ihChk (F :: Γ) S (.sort ss) (isSmallCtx_cons (isSmallTerm_to_dom ht.1.2) hΓ)
            (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy (isSmallSort0_ty_sort ht.1.1.2)) hS),
          isSmallTy_to_defEqTy hResTy, fun _ => hResTy⟩
      | pair a b sigTy =>
        simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at ht
        cases sigTy with
        | sigma nm fs ss F S =>
          have hSig := ht.2
          simp only [isSmallTerm, Bool.and_eq_true] at hSig
          rcases bind_ok h with ⟨_, hsig, h1⟩
          rcases bind_ok h1 with ⟨_, ha, h2⟩
          rcases bind_ok h2 with ⟨_, hb, hres⟩
          injection hres with hres; subst hres
          have hSigSort0 : isSmallSort0 (USort.sigmaSort fs ss) = true := isSmallSort0_sigmaSort hSig.1.1.1 hSig.1.1.2
          exact ⟨.pair ((isSmallSort0_iff fs).mp hSig.1.1.1) ((isSmallSort0_iff ss).mp hSig.1.1.2)
            (ihChk Γ _ _ hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy (isSmallSort0_ty_sort hSigSort0)) hsig)
            (ihChk Γ a F hΓ (isSmallTerm_to_ty ht.1.1) (isSmallTy_to_defEqTy (isSmallTerm_to_ty hSig.1.2)) ha)
            (ihChk Γ b (S.subst 0 a) hΓ (isSmallTerm_to_ty ht.1.2)
              (isSmallTy_to_defEqTy (isSmallTerm_to_ty (isSmallTerm_subst 0 hSig.2 ht.1.1))) hb),
            isSmallTy_to_defEqTy (isSmallTerm_to_ty ht.2), fun _ => isSmallTerm_to_ty ht.2⟩
        | _ => cases h
      | fst p =>
        rcases bind_ok h with ⟨pTy, hpTy, h1⟩
        rcases bind_ok h1 with ⟨pTyW, hpTyW, h2⟩
        obtain ⟨hpT, _, hpTyOfTerm⟩ := ihInf Γ p pTy hΓ (isSmallTerm_to_ty ht) hpTy
        have hrP := whnf_sound fuel Env.empty pTy pTyW hpTyW
        have hpTyWSmall : isSmallTy pTyW = true := isSmallTy_parRedStar hrP (hpTyOfTerm ht)
        cases pTyW with
        | sigma nm fs ss F S =>
          simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at hpTyWSmall
          injection h2 with h2; subst h2
          exact ⟨.fst (.convRed hpT hrP), isSmallTy_to_defEqTy (isSmallTerm_to_ty hpTyWSmall.1.2),
            fun _ => isSmallTerm_to_ty hpTyWSmall.1.2⟩
        | _ => cases h2
      | snd p =>
        rcases bind_ok h with ⟨pTy, hpTy, h1⟩
        rcases bind_ok h1 with ⟨pTyW, hpTyW, h2⟩
        obtain ⟨hpT, _, hpTyOfTerm⟩ := ihInf Γ p pTy hΓ (isSmallTerm_to_ty ht) hpTy
        have hrP := whnf_sound fuel Env.empty pTy pTyW hpTyW
        have hpTyWSmall : isSmallTy pTyW = true := isSmallTy_parRedStar hrP (hpTyOfTerm ht)
        cases pTyW with
        | sigma nm fs ss F S =>
          simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at hpTyWSmall
          injection h2 with h2; subst h2
          have hSTy := isSmallTerm_to_ty (isSmallTerm_subst 0 hpTyWSmall.2 (show isSmallTerm (.fst p) = true from ht))
          exact ⟨.snd (.convRed hpT hrP), isSmallTy_to_defEqTy hSTy, fun _ => hSTy⟩
        | _ => cases h2
      | unitS => injection h with h; subst h; exact ⟨.unitS Γ, rfl, fun _ => rfl⟩
      | ttS => injection h with h; subst h; exact ⟨.ttS Γ, rfl, fun _ => rfl⟩
      | emptyS => injection h with h; subst h; exact ⟨.emptyS Γ, rfl, fun _ => rfl⟩
      | exfalso T p =>
        simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨s, hs, h1⟩
        rcases bind_ok h1 with ⟨_, hp, hres⟩
        injection hres with hres; subst hres
        obtain ⟨hTT, hs1, _⟩ := ihTy Γ T s hΓ (isSmallTerm_to_ty ht.1) hs
        exact ⟨.exfalso hs1 hTT (ihChk Γ p .emptyS hΓ (isSmallTerm_to_ty ht.2) rfl hp),
          isSmallTy_to_defEqTy (isSmallTerm_to_ty ht.1), fun _ => isSmallTerm_to_ty ht.1⟩
      | unit => injection h with h; subst h; exact ⟨.unit Γ, rfl, fun _ => rfl⟩
      | tt => injection h with h; subst h; exact ⟨.tt Γ, rfl, fun _ => rfl⟩
      | unitRec ms m o sc =>
        simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hm, h1⟩
        rcases bind_ok h1 with ⟨_, ho, h2⟩
        rcases bind_ok h2 with ⟨_, hsc, hres⟩
        injection hres with hres; subst hres
        have hmTy : isSmallTy (.pi "_" .type0 ms.sortOf .unit (.sort ms)) = true := by
          simp [isSmallTy, isSmallTerm, isSmallSort0_type0,
            isSmallSort0_sortOf_is1 ht.1.1.1, isSmallSort0_ty_sort ht.1.1.1]
        have hRes : isSmallTy (.app m sc) = true := isSmallTerm_to_ty (by simp [isSmallTerm, ht.1.1.2, ht.2])
        exact ⟨.unitRec ((isSmallSort0_iff ms).mp ht.1.1.1)
          (ihChk Γ m _ hΓ (isSmallTerm_to_ty ht.1.1.2) (isSmallTy_to_defEqTy hmTy) hm)
          (ihChk Γ o _ hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty (by simp [isSmallTerm, ht.1.1.2]))) ho)
          (ihChk Γ sc .unit hΓ (isSmallTerm_to_ty ht.2) rfl hsc),
          isSmallTy_to_defEqTy hRes, fun _ => hRes⟩
      | empty => injection h with h; subst h; exact ⟨.empty Γ, rfl, fun _ => rfl⟩
      | emptyRec ms m sc =>
        simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hm, h1⟩
        rcases bind_ok h1 with ⟨_, hsc, hres⟩
        injection hres with hres; subst hres
        have hmTy : isSmallTy (.pi "_" .type0 ms.sortOf .empty (.sort ms)) = true := by
          simp [isSmallTy, isSmallTerm, isSmallSort0_type0,
            isSmallSort0_sortOf_is1 ht.1.1, isSmallSort0_ty_sort ht.1.1]
        have hRes : isSmallTy (.app m sc) = true := isSmallTerm_to_ty (by simp [isSmallTerm, ht.1.2, ht.2])
        exact ⟨.emptyRec ((isSmallSort0_iff ms).mp ht.1.1)
          (ihChk Γ m _ hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy hmTy) hm)
          (ihChk Γ sc .empty hΓ (isSmallTerm_to_ty ht.2) rfl hsc),
          isSmallTy_to_defEqTy hRes, fun _ => hRes⟩
      | bool => injection h with h; subst h; exact ⟨.bool Γ, rfl, fun _ => rfl⟩
      | btrue => injection h with h; subst h; exact ⟨.btrue Γ, rfl, fun _ => rfl⟩
      | bfalse => injection h with h; subst h; exact ⟨.bfalse Γ, rfl, fun _ => rfl⟩
      | boolRec ms m onT onF sc =>
        simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hm, h1⟩
        rcases bind_ok h1 with ⟨_, honT, h2⟩
        rcases bind_ok h2 with ⟨_, honF, h3⟩
        rcases bind_ok h3 with ⟨_, hsc, hres⟩
        injection hres with hres; subst hres
        have hmTy : isSmallTy (.pi "_" .type0 ms.sortOf .bool (.sort ms)) = true := by
          simp [isSmallTy, isSmallTerm, isSmallSort0_type0,
            isSmallSort0_sortOf_is1 ht.1.1.1.1, isSmallSort0_ty_sort ht.1.1.1.1]
        have hRes : isSmallTy (.app m sc) = true := isSmallTerm_to_ty (by simp [isSmallTerm, ht.1.1.1.2, ht.2])
        exact ⟨.boolRec ((isSmallSort0_iff ms).mp ht.1.1.1.1)
          (ihChk Γ m _ hΓ (isSmallTerm_to_ty ht.1.1.1.2) (isSmallTy_to_defEqTy hmTy) hm)
          (ihChk Γ onT _ hΓ (isSmallTerm_to_ty ht.1.1.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty (by simp [isSmallTerm, ht.1.1.1.2]))) honT)
          (ihChk Γ onF _ hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty (by simp [isSmallTerm, ht.1.1.1.2]))) honF)
          (ihChk Γ sc .bool hΓ (isSmallTerm_to_ty ht.2) rfl hsc),
          isSmallTy_to_defEqTy hRes, fun _ => hRes⟩
      | wType u aTy bTy =>
        simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, ha, h1⟩
        rcases bind_ok h1 with ⟨_, hb, hres⟩
        injection hres with hres; subst hres
        have hu0 : level0 u = 0 := (isLevel0_iff u).mp ht.1.1
        have hsu0 : isSmallSort0 (.type u) = true := by simp [isSmallSort0, hu0]
        have hsu1 : isSmallSort1 (.type (.succ u)) = true := by simp [isSmallSort1, level0_succ, hu0]
        have hBTy : isSmallTy (.pi "_" (.type u) (.type (.succ u)) aTy (.sort (.type u))) = true := by
          simp [isSmallTy, hsu0, ht.1.2, hsu1, ht.1.1]
        have hRes : isSmallTy (.sort (.type u)) = true := by simp [isSmallTy, ht.1.1]
        exact ⟨.wType hu0
          (ihChk Γ aTy (.sort (.type u)) hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy hRes) ha)
          (ihChk Γ bTy _ hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy hBTy) hb),
          isSmallTy_to_defEqTy hRes, fun _ => hRes⟩
      | sup u aTy bTy a f =>
        simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hw, h1⟩
        rcases bind_ok h1 with ⟨_, ha, h2⟩
        rcases bind_ok h2 with ⟨_, hf, hres⟩
        injection hres with hres; subst hres
        have hu0 : level0 u = 0 := (isLevel0_iff u).mp ht.1.1.1.1
        have hsu0 : isSmallSort0 (.type u) = true := by simp [isSmallSort0, hu0]
        have hW : isSmallTerm (.wType u aTy bTy) = true := by simp [isSmallTerm, ht.1.1.1.1, ht.1.1.1.2, ht.1.1.2]
        have hfTy : isSmallTy (.pi "_" (.type u) (.type u) (.app bTy a) ((Term.wType u aTy bTy).shift 1 0)) = true := by
          simp [isSmallTy, isSmallTerm, hsu0, isSmallSort0_to_1 hsu0, ht.1.1.2, ht.1.2,
            isSmallTerm_to_ty (isSmallTerm_shift 1 0 hW)]
        exact ⟨.sup hu0
          (ihChk Γ (.wType u aTy bTy) (.sort (.type u)) hΓ (isSmallTerm_to_ty hW)
            (isSmallTy_to_defEqTy (by simp [isSmallTy, ht.1.1.1.1])) hw)
          (ihChk Γ a aTy hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty ht.1.1.1.2)) ha)
          (ihChk Γ f _ hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy hfTy) hf),
          isSmallTy_to_defEqTy (isSmallTerm_to_ty hW), fun _ => isSmallTerm_to_ty hW⟩
      | wRec u aTy bTy ms m st sc =>
        simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hw, h1⟩
        rcases bind_ok h1 with ⟨_, hm, h2⟩
        rcases bind_ok h2 with ⟨_, hst, h3⟩
        rcases bind_ok h3 with ⟨_, hsc, hres⟩
        injection hres with hres; subst hres
        have hu0 : level0 u = 0 := (isLevel0_iff u).mp ht.1.1.1.1.1.1
        have hsu0 : isSmallSort0 (.type u) = true := by simp [isSmallSort0, hu0]
        have hW : isSmallTerm (.wType u aTy bTy) = true := by
          simp [isSmallTerm, ht.1.1.1.1.1.1, ht.1.1.1.1.2, ht.1.1.1.2]
        have hmTy : isSmallTy (.pi "_" (.type u) ms.sortOf (.wType u aTy bTy) (.sort ms)) = true := by
          simp [isSmallTy, hsu0, hW, isSmallSort0_sortOf_is1 ht.1.1.1.1.1.2, isSmallSort0_ty_sort ht.1.1.1.1.1.2]
        have hStTy : isSmallTerm (Term.wStepType u aTy bTy ms m) = true :=
          isSmallTerm_wStepType ht.1.1.1.1.1.1 ht.1.1.1.1.1.2 ht.1.1.1.1.2 ht.1.1.1.2 ht.1.1.2
        have hRes : isSmallTy (.app m sc) = true := isSmallTerm_to_ty (by simp [isSmallTerm, ht.1.1.2, ht.2])
        exact ⟨.wRec hu0 ((isSmallSort0_iff ms).mp ht.1.1.1.1.1.2)
          (ihChk Γ (.wType u aTy bTy) (.sort (.type u)) hΓ (isSmallTerm_to_ty hW)
            (isSmallTy_to_defEqTy (by simp [isSmallTy, ht.1.1.1.1.1.1])) hw)
          (ihChk Γ m _ hΓ (isSmallTerm_to_ty ht.1.1.2) (isSmallTy_to_defEqTy hmTy) hm)
          (ihChk Γ st _ hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty hStTy)) hst)
          (ihChk Γ sc _ hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty hW)) hsc),
          isSmallTy_to_defEqTy hRes, fun _ => hRes⟩
      | quot u ty rel eqv =>
        simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hty, h1⟩
        rcases bind_ok h1 with ⟨_, hrel, h2⟩
        rcases bind_ok h2 with ⟨_, heqv, hres⟩
        injection hres with hres; subst hres
        have hu0 : level0 u = 0 := (isLevel0_iff u).mp ht.1.1.1
        have hsu0 : isSmallSort0 (.type u) = true := by simp [isSmallSort0, hu0]
        have hRTy : isSmallTy (.pi "_" (.type u) (.type u) ty
            (.pi "_" (.type u) (.type .zero) (ty.shift 1 0) (.sort .sprop))) = true := by
          simp [isSmallTy, isSmallTerm, hsu0, isSmallSort0_to_1 hsu0, isSmallSort1_type0,
            ht.1.1.2, isSmallTerm_shift 1 0 ht.1.1.2]
        have hEqTy := isSmallTerm_isEquivType ht.1.1.1 ht.1.1.2 ht.1.2
        have hRes : isSmallTy (.sort (.type u)) = true := by simp [isSmallTy, ht.1.1.1]
        exact ⟨.quot hu0
          (ihChk Γ ty (.sort (.type u)) hΓ (isSmallTerm_to_ty ht.1.1.2) (isSmallTy_to_defEqTy hRes) hty)
          (ihChk Γ rel _ hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy hRTy) hrel)
          (ihChk Γ eqv _ hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty hEqTy)) heqv),
          isSmallTy_to_defEqTy hRes, fun _ => hRes⟩
      | quotMk u ty rel eqv a =>
        simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hq, h1⟩
        rcases bind_ok h1 with ⟨_, ha, hres⟩
        injection hres with hres; subst hres
        have hu0 : level0 u = 0 := (isLevel0_iff u).mp ht.1.1.1.1
        have hQ : isSmallTerm (.quot u ty rel eqv) = true := by
          simp [isSmallTerm, ht.1.1.1.1, ht.1.1.1.2, ht.1.1.2, ht.1.2]
        exact ⟨.quotMk hu0
          (ihChk Γ (.quot u ty rel eqv) (.sort (.type u)) hΓ (isSmallTerm_to_ty hQ)
            (isSmallTy_to_defEqTy (by simp [isSmallTy, ht.1.1.1.1])) hq)
          (ihChk Γ a ty hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty ht.1.1.1.2)) ha),
          isSmallTy_to_defEqTy (isSmallTerm_to_ty hQ), fun _ => isSmallTerm_to_ty hQ⟩
      | quotRec u ty rel eqv ms m onMk resp sc =>
        simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hq, h1⟩
        rcases bind_ok h1 with ⟨_, hm, h2⟩
        rcases bind_ok h2 with ⟨_, ho, h3⟩
        rcases bind_ok h3 with ⟨_, hrp, h4⟩
        rcases bind_ok h4 with ⟨_, hsc, hres⟩
        injection hres with hres; subst hres
        have hu0 : level0 u = 0 := (isLevel0_iff u).mp ht.1.1.1.1.1.1.1.1
        have hsu0 : isSmallSort0 (.type u) = true := by simp [isSmallSort0, hu0]
        have hQ : isSmallTerm (.quot u ty rel eqv) = true := by
          simp [isSmallTerm, ht.1.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2]
        have hmTy : isSmallTy (.pi "_" (.type u) ms.sortOf (.quot u ty rel eqv) (.sort ms)) = true := by
          simp [isSmallTy, hsu0, hQ, isSmallSort0_sortOf_is1 ht.1.1.1.1.1.1.1.2,
            isSmallSort0_ty_sort ht.1.1.1.1.1.1.1.2]
        have hOTy := isSmallTerm_quotOnMkType ht.1.1.1.1.1.1.1.1 ht.1.1.1.1.1.1.1.2
          ht.1.1.1.1.1.1.2 ht.1.1.1.1.1.2 ht.1.1.1.1.2 ht.1.1.1.2
        have hRpTy := isSmallTerm_quotRespType ht.1.1.1.1.1.1.1.1 ht.1.1.1.1.1.1.1.2
          ht.1.1.1.1.1.1.2 ht.1.1.1.1.1.2 ht.1.1.1.1.2 ht.1.1.1.2 ht.1.1.2
        have hRes : isSmallTy (.app m sc) = true := isSmallTerm_to_ty (by simp [isSmallTerm, ht.1.1.1.2, ht.2])
        exact ⟨.quotRec hu0 ((isSmallSort0_iff ms).mp ht.1.1.1.1.1.1.1.2)
          (ihChk Γ (.quot u ty rel eqv) (.sort (.type u)) hΓ (isSmallTerm_to_ty hQ)
            (isSmallTy_to_defEqTy (by simp [isSmallTy, ht.1.1.1.1.1.1.1.1])) hq)
          (ihChk Γ m _ hΓ (isSmallTerm_to_ty ht.1.1.1.2) (isSmallTy_to_defEqTy hmTy) hm)
          (ihChk Γ onMk _ hΓ (isSmallTerm_to_ty ht.1.1.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty hOTy)) ho)
          (ihChk Γ resp _ hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty hRpTy)) hrp)
          (ihChk Γ sc _ hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty hQ)) hsc),
          isSmallTy_to_defEqTy hRes, fun _ => hRes⟩
      | obsEq s ty l r =>
        simp only [isSmallTy, isSmallTerm, Bool.and_eq_true, Bool.or_eq_true] at ht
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
        have hTySmall : isSmallTy ty = true := by
          rcases ht.1.1 with ⟨_, hA⟩ | h1'
          · exact isSmallTerm_to_ty hA
          · cases s with | sprop => cases h1' | type _ => exact isSmallDom_to_ty (isSortType0_to_dom (Bool.and_eq_true _ _ |>.mp h1').2)
        exact ⟨.obsEq ((isSmallSort1_iff s).mp hs1)
          (ihChk Γ ty (.sort s) hΓ hTySmall (isSmallSort1_defEqTy_sort hs1) hty)
          (ihChk Γ l ty hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy hTySmall) hl)
          (ihChk Γ r ty hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy hTySmall) hr),
          rfl, fun _ => rfl⟩
      | refl s ty a =>
        simp only [isSmallTy, isSmallTerm, Bool.and_eq_true, Bool.or_eq_true] at ht
        rcases bind_ok h with ⟨_, hty, h1⟩
        rcases bind_ok h1 with ⟨_, ha, hres⟩
        injection hres with hres; subst hres
        have hs1 : isSmallSort1 s = true := by
          rcases ht.1 with ⟨h0, _⟩ | h1'
          · exact isSmallSort0_to_1 h0
          · cases s with | sprop => cases h1' | type l1 =>
            have hl1 : level0 l1 = 1 := (isLevel1_iff l1).mp (Bool.and_eq_true _ _ |>.mp h1').1
            simp [isSmallSort1, hl1]
        have hTySmall : isSmallTy ty = true := by
          rcases ht.1 with ⟨_, hA⟩ | h1'
          · exact isSmallTerm_to_ty hA
          · cases s with | sprop => cases h1' | type _ => exact isSmallDom_to_ty (isSortType0_to_dom (Bool.and_eq_true _ _ |>.mp h1').2)
        have hRes : isSmallTy (.obsEq s ty a a) = true := by
          simp only [isSmallTy, isSmallTerm, Bool.and_eq_true, Bool.or_eq_true]
          exact ⟨⟨ht.1, ht.2⟩, ht.2⟩
        exact ⟨.refl ((isSmallSort1_iff s).mp hs1)
          (ihChk Γ ty (.sort s) hΓ hTySmall (isSmallSort1_defEqTy_sort hs1) hty)
          (ihChk Γ a ty hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy hTySmall) ha),
          isSmallTy_to_defEqTy hRes, fun _ => hRes⟩
      | substS s ty P a b e p =>
        simp only [isSmallTy, isSmallTerm, Bool.and_eq_true, Bool.or_eq_true] at ht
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
        have hTySmall : isSmallTy ty = true := by
          rcases ht.1.1.1.1.1 with ⟨_, hA⟩ | h1'
          · exact isSmallTerm_to_ty hA
          · cases s with | sprop => cases h1' | type _ => exact isSmallDom_to_ty (isSortType0_to_dom (Bool.and_eq_true _ _ |>.mp h1').2)
        have hPTy : isSmallTy (.pi "_" s (.type .zero) ty (.sort .sprop)) = true := by
          simp only [isSmallTy, isSmallTerm, isSmallSort1, level0, Level.eval, Bool.and_eq_true, Bool.or_eq_true]
          exact ⟨⟨ht.1.1.1.1.1, by decide⟩, trivial⟩
        have hETy : isSmallTy (.obsEq s ty a b) = true := by
          simp only [isSmallTy, isSmallTerm, Bool.and_eq_true, Bool.or_eq_true]
          exact ⟨⟨ht.1.1.1.1.1, ht.1.1.1.2⟩, ht.1.1.2⟩
        have hRes : isSmallTy (.app P b) = true := isSmallTerm_to_ty (by simp [isSmallTerm, ht.1.1.1.1.2, ht.1.1.2])
        exact ⟨.substS ((isSmallSort1_iff s).mp hs1)
          (ihChk Γ ty (.sort s) hΓ hTySmall (isSmallSort1_defEqTy_sort hs1) hty)
          (ihChk Γ P _ hΓ (isSmallTerm_to_ty ht.1.1.1.1.2) (isSmallTy_to_defEqTy hPTy) hP)
          (ihChk Γ a ty hΓ (isSmallTerm_to_ty ht.1.1.1.2) (isSmallTy_to_defEqTy hTySmall) ha)
          (ihChk Γ b ty hΓ (isSmallTerm_to_ty ht.1.1.2) (isSmallTy_to_defEqTy hTySmall) hb)
          (ihChk Γ e _ hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy hETy) he)
          (ihChk Γ p _ hΓ (isSmallTerm_to_ty ht.2)
            (isSmallTy_to_defEqTy (isSmallTerm_to_ty (by simp [isSmallTerm, ht.1.1.1.1.2, ht.1.1.1.2]))) hp),
          isSmallTy_to_defEqTy hRes, fun _ => hRes⟩
      | cast u fTy tTy eq val =>
        simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hf, h1⟩
        rcases bind_ok h1 with ⟨_, ht', h2⟩
        rcases bind_ok h2 with ⟨_, he, h3⟩
        rcases bind_ok h3 with ⟨_, hv, hres⟩
        injection hres with hres; subst hres
        have hu0 : level0 u = 0 := (isLevel0_iff u).mp ht.1.1.1.1
        have hETy : isSmallTy (.obsEq (.type (.succ u)) (.sort (.type u)) fTy tTy) = true := by
          simp [isSmallTy, isSmallTerm, isLevel1, isSortType0, level0_succ, hu0, ht.1.1.1.2, ht.1.1.2]
        exact ⟨.cast hu0
          (ihChk Γ fTy (.sort (.type u)) hΓ (isSmallTerm_to_ty ht.1.1.1.2)
            (isSmallTy_to_defEqTy (by simp [isSmallTy, ht.1.1.1.1])) hf)
          (ihChk Γ tTy (.sort (.type u)) hΓ (isSmallTerm_to_ty ht.1.1.2)
            (isSmallTy_to_defEqTy (by simp [isSmallTy, ht.1.1.1.1])) ht')
          (ihChk Γ eq _ hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy hETy) he)
          (ihChk Γ val fTy hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty ht.1.1.1.2)) hv),
          isSmallTy_to_defEqTy (isSmallTerm_to_ty ht.1.1.2), fun _ => isSmallTerm_to_ty ht.1.1.2⟩
      | castRefl u ty eq val =>
        simp only [isSmallTy, isSmallTerm, Bool.and_eq_true] at ht
        rcases bind_ok h with ⟨_, hty, h1⟩
        rcases bind_ok h1 with ⟨_, he, h2⟩
        rcases bind_ok h2 with ⟨_, hv, hres⟩
        injection hres with hres; subst hres
        have hu0 : level0 u = 0 := (isLevel0_iff u).mp ht.1.1.1
        have hETy : isSmallTy (.obsEq (.type (.succ u)) (.sort (.type u)) ty ty) = true := by
          simp [isSmallTy, isSmallTerm, isLevel1, isSortType0, level0_succ, hu0, ht.1.1.2]
        have hRes : isSmallTy (.obsEq (.type u) ty (.cast u ty ty eq val) val) = true := by
          simp [isSmallTy, isSmallTerm, isSmallSort0, isLevel0, hu0, ht.1.1.2, ht.1.2, ht.2]
        exact ⟨.castRefl hu0
          (ihChk Γ ty (.sort (.type u)) hΓ (isSmallTerm_to_ty ht.1.1.2)
            (isSmallTy_to_defEqTy (by simp [isSmallTy, ht.1.1.1])) hty)
          (ihChk Γ eq _ hΓ (isSmallTerm_to_ty ht.1.2) (isSmallTy_to_defEqTy hETy) he)
          (ihChk Γ val ty hΓ (isSmallTerm_to_ty ht.2) (isSmallTy_to_defEqTy (isSmallTerm_to_ty ht.1.1.2)) hv),
          isSmallTy_to_defEqTy hRes, fun _ => hRes⟩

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

end Aletheia.Proofs.ExecutableConsistency
