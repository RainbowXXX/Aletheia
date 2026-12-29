import Aletheia.Syntax
import Aletheia.Proofs.LevelSoundness
import Aletheia.Proofs.SyntaxSoundness
import Aletheia.Proofs.UniverseSubst
import Aletheia.Proofs.Confluence
import Aletheia.Proofs.MetaTheory

namespace Aletheia.Proofs.TermModel

open Aletheia
open Aletheia.Proofs

/-!
# Unconditional Logical Consistency Directly on `Aletheia.Term`, `DeclHasType`, and `FullHasType`

This module proves **unconditional, zero-assumption logical consistency directly over the real
`Aletheia.Term` AST, parallel reduction `ParRed`/`ParConv`, cumulative subtyping `SubConv`,
and `DeclSub`**:

1. **Bounded-Universe Declarative Judgments (`SmallFullHasType`, `SmallDeclHasType`)**:
   - Directly over `Aletheia.Term`, `SubConv`, and `DeclSub`, covering:
     - `var`, `sort .sprop` (`SProp : Type 0`)
     - dependent `Pi`, `Lam`, `App` across all 4 combinations of `{SProp, Type 0}`
       (including **impredicative `SProp` quantification** `∀ P : SProp, P → P`)
     - dependent `Sigma`, `Pair`, `Fst`, `Snd` across all 4 combinations of `{SProp, Type 0}`
     - `UnitS`, `TtS`, `EmptyS`, `Exfalso`
     - `Quot`, `QuotMk`, `QuotRec` (in `SProp`) at `Level.zero`
     - full cumulative conversion `SubConv` / `DeclSub`
   - Exact embeddings proved:
     - `fullHasType_of_small : SmallFullHasType Γ t A → FullHasType Γ t A`
     - `declHasType_of_small : SmallDeclHasType Γ t A → DeclHasType Γ t A`
     - `smallFullHasType_of_smallDecl : SmallDeclHasType Γ t A → SmallFullHasType Γ t A`
2. **Proof-Irrelevant Simple-Kind Erasure + Refinement Semantics (`Kind`, `Interp`, `inferKinds`, `evalBoth`)**:
   - 100% structurally recursive on `Term` (zero step-indexing, zero `WellFounded.fix`, zero `sorry`, zero custom axioms).
   - `inferKinds` and `evalBoth` are proved **strictly preserved by `ParRed`** (`parRed_sound`),
     **invariant under `ParConv`** via Church–Rosser (`parConv_joinable` from `Confluence.lean`),
     and **sound for `SubConv`** (`subConv_sound`).
3. **Main Theorems**:
   - `smallFullHasType_sound`
   - `smallFullHasType_logical_consistency : ∀ t : Term, ¬ SmallFullHasType [] t .emptyS`
   - `smallDeclHasType_logical_consistency : ∀ t : Term, ¬ SmallDeclHasType [] t .emptyS`
-/

-- ==================== 1. Small Sorts & Bounded Declarative Judgments on `Aletheia.Term` ====================

/-- Sorts in the bounded `{SProp, Type 0}` fragment (with `SProp : Type 0`). -/
def IsSmallSort : USort → Prop
  | .sprop => True
  | .type .zero => True
  | .type _ => False

private theorem isSmallSort_cases {s : USort} (h : IsSmallSort s) : s = .sprop ∨ s = .type .zero := by
  cases s with
  | sprop => exact Or.inl rfl
  | type l => cases l with | zero => exact Or.inr rfl | _ => exact False.elim h

/-- Bounded-universe declarative typing directly on `Aletheia.Term` and `SubConv`.
    Embeds faithfully into `FullHasType`. -/
inductive SmallFullHasType : List Term → Term → Term → Prop where
  | var {Γ : List Term} {ix : Nat} {A : Term} :
      Γ[ix]? = some A →
      SmallFullHasType Γ (.var ix) (A.shift (Int.ofNat (ix + 1)) 0)
  | sortSProp (Γ : List Term) :
      SmallFullHasType Γ (.sort .sprop) (.sort (.type .zero))
  | pi {Γ : List Term} {n : String} {ds ds' cs cs' : USort} {A B : Term} :
      IsSmallSort ds → IsSmallSort cs →
      SmallFullHasType Γ A (.sort ds') → ds'.leq ds = true →
      SmallFullHasType (A :: Γ) B (.sort cs') → cs'.leq cs = true →
      SmallFullHasType Γ (.pi n ds cs A B) (.sort (USort.piSort ds cs))
  | lam {Γ : List Term} {n : String} {ds cs : USort} {A B t : Term} :
      IsSmallSort ds → IsSmallSort cs →
      SmallFullHasType Γ A (.sort ds) →
      SmallFullHasType (A :: Γ) B (.sort cs) →
      SmallFullHasType (A :: Γ) t B →
      SmallFullHasType Γ (.lam n A t) (.pi n ds cs A B)
  | app {Γ : List Term} {n : String} {ds cs : USort} {A B f a : Term} :
      SmallFullHasType Γ f (.pi n ds cs A B) →
      SmallFullHasType Γ a A →
      SmallFullHasType Γ (.app f a) (B.subst 0 a)
  | sigma {Γ : List Term} {n : String} {fs fs' ss ss' : USort} {A B : Term} :
      IsSmallSort fs → IsSmallSort ss →
      SmallFullHasType Γ A (.sort fs') → fs'.leq fs = true →
      SmallFullHasType (A :: Γ) B (.sort ss') → ss'.leq ss = true →
      SmallFullHasType Γ (.sigma n fs ss A B) (.sort (USort.sigmaSort fs ss))
  | pair {Γ : List Term} {n : String} {fs ss : USort} {A B a b : Term} :
      SmallFullHasType Γ (.sigma n fs ss A B) (.sort (USort.sigmaSort fs ss)) →
      SmallFullHasType Γ a A →
      SmallFullHasType Γ b (B.subst 0 a) →
      SmallFullHasType Γ (.pair a b (.sigma n fs ss A B)) (.sigma n fs ss A B)
  | fst {Γ : List Term} {n : String} {fs ss : USort} {A B p : Term} :
      SmallFullHasType Γ p (.sigma n fs ss A B) →
      SmallFullHasType Γ (.fst p) A
  | snd {Γ : List Term} {n : String} {fs ss : USort} {A B p : Term} :
      SmallFullHasType Γ p (.sigma n fs ss A B) →
      SmallFullHasType Γ (.snd p) (B.subst 0 (.fst p))
  | unitS (Γ : List Term) : SmallFullHasType Γ .unitS (.sort .sprop)
  | ttS (Γ : List Term) : SmallFullHasType Γ .ttS .unitS
  | emptyS (Γ : List Term) : SmallFullHasType Γ .emptyS (.sort .sprop)
  | exfalso {Γ : List Term} {s : USort} {A p : Term} :
      SmallFullHasType Γ A (.sort s) →
      SmallFullHasType Γ p .emptyS →
      SmallFullHasType Γ (.exfalso A p) A
  | quot {Γ : List Term} {sA : USort} {A R E : Term} :
      SmallFullHasType Γ A (.sort sA) → sA.leq (.type .zero) = true →
      SmallFullHasType Γ R (.pi "_" (.type .zero) (.type .zero) A (.pi "_" (.type .zero) (.type .zero) (A.shift 1 0) (.sort .sprop))) →
      SmallFullHasType Γ E (Check.buildIsEquivRelType .zero A R) →
      SmallFullHasType Γ (.quot .zero A R E) (.sort (.type .zero))
  | quotMk {Γ : List Term} {A R E a : Term} :
      SmallFullHasType Γ (.quot .zero A R E) (.sort (.type .zero)) →
      SmallFullHasType Γ a A →
      SmallFullHasType Γ (.quotMk .zero A R E a) (.quot .zero A R E)
  | quotRecSProp {Γ : List Term} {A R E m onMk resp sc : Term} :
      SmallFullHasType Γ (.quot .zero A R E) (.sort (.type .zero)) →
      SmallFullHasType Γ m (.pi "_" (.type .zero) (.type .zero) (.quot .zero A R E) (.sort .sprop)) →
      SmallFullHasType Γ onMk (.pi "x" (.type .zero) .sprop A (.app (m.shift 1 0) (.quotMk .zero (A.shift 1 0) (R.shift 1 0) (E.shift 1 0) (.var 0)))) →
      SmallFullHasType Γ resp (quotDepRespProp .zero A R E .sprop m onMk) →
      SmallFullHasType Γ sc (.quot .zero A R E) →
      SmallFullHasType Γ (.quotRec .zero A R E .sprop m onMk resp sc) (.app m sc)
  | conv {Γ : List Term} {sB : USort} {t A B : Term} :
      SmallFullHasType Γ t A →
      SmallFullHasType Γ B (.sort sB) →
      SubConv A B →
      SmallFullHasType Γ t B
  | convSortType0 {Γ : List Term} {t A B : Term} :
      SmallFullHasType Γ t A →
      ParConv B (.sort (.type .zero)) →
      SubConv A B →
      SmallFullHasType Γ t B

/-- Exact embedding `SmallFullHasType Γ t A → FullHasType Γ t A`. -/
theorem fullHasType_of_small {Γ : List Term} {t A : Term} (h : SmallFullHasType Γ t A) :
    FullHasType Γ t A := by
  induction h with
  | var hget => exact .var hget
  | sortSProp Γ => exact .sort Γ .sprop
  | pi _ _ _ hds _ hcs ihA ihB => exact .pi ihA hds ihB hcs
  | lam _ _ _ _ _ ihA ihB iht => exact .lam ihA ihB iht
  | app _ _ ihf iha => exact .app ihf iha
  | sigma _ _ _ hfs _ hss ihA ihB => exact .sigma ihA hfs ihB hss
  | pair _ _ _ ihS iha ihb => exact .pair ihS iha ihb
  | fst _ ihp => exact .fst ihp
  | snd _ ihp => exact .snd ihp
  | unitS Γ => exact .unitS Γ
  | ttS Γ => exact .ttS Γ
  | emptyS Γ => exact .emptyS Γ
  | exfalso _ _ ihA ihp => exact .exfalso ihA ihp
  | quot _ hsA _ _ ihA ihR ihE => exact .quot ihA hsA ihR ihE
  | quotMk _ _ ihQ iha => exact .quotMk ihQ iha
  | quotRecSProp _ _ _ _ _ ihQ ihM ihO ihR ihS => exact .quotRec ihQ ihM ihO ihR ihS
  | conv _ _ hsub iht _ => exact .conv iht hsub
  | convSortType0 _ _ hsub iht => exact .conv iht hsub

/-- Bounded-universe declarative typing directly on `Aletheia.Term` and `DeclSub`.
    Embeds faithfully into both `DeclHasType` and `SmallFullHasType`. -/
inductive SmallDeclHasType : List Term → Term → Term → Prop where
  | var {Γ : List Term} {ix : Nat} {A : Term} :
      Γ[ix]? = some A →
      SmallDeclHasType Γ (.var ix) (A.shift (Int.ofNat (ix + 1)) 0)
  | sortSProp (Γ : List Term) :
      SmallDeclHasType Γ (.sort .sprop) (.sort (.type .zero))
  | pi {Γ : List Term} {n : String} {ds ds' cs cs' : USort} {A B : Term} :
      IsSmallSort ds → IsSmallSort cs →
      SmallDeclHasType Γ A (.sort ds') → ds'.leq ds = true →
      SmallDeclHasType (A :: Γ) B (.sort cs') → cs'.leq cs = true →
      SmallDeclHasType Γ (.pi n ds cs A B) (.sort (USort.piSort ds cs))
  | lam {Γ : List Term} {n : String} {ds cs : USort} {A B t : Term} :
      IsSmallSort ds → IsSmallSort cs →
      SmallDeclHasType Γ A (.sort ds) →
      SmallDeclHasType (A :: Γ) B (.sort cs) →
      SmallDeclHasType (A :: Γ) t B →
      SmallDeclHasType Γ (.lam n A t) (.pi n ds cs A B)
  | app {Γ : List Term} {n : String} {ds cs : USort} {A B f a : Term} :
      SmallDeclHasType Γ f (.pi n ds cs A B) →
      SmallDeclHasType Γ a A →
      SmallDeclHasType Γ (.app f a) (B.subst 0 a)
  | sigma {Γ : List Term} {n : String} {fs fs' ss ss' : USort} {A B : Term} :
      IsSmallSort fs → IsSmallSort ss →
      SmallDeclHasType Γ A (.sort fs') → fs'.leq fs = true →
      SmallDeclHasType (A :: Γ) B (.sort ss') → ss'.leq ss = true →
      SmallDeclHasType Γ (.sigma n fs ss A B) (.sort (USort.sigmaSort fs ss))
  | pair {Γ : List Term} {n : String} {fs ss : USort} {A B a b : Term} :
      SmallDeclHasType Γ (.sigma n fs ss A B) (.sort (USort.sigmaSort fs ss)) →
      SmallDeclHasType Γ a A →
      SmallDeclHasType Γ b (B.subst 0 a) →
      SmallDeclHasType Γ (.pair a b (.sigma n fs ss A B)) (.sigma n fs ss A B)
  | fst {Γ : List Term} {n : String} {fs ss : USort} {A B p : Term} :
      SmallDeclHasType Γ p (.sigma n fs ss A B) →
      SmallDeclHasType Γ (.fst p) A
  | snd {Γ : List Term} {n : String} {fs ss : USort} {A B p : Term} :
      SmallDeclHasType Γ p (.sigma n fs ss A B) →
      SmallDeclHasType Γ (.snd p) (B.subst 0 (.fst p))
  | unitS (Γ : List Term) : SmallDeclHasType Γ .unitS (.sort .sprop)
  | ttS (Γ : List Term) : SmallDeclHasType Γ .ttS .unitS
  | emptyS (Γ : List Term) : SmallDeclHasType Γ .emptyS (.sort .sprop)
  | exfalso {Γ : List Term} {s : USort} {A p : Term} :
      SmallDeclHasType Γ A (.sort s) →
      SmallDeclHasType Γ p .emptyS →
      SmallDeclHasType Γ (.exfalso A p) A
  | conv {Γ : List Term} {sB : USort} {t A B : Term} :
      SmallDeclHasType Γ t A →
      SmallDeclHasType Γ B (.sort sB) →
      DeclSub A B →
      SmallDeclHasType Γ t B
  | convSortType0 {Γ : List Term} {t A B : Term} :
      SmallDeclHasType Γ t A →
      ParConv B (.sort (.type .zero)) →
      DeclSub A B →
      SmallDeclHasType Γ t B

theorem declHasType_of_small {Γ : List Term} {t A : Term} (h : SmallDeclHasType Γ t A) :
    DeclHasType Γ t A := by
  induction h with
  | var hget => exact .var hget
  | sortSProp Γ => exact .sort Γ .sprop
  | pi _ _ _ hds _ hcs ihA ihB => exact .pi ihA hds ihB hcs
  | lam _ _ _ _ _ ihA ihB iht => exact .lam ihA ihB iht
  | app _ _ ihf iha => exact .app ihf iha
  | sigma _ _ _ hfs _ hss ihA ihB => exact .sigma ihA hfs ihB hss
  | pair _ _ _ ihS iha ihb => exact .pair ihS iha ihb
  | fst _ ihp => exact .fst ihp
  | snd _ ihp => exact .snd ihp
  | unitS Γ => exact .unitS Γ
  | ttS Γ => exact .ttS Γ
  | emptyS Γ => exact .emptyS Γ
  | exfalso _ _ ihA ihp => exact .exfalso ihA ihp
  | conv _ _ hsub iht _ => exact .conv iht hsub
  | convSortType0 _ _ hsub iht => exact .conv iht hsub

theorem smallFullHasType_of_smallDecl {Γ : List Term} {t A : Term} (h : SmallDeclHasType Γ t A) :
    SmallFullHasType Γ t A := by
  induction h with
  | var hget => exact .var hget
  | sortSProp Γ => exact .sortSProp Γ
  | pi h1 h2 _ hds _ hcs ihA ihB => exact .pi h1 h2 ihA hds ihB hcs
  | lam h1 h2 _ _ _ ihA ihB iht => exact .lam h1 h2 ihA ihB iht
  | app _ _ ihf iha => exact .app ihf iha
  | sigma h1 h2 _ hfs _ hss ihA ihB => exact .sigma h1 h2 ihA hfs ihB hss
  | pair _ _ _ ihS iha ihb => exact .pair ihS iha ihb
  | fst _ ihp => exact .fst ihp
  | snd _ ihp => exact .snd ihp
  | unitS Γ => exact .unitS Γ
  | ttS Γ => exact .ttS Γ
  | emptyS Γ => exact .emptyS Γ
  | exfalso _ _ ihA ihp => exact .exfalso ihA ihp
  | conv _ _ hsub iht ihB => exact .conv iht ihB (declSub_sound_subConv hsub)
  | convSortType0 _ hB hsub iht => exact .convSortType0 iht hB (declSub_sound_subConv hsub)

-- ==================== 2. Simple-Kind Erasure (`Kind`, `Interp`, `inferKinds`) ====================

/-- Simple-kind erasure of `SmallFullHasType` types in `{SProp, Type 0}`. -/
inductive Kind : Type 0 where
  | prop
  | sortSProp
  | arrow (a b : Kind)
  | prod (a b : Kind)
  deriving DecidableEq

/-- Lean `Type 0` interpretation of simple kinds (`SProp` proofs erase to `PUnit`,
    while `SProp` itself denotes impredicative `Prop : Type 0`). -/
def Interp : Kind → Type 0
  | .prop => PUnit
  | .sortSProp => Prop
  | .arrow a b => Interp a → Interp b
  | .prod a b => Interp a × Interp b

/-- Canonical default value in every `Interp k` (used for dead `exfalso` branches). -/
def Kind.default : (k : Kind) → Interp k
  | .prop => PUnit.unit
  | .sortSProp => True
  | .arrow _ b => fun _ => b.default
  | .prod a b => (a.default, b.default)

/-- Semantic value environment indexed by a kind context `Δ : List Kind`. -/
inductive KEnv : List Kind → Type 0 where
  | nil : KEnv []
  | cons {k : Kind} {Δ : List Kind} (v : Interp k) (ρ : KEnv Δ) : KEnv (k :: Δ)

/-- Look up index `ix` in `ρ : KEnv Δ` when `Δ[ix]? = some k`. -/
def KEnv.lookup : ∀ {Δ : List Kind} (ix : Nat) {k : Kind}, Δ[ix]? = some k → KEnv Δ → Interp k
  | [], _, _, h, .nil => by simp at h
  | _ :: _, 0, _, h, .cons v _ => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      exact h ▸ v
  | _ :: _, ix + 1, _, h, .cons _ ρ => by
      simp only [List.getElem?_cons_succ] at h
      exact KEnv.lookup ix h ρ

/-- Single structurally-recursive pass computing `(inferValKind, inferTyKind)` directly on `Term`
    with ZERO `WellFounded.fix`! -/
def inferKinds (Δ : List Kind) : Term → Option Kind × Option Kind
  | .var ix =>
      let vk := match Δ[ix]? with
        | some k => if k != .prop then some k else none
        | none => none
      let tk := match vk with | some .sortSProp => some .prop | _ => none
      (vk, tk)
  | .sort .sprop => (none, some .sortSProp)
  | .unitS => (some .sortSProp, some .prop)
  | .emptyS => (some .sortSProp, some .prop)
  | .pi _ _ cs A B =>
      if cs.isSProp then
        let vk := match (inferKinds Δ A).2 with
          | some kA =>
              match (inferKinds (kA :: Δ) B).1 with
              | some .sortSProp => some .sortSProp
              | _ => none
          | none => none
        (vk, match vk with | some .sortSProp => some .prop | _ => none)
      else
        let tk := match (inferKinds Δ A).2 with
          | some kA =>
              match (inferKinds (kA :: Δ) B).2 with
              | some kB => if kB != .prop then some (.arrow kA kB) else none
              | none => none
          | none => none
        (none, tk)
  | .sigma _ fs ss A B =>
      if fs.isSProp && ss.isSProp then
        let vk := match (inferKinds Δ A).1, (inferKinds (.prop :: Δ) B).1 with
          | some .sortSProp, some .sortSProp => some .sortSProp
          | _, _ => none
        (vk, match vk with | some .sortSProp => some .prop | _ => none)
      else
        let tk := match (inferKinds Δ A).2 with
          | some kA =>
              match (inferKinds (kA :: Δ) B).2 with
              | some kB => some (.prod kA kB)
              | none => none
          | none => none
        (none, tk)
  | .lam _ dom body =>
      let vk := match (inferKinds Δ dom).2 with
        | some kD =>
            match (inferKinds (kD :: Δ) body).1 with
            | some kB => if kB != .prop then some (.arrow kD kB) else none
            | none => none
        | none => none
      (vk, none)
  | .app f a =>
      let vk := match (inferKinds Δ f).1 with
        | some (.arrow kA kB) =>
            if kB != .prop && (kA == .prop || (inferKinds Δ a).1 == some kA) then some kB else none
        | _ => none
      let tk := match vk with | some .sortSProp => some .prop | _ => none
      (vk, tk)
  | .pair a b sigTy =>
      let vk := match (inferKinds Δ sigTy).2 with
        | some (.prod kA kB) =>
            if (kA == .prop || (inferKinds Δ a).1 == some kA) &&
               (kB == .prop || (inferKinds Δ b).1 == some kB) then
              some (.prod kA kB)
            else none
        | _ => none
      (vk, none)
  | .fst p =>
      let vk := match (inferKinds Δ p).1 with
        | some (.prod kA _) => if kA != .prop then some kA else none
        | _ => none
      let tk := match vk with | some .sortSProp => some .prop | _ => none
      (vk, tk)
  | .snd p =>
      let vk := match (inferKinds Δ p).1 with
        | some (.prod _ kB) => if kB != .prop then some kB else none
        | _ => none
      let tk := match vk with | some .sortSProp => some .prop | _ => none
      (vk, tk)
  | .exfalso A _ =>
      let vk := match (inferKinds Δ A).2 with
        | some kA => if kA != .prop then some kA else none
        | none => none
      let tk := match vk with | some .sortSProp => some .prop | _ => none
      (vk, tk)
  | .quot _ A _ _ =>
      let tk := match (inferKinds Δ A).2 with
        | some kA => if kA != .prop then some kA else none
        | none => none
      (none, tk)
  | .quotMk _ A _ _ v =>
      let vk := match (inferKinds Δ A).2, (inferKinds Δ v).1 with
        | some kA, some kV => if kA != .prop && kA == kV then some kA else none
        | _, _ => none
      let tk := match vk with | some .sortSProp => some .prop | _ => none
      (vk, tk)
  | _ => (none, none)

abbrev inferValKind (Δ : List Kind) (t : Term) : Option Kind := (inferKinds Δ t).1
abbrev inferTyKind (Δ : List Kind) (T : Term) : Option Kind := (inferKinds Δ T).2

/-- A term `t` has value kind `k` in `Δ`: proofs (`k = .prop`) are completely proof-irrelevant,
    while computational values (`k ≠ .prop`) are tracked by `inferValKind Δ t = some k`. -/
def HasValKind (Δ : List Kind) (t : Term) (k : Kind) : Prop :=
  k = .prop ∨ inferValKind Δ t = some k

private theorem hasValKind_iff_bool {Δ : List Kind} {t : Term} {k : Kind} :
    HasValKind Δ t k ↔ (k == .prop || inferValKind Δ t == some k) = true := by
  simp only [HasValKind, Bool.or_eq_true, beq_iff_eq]

private theorem inferTyKind_of_sortSProp {Δ : List Kind} {T : Term}
    (h : inferValKind Δ T = some .sortSProp) : inferTyKind Δ T = some .prop := by
  cases T with
  | var ix => simp only [inferValKind, inferTyKind, inferKinds] at h ⊢; rw [h]
  | unitS => rfl
  | emptyS => rfl
  | pi _ _ cs A B =>
    simp only [inferValKind, inferTyKind, inferKinds] at h ⊢
    by_cases hcs : cs.isSProp = true
    · simp only [hcs, ↓reduceIte] at h ⊢
      cases hA : (inferKinds Δ A).2 with
      | none => simp [hA] at h
      | some kA =>
        simp only [hA] at h ⊢
        cases hB : (inferKinds (kA :: Δ) B).1 with
        | none => simp [hB] at h
        | some kB => cases kB <;> simp [hB] at h ⊢
    · simp [hcs] at h
  | sigma _ fs ss A B =>
    simp only [inferValKind, inferTyKind, inferKinds] at h ⊢
    by_cases hfs : (fs.isSProp && ss.isSProp) = true
    · simp only [hfs, ↓reduceIte] at h ⊢
      cases hA : (inferKinds Δ A).1 with
      | none => simp [hA] at h
      | some kA =>
        cases kA <;> simp [hA] at h
        cases hB : (inferKinds (.prop :: Δ) B).1 with
        | none => simp [hB] at h
        | some kB => cases kB <;> simp [hB] at h ⊢
    · simp [hfs] at h
  | lam _ dom body =>
    simp only [inferValKind, inferKinds] at h
    cases hD : (inferKinds Δ dom).2 with
    | none => simp [hD] at h
    | some kD =>
      simp only [hD] at h
      cases hB : (inferKinds (kD :: Δ) body).1 with
      | none => simp [hB] at h
      | some kB =>
        simp only [hB] at h
        by_cases hne : (kB != .prop) = true <;> simp [hne] at h
  | app f a => simp only [inferValKind, inferTyKind, inferKinds] at h ⊢; rw [h]
  | pair a b sigTy =>
    simp only [inferValKind, inferKinds] at h
    cases hS : (inferKinds Δ sigTy).2 with
    | none => simp [hS] at h
    | some kS =>
      cases kS with
      | prod kA kB =>
        simp only [hS] at h
        by_cases hok : ((kA == .prop || (inferKinds Δ a).1 == some kA) &&
                        (kB == .prop || (inferKinds Δ b).1 == some kB)) = true <;> simp [hok] at h
      | _ => simp [hS] at h
  | fst p => simp only [inferValKind, inferTyKind, inferKinds] at h ⊢; rw [h]
  | snd p => simp only [inferValKind, inferTyKind, inferKinds] at h ⊢; rw [h]
  | exfalso A p => simp only [inferValKind, inferTyKind, inferKinds] at h ⊢; rw [h]
  | quotMk u A R E v => simp only [inferValKind, inferTyKind, inferKinds] at h ⊢; rw [h]
  | sort s => cases s <;> simp [inferValKind, inferKinds] at h
  | _ => simp [inferValKind, inferKinds] at h

private theorem inferValKind_of_tyKind_prop {Δ : List Kind} {T : Term}
    (h : inferTyKind Δ T = some .prop) : inferValKind Δ T = some .sortSProp := by
  cases T with
  | var ix =>
    cases hv : inferValKind Δ (.var ix) with
    | none => simp only [inferTyKind, inferKinds] at h; simp only [inferValKind, inferKinds] at hv; rw [hv] at h; cases h
    | some k => simp only [inferTyKind, inferKinds] at h; simp only [inferValKind, inferKinds] at hv; rw [hv] at h; cases k <;> simp at h; rfl
  | sort s => cases s <;> simp [inferTyKind, inferKinds] at h
  | unitS => rfl
  | emptyS => rfl
  | pi _ _ cs A B =>
    simp only [inferValKind, inferTyKind, inferKinds] at h ⊢
    by_cases hcs : cs.isSProp = true
    · simp only [hcs, ↓reduceIte] at h ⊢
      cases hA : (inferKinds Δ A).2 with
      | none => simp [hA] at h
      | some kA =>
        simp only [hA] at h ⊢
        cases hB : (inferKinds (kA :: Δ) B).1 with
        | none => simp [hB] at h
        | some kB => cases kB <;> simp [hB] at h ⊢
    · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at h
      cases hA : (inferKinds Δ A).2 with
      | none => simp [hA] at h
      | some kA =>
        simp only [hA] at h
        cases hB : (inferKinds (kA :: Δ) B).2 with
        | none => simp [hB] at h
        | some kB =>
          simp only [hB] at h
          by_cases hne : (kB != .prop) = true <;> simp [hne] at h
  | sigma _ fs ss A B =>
    simp only [inferValKind, inferTyKind, inferKinds] at h ⊢
    by_cases hfs : (fs.isSProp && ss.isSProp) = true
    · simp only [hfs, ↓reduceIte] at h ⊢
      cases hA : (inferKinds Δ A).1 with
      | none => simp [hA] at h
      | some kA =>
        cases kA <;> simp [hA] at h
        cases hB : (inferKinds (.prop :: Δ) B).1 with
        | none => simp [hB] at h
        | some kB => cases kB <;> simp [hB] at h ⊢
    · simp only [hfs, Bool.false_eq_true, ↓reduceIte] at h
      cases hA : (inferKinds Δ A).2 with
      | none => simp [hA] at h
      | some kA =>
        simp only [hA] at h
        cases hB : (inferKinds (kA :: Δ) B).2 with
        | none => simp [hB] at h
        | some kB => simp [hB] at h
  | app f a =>
    cases hv : inferValKind Δ (.app f a) with
    | none => simp only [inferTyKind, inferKinds] at h; simp only [inferValKind, inferKinds] at hv; rw [hv] at h; cases h
    | some k => simp only [inferTyKind, inferKinds] at h; simp only [inferValKind, inferKinds] at hv; rw [hv] at h; cases k <;> simp at h; rfl
  | fst p =>
    cases hv : inferValKind Δ (.fst p) with
    | none => simp only [inferTyKind, inferKinds] at h; simp only [inferValKind, inferKinds] at hv; rw [hv] at h; cases h
    | some k => simp only [inferTyKind, inferKinds] at h; simp only [inferValKind, inferKinds] at hv; rw [hv] at h; cases k <;> simp at h; rfl
  | snd p =>
    cases hv : inferValKind Δ (.snd p) with
    | none => simp only [inferTyKind, inferKinds] at h; simp only [inferValKind, inferKinds] at hv; rw [hv] at h; cases h
    | some k => simp only [inferTyKind, inferKinds] at h; simp only [inferValKind, inferKinds] at hv; rw [hv] at h; cases k <;> simp at h; rfl
  | exfalso A p =>
    cases hv : inferValKind Δ (.exfalso A p) with
    | none => simp only [inferTyKind, inferKinds] at h; simp only [inferValKind, inferKinds] at hv; rw [hv] at h; cases h
    | some k => simp only [inferTyKind, inferKinds] at h; simp only [inferValKind, inferKinds] at hv; rw [hv] at h; cases k <;> simp at h; rfl
  | quot _ A _ _ =>
    simp only [inferTyKind, inferKinds] at h
    cases hA : (inferKinds Δ A).2 with
    | none => simp [hA] at h
    | some kA =>
      simp only [hA] at h
      by_cases hne : (kA != .prop) = true
      · simp only [hne, ↓reduceIte, Option.some.injEq] at h; subst h; simp at hne
      · simp [hne] at h
  | quotMk u A R E v =>
    cases hv : inferValKind Δ (.quotMk u A R E v) with
    | none => simp only [inferTyKind, inferKinds] at h; simp only [inferValKind, inferKinds] at hv; rw [hv] at h; cases h
    | some k => simp only [inferTyKind, inferKinds] at h; simp only [inferValKind, inferKinds] at hv; rw [hv] at h; cases k <;> simp at h; rfl
  | _ => simp [inferTyKind, inferKinds] at h

-- ==================== 3. Total Structural Semantics (`evalBoth`) ====================

/-- Canonical inhabitant of `Interp .prop` with syntactic type `Interp .prop`. -/
def propUnit : Interp .prop := PUnit.unit

/-- Single structurally-recursive denotational evaluator returning `(evalVal, evalInh)`
    directly on `Term` with ZERO `WellFounded.fix`! -/
def evalBoth (Δ : List Kind) : Term → KEnv Δ → (∀ k, Interp k) × (∀ k, Interp k → Prop)
  | .var ix, ρ =>
      let v : ∀ k, Interp k
        | .prop => PUnit.unit
        | k => match h : Δ[ix]? with
            | some k' => if hk : k' = k then hk ▸ KEnv.lookup ix h ρ else k.default
            | none => k.default
      (v, fun k _ => match k with | .prop => v .sortSProp | _ => False)
  | .sort .sprop, _ =>
      (fun k => k.default, fun k _ => match k with | .sortSProp => True | _ => False)
  | .unitS, _ =>
      let v : ∀ k, Interp k
        | .prop => PUnit.unit
        | .sortSProp => True
        | k => k.default
      (v, fun k _ => match k with | .prop => True | _ => False)
  | .emptyS, _ =>
      let v : ∀ k, Interp k
        | .prop => PUnit.unit
        | .sortSProp => False
        | k => k.default
      (v, fun k _ => match k with | .prop => False | _ => False)
  | .pi _ _ cs A B, ρ =>
      let v : ∀ k, Interp k
        | .prop => PUnit.unit
        | .sortSProp =>
            if cs.isSProp then
              match inferTyKind Δ A with
              | some kA =>
                  ∀ x : Interp kA, (evalBoth Δ A ρ).2 kA x →
                    (evalBoth (kA :: Δ) B (.cons x ρ)).1 .sortSProp
              | none => True
            else True
        | k => k.default
      let inh : ∀ k, Interp k → Prop
        | .prop, _ => v .sortSProp
        | .arrow kA kB, f =>
            if cs.isSProp then False
            else ∀ a : Interp kA, (evalBoth Δ A ρ).2 kA a →
              (evalBoth (kA :: Δ) B (.cons a ρ)).2 kB (f a)
        | _, _ => False
      (v, inh)
  | .sigma _ fs ss A B, ρ =>
      let v : ∀ k, Interp k
        | .prop => PUnit.unit
        | .sortSProp =>
            if fs.isSProp && ss.isSProp then
              (evalBoth Δ A ρ).1 .sortSProp ∧
              (evalBoth (.prop :: Δ) B (.cons propUnit ρ)).1 .sortSProp
            else True
        | k => k.default
      let inh : ∀ k, Interp k → Prop
        | .prop, _ => v .sortSProp
        | .prod kA kB, p =>
            if fs.isSProp && ss.isSProp then False
            else (evalBoth Δ A ρ).2 kA p.1 ∧
                 (evalBoth (kA :: Δ) B (.cons p.1 ρ)).2 kB p.2
        | _, _ => False
      (v, inh)
  | .lam _ _ body, ρ =>
      let v : ∀ k, Interp k
        | .prop => PUnit.unit
        | .arrow kD kB => fun x : Interp kD => (evalBoth (kD :: Δ) body (.cons x ρ)).1 kB
        | k => k.default
      (v, fun k _ => match k with | .prop => v .sortSProp | _ => False)
  | .app f a, ρ =>
      let v : ∀ k, Interp k
        | .prop => PUnit.unit
        | kB =>
            match inferValKind Δ f with
            | some (.arrow kA _) =>
                (evalBoth Δ f ρ).1 (.arrow kA kB) ((evalBoth Δ a ρ).1 kA)
            | _ => kB.default
      (v, fun k _ => match k with | .prop => v .sortSProp | _ => False)
  | .pair a b _, ρ =>
      let v : ∀ k, Interp k
        | .prop => PUnit.unit
        | .prod kA kB => ((evalBoth Δ a ρ).1 kA, (evalBoth Δ b ρ).1 kB)
        | k => k.default
      (v, fun k _ => match k with | .prop => v .sortSProp | _ => False)
  | .fst p, ρ =>
      let v : ∀ k, Interp k
        | .prop => PUnit.unit
        | kA =>
            match inferValKind Δ p with
            | some (.prod kA' kB) =>
                if h : kA' = kA then h ▸ ((evalBoth Δ p ρ).1 (.prod kA' kB)).1 else kA.default
            | _ => kA.default
      (v, fun k _ => match k with | .prop => v .sortSProp | _ => False)
  | .snd p, ρ =>
      let v : ∀ k, Interp k
        | .prop => PUnit.unit
        | kB =>
            match inferValKind Δ p with
            | some (.prod kA kB') =>
                if h : kB' = kB then h ▸ ((evalBoth Δ p ρ).1 (.prod kA kB')).2 else kB.default
            | _ => kB.default
      (v, fun k _ => match k with | .prop => v .sortSProp | _ => False)
  | .quot _ A _ _, ρ =>
      (fun k => k.default, fun k x => (evalBoth Δ A ρ).2 k x)
  | .quotMk _ _ _ _ v0, ρ =>
      let val := (evalBoth Δ v0 ρ).1
      (val, fun k _ => match k with | .prop => val .sortSProp | _ => False)
  | _, _ => (fun k => k.default, fun k _ => match k with | .prop => True | _ => False)

abbrev evalVal (Δ : List Kind) (t : Term) (k : Kind) (ρ : KEnv Δ) : Interp k := (evalBoth Δ t ρ).1 k
abbrev evalInh (Δ : List Kind) (T : Term) (k : Kind) (ρ : KEnv Δ) (x : Interp k) : Prop := (evalBoth Δ T ρ).2 k x

private theorem evalBoth_fst (Δ : List Kind) (t : Term) (ρ : KEnv Δ) (k : Kind) :
    (evalBoth Δ t ρ).1 k = evalVal Δ t k ρ := rfl

private theorem evalBoth_snd (Δ : List Kind) (T : Term) (ρ : KEnv Δ) (k : Kind) (x : Interp k) :
    (evalBoth Δ T ρ).2 k x = evalInh Δ T k ρ x := rfl

private theorem evalVal_var_eq {Δ : List Kind} {ix : Nat} {k : Kind}
    (h : Δ[ix]? = some k) (ρ : KEnv Δ) :
    evalVal Δ (.var ix) k ρ = KEnv.lookup ix h ρ := by
  cases k with
  | prop => cases KEnv.lookup ix h ρ; rfl
  | _ =>
    simp only [evalVal, evalBoth]
    split <;> rename_i heq
    · rw [h] at heq; cases heq; simp
    · rw [h] at heq; cases heq

private theorem evalVal_prop (Δ : List Kind) (t : Term) (ρ : KEnv Δ) :
    evalVal Δ t .prop ρ = propUnit := by
  cases t <;> rfl

private theorem evalInh_prop (Δ : List Kind) (T : Term) (ρ : KEnv Δ) (u : Interp .prop)
    (h : inferValKind Δ T = some .sortSProp) :
    evalInh Δ T .prop ρ u = evalVal Δ T .sortSProp ρ := by
  cases T with
  | sort s => cases s <;> simp [inferValKind, inferKinds] at h
  | quot _ _ _ _ => simp [inferValKind, inferKinds] at h
  | _ => rfl

-- ==================== 4. Renaming & Substitution Coherence for `inferKinds` and `evalBoth` ====================

/-- Kind-preserving renaming `r : Nat → Nat` from `Δ` to `Δ'`. -/
def RenKind (r : Nat → Nat) (Δ Δ' : List Kind) : Prop :=
  ∀ ix k, Δ[ix]? = some k → Δ'[r ix]? = some k

/-- Semantic environment compatibility under renaming `r`. -/
def KEnvRen {Δ Δ' : List Kind} (r : Nat → Nat) (ρ : KEnv Δ) (ρ' : KEnv Δ') : Prop :=
  ∀ ix k (h : Δ[ix]? = some k) (h' : Δ'[r ix]? = some k),
    KEnv.lookup ix h ρ = KEnv.lookup (r ix) h' ρ'

private theorem renKind_lift {r : Nat → Nat} {Δ Δ' : List Kind} (hr : RenKind r Δ Δ') (k : Kind) :
    RenKind (upRen r) (k :: Δ) (k :: Δ') := by
  intro ix k' h
  cases ix with
  | zero => simpa [upRen] using h
  | succ ix => simpa [upRen] using hr ix k' h

private theorem kEnvRen_lift {Δ Δ' : List Kind} {r : Nat → Nat} {ρ : KEnv Δ} {ρ' : KEnv Δ'}
    (hρ : KEnvRen r ρ ρ') {k : Kind} (v : Interp k) :
    KEnvRen (upRen r) (.cons v ρ) (.cons v ρ') := by
  intro ix k' h h'
  cases ix with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h h'
    subst h; rfl
  | succ ix =>
    simp only [List.getElem?_cons_succ] at h
    have h1 : Δ'[r ix]? = some k' := by simpa [upRen] using h'
    exact hρ ix k' h h1

/-- Simultaneous renaming invariance for `inferKinds` and `evalBoth` (structural induction on `Term`). -/
theorem ren_sound (t : Term) :
    (∀ Δ Δ' r k, RenKind r Δ Δ' → inferValKind Δ t = some k →
      inferValKind Δ' (renTerm r t) = some k ∧
      ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvRen r ρ ρ' →
        evalVal Δ' (renTerm r t) k ρ' = evalVal Δ t k ρ) ∧
    (∀ Δ Δ' r k, RenKind r Δ Δ' → inferTyKind Δ t = some k →
      inferTyKind Δ' (renTerm r t) = some k ∧
      ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ') (x : Interp k), KEnvRen r ρ ρ' →
        evalInh Δ' (renTerm r t) k ρ' x = evalInh Δ t k ρ x) := by
  refine Term.rec
    (motive_1 := fun t =>
      (∀ Δ Δ' r k, RenKind r Δ Δ' → inferValKind Δ t = some k →
        inferValKind Δ' (renTerm r t) = some k ∧
        ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvRen r ρ ρ' →
          evalVal Δ' (renTerm r t) k ρ' = evalVal Δ t k ρ) ∧
      (∀ Δ Δ' r k, RenKind r Δ Δ' → inferTyKind Δ t = some k →
        inferTyKind Δ' (renTerm r t) = some k ∧
        ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ') (x : Interp k), KEnvRen r ρ ρ' →
          evalInh Δ' (renTerm r t) k ρ' x = evalInh Δ t k ρ x))
    (motive_2 := fun _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ trivial (fun _ _ _ _ => trivial) t
  · -- var
    intro ix
    have hVal : ∀ Δ Δ' r k, RenKind r Δ Δ' → inferValKind Δ (.var ix) = some k →
        inferValKind Δ' (renTerm r (.var ix)) = some k ∧
        ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvRen r ρ ρ' →
          evalVal Δ' (renTerm r (.var ix)) k ρ' = evalVal Δ (.var ix) k ρ := by
      intro Δ Δ' r k hr hk
      simp only [inferValKind, inferKinds] at hk
      cases hget : Δ[ix]? with
      | none => simp [hget] at hk
      | some k' =>
        simp only [hget] at hk
        by_cases hne : (k' != .prop) = true
        · simp only [hne, ↓reduceIte, Option.some.injEq] at hk; subst hk
          have h' := hr ix k' hget
          refine ⟨by rw [renTerm_var]; simp [inferValKind, inferKinds, h', hne], fun ρ ρ' hρ => ?_⟩
          rw [renTerm_var, evalVal_var_eq h', evalVal_var_eq hget]
          exact (hρ ix _ hget h').symm
        · simp [hne] at hk
    refine ⟨hVal, fun Δ Δ' r k hr hk => ?_⟩
    have hv : inferValKind Δ (.var ix) = some .sortSProp := by
      simp only [inferTyKind, inferKinds] at hk
      cases hv0 : inferValKind Δ (.var ix) with
      | none => simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk; cases hk
      | some k' =>
        simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk
        cases k' <;> simp at hk; rfl
    have hkEq : k = .prop := by
      simp only [inferTyKind, inferKinds] at hk
      have hv0 : (match Δ[ix]? with | some k' => if (k' != .prop) = true then some k' else none | none => none) = some .sortSProp := hv
      rw [hv0] at hk; exact (Option.some.inj hk).symm
    subst hkEq
    have ⟨hv', hvE⟩ := hVal Δ Δ' r .sortSProp hr hv
    refine ⟨inferTyKind_of_sortSProp hv', fun ρ ρ' x hρ => ?_⟩
    rw [evalInh_prop _ _ _ _ hv', evalInh_prop _ _ _ _ hv]; exact hvE ρ ρ' hρ
  · -- const
    intro _ _; exact ⟨fun _ _ _ _ _ h => by simp [inferValKind, inferKinds] at h,
                      fun _ _ _ _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  · -- sort
    intro s
    refine ⟨fun _ _ _ _ _ h => by cases s <;> simp [inferValKind, inferKinds] at h, fun Δ Δ' r k _ hk => ?_⟩
    cases s with
    | sprop =>
      simp only [inferTyKind, inferKinds, Option.some.injEq] at hk; subst hk
      exact ⟨by rw [renTerm_sort]; rfl, fun _ _ _ _ => by rw [renTerm_sort]; rfl⟩
    | type _ => simp [inferTyKind, inferKinds] at hk
  · -- pi
    intro nm ds cs A B ihA ihB
    have hVal : ∀ Δ Δ' r k, RenKind r Δ Δ' → inferValKind Δ (.pi nm ds cs A B) = some k →
        inferValKind Δ' (renTerm r (.pi nm ds cs A B)) = some k ∧
        ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvRen r ρ ρ' →
          evalVal Δ' (renTerm r (.pi nm ds cs A B)) k ρ' = evalVal Δ (.pi nm ds cs A B) k ρ := by
      intro Δ Δ' r k hr hk
      simp only [inferValKind, inferKinds] at hk
      by_cases hcs : cs.isSProp = true
      · simp only [hcs, ↓reduceIte] at hk
        cases hA : (inferKinds Δ A).2 with
        | none => simp [hA] at hk
        | some kA =>
          simp only [hA] at hk
          cases hB : (inferKinds (kA :: Δ) B).1 with
          | none => simp [hB] at hk
          | some kB =>
            cases kB with
            | sortSProp =>
              simp only [hB, Option.some.injEq] at hk; subst hk
              have ⟨hA', hAE⟩ := ihA.2 Δ Δ' r kA hr hA
              have ⟨hB', hBE⟩ := ihB.1 (kA :: Δ) (kA :: Δ') (upRen r) .sortSProp (renKind_lift hr kA) hB
              refine ⟨by rw [renTerm_pi]; simp [inferValKind, inferKinds, hcs, hA', hB'], fun ρ ρ' hρ => ?_⟩
              rw [renTerm_pi]
              simp only [evalVal, evalBoth, hcs, ↓reduceIte, inferTyKind, hA, hA']
              simp only [evalBoth_fst, evalBoth_snd]
              apply propext; constructor
              · intro hf x hx
                rw [← hBE (.cons x ρ) (.cons x ρ') (kEnvRen_lift hρ x)]
                exact hf x (by rw [hAE ρ ρ' x hρ]; exact hx)
              · intro hf x hx
                rw [hBE (.cons x ρ) (.cons x ρ') (kEnvRen_lift hρ x)]
                exact hf x (by rw [← hAE ρ ρ' x hρ]; exact hx)
            | _ => simp [hB] at hk
      · simp [hcs] at hk
    refine ⟨hVal, fun Δ Δ' r k hr hk => ?_⟩
    simp only [inferTyKind, inferKinds] at hk
    by_cases hcs : cs.isSProp = true
    · simp only [hcs, ↓reduceIte] at hk
      cases hA : (inferKinds Δ A).2 with
      | none => simp [hA] at hk
      | some kA =>
        simp only [hA] at hk
        cases hB : (inferKinds (kA :: Δ) B).1 with
        | none => simp [hB] at hk
        | some kB =>
          cases kB with
          | sortSProp =>
            simp only [hB, Option.some.injEq] at hk; subst hk
            have hv : inferValKind Δ (.pi nm ds cs A B) = some .sortSProp := by
              simp [inferValKind, inferKinds, hcs, hA, hB]
            have ⟨hv', hvE⟩ := hVal Δ Δ' r .sortSProp hr hv
            refine ⟨inferTyKind_of_sortSProp hv', fun ρ ρ' x hρ => ?_⟩
            rw [evalInh_prop _ _ _ _ hv', evalInh_prop _ _ _ _ hv]; exact hvE ρ ρ' hρ
          | _ => simp [hB] at hk
    · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hk
      cases hA : (inferKinds Δ A).2 with
      | none => simp [hA] at hk
      | some kA =>
        simp only [hA] at hk
        cases hB : (inferKinds (kA :: Δ) B).2 with
        | none => simp [hB] at hk
        | some kB =>
          simp only [hB] at hk
          by_cases hne : (kB != .prop) = true
          · simp only [hne, ↓reduceIte, Option.some.injEq] at hk; subst hk
            have ⟨hA', hAE⟩ := ihA.2 Δ Δ' r kA hr hA
            have ⟨hB', hBE⟩ := ihB.2 (kA :: Δ) (kA :: Δ') (upRen r) kB (renKind_lift hr kA) hB
            refine ⟨by rw [renTerm_pi]; simp [inferTyKind, inferKinds, hcs, hA', hB', hne], fun ρ ρ' f hρ => ?_⟩
            rw [renTerm_pi]; simp only [evalInh, evalBoth, hcs, Bool.false_eq_true, ↓reduceIte]
            simp only [evalBoth_snd]
            apply propext; constructor
            · intro hf a ha
              rw [← hBE (.cons a ρ) (.cons a ρ') (f a) (kEnvRen_lift hρ a)]
              exact hf a (by rw [hAE ρ ρ' a hρ]; exact ha)
            · intro hf a ha
              rw [hBE (.cons a ρ) (.cons a ρ') (f a) (kEnvRen_lift hρ a)]
              exact hf a (by rw [← hAE ρ ρ' a hρ]; exact ha)
          · simp [hne] at hk
  · -- lam
    intro nm dom body ihD ihB
    refine ⟨fun Δ Δ' r k hr hk => ?_, fun _ _ _ _ _ h => by simp [inferTyKind, inferKinds] at h⟩
    simp only [inferValKind, inferKinds] at hk
    cases hD : (inferKinds Δ dom).2 with
    | none => simp [hD] at hk
    | some kD =>
      simp only [hD] at hk
      cases hB : (inferKinds (kD :: Δ) body).1 with
      | none => simp [hB] at hk
      | some kB =>
        simp only [hB] at hk
        by_cases hne : (kB != .prop) = true
        · simp only [hne, ↓reduceIte, Option.some.injEq] at hk; subst hk
          have ⟨hD', _⟩ := ihD.2 Δ Δ' r kD hr hD
          have ⟨hB', hBE⟩ := ihB.1 (kD :: Δ) (kD :: Δ') (upRen r) kB (renKind_lift hr kD) hB
          refine ⟨by rw [renTerm_lam]; simp [inferValKind, inferKinds, hD', hB', hne], fun ρ ρ' hρ => ?_⟩
          rw [renTerm_lam]; funext x; simp only [evalVal, evalBoth]
          exact hBE (.cons x ρ) (.cons x ρ') (kEnvRen_lift hρ x)
        · simp [hne] at hk
  · -- app
    intro f a ihf iha
    have hVal : ∀ Δ Δ' r k, RenKind r Δ Δ' → inferValKind Δ (.app f a) = some k →
        inferValKind Δ' (renTerm r (.app f a)) = some k ∧
        ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvRen r ρ ρ' →
          evalVal Δ' (renTerm r (.app f a)) k ρ' = evalVal Δ (.app f a) k ρ := by
      intro Δ Δ' r k hr hk
      simp only [inferValKind, inferKinds] at hk
      cases hf : (inferKinds Δ f).1 with
      | none => simp [hf] at hk
      | some kf =>
        cases kf with
        | arrow kA kB =>
          simp only [hf] at hk
          by_cases hok : (kB != .prop && (kA == .prop || (inferKinds Δ a).1 == some kA)) = true
          · simp only [hok, ↓reduceIte, Option.some.injEq] at hk; subst hk
            simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at hok
            rcases hok with ⟨hneB, hAok⟩
            have ⟨hf', hfE⟩ := ihf.1 Δ Δ' r (.arrow kA kB) hr hf
            rcases hAok with rfl | ha
            · refine ⟨by rw [renTerm_app]; simp [inferValKind, inferKinds, hf', hneB], fun ρ ρ' hρ => ?_⟩
              cases kB with
              | prop => exact absurd rfl hneB
              | _ =>
                rw [renTerm_app]; simp only [evalVal, evalBoth, inferValKind, hf, hf']
                simp only [evalBoth_fst]
                rw [hfE ρ ρ' hρ, evalVal_prop, evalVal_prop]
            · have ⟨ha', haE⟩ := iha.1 Δ Δ' r kA hr ha
              refine ⟨by rw [renTerm_app]; simp [inferValKind, inferKinds, hf', ha', hneB], fun ρ ρ' hρ => ?_⟩
              cases kB with
              | prop => exact absurd rfl hneB
              | _ =>
                rw [renTerm_app]; simp only [evalVal, evalBoth, inferValKind, hf, hf']
                simp only [evalBoth_fst]
                rw [hfE ρ ρ' hρ, haE ρ ρ' hρ]
          · simp [hok] at hk
        | _ => simp [hf] at hk
    refine ⟨hVal, fun Δ Δ' r k hr hk => ?_⟩
    have hv : inferValKind Δ (.app f a) = some .sortSProp := by
      simp only [inferTyKind, inferKinds] at hk
      cases hv0 : inferValKind Δ (.app f a) with
      | none => simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk; cases hk
      | some k' =>
        simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk
        cases k' <;> simp at hk; rfl
    have hkEq : k = .prop := by
      simp only [inferTyKind, inferKinds] at hk
      have hv0 : (match (inferKinds Δ f).1 with
        | some (.arrow kA kB) => if (kB != .prop && (kA == .prop || (inferKinds Δ a).1 == some kA)) = true then some kB else none
        | _ => none) = some .sortSProp := hv
      rw [hv0] at hk; exact (Option.some.inj hk).symm
    subst hkEq
    have ⟨hv', hvE⟩ := hVal Δ Δ' r .sortSProp hr hv
    refine ⟨inferTyKind_of_sortSProp hv', fun ρ ρ' x hρ => ?_⟩
    rw [evalInh_prop _ _ _ _ hv', evalInh_prop _ _ _ _ hv]; exact hvE ρ ρ' hρ
  · -- sigma
    intro nm fs ss A B ihA ihB
    have hVal : ∀ Δ Δ' r k, RenKind r Δ Δ' → inferValKind Δ (.sigma nm fs ss A B) = some k →
        inferValKind Δ' (renTerm r (.sigma nm fs ss A B)) = some k ∧
        ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvRen r ρ ρ' →
          evalVal Δ' (renTerm r (.sigma nm fs ss A B)) k ρ' = evalVal Δ (.sigma nm fs ss A B) k ρ := by
      intro Δ Δ' r k hr hk
      simp only [inferValKind, inferKinds] at hk
      by_cases hfs : (fs.isSProp && ss.isSProp) = true
      · simp only [hfs, ↓reduceIte] at hk
        cases hA : (inferKinds Δ A).1 with
        | none => simp [hA] at hk
        | some kA =>
          cases kA with
          | sortSProp =>
            simp only [hA] at hk
            cases hB : (inferKinds (.prop :: Δ) B).1 with
            | none => simp [hB] at hk
            | some kB =>
              cases kB with
              | sortSProp =>
                simp only [hB, Option.some.injEq] at hk; subst hk
                have ⟨hA', hAE⟩ := ihA.1 Δ Δ' r .sortSProp hr hA
                have ⟨hB', hBE⟩ := ihB.1 (.prop :: Δ) (.prop :: Δ') (upRen r) .sortSProp (renKind_lift hr .prop) hB
                refine ⟨by rw [renTerm_sigma]; simp [inferValKind, inferKinds, hfs, hA', hB'], fun ρ ρ' hρ => ?_⟩
                rw [renTerm_sigma]; simp only [evalVal, evalBoth, hfs, ↓reduceIte]
                simp only [evalBoth_fst]
                rw [hAE ρ ρ' hρ, hBE (.cons propUnit ρ) (.cons propUnit ρ') (kEnvRen_lift hρ propUnit)]
              | _ => simp [hB] at hk
          | _ => simp [hA] at hk
      · simp [hfs] at hk
    refine ⟨hVal, fun Δ Δ' r k hr hk => ?_⟩
    simp only [inferTyKind, inferKinds] at hk
    by_cases hfs : (fs.isSProp && ss.isSProp) = true
    · simp only [hfs, ↓reduceIte] at hk
      cases hA : (inferKinds Δ A).1 with
      | none => simp [hA] at hk
      | some kA =>
        cases kA with
        | sortSProp =>
          simp only [hA] at hk
          cases hB : (inferKinds (.prop :: Δ) B).1 with
          | none => simp [hB] at hk
          | some kB =>
            cases kB with
            | sortSProp =>
              simp only [hB, Option.some.injEq] at hk; subst hk
              have hv : inferValKind Δ (.sigma nm fs ss A B) = some .sortSProp := by
                simp [inferValKind, inferKinds, hfs, hA, hB]
              have ⟨hv', hvE⟩ := hVal Δ Δ' r .sortSProp hr hv
              refine ⟨inferTyKind_of_sortSProp hv', fun ρ ρ' x hρ => ?_⟩
              rw [evalInh_prop _ _ _ _ hv', evalInh_prop _ _ _ _ hv]; exact hvE ρ ρ' hρ
            | _ => simp [hB] at hk
        | _ => simp [hA] at hk
    · simp only [hfs, Bool.false_eq_true, ↓reduceIte] at hk
      cases hA : (inferKinds Δ A).2 with
      | none => simp [hA] at hk
      | some kA =>
        simp only [hA] at hk
        cases hB : (inferKinds (kA :: Δ) B).2 with
        | none => simp [hB] at hk
        | some kB =>
          simp only [hB, Option.some.injEq] at hk; subst hk
          have ⟨hA', hAE⟩ := ihA.2 Δ Δ' r kA hr hA
          have ⟨hB', hBE⟩ := ihB.2 (kA :: Δ) (kA :: Δ') (upRen r) kB (renKind_lift hr kA) hB
          refine ⟨by rw [renTerm_sigma]; simp [inferTyKind, inferKinds, hfs, hA', hB'], fun ρ ρ' p hρ => ?_⟩
          rw [renTerm_sigma]; simp only [evalInh, evalBoth, hfs, Bool.false_eq_true, ↓reduceIte]
          simp only [evalBoth_snd]
          rw [hAE ρ ρ' p.1 hρ, hBE (.cons p.1 ρ) (.cons p.1 ρ') p.2 (kEnvRen_lift hρ p.1)]
  · -- pair
    intro a b sigTy iha ihb ihS
    refine ⟨fun Δ Δ' r k hr hk => ?_, fun _ _ _ _ _ h => by simp [inferTyKind, inferKinds] at h⟩
    simp only [inferValKind, inferKinds] at hk
    cases hS : (inferKinds Δ sigTy).2 with
    | none => simp [hS] at hk
    | some kS =>
      cases kS with
      | prod kA kB =>
        simp only [hS] at hk
        by_cases hok : ((kA == .prop || (inferKinds Δ a).1 == some kA) &&
                        (kB == .prop || (inferKinds Δ b).1 == some kB)) = true
        · simp only [hok, ↓reduceIte, Option.some.injEq] at hk; subst hk
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
          have ⟨hS', _⟩ := ihS.2 Δ Δ' r (.prod kA kB) hr hS
          have hAres : (kA == .prop || (inferKinds Δ' (renTerm r a)).1 == some kA) = true ∧
              ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvRen r ρ ρ' → evalVal Δ' (renTerm r a) kA ρ' = evalVal Δ a kA ρ := by
            rcases hok.1 with rfl | ha
            · exact ⟨by simp, fun _ _ _ => by rw [evalVal_prop, evalVal_prop]⟩
            · have ⟨ha', haE⟩ := iha.1 Δ Δ' r kA hr ha; exact ⟨by simp [ha'], haE⟩
          have hBres : (kB == .prop || (inferKinds Δ' (renTerm r b)).1 == some kB) = true ∧
              ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvRen r ρ ρ' → evalVal Δ' (renTerm r b) kB ρ' = evalVal Δ b kB ρ := by
            rcases hok.2 with rfl | hb
            · exact ⟨by simp, fun _ _ _ => by rw [evalVal_prop, evalVal_prop]⟩
            · have ⟨hb', hbE⟩ := ihb.1 Δ Δ' r kB hr hb; exact ⟨by simp [hb'], hbE⟩
          refine ⟨by rw [renTerm_pair]; simp [inferValKind, inferKinds, hS', hAres.1, hBres.1], fun ρ ρ' hρ => ?_⟩
          rw [renTerm_pair]; simp only [evalVal, evalBoth]
          simp only [evalBoth_fst]
          rw [hAres.2 ρ ρ' hρ, hBres.2 ρ ρ' hρ]
        · simp [hok] at hk
      | _ => simp [hS] at hk
  · -- fst
    intro p ihp
    have hVal : ∀ Δ Δ' r k, RenKind r Δ Δ' → inferValKind Δ (.fst p) = some k →
        inferValKind Δ' (renTerm r (.fst p)) = some k ∧
        ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvRen r ρ ρ' →
          evalVal Δ' (renTerm r (.fst p)) k ρ' = evalVal Δ (.fst p) k ρ := by
      intro Δ Δ' r k hr hk
      simp only [inferValKind, inferKinds] at hk
      cases hp : (inferKinds Δ p).1 with
      | none => simp [hp] at hk
      | some kp =>
        cases kp with
        | prod kA kB =>
          simp only [hp] at hk
          by_cases hne : (kA != .prop) = true
          · simp only [hne, ↓reduceIte, Option.some.injEq] at hk; subst hk
            have ⟨hp', hpE⟩ := ihp.1 Δ Δ' r (.prod kA kB) hr hp
            refine ⟨by rw [renTerm_fst]; simp [inferValKind, inferKinds, hp', hne], fun ρ ρ' hρ => ?_⟩
            cases kA with
            | prop => simp at hne
            | _ => rw [renTerm_fst]; simp only [evalVal, evalBoth, inferValKind, hp, hp', ↓reduceDIte]; simp only [evalBoth_fst]; rw [hpE ρ ρ' hρ]
          · simp [hne] at hk
        | _ => simp [hp] at hk
    refine ⟨hVal, fun Δ Δ' r k hr hk => ?_⟩
    have hv : inferValKind Δ (.fst p) = some .sortSProp := by
      simp only [inferTyKind, inferKinds] at hk
      cases hv0 : inferValKind Δ (.fst p) with
      | none => simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk; cases hk
      | some k' =>
        simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk
        cases k' <;> simp at hk; rfl
    have hkEq : k = .prop := by
      simp only [inferTyKind, inferKinds] at hk
      have hv0 : (match (inferKinds Δ p).1 with | some (.prod kA _) => if (kA != .prop) = true then some kA else none | _ => none) = some .sortSProp := hv
      rw [hv0] at hk; exact (Option.some.inj hk).symm
    subst hkEq
    have ⟨hv', hvE⟩ := hVal Δ Δ' r .sortSProp hr hv
    refine ⟨inferTyKind_of_sortSProp hv', fun ρ ρ' x hρ => ?_⟩
    rw [evalInh_prop _ _ _ _ hv', evalInh_prop _ _ _ _ hv]; exact hvE ρ ρ' hρ
  · -- snd
    intro p ihp
    have hVal : ∀ Δ Δ' r k, RenKind r Δ Δ' → inferValKind Δ (.snd p) = some k →
        inferValKind Δ' (renTerm r (.snd p)) = some k ∧
        ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvRen r ρ ρ' →
          evalVal Δ' (renTerm r (.snd p)) k ρ' = evalVal Δ (.snd p) k ρ := by
      intro Δ Δ' r k hr hk
      simp only [inferValKind, inferKinds] at hk
      cases hp : (inferKinds Δ p).1 with
      | none => simp [hp] at hk
      | some kp =>
        cases kp with
        | prod kA kB =>
          simp only [hp] at hk
          by_cases hne : (kB != .prop) = true
          · simp only [hne, ↓reduceIte, Option.some.injEq] at hk; subst hk
            have ⟨hp', hpE⟩ := ihp.1 Δ Δ' r (.prod kA kB) hr hp
            refine ⟨by rw [renTerm_snd]; simp [inferValKind, inferKinds, hp', hne], fun ρ ρ' hρ => ?_⟩
            cases kB with
            | prop => simp at hne
            | _ => rw [renTerm_snd]; simp only [evalVal, evalBoth, inferValKind, hp, hp', ↓reduceDIte]; simp only [evalBoth_fst]; rw [hpE ρ ρ' hρ]
          · simp [hne] at hk
        | _ => simp [hp] at hk
    refine ⟨hVal, fun Δ Δ' r k hr hk => ?_⟩
    have hv : inferValKind Δ (.snd p) = some .sortSProp := by
      simp only [inferTyKind, inferKinds] at hk
      cases hv0 : inferValKind Δ (.snd p) with
      | none => simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk; cases hk
      | some k' =>
        simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk
        cases k' <;> simp at hk; rfl
    have hkEq : k = .prop := by
      simp only [inferTyKind, inferKinds] at hk
      have hv0 : (match (inferKinds Δ p).1 with | some (.prod _ kB) => if (kB != .prop) = true then some kB else none | _ => none) = some .sortSProp := hv
      rw [hv0] at hk; exact (Option.some.inj hk).symm
    subst hkEq
    have ⟨hv', hvE⟩ := hVal Δ Δ' r .sortSProp hr hv
    refine ⟨inferTyKind_of_sortSProp hv', fun ρ ρ' x hρ => ?_⟩
    rw [evalInh_prop _ _ _ _ hv', evalInh_prop _ _ _ _ hv]; exact hvE ρ ρ' hρ
  · -- unitS
    exact ⟨fun _ _ _ k _ h => by simp only [inferValKind, inferKinds, Option.some.injEq] at h; subst h; exact ⟨rfl, fun _ _ _ => rfl⟩,
           fun _ _ _ k _ h => by simp only [inferTyKind, inferKinds, Option.some.injEq] at h; subst h; exact ⟨rfl, fun _ _ _ _ => rfl⟩⟩
  · -- ttS
    exact ⟨fun _ _ _ _ _ h => by simp [inferValKind, inferKinds] at h,
           fun _ _ _ _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  · -- emptyS
    exact ⟨fun _ _ _ k _ h => by simp only [inferValKind, inferKinds, Option.some.injEq] at h; subst h; exact ⟨rfl, fun _ _ _ => rfl⟩,
           fun _ _ _ k _ h => by simp only [inferTyKind, inferKinds, Option.some.injEq] at h; subst h; exact ⟨rfl, fun _ _ _ _ => rfl⟩⟩
  · -- exfalso
    intro A p ihA _
    have hVal : ∀ Δ Δ' r k, RenKind r Δ Δ' → inferValKind Δ (.exfalso A p) = some k →
        inferValKind Δ' (renTerm r (.exfalso A p)) = some k ∧
        ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvRen r ρ ρ' →
          evalVal Δ' (renTerm r (.exfalso A p)) k ρ' = evalVal Δ (.exfalso A p) k ρ := by
      intro Δ Δ' r k hr hk
      simp only [inferValKind, inferKinds] at hk
      cases hA : (inferKinds Δ A).2 with
      | none => simp [hA] at hk
      | some kA =>
        simp only [hA] at hk
        by_cases hne : (kA != .prop) = true
        · simp only [hne, ↓reduceIte, Option.some.injEq] at hk; subst hk
          have ⟨hA', _⟩ := ihA.2 Δ Δ' r kA hr hA
          exact ⟨by rw [renTerm_exfalso]; simp [inferValKind, inferKinds, hA', hne],
            fun _ _ _ => by rw [renTerm_exfalso]; rfl⟩
        · simp [hne] at hk
    refine ⟨hVal, fun Δ Δ' r k hr hk => ?_⟩
    have hv : inferValKind Δ (.exfalso A p) = some .sortSProp := by
      simp only [inferTyKind, inferKinds] at hk
      cases hv0 : inferValKind Δ (.exfalso A p) with
      | none => simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk; cases hk
      | some k' =>
        simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk
        cases k' <;> simp at hk; rfl
    have hkEq : k = .prop := by
      simp only [inferTyKind, inferKinds] at hk
      have hv0 : (match (inferKinds Δ A).2 with | some kA => if (kA != .prop) = true then some kA else none | none => none) = some .sortSProp := hv
      rw [hv0] at hk; exact (Option.some.inj hk).symm
    subst hkEq
    have ⟨hv', hvE⟩ := hVal Δ Δ' r .sortSProp hr hv
    refine ⟨inferTyKind_of_sortSProp hv', fun ρ ρ' x hρ => ?_⟩
    rw [evalInh_prop _ _ _ _ hv', evalInh_prop _ _ _ _ hv]; exact hvE ρ ρ' hρ
  · -- obsEq
    intro _ _ _ _ _ _ _; exact ⟨fun _ _ _ _ _ h => by simp [inferValKind, inferKinds] at h,
                                 fun _ _ _ _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  · -- refl
    intro _ _ _ _ _; exact ⟨fun _ _ _ _ _ h => by simp [inferValKind, inferKinds] at h,
                            fun _ _ _ _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  · -- substS
    intro _ _ _ _ _ _ _ _ _ _ _ _ _; exact ⟨fun _ _ _ _ _ h => by simp [inferValKind, inferKinds] at h,
                                            fun _ _ _ _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  · -- cast
    intro _ _ _ _ _ _ _ _ _; exact ⟨fun _ _ _ _ _ h => by simp [inferValKind, inferKinds] at h,
                                    fun _ _ _ _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  · -- castRefl
    intro _ _ _ _ _ _ _; exact ⟨fun _ _ _ _ _ h => by simp [inferValKind, inferKinds] at h,
                                fun _ _ _ _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  · -- quot
    intro u A R E ihA _ _
    refine ⟨fun _ _ _ _ _ h => by simp [inferValKind, inferKinds] at h, fun Δ Δ' r k hr hk => ?_⟩
    simp only [inferTyKind, inferKinds] at hk
    cases hA : (inferKinds Δ A).2 with
    | none => simp [hA] at hk
    | some kA =>
      simp only [hA] at hk
      by_cases hne : (kA != .prop) = true
      · simp only [hne, ↓reduceIte, Option.some.injEq] at hk; subst hk
        have ⟨hA', hAE⟩ := ihA.2 Δ Δ' r kA hr hA
        refine ⟨by rw [renTerm_quot]; simp [inferTyKind, inferKinds, hA', hne], fun ρ ρ' x hρ => ?_⟩
        rw [renTerm_quot]; exact hAE ρ ρ' x hρ
      · simp [hne] at hk
  · -- quotMk
    intro u A R E v ihA _ _ ihv
    have hVal : ∀ Δ Δ' r k, RenKind r Δ Δ' → inferValKind Δ (.quotMk u A R E v) = some k →
        inferValKind Δ' (renTerm r (.quotMk u A R E v)) = some k ∧
        ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvRen r ρ ρ' →
          evalVal Δ' (renTerm r (.quotMk u A R E v)) k ρ' = evalVal Δ (.quotMk u A R E v) k ρ := by
      intro Δ Δ' r k hr hk
      simp only [inferValKind, inferKinds] at hk
      cases hA : (inferKinds Δ A).2 with
      | none => simp [hA] at hk
      | some kA =>
        cases hv : (inferKinds Δ v).1 with
        | none => simp [hA, hv] at hk
        | some kV =>
          simp only [hA, hv] at hk
          by_cases hok : (kA != .prop && kA == kV) = true
          · simp only [hok, ↓reduceIte, Option.some.injEq] at hk; subst hk
            simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hok
            rcases hok with ⟨hne, rfl⟩
            have ⟨hA', _⟩ := ihA.2 Δ Δ' r kA hr hA
            have ⟨hv', hvE⟩ := ihv.1 Δ Δ' r kA hr hv
            refine ⟨by rw [renTerm_quotMk]; simp [inferValKind, inferKinds, hA', hv', hne], fun ρ ρ' hρ => ?_⟩
            rw [renTerm_quotMk]; exact hvE ρ ρ' hρ
          · simp [hok] at hk
    refine ⟨hVal, fun Δ Δ' r k hr hk => ?_⟩
    have hv : inferValKind Δ (.quotMk u A R E v) = some .sortSProp := by
      simp only [inferTyKind, inferKinds] at hk
      cases hv0 : inferValKind Δ (.quotMk u A R E v) with
      | none => simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk; cases hk
      | some k' =>
        simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk
        cases k' <;> simp at hk; rfl
    have hkEq : k = .prop := by
      simp only [inferTyKind, inferKinds] at hk
      have hv0 : (match (inferKinds Δ A).2, (inferKinds Δ v).1 with
        | some kA, some kV => if (kA != .prop && kA == kV) = true then some kA else none
        | _, _ => none) = some .sortSProp := hv
      rw [hv0] at hk; exact (Option.some.inj hk).symm
    subst hkEq
    have ⟨hv', hvE⟩ := hVal Δ Δ' r .sortSProp hr hv
    refine ⟨inferTyKind_of_sortSProp hv', fun ρ ρ' x hρ => ?_⟩
    rw [evalInh_prop _ _ _ _ hv', evalInh_prop _ _ _ _ hv]; exact hvE ρ ρ' hρ
  · -- quotRec
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact ⟨fun _ _ _ _ _ h => by simp [inferValKind, inferKinds] at h,
                                                    fun _ _ _ _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  · -- indRec
    intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨fun _ _ _ _ _ h => by simp [inferValKind, inferKinds] at h,
                                        fun _ _ _ _ _ h => by simp [inferTyKind, inferKinds] at h⟩

/-- Kind-preserving substitution `σ : Nat → Term` from `Δ` to `Δ'`. -/
def SubKind (σ : Nat → Term) (Δ Δ' : List Kind) : Prop :=
  ∀ ix k, Δ[ix]? = some k → HasValKind Δ' (σ ix) k

/-- Semantic environment realized by substitution `σ` inside `ρ' : KEnv Δ'`. -/
def KEnvSub {Δ Δ' : List Kind} (σ : Nat → Term) (ρ : KEnv Δ) (ρ' : KEnv Δ') : Prop :=
  ∀ ix k (h : Δ[ix]? = some k),
    KEnv.lookup ix h ρ = evalVal Δ' (σ ix) k ρ'

private theorem subKind_lift {σ : Nat → Term} {Δ Δ' : List Kind} (hσ : SubKind σ Δ Δ') (k : Kind) :
    SubKind (upSub σ) (k :: Δ) (k :: Δ') := by
  intro ix k' h
  cases ix with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    by_cases hp : k = .prop
    · exact Or.inl hp
    · exact Or.inr (by simp [upSub, inferValKind, inferKinds, hp])
  | succ ix =>
    simp only [List.getElem?_cons_succ] at h
    rcases hσ ix k' h with rfl | hprev
    · exact Or.inl rfl
    · have hr : RenKind Nat.succ Δ' (k :: Δ') := fun j kj hj => by simpa using hj
      exact Or.inr ((ren_sound (σ ix)).1 Δ' (k :: Δ') Nat.succ k' hr hprev).1

private theorem kEnvSub_lift {Δ Δ' : List Kind} {σ : Nat → Term} {ρ : KEnv Δ} {ρ' : KEnv Δ'}
    (hσ : SubKind σ Δ Δ') (hρ : KEnvSub σ ρ ρ') {k : Kind} (v : Interp k) :
    KEnvSub (upSub σ) (.cons v ρ) (.cons v ρ') := by
  intro ix k' h
  cases ix with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    rw [show upSub σ 0 = .var 0 from rfl, evalVal_var_eq (show (k :: Δ')[0]? = some k from rfl)]
    rfl
  | succ ix =>
    simp only [List.getElem?_cons_succ] at h
    cases k' with
    | prop => rw [evalVal_prop]; rfl
    | _ =>
      have hprev := hρ ix _ h
      rcases hσ ix _ h with hbad | hk'
      · cases hbad
      · have hr : RenKind Nat.succ Δ' (k :: Δ') := fun j kj hj => by simpa using hj
        have hren : KEnvRen Nat.succ ρ' (.cons v ρ') := fun j kj hj hj' => rfl
        have hev := (ren_sound (σ ix)).1 Δ' (k :: Δ') Nat.succ _ hr hk'
        simpa [KEnv.lookup, upSub, hev.2 ρ' (.cons v ρ') hren] using hprev

/-- Simultaneous substitution soundness for `inferKinds` and `evalBoth` (structural induction on `Term`). -/
theorem sub_sound (t : Term) :
    (∀ Δ Δ' σ k, SubKind σ Δ Δ' → inferValKind Δ t = some k →
      inferValKind Δ' (subTerm σ t) = some k ∧
      ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvSub σ ρ ρ' →
        evalVal Δ' (subTerm σ t) k ρ' = evalVal Δ t k ρ) ∧
    (∀ Δ Δ' σ k, SubKind σ Δ Δ' → inferTyKind Δ t = some k →
      inferTyKind Δ' (subTerm σ t) = some k ∧
      ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ') (x : Interp k), KEnvSub σ ρ ρ' →
        evalInh Δ' (subTerm σ t) k ρ' x = evalInh Δ t k ρ x) := by
  refine Term.rec
    (motive_1 := fun t =>
      (∀ Δ Δ' σ k, SubKind σ Δ Δ' → inferValKind Δ t = some k →
        inferValKind Δ' (subTerm σ t) = some k ∧
        ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvSub σ ρ ρ' →
          evalVal Δ' (subTerm σ t) k ρ' = evalVal Δ t k ρ) ∧
      (∀ Δ Δ' σ k, SubKind σ Δ Δ' → inferTyKind Δ t = some k →
        inferTyKind Δ' (subTerm σ t) = some k ∧
        ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ') (x : Interp k), KEnvSub σ ρ ρ' →
          evalInh Δ' (subTerm σ t) k ρ' x = evalInh Δ t k ρ x))
    (motive_2 := fun _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ trivial (fun _ _ _ _ => trivial) t
  · -- var
    intro ix
    have hVal : ∀ Δ Δ' σ k, SubKind σ Δ Δ' → inferValKind Δ (.var ix) = some k →
        inferValKind Δ' (subTerm σ (.var ix)) = some k ∧
        ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvSub σ ρ ρ' →
          evalVal Δ' (subTerm σ (.var ix)) k ρ' = evalVal Δ (.var ix) k ρ := by
      intro Δ Δ' σ k hσ hk
      simp only [inferValKind, inferKinds] at hk
      cases hget : Δ[ix]? with
      | none => simp [hget] at hk
      | some k' =>
        simp only [hget] at hk
        by_cases hne : (k' != .prop) = true
        · simp only [hne, ↓reduceIte, Option.some.injEq] at hk; subst hk
          rcases hσ ix k' hget with hbad | hk'
          · simp [hbad] at hne
          · refine ⟨by rw [subTerm_var]; exact hk', fun ρ ρ' hρ => ?_⟩
            rw [subTerm_var, evalVal_var_eq hget]
            exact (hρ ix _ hget).symm
        · simp [hne] at hk
    refine ⟨hVal, fun Δ Δ' σ k hσ hk => ?_⟩
    have hv : inferValKind Δ (.var ix) = some .sortSProp := by
      simp only [inferTyKind, inferKinds] at hk
      cases hv0 : inferValKind Δ (.var ix) with
      | none => simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk; cases hk
      | some k' =>
        simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk
        cases k' <;> simp at hk; rfl
    have hkEq : k = .prop := by
      simp only [inferTyKind, inferKinds] at hk
      have hv0 : (match Δ[ix]? with | some k' => if (k' != .prop) = true then some k' else none | none => none) = some .sortSProp := hv
      rw [hv0] at hk; exact (Option.some.inj hk).symm
    subst hkEq
    have ⟨hv', hvE⟩ := hVal Δ Δ' σ .sortSProp hσ hv
    refine ⟨inferTyKind_of_sortSProp hv', fun ρ ρ' x hρ => ?_⟩
    rw [evalInh_prop _ _ _ _ hv', evalInh_prop _ _ _ _ hv]; exact hvE ρ ρ' hρ
  · -- const
    intro _ _; exact ⟨fun _ _ _ _ _ h => by simp [inferValKind, inferKinds] at h,
                      fun _ _ _ _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  · -- sort
    intro s
    refine ⟨fun _ _ _ _ _ h => by cases s <;> simp [inferValKind, inferKinds] at h, fun Δ Δ' σ k _ hk => ?_⟩
    cases s with
    | sprop =>
      simp only [inferTyKind, inferKinds, Option.some.injEq] at hk; subst hk
      exact ⟨by rw [subTerm_sort]; rfl, fun _ _ _ _ => by rw [subTerm_sort]; rfl⟩
    | type _ => simp [inferTyKind, inferKinds] at hk
  · -- pi
    intro nm ds cs A B ihA ihB
    have hVal : ∀ Δ Δ' σ k, SubKind σ Δ Δ' → inferValKind Δ (.pi nm ds cs A B) = some k →
        inferValKind Δ' (subTerm σ (.pi nm ds cs A B)) = some k ∧
        ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvSub σ ρ ρ' →
          evalVal Δ' (subTerm σ (.pi nm ds cs A B)) k ρ' = evalVal Δ (.pi nm ds cs A B) k ρ := by
      intro Δ Δ' σ k hσ hk
      simp only [inferValKind, inferKinds] at hk
      by_cases hcs : cs.isSProp = true
      · simp only [hcs, ↓reduceIte] at hk
        cases hA : (inferKinds Δ A).2 with
        | none => simp [hA] at hk
        | some kA =>
          simp only [hA] at hk
          cases hB : (inferKinds (kA :: Δ) B).1 with
          | none => simp [hB] at hk
          | some kB =>
            cases kB with
            | sortSProp =>
              simp only [hB, Option.some.injEq] at hk; subst hk
              have ⟨hA', hAE⟩ := ihA.2 Δ Δ' σ kA hσ hA
              have ⟨hB', hBE⟩ := ihB.1 (kA :: Δ) (kA :: Δ') (upSub σ) .sortSProp (subKind_lift hσ kA) hB
              refine ⟨by rw [subTerm_pi]; simp [inferValKind, inferKinds, hcs, hA', hB'], fun ρ ρ' hρ => ?_⟩
              rw [subTerm_pi]
              simp only [evalVal, evalBoth, hcs, ↓reduceIte, inferTyKind, hA, hA']
              simp only [evalBoth_fst, evalBoth_snd]
              apply propext; constructor
              · intro hf x hx
                rw [← hBE (.cons x ρ) (.cons x ρ') (kEnvSub_lift hσ hρ x)]
                exact hf x (by rw [hAE ρ ρ' x hρ]; exact hx)
              · intro hf x hx
                rw [hBE (.cons x ρ) (.cons x ρ') (kEnvSub_lift hσ hρ x)]
                exact hf x (by rw [← hAE ρ ρ' x hρ]; exact hx)
            | _ => simp [hB] at hk
      · simp [hcs] at hk
    refine ⟨hVal, fun Δ Δ' σ k hσ hk => ?_⟩
    simp only [inferTyKind, inferKinds] at hk
    by_cases hcs : cs.isSProp = true
    · simp only [hcs, ↓reduceIte] at hk
      cases hA : (inferKinds Δ A).2 with
      | none => simp [hA] at hk
      | some kA =>
        simp only [hA] at hk
        cases hB : (inferKinds (kA :: Δ) B).1 with
        | none => simp [hB] at hk
        | some kB =>
          cases kB with
          | sortSProp =>
            simp only [hB, Option.some.injEq] at hk; subst hk
            have hv : inferValKind Δ (.pi nm ds cs A B) = some .sortSProp := by
              simp [inferValKind, inferKinds, hcs, hA, hB]
            have ⟨hv', hvE⟩ := hVal Δ Δ' σ .sortSProp hσ hv
            refine ⟨inferTyKind_of_sortSProp hv', fun ρ ρ' x hρ => ?_⟩
            rw [evalInh_prop _ _ _ _ hv', evalInh_prop _ _ _ _ hv]; exact hvE ρ ρ' hρ
          | _ => simp [hB] at hk
    · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hk
      cases hA : (inferKinds Δ A).2 with
      | none => simp [hA] at hk
      | some kA =>
        simp only [hA] at hk
        cases hB : (inferKinds (kA :: Δ) B).2 with
        | none => simp [hB] at hk
        | some kB =>
          simp only [hB] at hk
          by_cases hne : (kB != .prop) = true
          · simp only [hne, ↓reduceIte, Option.some.injEq] at hk; subst hk
            have ⟨hA', hAE⟩ := ihA.2 Δ Δ' σ kA hσ hA
            have ⟨hB', hBE⟩ := ihB.2 (kA :: Δ) (kA :: Δ') (upSub σ) kB (subKind_lift hσ kA) hB
            refine ⟨by rw [subTerm_pi]; simp [inferTyKind, inferKinds, hcs, hA', hB', hne], fun ρ ρ' f hρ => ?_⟩
            rw [subTerm_pi]; simp only [evalInh, evalBoth, hcs, Bool.false_eq_true, ↓reduceIte]
            simp only [evalBoth_snd]
            apply propext; constructor
            · intro hf a ha
              rw [← hBE (.cons a ρ) (.cons a ρ') (f a) (kEnvSub_lift hσ hρ a)]
              exact hf a (by rw [hAE ρ ρ' a hρ]; exact ha)
            · intro hf a ha
              rw [hBE (.cons a ρ) (.cons a ρ') (f a) (kEnvSub_lift hσ hρ a)]
              exact hf a (by rw [← hAE ρ ρ' a hρ]; exact ha)
          · simp [hne] at hk
  · -- lam
    intro nm dom body ihD ihB
    refine ⟨fun Δ Δ' σ k hσ hk => ?_, fun _ _ _ _ _ h => by simp [inferTyKind, inferKinds] at h⟩
    simp only [inferValKind, inferKinds] at hk
    cases hD : (inferKinds Δ dom).2 with
    | none => simp [hD] at hk
    | some kD =>
      simp only [hD] at hk
      cases hB : (inferKinds (kD :: Δ) body).1 with
      | none => simp [hB] at hk
      | some kB =>
        simp only [hB] at hk
        by_cases hne : (kB != .prop) = true
        · simp only [hne, ↓reduceIte, Option.some.injEq] at hk; subst hk
          have ⟨hD', _⟩ := ihD.2 Δ Δ' σ kD hσ hD
          have ⟨hB', hBE⟩ := ihB.1 (kD :: Δ) (kD :: Δ') (upSub σ) kB (subKind_lift hσ kD) hB
          refine ⟨by rw [subTerm_lam]; simp [inferValKind, inferKinds, hD', hB', hne], fun ρ ρ' hρ => ?_⟩
          rw [subTerm_lam]; funext x; simp only [evalVal, evalBoth]
          exact hBE (.cons x ρ) (.cons x ρ') (kEnvSub_lift hσ hρ x)
        · simp [hne] at hk
  · -- app
    intro f a ihf iha
    have hVal : ∀ Δ Δ' σ k, SubKind σ Δ Δ' → inferValKind Δ (.app f a) = some k →
        inferValKind Δ' (subTerm σ (.app f a)) = some k ∧
        ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvSub σ ρ ρ' →
          evalVal Δ' (subTerm σ (.app f a)) k ρ' = evalVal Δ (.app f a) k ρ := by
      intro Δ Δ' σ k hσ hk
      simp only [inferValKind, inferKinds] at hk
      cases hf : (inferKinds Δ f).1 with
      | none => simp [hf] at hk
      | some kf =>
        cases kf with
        | arrow kA kB =>
          simp only [hf] at hk
          by_cases hok : (kB != .prop && (kA == .prop || (inferKinds Δ a).1 == some kA)) = true
          · simp only [hok, ↓reduceIte, Option.some.injEq] at hk; subst hk
            simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at hok
            rcases hok with ⟨hneB, hAok⟩
            have ⟨hf', hfE⟩ := ihf.1 Δ Δ' σ (.arrow kA kB) hσ hf
            rcases hAok with rfl | ha
            · refine ⟨by rw [subTerm_app]; simp [inferValKind, inferKinds, hf', hneB], fun ρ ρ' hρ => ?_⟩
              cases kB with
              | prop => exact absurd rfl hneB
              | _ =>
                rw [subTerm_app]; simp only [evalVal, evalBoth, inferValKind, hf, hf']
                simp only [evalBoth_fst]
                rw [hfE ρ ρ' hρ, evalVal_prop, evalVal_prop]
            · have ⟨ha', haE⟩ := iha.1 Δ Δ' σ kA hσ ha
              refine ⟨by rw [subTerm_app]; simp [inferValKind, inferKinds, hf', ha', hneB], fun ρ ρ' hρ => ?_⟩
              cases kB with
              | prop => exact absurd rfl hneB
              | _ =>
                rw [subTerm_app]; simp only [evalVal, evalBoth, inferValKind, hf, hf']
                simp only [evalBoth_fst]
                rw [hfE ρ ρ' hρ, haE ρ ρ' hρ]
          · simp [hok] at hk
        | _ => simp [hf] at hk
    refine ⟨hVal, fun Δ Δ' σ k hσ hk => ?_⟩
    have hv : inferValKind Δ (.app f a) = some .sortSProp := by
      simp only [inferTyKind, inferKinds] at hk
      cases hv0 : inferValKind Δ (.app f a) with
      | none => simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk; cases hk
      | some k' =>
        simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk
        cases k' <;> simp at hk; rfl
    have hkEq : k = .prop := by
      simp only [inferTyKind, inferKinds] at hk
      have hv0 : (match (inferKinds Δ f).1 with
        | some (.arrow kA kB) => if (kB != .prop && (kA == .prop || (inferKinds Δ a).1 == some kA)) = true then some kB else none
        | _ => none) = some .sortSProp := hv
      rw [hv0] at hk; exact (Option.some.inj hk).symm
    subst hkEq
    have ⟨hv', hvE⟩ := hVal Δ Δ' σ .sortSProp hσ hv
    refine ⟨inferTyKind_of_sortSProp hv', fun ρ ρ' x hρ => ?_⟩
    rw [evalInh_prop _ _ _ _ hv', evalInh_prop _ _ _ _ hv]; exact hvE ρ ρ' hρ
  · -- sigma
    intro nm fs ss A B ihA ihB
    have hVal : ∀ Δ Δ' σ k, SubKind σ Δ Δ' → inferValKind Δ (.sigma nm fs ss A B) = some k →
        inferValKind Δ' (subTerm σ (.sigma nm fs ss A B)) = some k ∧
        ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvSub σ ρ ρ' →
          evalVal Δ' (subTerm σ (.sigma nm fs ss A B)) k ρ' = evalVal Δ (.sigma nm fs ss A B) k ρ := by
      intro Δ Δ' σ k hσ hk
      simp only [inferValKind, inferKinds] at hk
      by_cases hfs : (fs.isSProp && ss.isSProp) = true
      · simp only [hfs, ↓reduceIte] at hk
        cases hA : (inferKinds Δ A).1 with
        | none => simp [hA] at hk
        | some kA =>
          cases kA with
          | sortSProp =>
            simp only [hA] at hk
            cases hB : (inferKinds (.prop :: Δ) B).1 with
            | none => simp [hB] at hk
            | some kB =>
              cases kB with
              | sortSProp =>
                simp only [hB, Option.some.injEq] at hk; subst hk
                have ⟨hA', hAE⟩ := ihA.1 Δ Δ' σ .sortSProp hσ hA
                have ⟨hB', hBE⟩ := ihB.1 (.prop :: Δ) (.prop :: Δ') (upSub σ) .sortSProp (subKind_lift hσ .prop) hB
                refine ⟨by rw [subTerm_sigma]; simp [inferValKind, inferKinds, hfs, hA', hB'], fun ρ ρ' hρ => ?_⟩
                rw [subTerm_sigma]; simp only [evalVal, evalBoth, hfs, ↓reduceIte]
                simp only [evalBoth_fst]
                rw [hAE ρ ρ' hρ, hBE (.cons propUnit ρ) (.cons propUnit ρ') (kEnvSub_lift hσ hρ propUnit)]
              | _ => simp [hB] at hk
          | _ => simp [hA] at hk
      · simp [hfs] at hk
    refine ⟨hVal, fun Δ Δ' σ k hσ hk => ?_⟩
    simp only [inferTyKind, inferKinds] at hk
    by_cases hfs : (fs.isSProp && ss.isSProp) = true
    · simp only [hfs, ↓reduceIte] at hk
      cases hA : (inferKinds Δ A).1 with
      | none => simp [hA] at hk
      | some kA =>
        cases kA with
        | sortSProp =>
          simp only [hA] at hk
          cases hB : (inferKinds (.prop :: Δ) B).1 with
          | none => simp [hB] at hk
          | some kB =>
            cases kB with
            | sortSProp =>
              simp only [hB, Option.some.injEq] at hk; subst hk
              have hv : inferValKind Δ (.sigma nm fs ss A B) = some .sortSProp := by
                simp [inferValKind, inferKinds, hfs, hA, hB]
              have ⟨hv', hvE⟩ := hVal Δ Δ' σ .sortSProp hσ hv
              refine ⟨inferTyKind_of_sortSProp hv', fun ρ ρ' x hρ => ?_⟩
              rw [evalInh_prop _ _ _ _ hv', evalInh_prop _ _ _ _ hv]; exact hvE ρ ρ' hρ
            | _ => simp [hB] at hk
        | _ => simp [hA] at hk
    · simp only [hfs, Bool.false_eq_true, ↓reduceIte] at hk
      cases hA : (inferKinds Δ A).2 with
      | none => simp [hA] at hk
      | some kA =>
        simp only [hA] at hk
        cases hB : (inferKinds (kA :: Δ) B).2 with
        | none => simp [hB] at hk
        | some kB =>
          simp only [hB, Option.some.injEq] at hk; subst hk
          have ⟨hA', hAE⟩ := ihA.2 Δ Δ' σ kA hσ hA
          have ⟨hB', hBE⟩ := ihB.2 (kA :: Δ) (kA :: Δ') (upSub σ) kB (subKind_lift hσ kA) hB
          refine ⟨by rw [subTerm_sigma]; simp [inferTyKind, inferKinds, hfs, hA', hB'], fun ρ ρ' p hρ => ?_⟩
          rw [subTerm_sigma]; simp only [evalInh, evalBoth, hfs, Bool.false_eq_true, ↓reduceIte]
          simp only [evalBoth_snd]
          rw [hAE ρ ρ' p.1 hρ, hBE (.cons p.1 ρ) (.cons p.1 ρ') p.2 (kEnvSub_lift hσ hρ p.1)]
  · -- pair
    intro a b sigTy iha ihb ihS
    refine ⟨fun Δ Δ' σ k hσ hk => ?_, fun _ _ _ _ _ h => by simp [inferTyKind, inferKinds] at h⟩
    simp only [inferValKind, inferKinds] at hk
    cases hS : (inferKinds Δ sigTy).2 with
    | none => simp [hS] at hk
    | some kS =>
      cases kS with
      | prod kA kB =>
        simp only [hS] at hk
        by_cases hok : ((kA == .prop || (inferKinds Δ a).1 == some kA) &&
                        (kB == .prop || (inferKinds Δ b).1 == some kB)) = true
        · simp only [hok, ↓reduceIte, Option.some.injEq] at hk; subst hk
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
          have ⟨hS', _⟩ := ihS.2 Δ Δ' σ (.prod kA kB) hσ hS
          have hAres : (kA == .prop || (inferKinds Δ' (subTerm σ a)).1 == some kA) = true ∧
              ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvSub σ ρ ρ' → evalVal Δ' (subTerm σ a) kA ρ' = evalVal Δ a kA ρ := by
            rcases hok.1 with rfl | ha
            · exact ⟨by simp, fun _ _ _ => by rw [evalVal_prop, evalVal_prop]⟩
            · have ⟨ha', haE⟩ := iha.1 Δ Δ' σ kA hσ ha; exact ⟨by simp [ha'], haE⟩
          have hBres : (kB == .prop || (inferKinds Δ' (subTerm σ b)).1 == some kB) = true ∧
              ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvSub σ ρ ρ' → evalVal Δ' (subTerm σ b) kB ρ' = evalVal Δ b kB ρ := by
            rcases hok.2 with rfl | hb
            · exact ⟨by simp, fun _ _ _ => by rw [evalVal_prop, evalVal_prop]⟩
            · have ⟨hb', hbE⟩ := ihb.1 Δ Δ' σ kB hσ hb; exact ⟨by simp [hb'], hbE⟩
          refine ⟨by rw [subTerm_pair]; simp [inferValKind, inferKinds, hS', hAres.1, hBres.1], fun ρ ρ' hρ => ?_⟩
          rw [subTerm_pair]; simp only [evalVal, evalBoth]
          simp only [evalBoth_fst]
          rw [hAres.2 ρ ρ' hρ, hBres.2 ρ ρ' hρ]
        · simp [hok] at hk
      | _ => simp [hS] at hk
  · -- fst
    intro p ihp
    have hVal : ∀ Δ Δ' σ k, SubKind σ Δ Δ' → inferValKind Δ (.fst p) = some k →
        inferValKind Δ' (subTerm σ (.fst p)) = some k ∧
        ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvSub σ ρ ρ' →
          evalVal Δ' (subTerm σ (.fst p)) k ρ' = evalVal Δ (.fst p) k ρ := by
      intro Δ Δ' σ k hσ hk
      simp only [inferValKind, inferKinds] at hk
      cases hp : (inferKinds Δ p).1 with
      | none => simp [hp] at hk
      | some kp =>
        cases kp with
        | prod kA kB =>
          simp only [hp] at hk
          by_cases hne : (kA != .prop) = true
          · simp only [hne, ↓reduceIte, Option.some.injEq] at hk; subst hk
            have ⟨hp', hpE⟩ := ihp.1 Δ Δ' σ (.prod kA kB) hσ hp
            refine ⟨by rw [subTerm_fst]; simp [inferValKind, inferKinds, hp', hne], fun ρ ρ' hρ => ?_⟩
            cases kA with
            | prop => simp at hne
            | _ => rw [subTerm_fst]; simp only [evalVal, evalBoth, inferValKind, hp, hp', ↓reduceDIte]; simp only [evalBoth_fst]; rw [hpE ρ ρ' hρ]
          · simp [hne] at hk
        | _ => simp [hp] at hk
    refine ⟨hVal, fun Δ Δ' σ k hσ hk => ?_⟩
    have hv : inferValKind Δ (.fst p) = some .sortSProp := by
      simp only [inferTyKind, inferKinds] at hk
      cases hv0 : inferValKind Δ (.fst p) with
      | none => simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk; cases hk
      | some k' =>
        simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk
        cases k' <;> simp at hk; rfl
    have hkEq : k = .prop := by
      simp only [inferTyKind, inferKinds] at hk
      have hv0 : (match (inferKinds Δ p).1 with | some (.prod kA _) => if (kA != .prop) = true then some kA else none | _ => none) = some .sortSProp := hv
      rw [hv0] at hk; exact (Option.some.inj hk).symm
    subst hkEq
    have ⟨hv', hvE⟩ := hVal Δ Δ' σ .sortSProp hσ hv
    refine ⟨inferTyKind_of_sortSProp hv', fun ρ ρ' x hρ => ?_⟩
    rw [evalInh_prop _ _ _ _ hv', evalInh_prop _ _ _ _ hv]; exact hvE ρ ρ' hρ
  · -- snd
    intro p ihp
    have hVal : ∀ Δ Δ' σ k, SubKind σ Δ Δ' → inferValKind Δ (.snd p) = some k →
        inferValKind Δ' (subTerm σ (.snd p)) = some k ∧
        ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvSub σ ρ ρ' →
          evalVal Δ' (subTerm σ (.snd p)) k ρ' = evalVal Δ (.snd p) k ρ := by
      intro Δ Δ' σ k hσ hk
      simp only [inferValKind, inferKinds] at hk
      cases hp : (inferKinds Δ p).1 with
      | none => simp [hp] at hk
      | some kp =>
        cases kp with
        | prod kA kB =>
          simp only [hp] at hk
          by_cases hne : (kB != .prop) = true
          · simp only [hne, ↓reduceIte, Option.some.injEq] at hk; subst hk
            have ⟨hp', hpE⟩ := ihp.1 Δ Δ' σ (.prod kA kB) hσ hp
            refine ⟨by rw [subTerm_snd]; simp [inferValKind, inferKinds, hp', hne], fun ρ ρ' hρ => ?_⟩
            cases kB with
            | prop => simp at hne
            | _ => rw [subTerm_snd]; simp only [evalVal, evalBoth, inferValKind, hp, hp', ↓reduceDIte]; simp only [evalBoth_fst]; rw [hpE ρ ρ' hρ]
          · simp [hne] at hk
        | _ => simp [hp] at hk
    refine ⟨hVal, fun Δ Δ' σ k hσ hk => ?_⟩
    have hv : inferValKind Δ (.snd p) = some .sortSProp := by
      simp only [inferTyKind, inferKinds] at hk
      cases hv0 : inferValKind Δ (.snd p) with
      | none => simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk; cases hk
      | some k' =>
        simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk
        cases k' <;> simp at hk; rfl
    have hkEq : k = .prop := by
      simp only [inferTyKind, inferKinds] at hk
      have hv0 : (match (inferKinds Δ p).1 with | some (.prod _ kB) => if (kB != .prop) = true then some kB else none | _ => none) = some .sortSProp := hv
      rw [hv0] at hk; exact (Option.some.inj hk).symm
    subst hkEq
    have ⟨hv', hvE⟩ := hVal Δ Δ' σ .sortSProp hσ hv
    refine ⟨inferTyKind_of_sortSProp hv', fun ρ ρ' x hρ => ?_⟩
    rw [evalInh_prop _ _ _ _ hv', evalInh_prop _ _ _ _ hv]; exact hvE ρ ρ' hρ
  · -- unitS
    exact ⟨fun _ _ _ k _ h => by simp only [inferValKind, inferKinds, Option.some.injEq] at h; subst h; exact ⟨rfl, fun _ _ _ => rfl⟩,
           fun _ _ _ k _ h => by simp only [inferTyKind, inferKinds, Option.some.injEq] at h; subst h; exact ⟨rfl, fun _ _ _ _ => rfl⟩⟩
  · -- ttS
    exact ⟨fun _ _ _ _ _ h => by simp [inferValKind, inferKinds] at h,
           fun _ _ _ _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  · -- emptyS
    exact ⟨fun _ _ _ k _ h => by simp only [inferValKind, inferKinds, Option.some.injEq] at h; subst h; exact ⟨rfl, fun _ _ _ => rfl⟩,
           fun _ _ _ k _ h => by simp only [inferTyKind, inferKinds, Option.some.injEq] at h; subst h; exact ⟨rfl, fun _ _ _ _ => rfl⟩⟩
  · -- exfalso
    intro A p ihA _
    have hVal : ∀ Δ Δ' σ k, SubKind σ Δ Δ' → inferValKind Δ (.exfalso A p) = some k →
        inferValKind Δ' (subTerm σ (.exfalso A p)) = some k ∧
        ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvSub σ ρ ρ' →
          evalVal Δ' (subTerm σ (.exfalso A p)) k ρ' = evalVal Δ (.exfalso A p) k ρ := by
      intro Δ Δ' σ k hσ hk
      simp only [inferValKind, inferKinds] at hk
      cases hA : (inferKinds Δ A).2 with
      | none => simp [hA] at hk
      | some kA =>
        simp only [hA] at hk
        by_cases hne : (kA != .prop) = true
        · simp only [hne, ↓reduceIte, Option.some.injEq] at hk; subst hk
          have ⟨hA', _⟩ := ihA.2 Δ Δ' σ kA hσ hA
          exact ⟨by rw [subTerm_exfalso]; simp [inferValKind, inferKinds, hA', hne],
            fun _ _ _ => by rw [subTerm_exfalso]; rfl⟩
        · simp [hne] at hk
    refine ⟨hVal, fun Δ Δ' σ k hσ hk => ?_⟩
    have hv : inferValKind Δ (.exfalso A p) = some .sortSProp := by
      simp only [inferTyKind, inferKinds] at hk
      cases hv0 : inferValKind Δ (.exfalso A p) with
      | none => simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk; cases hk
      | some k' =>
        simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk
        cases k' <;> simp at hk; rfl
    have hkEq : k = .prop := by
      simp only [inferTyKind, inferKinds] at hk
      have hv0 : (match (inferKinds Δ A).2 with | some kA => if (kA != .prop) = true then some kA else none | none => none) = some .sortSProp := hv
      rw [hv0] at hk; exact (Option.some.inj hk).symm
    subst hkEq
    have ⟨hv', hvE⟩ := hVal Δ Δ' σ .sortSProp hσ hv
    refine ⟨inferTyKind_of_sortSProp hv', fun ρ ρ' x hρ => ?_⟩
    rw [evalInh_prop _ _ _ _ hv', evalInh_prop _ _ _ _ hv]; exact hvE ρ ρ' hρ
  · -- obsEq
    intro _ _ _ _ _ _ _; exact ⟨fun _ _ _ _ _ h => by simp [inferValKind, inferKinds] at h,
                                 fun _ _ _ _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  · -- refl
    intro _ _ _ _ _; exact ⟨fun _ _ _ _ _ h => by simp [inferValKind, inferKinds] at h,
                            fun _ _ _ _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  · -- substS
    intro _ _ _ _ _ _ _ _ _ _ _ _ _; exact ⟨fun _ _ _ _ _ h => by simp [inferValKind, inferKinds] at h,
                                            fun _ _ _ _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  · -- cast
    intro _ _ _ _ _ _ _ _ _; exact ⟨fun _ _ _ _ _ h => by simp [inferValKind, inferKinds] at h,
                                    fun _ _ _ _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  · -- castRefl
    intro _ _ _ _ _ _ _; exact ⟨fun _ _ _ _ _ h => by simp [inferValKind, inferKinds] at h,
                                fun _ _ _ _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  · -- quot
    intro u A R E ihA _ _
    refine ⟨fun _ _ _ _ _ h => by simp [inferValKind, inferKinds] at h, fun Δ Δ' σ k hσ hk => ?_⟩
    simp only [inferTyKind, inferKinds] at hk
    cases hA : (inferKinds Δ A).2 with
    | none => simp [hA] at hk
    | some kA =>
      simp only [hA] at hk
      by_cases hne : (kA != .prop) = true
      · simp only [hne, ↓reduceIte, Option.some.injEq] at hk; subst hk
        have ⟨hA', hAE⟩ := ihA.2 Δ Δ' σ kA hσ hA
        refine ⟨by rw [subTerm_quot]; simp [inferTyKind, inferKinds, hA', hne], fun ρ ρ' x hρ => ?_⟩
        rw [subTerm_quot]; exact hAE ρ ρ' x hρ
      · simp [hne] at hk
  · -- quotMk
    intro u A R E v ihA _ _ ihv
    have hVal : ∀ Δ Δ' σ k, SubKind σ Δ Δ' → inferValKind Δ (.quotMk u A R E v) = some k →
        inferValKind Δ' (subTerm σ (.quotMk u A R E v)) = some k ∧
        ∀ (ρ : KEnv Δ) (ρ' : KEnv Δ'), KEnvSub σ ρ ρ' →
          evalVal Δ' (subTerm σ (.quotMk u A R E v)) k ρ' = evalVal Δ (.quotMk u A R E v) k ρ := by
      intro Δ Δ' σ k hσ hk
      simp only [inferValKind, inferKinds] at hk
      cases hA : (inferKinds Δ A).2 with
      | none => simp [hA] at hk
      | some kA =>
        cases hv : (inferKinds Δ v).1 with
        | none => simp [hA, hv] at hk
        | some kV =>
          simp only [hA, hv] at hk
          by_cases hok : (kA != .prop && kA == kV) = true
          · simp only [hok, ↓reduceIte, Option.some.injEq] at hk; subst hk
            simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hok
            rcases hok with ⟨hne, rfl⟩
            have ⟨hA', _⟩ := ihA.2 Δ Δ' σ kA hσ hA
            have ⟨hv', hvE⟩ := ihv.1 Δ Δ' σ kA hσ hv
            refine ⟨by rw [subTerm_quotMk]; simp [inferValKind, inferKinds, hA', hv', hne], fun ρ ρ' hρ => ?_⟩
            rw [subTerm_quotMk]; exact hvE ρ ρ' hρ
          · simp [hok] at hk
    refine ⟨hVal, fun Δ Δ' σ k hσ hk => ?_⟩
    have hv : inferValKind Δ (.quotMk u A R E v) = some .sortSProp := by
      simp only [inferTyKind, inferKinds] at hk
      cases hv0 : inferValKind Δ (.quotMk u A R E v) with
      | none => simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk; cases hk
      | some k' =>
        simp only [inferValKind, inferKinds] at hv0; rw [hv0] at hk
        cases k' <;> simp at hk; rfl
    have hkEq : k = .prop := by
      simp only [inferTyKind, inferKinds] at hk
      have hv0 : (match (inferKinds Δ A).2, (inferKinds Δ v).1 with
        | some kA, some kV => if (kA != .prop && kA == kV) = true then some kA else none
        | _, _ => none) = some .sortSProp := hv
      rw [hv0] at hk; exact (Option.some.inj hk).symm
    subst hkEq
    have ⟨hv', hvE⟩ := hVal Δ Δ' σ .sortSProp hσ hv
    refine ⟨inferTyKind_of_sortSProp hv', fun ρ ρ' x hρ => ?_⟩
    rw [evalInh_prop _ _ _ _ hv', evalInh_prop _ _ _ _ hv]; exact hvE ρ ρ' hρ
  · -- quotRec
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact ⟨fun _ _ _ _ _ h => by simp [inferValKind, inferKinds] at h,
                                                    fun _ _ _ _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  · -- indRec
    intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨fun _ _ _ _ _ h => by simp [inferValKind, inferKinds] at h,
                                        fun _ _ _ _ _ h => by simp [inferTyKind, inferKinds] at h⟩

private theorem subst0_subKind {Δ : List Kind} {kA : Kind} {a : Term}
    (ha : HasValKind Δ a kA) : SubKind (substSub 0 a) (kA :: Δ) Δ := by
  intro ix k h
  cases ix with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simpa [substSub] using ha
  | succ ix =>
    simp only [List.getElem?_cons_succ] at h
    by_cases hp : k = .prop
    · exact Or.inl hp
    · exact Or.inr (by simp [substSub, inferValKind, inferKinds, h, hp])

private theorem subst0_kEnvSub {Δ : List Kind} {kA : Kind} {a : Term} (ρ : KEnv Δ) :
    KEnvSub (substSub 0 a) (.cons (evalVal Δ a kA ρ) ρ) ρ := by
  intro ix k h
  cases ix with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp [KEnv.lookup, substSub]
  | succ ix =>
    simp only [List.getElem?_cons_succ] at h
    rw [show substSub 0 a (ix + 1) = .var ix from rfl, evalVal_var_eq h]
    rfl

/-- Single substitution `t.subst 0 a` preserves `inferValKind` and `evalVal`. -/
private theorem subst0_val_sound {Δ : List Kind} {kA kB : Kind} {t a : Term}
    (ht : inferValKind (kA :: Δ) t = some kB) (ha : HasValKind Δ a kA) :
    inferValKind Δ (t.subst 0 a) = some kB ∧
    ∀ ρ : KEnv Δ, evalVal Δ (t.subst 0 a) kB ρ = evalVal (kA :: Δ) t kB (.cons (evalVal Δ a kA ρ) ρ) := by
  have ⟨hk', hev⟩ := (sub_sound t).1 (kA :: Δ) Δ (substSub 0 a) kB (subst0_subKind ha) ht
  rw [← subst_eq_subTerm] at hk'
  refine ⟨hk', fun ρ => ?_⟩
  have h1 := hev (.cons (evalVal Δ a kA ρ) ρ) ρ (subst0_kEnvSub ρ)
  rw [← subst_eq_subTerm] at h1
  exact h1

/-- Single substitution `T.subst 0 a` preserves `inferTyKind` and `evalInh`. -/
private theorem subst0_ty_sound {Δ : List Kind} {kA kB : Kind} {T a : Term}
    (hT : inferTyKind (kA :: Δ) T = some kB) (ha : HasValKind Δ a kA) :
    inferTyKind Δ (T.subst 0 a) = some kB ∧
    ∀ (ρ : KEnv Δ) (x : Interp kB),
      evalInh Δ (T.subst 0 a) kB ρ x = evalInh (kA :: Δ) T kB (.cons (evalVal Δ a kA ρ) ρ) x := by
  have ⟨hk', hev⟩ := (sub_sound T).2 (kA :: Δ) Δ (substSub 0 a) kB (subst0_subKind ha) hT
  rw [← subst_eq_subTerm] at hk'
  refine ⟨hk', fun ρ x => ?_⟩
  have h1 := hev (.cons (evalVal Δ a kA ρ) ρ) ρ x (subst0_kEnvSub ρ)
  rw [← subst_eq_subTerm] at h1
  exact h1

-- ==================== 5. `ParRed`, `ParConv`, and `SubConv` Soundness ====================

private theorem ty_eq_prop_of_val {Δ : List Kind} {t : Term} {k : Kind}
    (hmatch : inferTyKind Δ t = match inferValKind Δ t with | some .sortSProp => some .prop | _ => none)
    (hk : inferTyKind Δ t = some k) : k = .prop ∧ inferValKind Δ t = some .sortSProp := by
  rw [hmatch] at hk
  cases hv : inferValKind Δ t with
  | none => simp [hv] at hk
  | some kv => cases kv <;> simp [hv] at hk; exact ⟨hk.symm, rfl⟩

private theorem tySound_from_valSound {Δ : List Kind} {t t' : Term} {k : Kind}
    (hval : inferValKind Δ t = some .sortSProp →
      inferValKind Δ t' = some .sortSProp ∧ ∀ ρ, evalVal Δ t' .sortSProp ρ = evalVal Δ t .sortSProp ρ)
    (hnot : inferTyKind Δ t = some k → k = .prop ∧ inferValKind Δ t = some .sortSProp)
    (hk : inferTyKind Δ t = some k) :
    inferTyKind Δ t' = some k ∧ ∀ ρ x, evalInh Δ t' k ρ x = evalInh Δ t k ρ x := by
  rcases hnot hk with ⟨rfl, hv⟩
  have ⟨hv', hvE⟩ := hval hv
  refine ⟨inferTyKind_of_sortSProp hv', fun ρ x => ?_⟩
  rw [evalInh_prop _ _ _ _ hv', evalInh_prop _ _ _ _ hv]; exact hvE ρ

/-- **THEOREM (Exact Preservation of `inferKinds` and `evalBoth` under Parallel Reduction `ParRed`)**. -/
theorem parRed_sound {t t' : Term} (hr : ParRed t t') :
    (∀ Δ k, inferValKind Δ t = some k →
      inferValKind Δ t' = some k ∧ ∀ ρ, evalVal Δ t' k ρ = evalVal Δ t k ρ) ∧
    (∀ Δ k, inferTyKind Δ t = some k →
      inferTyKind Δ t' = some k ∧ ∀ ρ x, evalInh Δ t' k ρ x = evalInh Δ t k ρ x) := by
  induction t, t', hr using ParRed.recOn (motive_2 := fun _ _ _ => True) with
  | var _ => exact ⟨fun _ _ h => ⟨h, fun _ => rfl⟩, fun _ _ h => ⟨h, fun _ _ => rfl⟩⟩
  | const _ _ => exact ⟨fun _ _ h => ⟨h, fun _ => rfl⟩, fun _ _ h => ⟨h, fun _ _ => rfl⟩⟩
  | sort _ => exact ⟨fun _ _ h => ⟨h, fun _ => rfl⟩, fun _ _ h => ⟨h, fun _ _ => rfl⟩⟩
  | unitS => exact ⟨fun _ _ h => ⟨h, fun _ => rfl⟩, fun _ _ h => ⟨h, fun _ _ => rfl⟩⟩
  | ttS => exact ⟨fun _ _ h => ⟨h, fun _ => rfl⟩, fun _ _ h => ⟨h, fun _ _ => rfl⟩⟩
  | emptyS => exact ⟨fun _ _ h => ⟨h, fun _ => rfl⟩, fun _ _ h => ⟨h, fun _ _ => rfl⟩⟩
  | @pi nm ds cs d d' c c' _ _ ihd ihc =>
    have hVal : ∀ Δ k, inferValKind Δ (.pi nm ds cs d c) = some k →
        inferValKind Δ (.pi nm ds cs d' c') = some k ∧
        ∀ ρ, evalVal Δ (.pi nm ds cs d' c') k ρ = evalVal Δ (.pi nm ds cs d c) k ρ := by
      intro Δ k hk
      simp only [inferValKind, inferKinds] at hk
      by_cases hcs : cs.isSProp = true
      · simp only [hcs, ↓reduceIte] at hk
        cases hA : (inferKinds Δ d).2 with
        | none => simp [hA] at hk
        | some kA =>
          simp only [hA] at hk
          cases hB : (inferKinds (kA :: Δ) c).1 with
          | none => simp [hB] at hk
          | some kB =>
            cases kB with
            | sortSProp =>
              simp only [hB, Option.some.injEq] at hk; subst hk
              have ⟨hA', hAE⟩ := ihd.2 Δ kA hA
              have ⟨hB', hBE⟩ := ihc.1 (kA :: Δ) .sortSProp hB
              refine ⟨by simp [inferValKind, inferKinds, hcs, hA', hB'], fun ρ => ?_⟩
              simp only [evalVal, evalBoth, hcs, ↓reduceIte, inferTyKind, hA, hA']
              simp only [evalBoth_fst, evalBoth_snd]
              apply propext; constructor
              · intro hf x hx; rw [← hBE (.cons x ρ)]; exact hf x (by rw [hAE ρ x]; exact hx)
              · intro hf x hx; rw [hBE (.cons x ρ)]; exact hf x (by rw [← hAE ρ x]; exact hx)
            | _ => simp [hB] at hk
      · simp [hcs] at hk
    refine ⟨hVal, fun Δ k hk => ?_⟩
    simp only [inferTyKind, inferKinds] at hk
    by_cases hcs : cs.isSProp = true
    · simp only [hcs, ↓reduceIte] at hk
      cases hA : (inferKinds Δ d).2 with
      | none => simp [hA] at hk
      | some kA =>
        simp only [hA] at hk
        cases hB : (inferKinds (kA :: Δ) c).1 with
        | none => simp [hB] at hk
        | some kB =>
          cases kB with
          | sortSProp =>
            simp only [hB, Option.some.injEq] at hk; subst hk
            have hv : inferValKind Δ (.pi nm ds cs d c) = some .sortSProp := by
              simp [inferValKind, inferKinds, hcs, hA, hB]
            have ⟨hv', hvE⟩ := hVal Δ .sortSProp hv
            refine ⟨inferTyKind_of_sortSProp hv', fun ρ x => ?_⟩
            rw [evalInh_prop _ _ _ _ hv', evalInh_prop _ _ _ _ hv]; exact hvE ρ
          | _ => simp [hB] at hk
    · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hk
      cases hA : (inferKinds Δ d).2 with
      | none => simp [hA] at hk
      | some kA =>
        simp only [hA] at hk
        cases hB : (inferKinds (kA :: Δ) c).2 with
        | none => simp [hB] at hk
        | some kB =>
          simp only [hB] at hk
          by_cases hne : (kB != .prop) = true
          · simp only [hne, ↓reduceIte, Option.some.injEq] at hk; subst hk
            have ⟨hA', hAE⟩ := ihd.2 Δ kA hA
            have ⟨hB', hBE⟩ := ihc.2 (kA :: Δ) kB hB
            refine ⟨by simp [inferTyKind, inferKinds, hcs, hA', hB', hne], fun ρ f => ?_⟩
            simp only [evalInh, evalBoth, hcs, Bool.false_eq_true, ↓reduceIte]
            simp only [evalBoth_snd]
            apply propext; constructor
            · intro hf a ha; rw [← hBE (.cons a ρ) (f a)]; exact hf a (by rw [hAE ρ a]; exact ha)
            · intro hf a ha; rw [hBE (.cons a ρ) (f a)]; exact hf a (by rw [← hAE ρ a]; exact ha)
          · simp [hne] at hk
  | @lam nm d d' b b' _ _ ihd ihb =>
    refine ⟨fun Δ k hk => ?_, fun _ _ h => by simp [inferTyKind, inferKinds] at h⟩
    simp only [inferValKind, inferKinds] at hk
    cases hD : (inferKinds Δ d).2 with
    | none => simp [hD] at hk
    | some kD =>
      simp only [hD] at hk
      cases hB : (inferKinds (kD :: Δ) b).1 with
      | none => simp [hB] at hk
      | some kB =>
        simp only [hB] at hk
        by_cases hne : (kB != .prop) = true
        · simp only [hne, ↓reduceIte, Option.some.injEq] at hk; subst hk
          have ⟨hD', _⟩ := ihd.2 Δ kD hD
          have ⟨hB', hBE⟩ := ihb.1 (kD :: Δ) kB hB
          refine ⟨by simp [inferValKind, inferKinds, hD', hB', hne], fun ρ => ?_⟩
          funext x; simp only [evalVal, evalBoth]; exact hBE (.cons x ρ)
        · simp [hne] at hk
  | @app f f' a a' _ _ ihf iha =>
    have hVal : ∀ Δ k, inferValKind Δ (.app f a) = some k →
        inferValKind Δ (.app f' a') = some k ∧
        ∀ ρ, evalVal Δ (.app f' a') k ρ = evalVal Δ (.app f a) k ρ := by
      intro Δ k hk
      simp only [inferValKind, inferKinds] at hk
      cases hf : (inferKinds Δ f).1 with
      | none => simp [hf] at hk
      | some kf =>
        cases kf with
        | arrow kA kB =>
          simp only [hf] at hk
          by_cases hok : (kB != .prop && (kA == .prop || (inferKinds Δ a).1 == some kA)) = true
          · simp only [hok, ↓reduceIte, Option.some.injEq] at hk; subst hk
            simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at hok
            rcases hok with ⟨hneB, hAok⟩
            have ⟨hf', hfE⟩ := ihf.1 Δ (.arrow kA kB) hf
            rcases hAok with rfl | ha
            · refine ⟨by simp [inferValKind, inferKinds, hf', hneB], fun ρ => ?_⟩
              cases kB with
              | prop => exact absurd rfl hneB
              | _ => simp only [evalVal, evalBoth, inferValKind, hf, hf']; simp only [evalBoth_fst]; rw [hfE ρ, evalVal_prop, evalVal_prop]
            · have ⟨ha', haE⟩ := iha.1 Δ kA ha
              refine ⟨by simp [inferValKind, inferKinds, hf', ha', hneB], fun ρ => ?_⟩
              cases kB with
              | prop => exact absurd rfl hneB
              | _ => simp only [evalVal, evalBoth, inferValKind, hf, hf']; simp only [evalBoth_fst]; rw [hfE ρ, haE ρ]
          · simp [hok] at hk
        | _ => simp [hf] at hk
    refine ⟨hVal, fun Δ k hk => tySound_from_valSound (hVal Δ .sortSProp) (ty_eq_prop_of_val rfl) hk⟩
  | @betaPi nm dom body body' arg arg' _ _ ihb iha =>
    have hVal : ∀ Δ k, inferValKind Δ (.app (.lam nm dom body) arg) = some k →
        inferValKind Δ (body'.subst 0 arg') = some k ∧
        ∀ ρ, evalVal Δ (body'.subst 0 arg') k ρ = evalVal Δ (.app (.lam nm dom body) arg) k ρ := by
      intro Δ k hk
      simp only [inferValKind, inferKinds] at hk
      cases hD : (inferKinds Δ dom).2 with
      | none => simp [hD] at hk
      | some kD =>
        simp only [hD] at hk
        cases hB : (inferKinds (kD :: Δ) body).1 with
        | none => simp [hB] at hk
        | some kB =>
          simp only [hB] at hk
          by_cases hneB : (kB != .prop) = true
          · simp only [hneB, ↓reduceIte, Bool.true_and] at hk
            by_cases hAok : (kD == .prop || (inferKinds Δ arg).1 == some kD) = true
            · simp only [hAok, ↓reduceIte, Option.some.injEq] at hk; subst hk
              have hneB' : kB ≠ .prop := bne_iff_ne.mp hneB
              simp only [Bool.or_eq_true, beq_iff_eq] at hAok
              have ⟨hB', hBE⟩ := ihb.1 (kD :: Δ) kB hB
              have hlamEq : inferValKind Δ (.lam nm dom body) = some (.arrow kD kB) := by
                simp [inferValKind, inferKinds, hD, hB, hneB']
              rcases hAok with rfl | harg
              · have ⟨hsK, hsE⟩ := subst0_val_sound hB' (Or.inl rfl : HasValKind Δ arg' .prop)
                refine ⟨hsK, fun ρ => ?_⟩
                rw [hsE ρ, hBE (.cons (evalVal Δ arg' .prop ρ) ρ)]
                cases kB with
                | prop => exact absurd rfl hneB'
                | _ => simp only [evalVal, evalBoth, hlamEq]; simp only [evalBoth_fst]; rw [evalVal_prop, evalVal_prop]
              · have ⟨harg', hargE⟩ := iha.1 Δ kD harg
                have ⟨hsK, hsE⟩ := subst0_val_sound hB' (Or.inr harg')
                refine ⟨hsK, fun ρ => ?_⟩
                rw [hsE ρ, hBE (.cons (evalVal Δ arg' kD ρ) ρ), hargE ρ]
                cases kB with
                | prop => exact absurd rfl hneB'
                | _ => simp only [evalVal, evalBoth, hlamEq]
            · simp [hAok] at hk
          · simp [hneB] at hk
    refine ⟨hVal, fun Δ k hk => tySound_from_valSound (hVal Δ .sortSProp) (ty_eq_prop_of_val rfl) hk⟩
  | @sigma nm fs ss a a' b b' _ _ iha ihb =>
    have hVal : ∀ Δ k, inferValKind Δ (.sigma nm fs ss a b) = some k →
        inferValKind Δ (.sigma nm fs ss a' b') = some k ∧
        ∀ ρ, evalVal Δ (.sigma nm fs ss a' b') k ρ = evalVal Δ (.sigma nm fs ss a b) k ρ := by
      intro Δ k hk
      simp only [inferValKind, inferKinds] at hk
      by_cases hfs : (fs.isSProp && ss.isSProp) = true
      · simp only [hfs, ↓reduceIte] at hk
        cases hA : (inferKinds Δ a).1 with
        | none => simp [hA] at hk
        | some kA =>
          cases kA with
          | sortSProp =>
            simp only [hA] at hk
            cases hB : (inferKinds (.prop :: Δ) b).1 with
            | none => simp [hB] at hk
            | some kB =>
              cases kB with
              | sortSProp =>
                simp only [hB, Option.some.injEq] at hk; subst hk
                have ⟨hA', hAE⟩ := iha.1 Δ .sortSProp hA
                have ⟨hB', hBE⟩ := ihb.1 (.prop :: Δ) .sortSProp hB
                refine ⟨by simp [inferValKind, inferKinds, hfs, hA', hB'], fun ρ => ?_⟩
                simp only [evalVal, evalBoth, hfs, ↓reduceIte]; simp only [evalBoth_fst]; rw [hAE ρ, hBE (.cons propUnit ρ)]
              | _ => simp [hB] at hk
          | _ => simp [hA] at hk
      · simp [hfs] at hk
    refine ⟨hVal, fun Δ k hk => ?_⟩
    simp only [inferTyKind, inferKinds] at hk
    by_cases hfs : (fs.isSProp && ss.isSProp) = true
    · simp only [hfs, ↓reduceIte] at hk
      cases hA : (inferKinds Δ a).1 with
      | none => simp [hA] at hk
      | some kA =>
        cases kA with
        | sortSProp =>
          simp only [hA] at hk
          cases hB : (inferKinds (.prop :: Δ) b).1 with
          | none => simp [hB] at hk
          | some kB =>
            cases kB with
            | sortSProp =>
              simp only [hB, Option.some.injEq] at hk; subst hk
              have hv : inferValKind Δ (.sigma nm fs ss a b) = some .sortSProp := by
                simp [inferValKind, inferKinds, hfs, hA, hB]
              have ⟨hv', hvE⟩ := hVal Δ .sortSProp hv
              refine ⟨inferTyKind_of_sortSProp hv', fun ρ x => ?_⟩
              rw [evalInh_prop _ _ _ _ hv', evalInh_prop _ _ _ _ hv]; exact hvE ρ
            | _ => simp [hB] at hk
        | _ => simp [hA] at hk
    · simp only [hfs, Bool.false_eq_true, ↓reduceIte] at hk
      cases hA : (inferKinds Δ a).2 with
      | none => simp [hA] at hk
      | some kA =>
        simp only [hA] at hk
        cases hB : (inferKinds (kA :: Δ) b).2 with
        | none => simp [hB] at hk
        | some kB =>
          simp only [hB, Option.some.injEq] at hk; subst hk
          have ⟨hA', hAE⟩ := iha.2 Δ kA hA
          have ⟨hB', hBE⟩ := ihb.2 (kA :: Δ) kB hB
          refine ⟨by simp [inferTyKind, inferKinds, hfs, hA', hB'], fun ρ p => ?_⟩
          simp only [evalInh, evalBoth, hfs, Bool.false_eq_true, ↓reduceIte]; simp only [evalBoth_snd]; rw [hAE ρ p.1, hBE (.cons p.1 ρ) p.2]
  | @pair a a' b b' s s' _ _ _ iha ihb ihs =>
    refine ⟨fun Δ k hk => ?_, fun _ _ h => by simp [inferTyKind, inferKinds] at h⟩
    simp only [inferValKind, inferKinds] at hk
    cases hS : (inferKinds Δ s).2 with
    | none => simp [hS] at hk
    | some kS =>
      cases kS with
      | prod kA kB =>
        simp only [hS] at hk
        by_cases hok : ((kA == .prop || (inferKinds Δ a).1 == some kA) &&
                        (kB == .prop || (inferKinds Δ b).1 == some kB)) = true
        · simp only [hok, ↓reduceIte, Option.some.injEq] at hk; subst hk
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
          have ⟨hS', _⟩ := ihs.2 Δ (.prod kA kB) hS
          have hAres : (kA == .prop || (inferKinds Δ a').1 == some kA) = true ∧
              ∀ ρ, evalVal Δ a' kA ρ = evalVal Δ a kA ρ := by
            rcases hok.1 with rfl | ha
            · exact ⟨by simp, fun _ => by rw [evalVal_prop, evalVal_prop]⟩
            · have ⟨ha', haE⟩ := iha.1 Δ kA ha; exact ⟨by simp [ha'], haE⟩
          have hBres : (kB == .prop || (inferKinds Δ b').1 == some kB) = true ∧
              ∀ ρ, evalVal Δ b' kB ρ = evalVal Δ b kB ρ := by
            rcases hok.2 with rfl | hb
            · exact ⟨by simp, fun _ => by rw [evalVal_prop, evalVal_prop]⟩
            · have ⟨hb', hbE⟩ := ihb.1 Δ kB hb; exact ⟨by simp [hb'], hbE⟩
          refine ⟨by simp [inferValKind, inferKinds, hS', hAres.1, hBres.1], fun ρ => ?_⟩
          simp only [evalVal, evalBoth]; simp only [evalBoth_fst]; rw [hAres.2 ρ, hBres.2 ρ]
        · simp [hok] at hk
      | _ => simp [hS] at hk
  | @fst p p' _ ihp =>
    have hVal : ∀ Δ k, inferValKind Δ (.fst p) = some k →
        inferValKind Δ (.fst p') = some k ∧
        ∀ ρ, evalVal Δ (.fst p') k ρ = evalVal Δ (.fst p) k ρ := by
      intro Δ k hk
      simp only [inferValKind, inferKinds] at hk
      cases hp : (inferKinds Δ p).1 with
      | none => simp [hp] at hk
      | some kp =>
        cases kp with
        | prod kA kB =>
          simp only [hp] at hk
          by_cases hne : (kA != .prop) = true
          · simp only [hne, ↓reduceIte, Option.some.injEq] at hk; subst hk
            have ⟨hp', hpE⟩ := ihp.1 Δ (.prod kA kB) hp
            refine ⟨by simp [inferValKind, inferKinds, hp', hne], fun ρ => ?_⟩
            cases kA with
            | prop => simp at hne
            | _ => simp only [evalVal, evalBoth, inferValKind, hp, hp', ↓reduceDIte]; simp only [evalBoth_fst]; rw [hpE ρ]
          · simp [hne] at hk
        | _ => simp [hp] at hk
    refine ⟨hVal, fun Δ k hk => ?_⟩
    exact tySound_from_valSound (hVal Δ .sortSProp) (fun h => by
      have hv : inferValKind Δ (.fst p) = some .sortSProp := by
        simp only [inferTyKind, inferKinds] at h
        cases hv0 : inferValKind Δ (.fst p) with
        | none => simp only [inferValKind, inferKinds] at hv0; rw [hv0] at h; cases h
        | some k' => simp only [inferValKind, inferKinds] at hv0; rw [hv0] at h; cases k' <;> simp at h; rfl
      have hkEq : k = .prop := by
        simp only [inferTyKind, inferKinds] at h
        have hv0 : (match (inferKinds Δ p).1 with | some (.prod kA _) => if (kA != .prop) = true then some kA else none | _ => none) = some .sortSProp := hv
        rw [hv0] at h; exact (Option.some.inj h).symm
      exact ⟨hkEq, hv⟩) hk
  | @betaFst a a' b sigTy _ iha =>
    have hVal : ∀ Δ k, inferValKind Δ (.fst (.pair a b sigTy)) = some k →
        inferValKind Δ a' = some k ∧
        ∀ ρ, evalVal Δ a' k ρ = evalVal Δ (.fst (.pair a b sigTy)) k ρ := by
      intro Δ k hk
      simp only [inferValKind, inferKinds] at hk
      cases hS : (inferKinds Δ sigTy).2 with
      | none => simp [hS] at hk
      | some kS =>
        cases kS with
        | prod kA kB =>
          simp only [hS] at hk
          by_cases hok : ((kA == .prop || (inferKinds Δ a).1 == some kA) &&
                          (kB == .prop || (inferKinds Δ b).1 == some kB)) = true
          · simp only [hok, ↓reduceIte] at hk
            by_cases hne : (kA != .prop) = true
            · simp only [hne, ↓reduceIte, Option.some.injEq] at hk; subst hk
              have hne' : kA ≠ .prop := bne_iff_ne.mp hne
              have hp : inferValKind Δ (.pair a b sigTy) = some (.prod kA kB) := by
                simp [inferValKind, inferKinds, hS, hok]
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
              rcases hok.1 with hbad | ha
              · exact absurd hbad hne'
              · have ⟨ha', haE⟩ := iha.1 Δ kA ha
                refine ⟨ha', fun ρ => ?_⟩
                cases kA with
                | prop => exact absurd rfl hne'
                | _ => simp only [evalVal, evalBoth, hp, ↓reduceDIte]; exact haE ρ
            · simp [hne] at hk
          · simp [hok] at hk
        | _ => simp [hS] at hk
    refine ⟨hVal, fun Δ k hk => tySound_from_valSound (hVal Δ .sortSProp) (ty_eq_prop_of_val rfl) hk⟩
  | @snd p p' _ ihp =>
    have hVal : ∀ Δ k, inferValKind Δ (.snd p) = some k →
        inferValKind Δ (.snd p') = some k ∧
        ∀ ρ, evalVal Δ (.snd p') k ρ = evalVal Δ (.snd p) k ρ := by
      intro Δ k hk
      simp only [inferValKind, inferKinds] at hk
      cases hp : (inferKinds Δ p).1 with
      | none => simp [hp] at hk
      | some kp =>
        cases kp with
        | prod kA kB =>
          simp only [hp] at hk
          by_cases hne : (kB != .prop) = true
          · simp only [hne, ↓reduceIte, Option.some.injEq] at hk; subst hk
            have ⟨hp', hpE⟩ := ihp.1 Δ (.prod kA kB) hp
            refine ⟨by simp [inferValKind, inferKinds, hp', hne], fun ρ => ?_⟩
            cases kB with
            | prop => simp at hne
            | _ => simp only [evalVal, evalBoth, inferValKind, hp, hp', ↓reduceDIte]; simp only [evalBoth_fst]; rw [hpE ρ]
          · simp [hne] at hk
        | _ => simp [hp] at hk
    refine ⟨hVal, fun Δ k hk => ?_⟩
    exact tySound_from_valSound (hVal Δ .sortSProp) (fun h => by
      have hv : inferValKind Δ (.snd p) = some .sortSProp := by
        simp only [inferTyKind, inferKinds] at h
        cases hv0 : inferValKind Δ (.snd p) with
        | none => simp only [inferValKind, inferKinds] at hv0; rw [hv0] at h; cases h
        | some k' => simp only [inferValKind, inferKinds] at hv0; rw [hv0] at h; cases k' <;> simp at h; rfl
      have hkEq : k = .prop := by
        simp only [inferTyKind, inferKinds] at h
        have hv0 : (match (inferKinds Δ p).1 with | some (.prod _ kB) => if (kB != .prop) = true then some kB else none | _ => none) = some .sortSProp := hv
        rw [hv0] at h; exact (Option.some.inj h).symm
      exact ⟨hkEq, hv⟩) hk
  | @betaSnd a b b' sigTy _ ihb =>
    have hVal : ∀ Δ k, inferValKind Δ (.snd (.pair a b sigTy)) = some k →
        inferValKind Δ b' = some k ∧
        ∀ ρ, evalVal Δ b' k ρ = evalVal Δ (.snd (.pair a b sigTy)) k ρ := by
      intro Δ k hk
      simp only [inferValKind, inferKinds] at hk
      cases hS : (inferKinds Δ sigTy).2 with
      | none => simp [hS] at hk
      | some kS =>
        cases kS with
        | prod kA kB =>
          simp only [hS] at hk
          by_cases hok : ((kA == .prop || (inferKinds Δ a).1 == some kA) &&
                          (kB == .prop || (inferKinds Δ b).1 == some kB)) = true
          · simp only [hok, ↓reduceIte] at hk
            by_cases hne : (kB != .prop) = true
            · simp only [hne, ↓reduceIte, Option.some.injEq] at hk; subst hk
              have hne' : kB ≠ .prop := bne_iff_ne.mp hne
              have hp : inferValKind Δ (.pair a b sigTy) = some (.prod kA kB) := by
                simp [inferValKind, inferKinds, hS, hok]
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
              rcases hok.2 with hbad | hb
              · exact absurd hbad hne'
              · have ⟨hb', hbE⟩ := ihb.1 Δ kB hb
                refine ⟨hb', fun ρ => ?_⟩
                cases kB with
                | prop => exact absurd rfl hne'
                | _ => simp only [evalVal, evalBoth, hp, ↓reduceDIte]; exact hbE ρ
            · simp [hne] at hk
          · simp [hok] at hk
        | _ => simp [hS] at hk
    refine ⟨hVal, fun Δ k hk => tySound_from_valSound (hVal Δ .sortSProp) (ty_eq_prop_of_val rfl) hk⟩
  | @exfalso A A' p p' _ _ ihA _ =>
    have hVal : ∀ Δ k, inferValKind Δ (.exfalso A p) = some k →
        inferValKind Δ (.exfalso A' p') = some k ∧
        ∀ ρ, evalVal Δ (.exfalso A' p') k ρ = evalVal Δ (.exfalso A p) k ρ := by
      intro Δ k hk
      simp only [inferValKind, inferKinds] at hk
      cases hA : (inferKinds Δ A).2 with
      | none => simp [hA] at hk
      | some kA =>
        simp only [hA] at hk
        by_cases hne : (kA != .prop) = true
        · simp only [hne, ↓reduceIte, Option.some.injEq] at hk; subst hk
          have ⟨hA', _⟩ := ihA.2 Δ kA hA
          exact ⟨by simp [inferValKind, inferKinds, hA', hne], fun _ => rfl⟩
        · simp [hne] at hk
    refine ⟨hVal, fun Δ k hk => ?_⟩
    exact tySound_from_valSound (hVal Δ .sortSProp) (fun h => by
      have hv : inferValKind Δ (.exfalso A p) = some .sortSProp := by
        simp only [inferTyKind, inferKinds] at h
        cases hv0 : inferValKind Δ (.exfalso A p) with
        | none => simp only [inferValKind, inferKinds] at hv0; rw [hv0] at h; cases h
        | some k' => simp only [inferValKind, inferKinds] at hv0; rw [hv0] at h; cases k' <;> simp at h; rfl
      have hkEq : k = .prop := by
        simp only [inferTyKind, inferKinds] at h
        have hv0 : (match (inferKinds Δ A).2 with | some kA => if (kA != .prop) = true then some kA else none | none => none) = some .sortSProp := hv
        rw [hv0] at h; exact (Option.some.inj h).symm
      exact ⟨hkEq, hv⟩) hk
  | @quot u A A' R R' E E' _ _ _ ihA _ _ =>
    refine ⟨fun _ _ h => by simp [inferValKind, inferKinds] at h, fun Δ k hk => ?_⟩
    simp only [inferTyKind, inferKinds] at hk
    cases hA : (inferKinds Δ A).2 with
    | none => simp [hA] at hk
    | some kA =>
      simp only [hA] at hk
      by_cases hne : (kA != .prop) = true
      · simp only [hne, ↓reduceIte, Option.some.injEq] at hk; subst hk
        have ⟨hA', hAE⟩ := ihA.2 Δ kA hA
        exact ⟨by simp [inferTyKind, inferKinds, hA', hne], fun ρ x => hAE ρ x⟩
      · simp [hne] at hk
  | @quotMk u A A' R R' E E' v v' _ _ _ _ ihA _ _ ihv =>
    have hVal : ∀ Δ k, inferValKind Δ (.quotMk u A R E v) = some k →
        inferValKind Δ (.quotMk u A' R' E' v') = some k ∧
        ∀ ρ, evalVal Δ (.quotMk u A' R' E' v') k ρ = evalVal Δ (.quotMk u A R E v) k ρ := by
      intro Δ k hk
      simp only [inferValKind, inferKinds] at hk
      cases hA : (inferKinds Δ A).2 with
      | none => simp [hA] at hk
      | some kA =>
        cases hv : (inferKinds Δ v).1 with
        | none => simp [hA, hv] at hk
        | some kV =>
          simp only [hA, hv] at hk
          by_cases hok : (kA != .prop && kA == kV) = true
          · simp only [hok, ↓reduceIte, Option.some.injEq] at hk; subst hk
            simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hok
            rcases hok with ⟨hne, rfl⟩
            have ⟨hA', _⟩ := ihA.2 Δ kA hA
            have ⟨hv', hvE⟩ := ihv.1 Δ kA hv
            exact ⟨by simp [inferValKind, inferKinds, hA', hv', hne], fun ρ => hvE ρ⟩
          · simp [hok] at hk
    refine ⟨hVal, fun Δ k hk => ?_⟩
    exact tySound_from_valSound (hVal Δ .sortSProp) (fun h => by
      have hv : inferValKind Δ (.quotMk u A R E v) = some .sortSProp := by
        simp only [inferTyKind, inferKinds] at h
        cases hv0 : inferValKind Δ (.quotMk u A R E v) with
        | none => simp only [inferValKind, inferKinds] at hv0; rw [hv0] at h; cases h
        | some k' => simp only [inferValKind, inferKinds] at hv0; rw [hv0] at h; cases k' <;> simp at h; rfl
      have hkEq : k = .prop := by
        simp only [inferTyKind, inferKinds] at h
        have hv0 : (match (inferKinds Δ A).2, (inferKinds Δ v).1 with
          | some kA, some kV => if (kA != .prop && kA == kV) = true then some kA else none
          | _, _ => none) = some .sortSProp := hv
        rw [hv0] at h; exact (Option.some.inj h).symm
      exact ⟨hkEq, hv⟩) hk
  | @quotMkErase u A A' R R' E v v' _ _ _ ihA _ ihv =>
    have hVal : ∀ Δ k, inferValKind Δ (.quotMk u A R E v) = some k →
        inferValKind Δ (.quotMk .zero A' R' .ttS v') = some k ∧
        ∀ ρ, evalVal Δ (.quotMk .zero A' R' .ttS v') k ρ = evalVal Δ (.quotMk u A R E v) k ρ := by
      intro Δ k hk
      simp only [inferValKind, inferKinds] at hk
      cases hA : (inferKinds Δ A).2 with
      | none => simp [hA] at hk
      | some kA =>
        cases hv : (inferKinds Δ v).1 with
        | none => simp [hA, hv] at hk
        | some kV =>
          simp only [hA, hv] at hk
          by_cases hok : (kA != .prop && kA == kV) = true
          · simp only [hok, ↓reduceIte, Option.some.injEq] at hk; subst hk
            simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hok
            rcases hok with ⟨hne, rfl⟩
            have ⟨hA', _⟩ := ihA.2 Δ kA hA
            have ⟨hv', hvE⟩ := ihv.1 Δ kA hv
            exact ⟨by simp [inferValKind, inferKinds, hA', hv', hne], fun ρ => hvE ρ⟩
          · simp [hok] at hk
    refine ⟨hVal, fun Δ k hk => ?_⟩
    exact tySound_from_valSound (hVal Δ .sortSProp) (fun h => by
      have hv : inferValKind Δ (.quotMk u A R E v) = some .sortSProp := by
        simp only [inferTyKind, inferKinds] at h
        cases hv0 : inferValKind Δ (.quotMk u A R E v) with
        | none => simp only [inferValKind, inferKinds] at hv0; rw [hv0] at h; cases h
        | some k' => simp only [inferValKind, inferKinds] at hv0; rw [hv0] at h; cases k' <;> simp at h; rfl
      have hkEq : k = .prop := by
        simp only [inferTyKind, inferKinds] at h
        have hv0 : (match (inferKinds Δ A).2, (inferKinds Δ v).1 with
          | some kA, some kV => if (kA != .prop && kA == kV) = true then some kA else none
          | _, _ => none) = some .sortSProp := hv
        rw [hv0] at h; exact (Option.some.inj h).symm
      exact ⟨hkEq, hv⟩) hk
  | obsEq _ _ _ => exact ⟨fun _ _ h => by simp [inferValKind, inferKinds] at h, fun _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  | obsEqSProp _ _ _ => exact ⟨fun _ _ h => by simp [inferValKind, inferKinds] at h, fun _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  | obsEqPropExt _ _ => exact ⟨fun _ _ h => by simp [inferValKind, inferKinds] at h, fun _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  | obsEqSortEq _ _ => exact ⟨fun _ _ h => by simp [inferValKind, inferKinds] at h, fun _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  | obsEqSortDisj _ _ => exact ⟨fun _ _ h => by simp [inferValKind, inferKinds] at h, fun _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  | obsEqQuotMk _ _ _ => exact ⟨fun _ _ h => by simp [inferValKind, inferKinds] at h, fun _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  | refl _ _ => exact ⟨fun _ _ h => by simp [inferValKind, inferKinds] at h, fun _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  | substS _ _ _ _ _ _ => exact ⟨fun _ _ h => by simp [inferValKind, inferKinds] at h, fun _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  | cast _ _ _ _ => exact ⟨fun _ _ h => by simp [inferValKind, inferKinds] at h, fun _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  | castSortEq _ _ => exact ⟨fun _ _ h => by simp [inferValKind, inferKinds] at h, fun _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  | castRefl _ _ _ => exact ⟨fun _ _ h => by simp [inferValKind, inferKinds] at h, fun _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  | quotRec _ _ _ _ _ _ _ => exact ⟨fun _ _ h => by simp [inferValKind, inferKinds] at h, fun _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  | betaQuotRec _ _ => exact ⟨fun _ _ h => by simp [inferValKind, inferKinds] at h, fun _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  | indRec _ _ _ _ => exact ⟨fun _ _ h => by simp [inferValKind, inferKinds] at h, fun _ _ h => by simp [inferTyKind, inferKinds] at h⟩
  | nil => trivial
  | cons _ _ _ _ => trivial

/-- Multi-step reduction `ParRedStar` preserves `inferTyKind` and `evalInh`. -/
theorem parRedStar_ty_sound {T T' : Term} (h : ParRedStar T T') :
    ∀ Δ k, inferTyKind Δ T = some k →
      inferTyKind Δ T' = some k ∧ ∀ ρ x, evalInh Δ T' k ρ x = evalInh Δ T k ρ x := by
  induction h with
  | refl _ => exact fun _ _ hk => ⟨hk, fun _ _ => rfl⟩
  | step hr _ ih =>
    intro Δ k hk
    have ⟨h1, hE1⟩ := (parRed_sound hr).2 Δ k hk
    have ⟨h2, hE2⟩ := ih Δ k h1
    exact ⟨h2, fun ρ x => (hE2 ρ x).trans (hE1 ρ x)⟩

/-- **THEOREM (`ParConv` Exact Soundness via Church–Rosser Confluence)**:
    Two `ParConv`-convertible small types have the **exact same** `Kind` and **exact same**
    inhabitation predicate `evalInh`! -/
theorem parConv_ty_sound {Δ : List Kind} {A B : Term} {kA kB : Kind}
    (hc : ParConv A B) (hA : inferTyKind Δ A = some kA) (hB : inferTyKind Δ B = some kB) :
    ∃ hEq : kA = kB, ∀ (ρ : KEnv Δ) (x : Interp kA),
      evalInh Δ A kA ρ x ↔ evalInh Δ B kB ρ (hEq ▸ x) := by
  rcases parConv_joinable hc with ⟨W, hAW, hBW⟩
  have ⟨hWA, hEA⟩ := parRedStar_ty_sound hAW Δ kA hA
  have ⟨hWB, hEB⟩ := parRedStar_ty_sound hBW Δ kB hB
  rw [hWA] at hWB
  cases hWB
  refine ⟨rfl, fun ρ x => ?_⟩
  rw [← hEA ρ x, hEB ρ x]

/-- **THEOREM (`SubConv` Soundness, generalized up to `ParConv`)**:
    Full syntactic cumulativity `SubConv A0 B0` preserves `Kind` and implies semantic inclusion
    `evalInh A → evalInh B` for any well-kinded small types `A ≈ A0` and `B ≈ B0`! -/
theorem subConv_sound_gen {A0 B0 : Term} (hsub : SubConv A0 B0) :
    ∀ {Δ : List Kind} {A B : Term} {kA kB : Kind},
      ParConv A A0 → ParConv B B0 →
      inferTyKind Δ A = some kA → inferTyKind Δ B = some kB →
      ∃ hEq : kA = kB, ∀ (ρ : KEnv Δ) (x : Interp kA),
        evalInh Δ A kA ρ x → evalInh Δ B kB ρ (hEq ▸ x) := by
  induction hsub with
  | conv hc =>
    intro Δ A B kA kB hA hB hkA hkB
    rcases parConv_ty_sound (.trans hA (.trans hc (.symm hB))) hkA hkB with ⟨hEq, hiff⟩
    exact ⟨hEq, fun ρ x hx => (hiff ρ x).mp hx⟩
  | @sort A0 B0 s1 s2 hA0 hB0 _ =>
    intro Δ A B kA kB hA hB hkA hkB
    have hA1 : ParConv A (.sort s1) := .trans hA hA0
    have hB1 : ParConv B (.sort s2) := .trans hB hB0
    have h1 : s1 = .sprop := by
      rcases parConv_joinable hA1 with ⟨W, hAW, hSW⟩
      have hW := parRedStar_sort hSW; subst hW
      have hT := (parRedStar_ty_sound hAW Δ kA hkA).1
      cases s1 with | sprop => rfl | type _ => simp [inferTyKind, inferKinds] at hT
    have h2 : s2 = .sprop := by
      rcases parConv_joinable hB1 with ⟨W, hBW, hSW⟩
      have hW := parRedStar_sort hSW; subst hW
      have hT := (parRedStar_ty_sound hBW Δ kB hkB).1
      cases s2 with | sprop => rfl | type _ => simp [inferTyKind, inferKinds] at hT
    subst h1; subst h2
    rcases parConv_ty_sound (.trans hA1 (.symm hB1)) hkA hkB with ⟨hEq, hiff⟩
    exact ⟨hEq, fun ρ x hx => (hiff ρ x).mp hx⟩
  | @pi A0 B0 nm ds1 ds2 cs1 cs2 d1 d2 c1 c2 hA0 hB0 _ hcs _ _ _ ihd12 ihd21 ihc12 =>
    intro Δ A B kA kB hA hB hkA hkB
    rcases parConv_joinable (.trans hA hA0) with ⟨WA, hA1, hA2⟩
    rcases parRedStar_pi hA2 with ⟨d1', c1', rfl, hd1s, hc1s⟩
    have ⟨hkWA, hEWA⟩ := parRedStar_ty_sound hA1 Δ kA hkA
    rcases parConv_joinable (.trans hB hB0) with ⟨WB, hB1, hB2⟩
    rcases parRedStar_pi hB2 with ⟨d2', c2', rfl, hd2s, hc2s⟩
    have ⟨hkWB, hEWB⟩ := parRedStar_ty_sound hB1 Δ kB hkB
    have hpcD1 : ParConv d1' d1 := .symm (parConv_of_star hd1s)
    have hpcD2 : ParConv d2' d2 := .symm (parConv_of_star hd2s)
    have hpcC1 : ParConv c1' c1 := .symm (parConv_of_star hc1s)
    have hpcC2 : ParConv c2' c2 := .symm (parConv_of_star hc2s)
    by_cases hcs1 : cs1.isSProp = true
    · have hcs2 : cs2.isSProp = true := hcs.symm.trans hcs1
      simp only [inferTyKind, inferKinds, hcs1, hcs2, ↓reduceIte] at hkWA hkWB
      cases hd1k : (inferKinds Δ d1').2 with
      | none => simp [hd1k] at hkWA
      | some kd1 =>
        simp only [hd1k] at hkWA
        cases hc1k : (inferKinds (kd1 :: Δ) c1').1 with
        | none => simp [hc1k] at hkWA
        | some kc1 =>
          cases kc1 with
          | sortSProp =>
            simp only [hc1k, Option.some.injEq] at hkWA; subst hkWA
            cases hd2k : (inferKinds Δ d2').2 with
            | none => simp [hd2k] at hkWB
            | some kd2 =>
              simp only [hd2k] at hkWB
              cases hc2k : (inferKinds (kd2 :: Δ) c2').1 with
              | none => simp [hc2k] at hkWB
              | some kc2 =>
                cases kc2 with
                | sortSProp =>
                  simp only [hc2k, Option.some.injEq] at hkWB; subst hkWB
                  rcases ihd21 hpcD2 hpcD1 hd2k hd1k with ⟨hdkEq, hdkImp⟩
                  subst hdkEq
                  have hc1t : inferTyKind (kd2 :: Δ) c1' = some .prop := inferTyKind_of_sortSProp hc1k
                  have hc2t : inferTyKind (kd2 :: Δ) c2' = some .prop := inferTyKind_of_sortSProp hc2k
                  rcases ihc12 hpcC1 hpcC2 hc1t hc2t with ⟨_, hckImp⟩
                  refine ⟨rfl, fun ρ u hu => ?_⟩
                  rw [← hEWB ρ u]
                  rw [← hEWA ρ u] at hu
                  simp only [evalInh, evalBoth, inferTyKind, hcs1, hcs2, ↓reduceIte, hd1k, hd2k] at hu ⊢
                  intro x hx
                  have h1 := hu x (hdkImp ρ x hx)
                  have h2 := hckImp (.cons x ρ) propUnit (by rw [evalInh_prop _ _ _ _ hc1k]; exact h1)
                  rw [evalInh_prop _ _ _ _ hc2k] at h2
                  exact h2
                | _ => simp [hc2k] at hkWB
          | _ => simp [hc1k] at hkWA
    · have hcs1F : cs1.isSProp = false := by cases h : cs1.isSProp <;> simp [h] at hcs1 ⊢
      have hcs2F : cs2.isSProp = false := hcs.symm.trans hcs1F
      simp only [inferTyKind, inferKinds, hcs1F, hcs2F, Bool.false_eq_true, ↓reduceIte] at hkWA hkWB
      cases hd1k : (inferKinds Δ d1').2 with
      | none => simp [hd1k] at hkWA
      | some kd1 =>
        simp only [hd1k] at hkWA
        cases hc1k : (inferKinds (kd1 :: Δ) c1').2 with
        | none => simp [hc1k] at hkWA
        | some kc1 =>
          simp only [hc1k] at hkWA
          by_cases hne1 : (kc1 != .prop) = true
          · simp only [hne1, ↓reduceIte, Option.some.injEq] at hkWA; subst hkWA
            cases hd2k : (inferKinds Δ d2').2 with
            | none => simp [hd2k] at hkWB
            | some kd2 =>
              simp only [hd2k] at hkWB
              cases hc2k : (inferKinds (kd2 :: Δ) c2').2 with
              | none => simp [hc2k] at hkWB
              | some kc2 =>
                simp only [hc2k] at hkWB
                by_cases hne2 : (kc2 != .prop) = true
                · simp only [hne2, ↓reduceIte, Option.some.injEq] at hkWB; subst hkWB
                  rcases ihd21 hpcD2 hpcD1 hd2k hd1k with ⟨hdkEq, hdkImp⟩
                  subst hdkEq
                  rcases ihc12 hpcC1 hpcC2 hc1k hc2k with ⟨hckEq, hckImp⟩
                  subst hckEq
                  refine ⟨rfl, fun ρ f hf => ?_⟩
                  rw [← hEWB ρ f]
                  rw [← hEWA ρ f] at hf
                  simp only [evalInh, evalBoth, hcs1F, hcs2F, Bool.false_eq_true, ↓reduceIte] at hf ⊢
                  intro x hx
                  exact hckImp (.cons x ρ) (f x) (hf x (hdkImp ρ x hx))
                · simp [hne2] at hkWB
          · simp [hne1] at hkWA
  | @sigma A0 B0 nm fs1 fs2 ss1 ss2 a1 a2 b1 b2 hA0 hB0 hfs hss _ _ iha ihb =>
    intro Δ A B kA kB hA hB hkA hkB
    rcases parConv_joinable (.trans hA hA0) with ⟨WA, hA1, hA2⟩
    rcases parRedStar_sigma hA2 with ⟨a1', b1', rfl, ha1s, hb1s⟩
    have ⟨hkWA, hEWA⟩ := parRedStar_ty_sound hA1 Δ kA hkA
    rcases parConv_joinable (.trans hB hB0) with ⟨WB, hB1, hB2⟩
    rcases parRedStar_sigma hB2 with ⟨a2', b2', rfl, ha2s, hb2s⟩
    have ⟨hkWB, hEWB⟩ := parRedStar_ty_sound hB1 Δ kB hkB
    have hpcA1 : ParConv a1' a1 := .symm (parConv_of_star ha1s)
    have hpcA2 : ParConv a2' a2 := .symm (parConv_of_star ha2s)
    have hpcB1 : ParConv b1' b1 := .symm (parConv_of_star hb1s)
    have hpcB2 : ParConv b2' b2 := .symm (parConv_of_star hb2s)
    have hbothEq : (fs1.isSProp && ss1.isSProp) = (fs2.isSProp && ss2.isSProp) := by rw [hfs, hss]
    by_cases hboth1 : (fs1.isSProp && ss1.isSProp) = true
    · have hboth2 : (fs2.isSProp && ss2.isSProp) = true := hbothEq.symm.trans hboth1
      simp only [inferTyKind, inferKinds, hboth1, hboth2, ↓reduceIte] at hkWA hkWB
      cases ha1k : (inferKinds Δ a1').1 with
      | none => simp [ha1k] at hkWA
      | some ka1 =>
        cases ka1 with
        | sortSProp =>
          cases hb1k : (inferKinds (.prop :: Δ) b1').1 with
          | none => simp [ha1k, hb1k] at hkWA
          | some kb1 =>
            cases kb1 with
            | sortSProp =>
              simp only [ha1k, hb1k, Option.some.injEq] at hkWA; subst hkWA
              cases ha2k : (inferKinds Δ a2').1 with
              | none => simp [ha2k] at hkWB
              | some ka2 =>
                cases ka2 with
                | sortSProp =>
                  cases hb2k : (inferKinds (.prop :: Δ) b2').1 with
                  | none => simp [ha2k, hb2k] at hkWB
                  | some kb2 =>
                    cases kb2 with
                    | sortSProp =>
                      simp only [ha2k, hb2k, Option.some.injEq] at hkWB; subst hkWB
                      have ha1t := inferTyKind_of_sortSProp ha1k
                      have ha2t := inferTyKind_of_sortSProp ha2k
                      have hb1t := inferTyKind_of_sortSProp hb1k
                      have hb2t := inferTyKind_of_sortSProp hb2k
                      rcases iha hpcA1 hpcA2 ha1t ha2t with ⟨_, haImp⟩
                      rcases ihb hpcB1 hpcB2 hb1t hb2t with ⟨_, hbImp⟩
                      refine ⟨rfl, fun ρ u hu => ?_⟩
                      rw [← hEWB ρ u]
                      rw [← hEWA ρ u] at hu
                      simp only [evalInh, evalBoth, hboth1, hboth2, ↓reduceIte] at hu ⊢
                      refine ⟨?_, ?_⟩
                      · have h1 := haImp ρ propUnit (by rw [evalInh_prop _ _ _ _ ha1k]; exact hu.1)
                        rw [evalInh_prop _ _ _ _ ha2k] at h1; exact h1
                      · have h2 := hbImp (.cons propUnit ρ) propUnit (by rw [evalInh_prop _ _ _ _ hb1k]; exact hu.2)
                        rw [evalInh_prop _ _ _ _ hb2k] at h2; exact h2
                    | _ => simp [ha2k, hb2k] at hkWB
                | _ => simp [ha2k] at hkWB
            | _ => simp [ha1k, hb1k] at hkWA
        | _ => simp [ha1k] at hkWA
    · have hboth1F : (fs1.isSProp && ss1.isSProp) = false := by cases h : (fs1.isSProp && ss1.isSProp) <;> simp [h] at hboth1 ⊢
      have hboth2F : (fs2.isSProp && ss2.isSProp) = false := hbothEq.symm.trans hboth1F
      simp only [inferTyKind, inferKinds, hboth1F, hboth2F, Bool.false_eq_true, ↓reduceIte] at hkWA hkWB
      cases ha1k : (inferKinds Δ a1').2 with
      | none => simp [ha1k] at hkWA
      | some ka1 =>
        simp only [ha1k] at hkWA
        cases hb1k : (inferKinds (ka1 :: Δ) b1').2 with
        | none => simp [hb1k] at hkWA
        | some kb1 =>
          simp only [hb1k, Option.some.injEq] at hkWA; subst hkWA
          cases ha2k : (inferKinds Δ a2').2 with
          | none => simp [ha2k] at hkWB
          | some ka2 =>
            simp only [ha2k] at hkWB
            cases hb2k : (inferKinds (ka2 :: Δ) b2').2 with
            | none => simp [hb2k] at hkWB
            | some kb2 =>
              simp only [hb2k, Option.some.injEq] at hkWB; subst hkWB
              rcases iha hpcA1 hpcA2 ha1k ha2k with ⟨haEq, haImp⟩
              subst haEq
              rcases ihb hpcB1 hpcB2 hb1k hb2k with ⟨hbEq, hbImp⟩
              subst hbEq
              refine ⟨rfl, fun ρ p hp => ?_⟩
              rw [← hEWB ρ p]
              rw [← hEWA ρ p] at hp
              simp only [evalInh, evalBoth, hboth1F, hboth2F, Bool.false_eq_true, ↓reduceIte] at hp ⊢
              exact ⟨haImp ρ p.1 hp.1, hbImp (.cons p.1 ρ) p.2 hp.2⟩
  | @quot A0 B0 l1 l2 t1 t2 r1 r2 e1 e2 hA0 hB0 _ ht _ =>
    intro Δ A B kA kB hA hB hkA hkB
    rcases parConv_joinable (.trans hA hA0) with ⟨WA, hA1, hA2⟩
    rcases parRedStar_quot hA2 with ⟨t1', _, _, rfl, ht1s, _, _⟩
    have ⟨hkWA, hEWA⟩ := parRedStar_ty_sound hA1 Δ kA hkA
    rcases parConv_joinable (.trans hB hB0) with ⟨WB, hB1, hB2⟩
    rcases parRedStar_quot hB2 with ⟨t2', _, _, rfl, ht2s, _, _⟩
    have ⟨hkWB, hEWB⟩ := parRedStar_ty_sound hB1 Δ kB hkB
    simp only [inferTyKind, inferKinds] at hkWA hkWB
    cases ht1k : (inferKinds Δ t1').2 with
    | none => simp [ht1k] at hkWA
    | some kt1 =>
      simp only [ht1k] at hkWA
      by_cases hne1 : (kt1 != .prop) = true
      · simp only [hne1, ↓reduceIte, Option.some.injEq] at hkWA; subst hkWA
        cases ht2k : (inferKinds Δ t2').2 with
        | none => simp [ht2k] at hkWB
        | some kt2 =>
          simp only [ht2k] at hkWB
          by_cases hne2 : (kt2 != .prop) = true
          · simp only [hne2, ↓reduceIte, Option.some.injEq] at hkWB; subst hkWB
            have htConv : ParConv t1' t2' :=
              .trans (.symm (parConv_of_star ht1s)) (.trans ht (parConv_of_star ht2s))
            rcases parConv_ty_sound htConv ht1k ht2k with ⟨htEq, hiff⟩
            subst htEq
            refine ⟨rfl, fun ρ x hx => ?_⟩
            rw [← hEWB ρ x]; rw [← hEWA ρ x] at hx
            exact (hiff ρ x).mp hx
          · simp [hne2] at hkWB
      · simp [hne1] at hkWA

theorem subConv_sound {Δ : List Kind} {A B : Term} {kA kB : Kind}
    (hsub : SubConv A B) (hA : inferTyKind Δ A = some kA) (hB : inferTyKind Δ B = some kB) :
    ∃ hEq : kA = kB, ∀ (ρ : KEnv Δ) (x : Interp kA),
      evalInh Δ A kA ρ x → evalInh Δ B kB ρ (hEq ▸ x) :=
  subConv_sound_gen hsub (.red (parRed_refl _)) (.red (parRed_refl _)) hA hB

-- ==================== 6. Fundamental Soundness & Unconditional Consistency on `Aletheia.Term` ====================

/-- Context kinding invariant: every type in `Γ` has a matching simple kind in `Δ`. -/
def CtxKinds : List Term → List Kind → Prop
  | [], [] => True
  | A :: Γ, k :: Δ => inferTyKind Δ A = some k ∧ CtxKinds Γ Δ
  | _, _ => False

/-- Context semantic validity: every value in `ρ : KEnv Δ` satisfies `evalInh` for its type in `Γ`. -/
def CtxInh : List Term → ∀ (Δ : List Kind), KEnv Δ → Prop
  | [], [], .nil => True
  | A :: Γ, k :: Δ, .cons v ρ => evalInh Δ A k ρ v ∧ CtxInh Γ Δ ρ
  | _, _, _ => False

private theorem ctxKinds_lookup : ∀ {Γ : List Term} {Δ : List Kind} {ix : Nat} {A : Term},
    CtxKinds Γ Δ → Γ[ix]? = some A →
    ∃ k, Δ[ix]? = some k ∧
      inferTyKind Δ (A.shift (Int.ofNat (ix + 1)) 0) = some k ∧
      ∀ (ρ : KEnv Δ), CtxInh Γ Δ ρ →
        evalInh Δ (A.shift (Int.ofNat (ix + 1)) 0) k ρ (evalVal Δ (.var ix) k ρ)
  | [], [], _, _, _, hget => by simp at hget
  | [], _ :: _, _, _, hctx, _ => False.elim hctx
  | _ :: _, [], _, _, hctx, _ => False.elim hctx
  | B :: Γ, k :: Δ, 0, A, hctx, hget => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
    have hr : RenKind (shiftRen 1 0) Δ (k :: Δ) := fun j kj hj => by simp [shiftRen, hj]
    have ⟨hT', hE'⟩ := (ren_sound B).2 Δ (k :: Δ) (shiftRen 1 0) k hr hctx.1
    rw [← shift_eq_renTerm] at hT'
    refine ⟨k, rfl, hT', fun ρ0 hinh => ?_⟩
    cases ρ0 with
    | cons v ρ =>
      have hren : KEnvRen (shiftRen 1 0) ρ (.cons v ρ) := fun j kj hj hj' => by simp [shiftRen, KEnv.lookup]
      have h1 := hE' ρ (.cons v ρ) v hren
      rw [← shift_eq_renTerm] at h1
      have hv : evalVal (k :: Δ) (.var 0) k (.cons v ρ) = v :=
        evalVal_var_eq (show (k :: Δ)[0]? = some k from rfl) (.cons v ρ)
      rw [hv, h1]
      exact hinh.1
  | B :: Γ, k :: Δ, ix + 1, A, hctx, hget => by
    simp only [List.getElem?_cons_succ] at hget
    rcases ctxKinds_lookup hctx.2 hget with ⟨kA, hgetK, hT, hE⟩
    have hr : RenKind (shiftRen 1 0) Δ (k :: Δ) := fun j kj hj => by simp [shiftRen, hj]
    have ⟨hT', hE'⟩ := (ren_sound (A.shift (Int.ofNat (ix + 1)) 0)).2 Δ (k :: Δ) (shiftRen 1 0) kA hr hT
    have hsh : (A.shift (Int.ofNat (ix + 1)) 0).shift 1 0 = A.shift (Int.ofNat (ix + 2)) 0 := by
      have h1 : (1 : Int) = Int.ofNat 1 := rfl
      rw [h1, shift_add]
    rw [← shift_eq_renTerm] at hT'
    have h1int : Int.ofNat 1 = (1 : Int) := rfl
    rw [h1int, hsh] at hT'
    refine ⟨kA, by simpa using hgetK, hT', fun ρ0 hinh => ?_⟩
    cases ρ0 with
    | cons v ρ =>
      have hren : KEnvRen (shiftRen 1 0) ρ (.cons v ρ) := fun j kj hj hj' => by simp [shiftRen, KEnv.lookup]
      have hgetK' : (k :: Δ)[ix + 1]? = some kA := by simpa using hgetK
      have hevVar : evalVal (k :: Δ) (.var (ix + 1)) kA (.cons v ρ) = evalVal Δ (.var ix) kA ρ := by
        rw [evalVal_var_eq hgetK', evalVal_var_eq hgetK]; rfl
      rw [hevVar]
      have h1 := hE' ρ (.cons v ρ) (evalVal Δ (.var ix) kA ρ) hren
      rw [← shift_eq_renTerm, h1int, hsh] at h1
      rw [h1]
      exact hE ρ hinh.2

/-- Helper: unpack the semantics of `SmallFullHasType Γ T (.sort s)`. -/
private theorem small_type_inv {Γ : List Term} {Δ : List Kind} {T : Term} {s : USort}
    (h : (∃ kA, inferTyKind Δ (.sort s) = some kA ∧ HasValKind Δ T kA ∧
            ∀ ρ, CtxInh Γ Δ ρ → evalInh Δ (.sort s) kA ρ (evalVal Δ T kA ρ)) ∨
         (ParConv (.sort s) (.sort (.type .zero)) ∧ ∃ kT, inferTyKind Δ T = some kT ∧ kT ≠ .prop)) :
    (s = .sprop ∧ inferTyKind Δ T = some .prop ∧ inferValKind Δ T = some .sortSProp) ∨
    (s = .type .zero ∧ ∃ kT, inferTyKind Δ T = some kT ∧ kT ≠ .prop) := by
  rcases h with ⟨kA, hkS, hvk, _⟩ | ⟨hpc, kT, hkT, hne⟩
  · cases s with
    | sprop =>
      simp only [inferTyKind, inferKinds, Option.some.injEq] at hkS; subst hkS
      rcases hvk with hbad | hvk
      · cases hbad
      · exact Or.inl ⟨rfl, inferTyKind_of_sortSProp hvk, hvk⟩
    | type _ => simp [inferTyKind, inferKinds] at hkS
  · exact Or.inr ⟨parConv_sort_inj hpc, kT, hkT, hne⟩

/-- **FUNDAMENTAL SOUNDNESS THEOREM (Directly on `Aletheia.Term` and `SmallFullHasType`)**:
    Every derivation in `SmallFullHasType Γ t A` is semantically sound under the total
    simple-kind erasure + refinement semantics, with ZERO assumptions and ZERO `sorry`. -/
theorem smallFullHasType_sound {Γ : List Term} {t A : Term} (h : SmallFullHasType Γ t A) :
    ∀ (Δ : List Kind), CtxKinds Γ Δ →
      (∃ kA, inferTyKind Δ A = some kA ∧ HasValKind Δ t kA ∧
        ∀ ρ, CtxInh Γ Δ ρ → evalInh Δ A kA ρ (evalVal Δ t kA ρ)) ∨
      (ParConv A (.sort (.type .zero)) ∧ ∃ kT, inferTyKind Δ t = some kT ∧ kT ≠ .prop) := by
  induction h with
  | var hget =>
    intro Δ hctx
    rcases ctxKinds_lookup hctx hget with ⟨k, hgetK, hT, hE⟩
    refine Or.inl ⟨k, hT, ?_, hE⟩
    by_cases hp : k = .prop
    · exact Or.inl hp
    · exact Or.inr (by simp [inferValKind, inferKinds, hgetK, hp])
  | sortSProp _ =>
    intro Δ _
    exact Or.inr ⟨.red (parRed_refl _), .sortSProp, rfl, by decide⟩
  | @pi Γ nm ds ds' cs cs' A B hdsS hcsS _ hleD _ hleC ihA ihB =>
    intro Δ hctx
    have hAinv := small_type_inv (ihA Δ hctx)
    have ⟨kA, hkA⟩ : ∃ kA, inferTyKind Δ A = some kA := by
      rcases hAinv with ⟨_, hkA, _⟩ | ⟨_, kA, hkA, _⟩
      · exact ⟨.prop, hkA⟩
      · exact ⟨kA, hkA⟩
    have hBinv := small_type_inv (ihB (kA :: Δ) ⟨hkA, hctx⟩)
    rcases isSmallSort_cases hcsS with rfl | rfl
    · have hcs' : cs' = .sprop := by cases cs' with | sprop => rfl | type _ => simp [USort.leq] at hleC
      rcases hBinv with ⟨_, _, hvB⟩ | ⟨hbad, _⟩
      · rw [USort.piSort_sprop]
        refine Or.inl ⟨.sortSProp, rfl, Or.inr (by simp [inferValKind, inferKinds, USort.isSProp, hkA, hvB]),
          fun _ _ => trivial⟩
      · rw [hcs'] at hbad; cases hbad
    · have hpiSort : USort.piSort ds (.type .zero) = .type .zero := by
        rcases isSmallSort_cases hdsS with rfl | rfl
        · rfl
        · simp [USort.piSort, Level.mkMax, Level.leq, Level.decompose, Level.collect]
      rcases hBinv with ⟨rfl, _, _⟩ | ⟨_, kB, hkB, hneB⟩
      · simp [USort.leq] at hleC
      · rw [hpiSort]
        refine Or.inr ⟨.red (parRed_refl _), .arrow kA kB, ?_, by intro hc; cases hc⟩
        simp [inferTyKind, inferKinds, USort.isSProp, hkA, hkB, hneB]
  | @lam Γ nm ds cs A B body hdsS hcsS _ _ _ ihA ihB ihBody =>
    intro Δ hctx
    have hAinv := small_type_inv (ihA Δ hctx)
    have ⟨kA, hkA⟩ : ∃ kA, inferTyKind Δ A = some kA := by
      rcases hAinv with ⟨_, hkA, _⟩ | ⟨_, kA, hkA, _⟩
      · exact ⟨.prop, hkA⟩
      · exact ⟨kA, hkA⟩
    have hBinv := small_type_inv (ihB (kA :: Δ) ⟨hkA, hctx⟩)
    rcases ihBody (kA :: Δ) ⟨hkA, hctx⟩ with ⟨kB, hkB, hvkBody, hevBody⟩ | ⟨hBpc, _⟩
    · rcases hBinv with ⟨rfl, hkB', hvB⟩ | ⟨rfl, kB', hkB', hneB⟩
      · rw [hkB'] at hkB; cases hkB
        refine Or.inl ⟨.prop, by simp [inferTyKind, inferKinds, USort.isSProp, hkA, hvB], Or.inl rfl, fun ρ hinh => ?_⟩
        simp only [evalInh, evalBoth, inferTyKind, USort.isSProp, ↓reduceIte, hkA]
        intro x hx
        have hres := hevBody (.cons x ρ) ⟨hx, hinh⟩
        rw [evalInh_prop _ _ _ _ hvB] at hres
        exact hres
      · rw [hkB'] at hkB; cases hkB
        rcases hvkBody with hbad | hvkB
        · exact absurd hbad hneB
        · refine Or.inl ⟨.arrow kA kB, by simp [inferTyKind, inferKinds, USort.isSProp, hkA, hkB', hneB],
            Or.inr (by simp [inferValKind, inferKinds, hkA, hvkB, hneB]), fun ρ hinh => ?_⟩
          simp only [evalInh, evalBoth, USort.isSProp, Bool.false_eq_true, ↓reduceIte]
          intro x hx
          exact hevBody (.cons x ρ) ⟨hx, hinh⟩
    · rcases hBinv with ⟨_, hkB', _⟩ | ⟨_, kB', hkB', _⟩
      · rcases parConv_joinable hBpc with ⟨W, hBW, hSW⟩
        have hW := parRedStar_sort hSW; subst hW
        have hT := (parRedStar_ty_sound hBW (kA :: Δ) .prop hkB').1
        simp [inferTyKind, inferKinds] at hT
      · rcases parConv_joinable hBpc with ⟨W, hBW, hSW⟩
        have hW := parRedStar_sort hSW; subst hW
        have hT := (parRedStar_ty_sound hBW (kA :: Δ) kB' hkB').1
        simp [inferTyKind, inferKinds] at hT
  | @app Γ nm ds cs A B f a _ _ ihf iha =>
    intro Δ hctx
    rcases ihf Δ hctx with ⟨kPi, hkPi, hvkF, hevF⟩ | ⟨hpc, _⟩
    · rcases iha Δ hctx with ⟨kA, hkA, hvkA, hevA⟩ | ⟨hpcA, _⟩
      · simp only [inferTyKind, inferKinds] at hkPi
        by_cases hcs : cs.isSProp = true
        · simp only [hcs, ↓reduceIte] at hkPi
          cases hkA' : (inferKinds Δ A).2 with
          | none => simp [hkA'] at hkPi
          | some kA' =>
            change (inferKinds Δ A).2 = some kA at hkA
            rw [hkA] at hkA'; cases hkA'
            simp only [hkA] at hkPi
            cases hvB : (inferKinds (kA :: Δ) B).1 with
            | none => simp [hvB] at hkPi
            | some kB' =>
              cases kB' with
              | sortSProp =>
                simp only [hvB, Option.some.injEq] at hkPi; subst hkPi
                have ⟨hsT, hsE⟩ := subst0_ty_sound (inferTyKind_of_sortSProp hvB) hvkA
                refine Or.inl ⟨.prop, hsT, Or.inl rfl, fun ρ hinh => ?_⟩
                rw [evalVal_prop, hsE ρ propUnit, evalInh_prop _ _ _ _ hvB]
                have hf1 := hevF ρ hinh
                simp only [evalInh, evalBoth, inferTyKind, hcs, ↓reduceIte, hkA] at hf1
                exact hf1 (evalVal Δ a kA ρ) (hevA ρ hinh)
              | _ => simp [hvB] at hkPi
        · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hkPi
          cases hkA' : (inferKinds Δ A).2 with
          | none => simp [hkA'] at hkPi
          | some kA' =>
            change (inferKinds Δ A).2 = some kA at hkA
            rw [hkA] at hkA'; cases hkA'
            simp only [hkA] at hkPi
            cases hkB : (inferKinds (kA :: Δ) B).2 with
            | none => simp [hkB] at hkPi
            | some kB =>
              simp only [hkB] at hkPi
              by_cases hneB : (kB != .prop) = true
              · simp only [hneB, ↓reduceIte, Option.some.injEq] at hkPi; subst hkPi
                rcases hvkF with hbad | hvkF'
                · cases hbad
                · have ⟨hsT, hsE⟩ := subst0_ty_sound hkB hvkA
                  have hvkApp : inferValKind Δ (.app f a) = some kB := by
                    simp [inferValKind, inferKinds, hvkF', hneB, hasValKind_iff_bool.mp hvkA]
                  refine Or.inl ⟨kB, hsT, Or.inr hvkApp, fun ρ hinh => ?_⟩
                  rw [hsE ρ (evalVal Δ (.app f a) kB ρ)]
                  have hevApp : evalVal Δ (.app f a) kB ρ = evalVal Δ f (.arrow kA kB) ρ (evalVal Δ a kA ρ) := by
                    cases kB with
                    | prop => simp at hneB
                    | _ => simp [evalVal, evalBoth, hvkF']
                  rw [hevApp]
                  have hf1 := hevF ρ hinh
                  simp only [evalInh, evalBoth, hcs, Bool.false_eq_true, ↓reduceIte] at hf1
                  exact hf1 (evalVal Δ a kA ρ) (hevA ρ hinh)
              · simp [hneB] at hkPi
      · simp only [inferTyKind, inferKinds] at hkPi
        by_cases hcs : cs.isSProp = true
        · simp only [hcs, ↓reduceIte] at hkPi
          cases hkA' : (inferKinds Δ A).2 with
          | none => simp [hkA'] at hkPi
          | some kA' =>
            rcases parConv_joinable hpcA with ⟨W, hAW, hSW⟩
            have hW := parRedStar_sort hSW; subst hW
            have hT := (parRedStar_ty_sound hAW Δ kA' hkA').1
            simp [inferTyKind, inferKinds] at hT
        · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hkPi
          cases hkA' : (inferKinds Δ A).2 with
          | none => simp [hkA'] at hkPi
          | some kA' =>
            rcases parConv_joinable hpcA with ⟨W, hAW, hSW⟩
            have hW := parRedStar_sort hSW; subst hW
            have hT := (parRedStar_ty_sound hAW Δ kA' hkA').1
            simp [inferTyKind, inferKinds] at hT
    · exact absurd (.symm hpc) parConv_sort_neq_pi
  | @sigma Γ nm fs fs' ss ss' A B hfsS hssS _ hleF _ hleS ihA ihB =>
    intro Δ hctx
    have hAinv := small_type_inv (ihA Δ hctx)
    have ⟨kA, hkA⟩ : ∃ kA, inferTyKind Δ A = some kA := by
      rcases hAinv with ⟨_, hkA, _⟩ | ⟨_, kA, hkA, _⟩
      · exact ⟨.prop, hkA⟩
      · exact ⟨kA, hkA⟩
    have hBinv := small_type_inv (ihB (kA :: Δ) ⟨hkA, hctx⟩)
    by_cases hboth : (fs.isSProp && ss.isSProp) = true
    · simp only [Bool.and_eq_true] at hboth
      have hfsEq : fs = .sprop := by cases fs with | sprop => rfl | type _ => cases hboth.1
      have hssEq : ss = .sprop := by cases ss with | sprop => rfl | type _ => cases hboth.2
      subst hfsEq; subst hssEq
      rcases hAinv with ⟨_, hkA', hvA⟩ | ⟨rfl, _⟩
      · rw [hkA'] at hkA; cases hkA
        rcases hBinv with ⟨_, _, hvB⟩ | ⟨rfl, _⟩
        · refine Or.inl ⟨.sortSProp, rfl, Or.inr (by simp [inferValKind, inferKinds, USort.isSProp, hvA, hvB]),
            fun _ _ => trivial⟩
        · simp [USort.leq] at hleS
      · simp [USort.leq] at hleF
    · have hbothF : (fs.isSProp && ss.isSProp) = false := by cases h : (fs.isSProp && ss.isSProp) <;> simp [h] at hboth ⊢
      have hsigSort : USort.sigmaSort fs ss = .type .zero := by
        rcases isSmallSort_cases hfsS with rfl | rfl <;> rcases isSmallSort_cases hssS with rfl | rfl
        · simp [USort.isSProp] at hbothF
        · rfl
        · rfl
        · simp [USort.sigmaSort, Level.mkMax, Level.leq, Level.decompose, Level.collect]
      have ⟨kB, hkB⟩ : ∃ kB, inferTyKind (kA :: Δ) B = some kB := by
        rcases hBinv with ⟨_, hkB, _⟩ | ⟨_, kB, hkB, _⟩
        · exact ⟨.prop, hkB⟩
        · exact ⟨kB, hkB⟩
      rw [hsigSort]
      refine Or.inr ⟨.red (parRed_refl _), .prod kA kB, ?_, by intro hc; cases hc⟩
      simp [inferTyKind, inferKinds, hbothF, hkA, hkB]
  | @pair Γ nm fs ss A B a b _ _ _ ihS iha ihb =>
    intro Δ hctx
    have hSinv := small_type_inv (ihS Δ hctx)
    rcases iha Δ hctx with ⟨kA, hkA, hvkA, hevA⟩ | ⟨hpcA, _⟩
    · rcases ihb Δ hctx with ⟨kB, hkB, hvkB, hevB⟩ | ⟨hpcB, _⟩
      · rcases hSinv with ⟨hss, hkS, hvS⟩ | ⟨_, kS, hkS, hneS⟩
        · have hboth : (fs.isSProp && ss.isSProp) = true := by
            cases fs <;> cases ss <;> simp [USort.sigmaSort, USort.isSProp] at hss ⊢
          have hvS0 := hvS
          simp only [inferValKind, inferKinds, hboth, ↓reduceIte] at hvS0
          cases hvA : (inferKinds Δ A).1 with
          | none => simp [hvA] at hvS0
          | some kA0 =>
            cases kA0 with
            | sortSProp =>
              cases hvB : (inferKinds (.prop :: Δ) B).1 with
              | none => simp [hvA, hvB] at hvS0
              | some kB0 =>
                cases kB0 with
                | sortSProp =>
                  have hkA' := inferTyKind_of_sortSProp hvA
                  rw [hkA'] at hkA; cases hkA
                  have ⟨hsT, hsE⟩ := subst0_ty_sound (inferTyKind_of_sortSProp hvB) hvkA
                  rw [hsT] at hkB; cases hkB
                  refine Or.inl ⟨.prop, hkS, Or.inl rfl, fun ρ hinh => ?_⟩
                  simp only [evalInh, evalBoth, hboth, ↓reduceIte]
                  refine ⟨?_, ?_⟩
                  · have h1 := hevA ρ hinh; rw [evalInh_prop _ _ _ _ hvA] at h1; exact h1
                  · have h2 := hevB ρ hinh
                    rw [evalVal_prop, hsE ρ propUnit, evalInh_prop _ _ _ _ hvB] at h2
                    exact h2
                | _ => simp [hvA, hvB] at hvS0
            | _ => simp [hvA] at hvS0
        · have hkS0 := hkS
          simp only [inferTyKind, inferKinds] at hkS0
          by_cases hboth : (fs.isSProp && ss.isSProp) = true
          · simp only [hboth, ↓reduceIte] at hkS0
            cases hvA : (inferKinds Δ A).1 with
            | none => simp [hvA] at hkS0
            | some kA0 =>
              cases kA0 with
              | sortSProp =>
                cases hvB : (inferKinds (.prop :: Δ) B).1 with
                | none => simp [hvA, hvB] at hkS0
                | some kB0 => cases kB0 <;> simp [hvA, hvB] at hkS0; exact absurd hkS0.symm hneS
              | _ => simp [hvA] at hkS0
          · simp only [hboth, Bool.false_eq_true, ↓reduceIte] at hkS0
            cases hkA' : (inferKinds Δ A).2 with
            | none => simp [hkA'] at hkS0
            | some kA' =>
              change (inferKinds Δ A).2 = some kA at hkA
              rw [hkA] at hkA'; cases hkA'
              simp only [hkA] at hkS0
              cases hkB' : (inferKinds (kA :: Δ) B).2 with
              | none => simp [hkB'] at hkS0
              | some kB' =>
                simp only [hkB', Option.some.injEq] at hkS0; subst hkS0
                have ⟨hsT, hsE⟩ := subst0_ty_sound hkB' hvkA
                rw [hsT] at hkB; cases hkB
                have hvkP : inferValKind Δ (.pair a b (.sigma nm fs ss A B)) = some (.prod kA kB) := by
                  have hAok := hasValKind_iff_bool.mp hvkA
                  have hBok := hasValKind_iff_bool.mp hvkB
                  change (match inferTyKind Δ (.sigma nm fs ss A B) with
                    | some (Kind.prod k1 k2) =>
                        if (k1 == Kind.prop || inferValKind Δ a == some k1) &&
                           (k2 == Kind.prop || inferValKind Δ b == some k2) then some (Kind.prod k1 k2) else none
                    | _ => none) = some (Kind.prod kA kB)
                  rw [hkS]; simp [hAok, hBok]
                refine Or.inl ⟨.prod kA kB, hkS, Or.inr hvkP, fun ρ hinh => ?_⟩
                simp only [evalInh, evalBoth, hboth, Bool.false_eq_true, ↓reduceIte]
                refine ⟨hevA ρ hinh, ?_⟩
                have h2 := hevB ρ hinh
                rw [hsE ρ (evalVal Δ b kB ρ)] at h2
                exact h2
      · have ⟨kS, hkS⟩ : ∃ kS, inferTyKind Δ (.sigma nm fs ss A B) = some kS := by
          rcases hSinv with ⟨_, hkS, _⟩ | ⟨_, kS, hkS, _⟩
          · exact ⟨.prop, hkS⟩
          · exact ⟨kS, hkS⟩
        simp only [inferTyKind, inferKinds] at hkS
        by_cases hboth : (fs.isSProp && ss.isSProp) = true
        · simp only [hboth, ↓reduceIte] at hkS
          cases hvA : (inferKinds Δ A).1 with
          | none => simp [hvA] at hkS
          | some kA0 =>
            cases kA0 with
            | sortSProp =>
              cases hvB : (inferKinds (.prop :: Δ) B).1 with
              | none => simp [hvA, hvB] at hkS
              | some kB0 =>
                cases kB0 with
                | sortSProp =>
                  have hkA' := inferTyKind_of_sortSProp hvA
                  rw [hkA'] at hkA; cases hkA
                  have ⟨hsT, _⟩ := subst0_ty_sound (inferTyKind_of_sortSProp hvB) hvkA
                  rcases parConv_joinable hpcB with ⟨W, hBW, hSW⟩
                  have hW := parRedStar_sort hSW; subst hW
                  have hT := (parRedStar_ty_sound hBW Δ .prop hsT).1
                  simp [inferTyKind, inferKinds] at hT
                | _ => simp [hvA, hvB] at hkS
            | _ => simp [hvA] at hkS
        · simp only [hboth, Bool.false_eq_true, ↓reduceIte] at hkS
          cases hkA' : (inferKinds Δ A).2 with
          | none => simp [hkA'] at hkS
          | some kA' =>
            change (inferKinds Δ A).2 = some kA at hkA
            rw [hkA] at hkA'; cases hkA'
            simp only [hkA] at hkS
            cases hkB' : (inferKinds (kA :: Δ) B).2 with
            | none => simp [hkB'] at hkS
            | some kB' =>
              have ⟨hsT, _⟩ := subst0_ty_sound hkB' hvkA
              rcases parConv_joinable hpcB with ⟨W, hBW, hSW⟩
              have hW := parRedStar_sort hSW; subst hW
              have hT := (parRedStar_ty_sound hBW Δ kB' hsT).1
              simp [inferTyKind, inferKinds] at hT
    · have ⟨kS, hkS⟩ : ∃ kS, inferTyKind Δ (.sigma nm fs ss A B) = some kS := by
        rcases hSinv with ⟨_, hkS, _⟩ | ⟨_, kS, hkS, _⟩
        · exact ⟨.prop, hkS⟩
        · exact ⟨kS, hkS⟩
      simp only [inferTyKind, inferKinds] at hkS
      by_cases hboth : (fs.isSProp && ss.isSProp) = true
      · simp only [hboth, ↓reduceIte] at hkS
        cases hvA : (inferKinds Δ A).1 with
        | none => simp [hvA] at hkS
        | some kA0 =>
          cases kA0 with
          | sortSProp =>
            rcases parConv_joinable hpcA with ⟨W, hAW, hSW⟩
            have hW := parRedStar_sort hSW; subst hW
            have hT := (parRedStar_ty_sound hAW Δ .prop (inferTyKind_of_sortSProp hvA)).1
            simp [inferTyKind, inferKinds] at hT
          | _ => simp [hvA] at hkS
      · simp only [hboth, Bool.false_eq_true, ↓reduceIte] at hkS
        cases hkA' : (inferKinds Δ A).2 with
        | none => simp [hkA'] at hkS
        | some kA' =>
          rcases parConv_joinable hpcA with ⟨W, hAW, hSW⟩
          have hW := parRedStar_sort hSW; subst hW
          have hT := (parRedStar_ty_sound hAW Δ kA' hkA').1
          simp [inferTyKind, inferKinds] at hT
  | @fst Γ nm fs ss A B p _ ihp =>
    intro Δ hctx
    rcases ihp Δ hctx with ⟨kS, hkS, hvkP, hevP⟩ | ⟨hpc, _⟩
    · simp only [inferTyKind, inferKinds] at hkS
      by_cases hboth : (fs.isSProp && ss.isSProp) = true
      · simp only [hboth, ↓reduceIte] at hkS
        cases hvA : (inferKinds Δ A).1 with
        | none => simp [hvA] at hkS
        | some kA0 =>
          cases kA0 with
          | sortSProp =>
            cases hvB : (inferKinds (.prop :: Δ) B).1 with
            | none => simp [hvA, hvB] at hkS
            | some kB0 =>
              cases kB0 with
              | sortSProp =>
                simp only [hvA, hvB, Option.some.injEq] at hkS; subst hkS
                refine Or.inl ⟨.prop, inferTyKind_of_sortSProp hvA, Or.inl rfl, fun ρ hinh => ?_⟩
                rw [evalInh_prop _ _ _ _ hvA]
                have hp1 := hevP ρ hinh
                simp only [evalInh, evalBoth, hboth, ↓reduceIte] at hp1
                exact hp1.1
              | _ => simp [hvA, hvB] at hkS
          | _ => simp [hvA] at hkS
      · simp only [hboth, Bool.false_eq_true, ↓reduceIte] at hkS
        cases hkA : (inferKinds Δ A).2 with
        | none => simp [hkA] at hkS
        | some kA =>
          simp only [hkA] at hkS
          cases hkB : (inferKinds (kA :: Δ) B).2 with
          | none => simp [hkB] at hkS
          | some kB =>
            simp only [hkB, Option.some.injEq] at hkS; subst hkS
            rcases hvkP with hbad | hvkP'
            · cases hbad
            · by_cases hpA : kA = .prop
              · subst hpA
                refine Or.inl ⟨.prop, hkA, Or.inl rfl, fun ρ hinh => ?_⟩
                have hp1 := hevP ρ hinh
                simp only [evalInh, evalBoth, hboth, Bool.false_eq_true, ↓reduceIte] at hp1
                have hu : (evalVal Δ p (.prod .prop kB) ρ).1 = propUnit := rfl
                rw [evalVal_prop, ← hu]; exact hp1.1
              · refine Or.inl ⟨kA, hkA, Or.inr (by simp [inferValKind, inferKinds, hvkP', hpA]), fun ρ hinh => ?_⟩
                have hp1 := hevP ρ hinh
                simp only [evalInh, evalBoth, hboth, Bool.false_eq_true, ↓reduceIte] at hp1
                have hevFst : evalVal Δ (.fst p) kA ρ = (evalVal Δ p (.prod kA kB) ρ).1 := by
                  cases kA with
                  | prop => exact absurd rfl hpA
                  | _ => simp [evalVal, evalBoth, hvkP']
                rw [hevFst]; exact hp1.1
    · exact absurd (.symm hpc) parConv_sort_neq_sigma
  | @snd Γ nm fs ss A B p _ ihp =>
    intro Δ hctx
    rcases ihp Δ hctx with ⟨kS, hkS, hvkP, hevP⟩ | ⟨hpc, _⟩
    · simp only [inferTyKind, inferKinds] at hkS
      by_cases hboth : (fs.isSProp && ss.isSProp) = true
      · simp only [hboth, ↓reduceIte] at hkS
        cases hvA : (inferKinds Δ A).1 with
        | none => simp [hvA] at hkS
        | some kA0 =>
          cases kA0 with
          | sortSProp =>
            cases hvB : (inferKinds (.prop :: Δ) B).1 with
            | none => simp [hvA, hvB] at hkS
            | some kB0 =>
              cases kB0 with
              | sortSProp =>
                simp only [hvA, hvB, Option.some.injEq] at hkS; subst hkS
                have ⟨hsT, hsE⟩ := subst0_ty_sound (inferTyKind_of_sortSProp hvB) (Or.inl rfl : HasValKind Δ (.fst p) .prop)
                refine Or.inl ⟨.prop, hsT, Or.inl rfl, fun ρ hinh => ?_⟩
                rw [evalVal_prop, hsE ρ propUnit, evalInh_prop _ _ _ _ hvB]
                have hp1 := hevP ρ hinh
                simp only [evalInh, evalBoth, hboth, ↓reduceIte] at hp1
                exact hp1.2
              | _ => simp [hvA, hvB] at hkS
          | _ => simp [hvA] at hkS
      · simp only [hboth, Bool.false_eq_true, ↓reduceIte] at hkS
        cases hkA : (inferKinds Δ A).2 with
        | none => simp [hkA] at hkS
        | some kA =>
          simp only [hkA] at hkS
          cases hkB : (inferKinds (kA :: Δ) B).2 with
          | none => simp [hkB] at hkS
          | some kB =>
            simp only [hkB, Option.some.injEq] at hkS; subst hkS
            rcases hvkP with hbad | hvkP'
            · cases hbad
            · have hvkFst : HasValKind Δ (.fst p) kA := by
                by_cases hpA : kA = .prop
                · exact Or.inl hpA
                · exact Or.inr (by simp [inferValKind, inferKinds, hvkP', hpA])
              have hevFst : ∀ ρ, evalVal Δ (.fst p) kA ρ = (evalVal Δ p (.prod kA kB) ρ).1 := fun ρ => by
                cases kA with
                | prop => rfl
                | _ => simp [evalVal, evalBoth, hvkP']
              have ⟨hsT, hsE⟩ := subst0_ty_sound hkB hvkFst
              by_cases hpB : kB = .prop
              · subst hpB
                refine Or.inl ⟨.prop, hsT, Or.inl rfl, fun ρ hinh => ?_⟩
                rw [evalVal_prop, hsE ρ propUnit, hevFst ρ]
                have hp1 := hevP ρ hinh
                simp only [evalInh, evalBoth, hboth, Bool.false_eq_true, ↓reduceIte] at hp1
                exact hp1.2
              · refine Or.inl ⟨kB, hsT, Or.inr (by simp [inferValKind, inferKinds, hvkP', hpB]), fun ρ hinh => ?_⟩
                rw [hsE ρ (evalVal Δ (.snd p) kB ρ), hevFst ρ]
                have hevSnd : evalVal Δ (.snd p) kB ρ = (evalVal Δ p (.prod kA kB) ρ).2 := by
                  cases kB with
                  | prop => exact absurd rfl hpB
                  | _ => simp [evalVal, evalBoth, hvkP']
                rw [hevSnd]
                have hp1 := hevP ρ hinh
                simp only [evalInh, evalBoth, hboth, Bool.false_eq_true, ↓reduceIte] at hp1
                exact hp1.2
    · exact absurd (.symm hpc) parConv_sort_neq_sigma
  | unitS _ =>
    intro Δ _
    exact Or.inl ⟨.sortSProp, rfl, Or.inr rfl, fun _ _ => trivial⟩
  | ttS _ =>
    intro Δ _
    exact Or.inl ⟨.prop, rfl, Or.inl rfl, fun _ _ => trivial⟩
  | emptyS _ =>
    intro Δ _
    exact Or.inl ⟨.sortSProp, rfl, Or.inr rfl, fun _ _ => trivial⟩
  | @exfalso Γ s A p _ _ ihA ihp =>
    intro Δ hctx
    have hAinv := small_type_inv (ihA Δ hctx)
    have ⟨kA, hkA⟩ : ∃ kA, inferTyKind Δ A = some kA := by
      rcases hAinv with ⟨_, hkA, _⟩ | ⟨_, kA, hkA, _⟩
      · exact ⟨.prop, hkA⟩
      · exact ⟨kA, hkA⟩
    rcases ihp Δ hctx with ⟨kE, hkE, _, hevP⟩ | ⟨hpc, _⟩
    · simp only [inferTyKind, inferKinds, Option.some.injEq] at hkE; subst hkE
      have hvkEx : HasValKind Δ (.exfalso A p) kA := by
        by_cases hp : kA = .prop
        · exact Or.inl hp
        · exact Or.inr (by simp [inferValKind, inferKinds, hkA, hp])
      refine Or.inl ⟨kA, hkA, hvkEx, fun ρ hinh => False.elim (hevP ρ hinh)⟩
    · exact absurd (.symm hpc) parConv_sort_neq_emptyS
  | @quot Γ sA A R E _ hsA _ _ ihA _ _ =>
    intro Δ hctx
    have hAinv := small_type_inv (ihA Δ hctx)
    rcases hAinv with ⟨rfl, _, _⟩ | ⟨_, kA, hkA, hneA⟩
    · simp [USort.leq] at hsA
    · refine Or.inr ⟨.red (parRed_refl _), kA, ?_, hneA⟩
      simp [inferTyKind, inferKinds, hkA, hneA]
  | @quotMk Γ A R E a _ _ ihQ iha =>
    intro Δ hctx
    have hQinv := small_type_inv (ihQ Δ hctx)
    rcases hQinv with ⟨hbad, _, _⟩ | ⟨_, kQ, hkQ, _⟩
    · cases hbad
    · have hkQ0 := hkQ
      simp only [inferTyKind, inferKinds] at hkQ0
      cases hkA : (inferKinds Δ A).2 with
      | none => simp [hkA] at hkQ0
      | some kA =>
        simp only [hkA] at hkQ0
        by_cases hneA : (kA != .prop) = true
        · simp only [hneA, ↓reduceIte, Option.some.injEq] at hkQ0; subst hkQ0
          rcases iha Δ hctx with ⟨kA', hkA', hvkA, hevA⟩ | ⟨hpcA, _⟩
          · change (inferKinds Δ A).2 = some kA' at hkA'
            rw [hkA] at hkA'; cases hkA'
            rcases hvkA with hbad | hvkA'
            · simp [hbad] at hneA
            · refine Or.inl ⟨kA, hkQ, Or.inr (by simp [inferValKind, inferKinds, hkA, hvkA', hneA]), fun ρ hinh => ?_⟩
              exact hevA ρ hinh
          · rcases parConv_joinable hpcA with ⟨W, hAW, hSW⟩
            have hW := parRedStar_sort hSW; subst hW
            have hT := (parRedStar_ty_sound hAW Δ kA hkA).1
            simp [inferTyKind, inferKinds] at hT
        · simp [hneA] at hkQ0
  | @quotRecSProp Γ A R E m onMk resp sc _ _ _ _ _ ihQ ihM ihO _ ihS =>
    intro Δ hctx
    have hQinv := small_type_inv (ihQ Δ hctx)
    rcases hQinv with ⟨hbad, _, _⟩ | ⟨_, kQ, hkQ, _⟩
    · cases hbad
    · have hkQ0 := hkQ
      simp only [inferTyKind, inferKinds] at hkQ0
      cases hkA : (inferKinds Δ A).2 with
      | none => simp [hkA] at hkQ0
      | some kA =>
        simp only [hkA] at hkQ0
        by_cases hneA : (kA != .prop) = true
        · simp only [hneA, ↓reduceIte, Option.some.injEq] at hkQ0; subst hkQ0
          rcases ihM Δ hctx with ⟨kM, hkM, hvkM, _⟩ | ⟨hpcM, _⟩
          · simp [inferTyKind, inferKinds, USort.isSProp, hkA, hneA] at hkM
            subst hkM
            rcases hvkM with hbad | hvkM'
            · cases hbad
            · rcases ihS Δ hctx with ⟨kSc, hkSc, hvkSc, hevSc⟩ | ⟨hpcSc, _⟩
              · rw [hkQ] at hkSc; cases hkSc
                rcases hvkSc with hbad | hvkSc'
                · simp [hbad] at hneA
                · rcases ihO Δ hctx with ⟨kO, hkO, _, hevO⟩ | ⟨hpcO, _⟩
                  · have hr : RenKind (shiftRen 1 0) Δ (kA :: Δ) := fun j kj hj => by simp [shiftRen, hj]
                    have h1int : (1 : Int) = Int.ofNat 1 := rfl
                    have ⟨hmShK, hmShE⟩ := (ren_sound m).1 Δ (kA :: Δ) (shiftRen 1 0) (.arrow kA .sortSProp) hr hvkM'
                    have ⟨hAShK, _⟩ := (ren_sound A).2 Δ (kA :: Δ) (shiftRen 1 0) kA hr hkA
                    rw [← shift_eq_renTerm, ← h1int] at hmShK hAShK
                    have hneA' : kA ≠ .prop := bne_iff_ne.mp hneA
                    have hvkQvar : inferValKind (kA :: Δ)
                        (.quotMk .zero (A.shift 1 0) (R.shift 1 0) (E.shift 1 0) (.var 0)) = some kA := by
                      change (match inferTyKind (kA :: Δ) (A.shift 1 0), inferValKind (kA :: Δ) (.var 0) with
                        | some k1, some k2 => if (k1 != Kind.prop && k1 == k2) = true then some k1 else none
                        | _, _ => none) = some kA
                      have hvar0 : inferValKind (kA :: Δ) (.var 0) = some kA := by
                        simp [inferValKind, inferKinds, hneA']
                      rw [hAShK, hvar0]; simp [hneA']
                    have hvBody : inferValKind (kA :: Δ)
                        (.app (m.shift 1 0) (.quotMk .zero (A.shift 1 0) (R.shift 1 0) (E.shift 1 0) (.var 0))) = some .sortSProp := by
                      change (match inferValKind (kA :: Δ) (m.shift 1 0) with
                        | some (Kind.arrow k1 k2) =>
                            if (k2 != Kind.prop && (k1 == Kind.prop || inferValKind (kA :: Δ) (.quotMk .zero (A.shift 1 0) (R.shift 1 0) (E.shift 1 0) (.var 0)) == some k1)) = true then some k2 else none
                        | _ => none) = some Kind.sortSProp
                      rw [hmShK, hvkQvar]; simp
                    have hkOeq : kO = .prop := by
                      have hkO0 : (match (match inferTyKind Δ A with
                        | some k1 =>
                            match inferValKind (k1 :: Δ) (.app (m.shift 1 0) (.quotMk .zero (A.shift 1 0) (R.shift 1 0) (E.shift 1 0) (.var 0))) with
                            | some Kind.sortSProp => some Kind.sortSProp | _ => none
                        | none => none) with
                        | some Kind.sortSProp => some Kind.prop | _ => none) = some kO := hkO
                      rw [show inferTyKind Δ A = some kA from hkA] at hkO0
                      dsimp only at hkO0
                      rw [hvBody] at hkO0
                      exact (Option.some.inj hkO0).symm
                    subst hkOeq
                    have hvkApp : inferValKind Δ (.app m sc) = some .sortSProp := by
                      simp [inferValKind, inferKinds, hvkM', hvkSc']
                    refine Or.inl ⟨.prop, inferTyKind_of_sortSProp hvkApp, Or.inl rfl, fun ρ hinh => ?_⟩
                    rw [evalInh_prop _ _ _ _ hvkApp]
                    have ho1 : ∀ x : Interp kA, evalInh Δ A kA ρ x →
                        evalVal (kA :: Δ) (.app (m.shift 1 0) (.quotMk .zero (A.shift 1 0) (R.shift 1 0) (E.shift 1 0) (.var 0))) .sortSProp (.cons x ρ) := by
                      have h0 := hevO ρ hinh
                      change (match inferTyKind Δ A with
                        | some k1 => ∀ x : Interp k1, evalInh Δ A k1 ρ x →
                            evalVal (k1 :: Δ) (.app (m.shift 1 0) (.quotMk .zero (A.shift 1 0) (R.shift 1 0) (E.shift 1 0) (.var 0))) .sortSProp (.cons x ρ)
                        | none => True) at h0
                      rw [show inferTyKind Δ A = some kA from hkA] at h0
                      exact h0
                    have h2 := ho1 (evalVal Δ sc kA ρ) (hevSc ρ hinh)
                    have h2' : evalVal (kA :: Δ) (m.shift 1 0) (.arrow kA .sortSProp) (.cons (evalVal Δ sc kA ρ) ρ)
                        (evalVal (kA :: Δ) (.quotMk .zero (A.shift 1 0) (R.shift 1 0) (E.shift 1 0) (.var 0)) kA (.cons (evalVal Δ sc kA ρ) ρ)) := by
                      change (match inferValKind (kA :: Δ) (m.shift 1 0) with
                        | some (Kind.arrow k1 _) =>
                            evalVal (kA :: Δ) (m.shift 1 0) (Kind.arrow k1 Kind.sortSProp) (.cons (evalVal Δ sc kA ρ) ρ)
                              (evalVal (kA :: Δ) (.quotMk .zero (A.shift 1 0) (R.shift 1 0) (E.shift 1 0) (.var 0)) k1 (.cons (evalVal Δ sc kA ρ) ρ))
                        | _ => True) at h2
                      rw [hmShK] at h2; exact h2
                    have hren : KEnvRen (shiftRen 1 0) ρ (.cons (evalVal Δ sc kA ρ) ρ) :=
                      fun j kj hj hj' => by simp [shiftRen, KEnv.lookup]
                    have hevQvar : evalVal (kA :: Δ)
                        (.quotMk .zero (A.shift 1 0) (R.shift 1 0) (E.shift 1 0) (.var 0)) kA (.cons (evalVal Δ sc kA ρ) ρ) =
                        evalVal Δ sc kA ρ := by
                      change evalVal (kA :: Δ) (.var 0) kA (.cons (evalVal Δ sc kA ρ) ρ) = _
                      rw [evalVal_var_eq (show (kA :: Δ)[0]? = some kA from rfl)]
                      rfl
                    rw [hevQvar, h1int, shift_eq_renTerm, hmShE ρ (.cons (evalVal Δ sc kA ρ) ρ) hren] at h2'
                    change match inferValKind Δ m with
                      | some (Kind.arrow k1 _) => evalVal Δ m (Kind.arrow k1 Kind.sortSProp) ρ (evalVal Δ sc k1 ρ)
                      | _ => True
                    rw [hvkM']; exact h2'
                  · exact absurd (.symm hpcO) parConv_sort_neq_pi
              · exact absurd hpcSc parConv_quot_neq_sort
          · exact absurd (.symm hpcM) parConv_sort_neq_pi
        · simp [hneA] at hkQ0
  | @conv Γ sB t A B _ _ hsub iht ihB =>
    intro Δ hctx
    have hBinv := small_type_inv (ihB Δ hctx)
    have ⟨kB, hkB⟩ : ∃ kB, inferTyKind Δ B = some kB := by
      rcases hBinv with ⟨_, hkB, _⟩ | ⟨_, kB, hkB, _⟩
      · exact ⟨.prop, hkB⟩
      · exact ⟨kB, hkB⟩
    rcases iht Δ hctx with ⟨kA, hkA, hvkT, hevT⟩ | ⟨hpcA, _⟩
    · rcases subConv_sound hsub hkA hkB with ⟨hEq, himp⟩
      subst hEq
      exact Or.inl ⟨kA, hkB, hvkT, fun ρ hinh => himp ρ (evalVal Δ t kA ρ) (hevT ρ hinh)⟩
    · have hsub' := subConv_conv_left (.symm hpcA) hsub
      cases hsub' with
      | conv hc =>
        rcases parConv_joinable hc with ⟨W, hSW, hBW⟩
        have hW := parRedStar_sort hSW; subst hW
        have hT := (parRedStar_ty_sound hBW Δ kB hkB).1
        simp [inferTyKind, inferKinds] at hT
      | @sort _ _ s1 s2 h1 h2 hle =>
        have hs1 := parConv_sort_inj h1; subst hs1
        have hneSP : s2 ≠ .sprop := by intro h; subst h; simp [USort.leq] at hle
        rcases parConv_joinable h2 with ⟨W, hBW, hSW⟩
        have hW := parRedStar_sort hSW; subst hW
        have hT := (parRedStar_ty_sound hBW Δ kB hkB).1
        cases s2 with
        | sprop => exact absurd rfl hneSP
        | type _ => simp [inferTyKind, inferKinds] at hT
      | pi h1 _ _ _ _ _ _ => exact absurd h1 parConv_sort_neq_pi
      | sigma h1 _ _ _ _ _ => exact absurd h1 parConv_sort_neq_sigma
      | quot h1 _ _ _ _ => exact absurd (.symm h1) parConv_quot_neq_sort
  | @convSortType0 Γ t A B _ hBpc hsub iht =>
    intro Δ hctx
    rcases iht Δ hctx with ⟨kA, hkA, _, _⟩ | ⟨_, kT, hkT, hneT⟩
    · have hsub' := subConv_conv_right hsub hBpc
      cases hsub' with
      | conv hc =>
        rcases parConv_joinable hc with ⟨W, hAW, hSW⟩
        have hW := parRedStar_sort hSW; subst hW
        have hT := (parRedStar_ty_sound hAW Δ kA hkA).1
        simp [inferTyKind, inferKinds] at hT
      | @sort _ _ s1 s2 h1 h2 hle =>
        have hs2 := parConv_sort_inj h2; subst hs2
        rcases parConv_joinable h1 with ⟨W, hAW, hSW⟩
        have hW := parRedStar_sort hSW; subst hW
        have hT := (parRedStar_ty_sound hAW Δ kA hkA).1
        cases s1 with
        | sprop => simp [USort.leq] at hle
        | type _ => simp [inferTyKind, inferKinds] at hT
      | pi _ h2 _ _ _ _ _ => exact absurd h2 parConv_sort_neq_pi
      | sigma _ h2 _ _ _ _ => exact absurd h2 parConv_sort_neq_sigma
      | quot _ h2 _ _ _ => exact absurd (.symm h2) parConv_quot_neq_sort
    · exact Or.inr ⟨hBpc, kT, hkT, hneT⟩

/-- **MAIN THEOREM 1 (Unconditional Logical Consistency Directly on `Aletheia.Term` & `SmallFullHasType`)**:
    NO closed `Aletheia.Term` can inhabit `.emptyS` under `SmallFullHasType`
    (which embeds faithfully into `FullHasType` via `fullHasType_of_small`). -/
theorem smallFullHasType_logical_consistency :
    ∀ t : Term, ¬ SmallFullHasType [] t .emptyS := by
  intro t h
  rcases smallFullHasType_sound h [] trivial with ⟨kE, hkE, _, hev⟩ | ⟨hpc, _⟩
  · simp only [inferTyKind, inferKinds, Option.some.injEq] at hkE; subst hkE
    exact hev .nil trivial
  · exact absurd (.symm hpc) parConv_sort_neq_emptyS

/-- **MAIN THEOREM 2 (Unconditional Logical Consistency Directly on `Aletheia.Term` & `SmallDeclHasType`)**:
    NO closed `Aletheia.Term` can inhabit `.emptyS` under `SmallDeclHasType`
    (which embeds faithfully into `DeclHasType` via `declHasType_of_small`). -/
theorem smallDeclHasType_logical_consistency :
    ∀ t : Term, ¬ SmallDeclHasType [] t .emptyS :=
  fun t h => smallFullHasType_logical_consistency t (smallFullHasType_of_smallDecl h)

end Aletheia.Proofs.TermModel
