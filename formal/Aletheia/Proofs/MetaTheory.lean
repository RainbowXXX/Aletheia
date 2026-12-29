import Aletheia.Syntax
import Aletheia.Check
import Aletheia.Proofs.LevelSoundness
import Aletheia.Proofs.SyntaxSoundness
import Aletheia.Proofs.UniverseSubst
import Aletheia.Proofs.Confluence

namespace Aletheia.Proofs

open Aletheia

/-!
# Formal Metatheory of Aletheia's Core OTT Calculus:
# Weakening, Term Substitution, Inversion, Subject Reduction, and Canonical Non-Confusion

Directly over `Aletheia.Term`, `DeclSub`, `DeclHasType`, `SubConv`, and `FullHasType`
(extending `DeclHasType` with `Quot`, `QuotMk`, `QuotRec`, and confluent `SubConv`):
1. `parConv_ren`, `parConv_subTerm`, `parConv_subst_arg`, `subConv_ren`, `subConv_subTerm`, `subConv_subst`
2. `declSub_ren`, `declSub_subTerm`
3. **`declHasType_ren`**, **`declHasType_weaken`**, **`declHasType_subTerm`**, **`declHasType_subst`**
4. **`FullHasType`** (full core OTT typing with `Quot`/`QuotMk`/`QuotRec` and `SubConv`),
   embedding `fullHasType_of_declHasType`, plus `fullHasType_ren`, `fullHasType_weaken`,
   `fullHasType_subTerm`, `fullHasType_subst`
5. **Generation / Inversion Lemmas** (`lam`, `pair`, `quotMk`, `ttS`, `sort`)
6. **Subject Reduction** for:
   - `fullHasType_betaPi_sr` (`(λ x:A. t) a → t[a/0]`)
   - `fullHasType_betaFst_sr` (`fst (a, b) → a`)
   - `fullHasType_betaSnd_sr` (`snd (a, b) → b`)
   - `fullHasType_betaQuotRec_sr` (`quotRec ... (quotMk ... x) → onMk x`)
7. **Canonical-Form Non-Confusion**:
   - `fullHasType_ttS_not_emptyS`, `fullHasType_sort_not_emptyS`,
     `fullHasType_lam_not_emptyS`, `fullHasType_pair_not_emptyS`, `fullHasType_quotMk_not_emptyS`
-/

-- ==================== 1. Stability of `ParConv`, `SubConv`, and `DeclSub` under Renaming & Substitution ====================

theorem parConv_ren {t u : Term} (ρ : Nat → Nat) (h : ParConv t u) :
    ParConv (renTerm ρ t) (renTerm ρ u) := by
  induction h with
  | red hr => exact .red (parRed_ren hr ρ)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem parConv_subTerm {t u : Term} (σ : Nat → Term) (h : ParConv t u) :
    ParConv (subTerm σ t) (subTerm σ u) := by
  induction h with
  | red hr => exact .red (parRed_subTerm hr (fun i => parRed_refl (σ i)))
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem parConv_subst {t u : Term} (ix : Nat) (v : Term) (h : ParConv t u) :
    ParConv (t.subst ix v) (u.subst ix v) := by
  rw [subst_eq_subTerm, subst_eq_subTerm]
  exact parConv_subTerm (substSub ix v) h

/-- Congruence of `ParConv` in the substituted argument! -/
theorem parConv_subst_arg (t : Term) (ix : Nat) {v1 v2 : Term} (hv : ParConv v1 v2) :
    ParConv (t.subst ix v1) (t.subst ix v2) := by
  induction hv with
  | red hr => exact .red (parRed_subst ix (parRed_refl t) hr)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem subConv_ren {A B : Term} (ρ : Nat → Nat) (h : SubConv A B) :
    SubConv (renTerm ρ A) (renTerm ρ B) := by
  induction h generalizing ρ with
  | conv hc => exact .conv (parConv_ren ρ hc)
  | sort h1 h2 hle =>
    have h1' := parConv_ren ρ h1; rw [renTerm_sort] at h1'
    have h2' := parConv_ren ρ h2; rw [renTerm_sort] at h2'
    exact .sort h1' h2' hle
  | pi h1 h2 hds hcs _ _ _ ihd1 ihd2 ihc =>
    have h1' := parConv_ren ρ h1; rw [renTerm_pi] at h1'
    have h2' := parConv_ren ρ h2; rw [renTerm_pi] at h2'
    exact .pi h1' h2' hds hcs (ihd1 ρ) (ihd2 ρ) (ihc (upRen ρ))
  | sigma h1 h2 hfs hss _ _ iha ihb =>
    have h1' := parConv_ren ρ h1; rw [renTerm_sigma] at h1'
    have h2' := parConv_ren ρ h2; rw [renTerm_sigma] at h2'
    exact .sigma h1' h2' hfs hss (iha ρ) (ihb (upRen ρ))

theorem subConv_subTerm {A B : Term} (σ : Nat → Term) (h : SubConv A B) :
    SubConv (subTerm σ A) (subTerm σ B) := by
  induction h generalizing σ with
  | conv hc => exact .conv (parConv_subTerm σ hc)
  | sort h1 h2 hle =>
    have h1' := parConv_subTerm σ h1; rw [subTerm_sort] at h1'
    have h2' := parConv_subTerm σ h2; rw [subTerm_sort] at h2'
    exact .sort h1' h2' hle
  | pi h1 h2 hds hcs _ _ _ ihd1 ihd2 ihc =>
    have h1' := parConv_subTerm σ h1; rw [subTerm_pi] at h1'
    have h2' := parConv_subTerm σ h2; rw [subTerm_pi] at h2'
    exact .pi h1' h2' hds hcs (ihd1 σ) (ihd2 σ) (ihc (upSub σ))
  | sigma h1 h2 hfs hss _ _ iha ihb =>
    have h1' := parConv_subTerm σ h1; rw [subTerm_sigma] at h1'
    have h2' := parConv_subTerm σ h2; rw [subTerm_sigma] at h2'
    exact .sigma h1' h2' hfs hss (iha σ) (ihb (upSub σ))

theorem subConv_subst {A B : Term} (ix : Nat) (v : Term) (h : SubConv A B) :
    SubConv (A.subst ix v) (B.subst ix v) := by
  rw [subst_eq_subTerm, subst_eq_subTerm]
  exact subConv_subTerm (substSub ix v) h

private theorem renTerm_shift1_m (ρ : Nat → Nat) (t : Term) :
    renTerm (upRen ρ) (t.shift 1 0) = (renTerm ρ t).shift 1 0 := by
  have h1 : (1 : Int) = Int.ofNat 1 := rfl
  rw [h1, shift_eq_renTerm, shift_eq_renTerm, renTerm_comp, renTerm_comp]
  exact renTerm_ext (fun i => by simp [upRen, shiftRen]) t

private theorem subTerm_shift1_m (σ : Nat → Term) (t : Term) :
    subTerm (upSub σ) (t.shift 1 0) = (subTerm σ t).shift 1 0 := by
  have h1 : (1 : Int) = Int.ofNat 1 := rfl
  rw [h1, shift_eq_renTerm, shift_eq_renTerm, subTerm_renTerm, renTerm_subTerm]
  apply subTerm_ext; intro i
  simp only [shiftRen, Nat.zero_le, ↓reduceIte, upSub]
  exact renTerm_ext (fun j => by simp [shiftRen]) _

private theorem renTerm_andS_m (ρ : Nat → Nat) (a b : Term) :
    renTerm ρ (Term.andS a b) = Term.andS (renTerm ρ a) (renTerm ρ b) := by
  unfold Term.andS; rw [renTerm_sigma, renTerm_shift1_m]

private theorem subTerm_andS_m (σ : Nat → Term) (a b : Term) :
    subTerm σ (Term.andS a b) = Term.andS (subTerm σ a) (subTerm σ b) := by
  unfold Term.andS; rw [subTerm_sigma, subTerm_shift1_m]

theorem declSub_ren {A B : Term} (ρ : Nat → Nat) (h : DeclSub A B) :
    DeclSub (renTerm ρ A) (renTerm ρ B) := by
  induction h generalizing ρ with
  | refl _ => exact .refl _
  | trans _ _ ih1 ih2 => exact .trans (ih1 ρ) (ih2 ρ)
  | sortCumul hle => rw [renTerm_sort, renTerm_sort]; exact .sortCumul hle
  | piCong hds hcs _ _ _ ih1 ih2 ih3 =>
    rw [renTerm_pi, renTerm_pi]; exact .piCong hds hcs (ih1 ρ) (ih2 ρ) (ih3 (upRen ρ))
  | sigmaCong hfs hss _ _ ih1 ih2 =>
    rw [renTerm_sigma, renTerm_sigma]; exact .sigmaCong hfs hss (ih1 ρ) (ih2 (upRen ρ))
  | betaPi n dom body arg =>
    rw [renTerm_app, renTerm_lam, renTerm_subst0]; exact .betaPi n _ _ _
  | betaPiSym n dom body arg =>
    rw [renTerm_app, renTerm_lam, renTerm_subst0]; exact .betaPiSym n _ _ _
  | betaFst _ _ _ => rw [renTerm_fst, renTerm_pair]; exact .betaFst _ _ _
  | betaSnd _ _ _ => rw [renTerm_snd, renTerm_pair]; exact .betaSnd _ _ _
  | eqSPropElem _ _ _ => rw [renTerm_obsEq, renTerm_unitS]; exact .eqSPropElem _ _ _
  | eqPropExt u P Q =>
    rw [renTerm_obsEq, renTerm_sort, renTerm_andS_m, renTerm_pi, renTerm_pi, renTerm_shift1_m, renTerm_shift1_m]
    exact .eqPropExt u _ _
  | eqSortEqual hd =>
    rw [renTerm_obsEq, renTerm_sort, renTerm_sort, renTerm_sort, renTerm_unitS]; exact .eqSortEqual hd
  | eqSortDisjoint hd =>
    rw [renTerm_obsEq, renTerm_sort, renTerm_sort, renTerm_sort, renTerm_emptyS]; exact .eqSortDisjoint hd
  | eqQuotMk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    rw [renTerm_obsEq, renTerm_quot, renTerm_quotMk, renTerm_quotMk, renTerm_app, renTerm_app]
    exact .eqQuotMk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | castSortEq _ _ heqv => rw [renTerm_cast, renTerm_sort, renTerm_sort]; exact .castSortEq _ _ heqv
  | betaQuotRec _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    rw [renTerm_quotRec, renTerm_quotMk, renTerm_app]; exact .betaQuotRec _ _ _ _ _ _ _ _ _ _ _ _ _

theorem declSub_subTerm {A B : Term} (σ : Nat → Term) (h : DeclSub A B) :
    DeclSub (subTerm σ A) (subTerm σ B) := by
  induction h generalizing σ with
  | refl _ => exact .refl _
  | trans _ _ ih1 ih2 => exact .trans (ih1 σ) (ih2 σ)
  | sortCumul hle => rw [subTerm_sort, subTerm_sort]; exact .sortCumul hle
  | piCong hds hcs _ _ _ ih1 ih2 ih3 =>
    rw [subTerm_pi, subTerm_pi]; exact .piCong hds hcs (ih1 σ) (ih2 σ) (ih3 (upSub σ))
  | sigmaCong hfs hss _ _ ih1 ih2 =>
    rw [subTerm_sigma, subTerm_sigma]; exact .sigmaCong hfs hss (ih1 σ) (ih2 (upSub σ))
  | betaPi n dom body arg =>
    rw [subTerm_app, subTerm_lam, subTerm_subst0]; exact .betaPi n _ _ _
  | betaPiSym n dom body arg =>
    rw [subTerm_app, subTerm_lam, subTerm_subst0]; exact .betaPiSym n _ _ _
  | betaFst _ _ _ => rw [subTerm_fst, subTerm_pair]; exact .betaFst _ _ _
  | betaSnd _ _ _ => rw [subTerm_snd, subTerm_pair]; exact .betaSnd _ _ _
  | eqSPropElem _ _ _ => rw [subTerm_obsEq, subTerm_unitS]; exact .eqSPropElem _ _ _
  | eqPropExt u P Q =>
    rw [subTerm_obsEq, subTerm_sort, subTerm_andS_m, subTerm_pi, subTerm_pi, subTerm_shift1_m, subTerm_shift1_m]
    exact .eqPropExt u _ _
  | eqSortEqual hd =>
    rw [subTerm_obsEq, subTerm_sort, subTerm_sort, subTerm_sort, subTerm_unitS]; exact .eqSortEqual hd
  | eqSortDisjoint hd =>
    rw [subTerm_obsEq, subTerm_sort, subTerm_sort, subTerm_sort, subTerm_emptyS]; exact .eqSortDisjoint hd
  | eqQuotMk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    rw [subTerm_obsEq, subTerm_quot, subTerm_quotMk, subTerm_quotMk, subTerm_app, subTerm_app]
    exact .eqQuotMk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | castSortEq _ _ heqv => rw [subTerm_cast, subTerm_sort, subTerm_sort]; exact .castSortEq _ _ heqv
  | betaQuotRec _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    rw [subTerm_quotRec, subTerm_quotMk, subTerm_app]; exact .betaQuotRec _ _ _ _ _ _ _ _ _ _ _ _ _

-- ==================== 2. Weakening & Term Substitution for `DeclHasType` ====================

/-- Context-renaming invariant: `ρ` maps every variable in `Γ` to a variable in `Δ` of matching shifted type. -/
def RenCtx (ρ : Nat → Nat) (Γ Δ : List Term) : Prop :=
  ∀ ix A, Γ[ix]? = some A →
    ∃ B, Δ[ρ ix]? = some B ∧
      B.shift (Int.ofNat (ρ ix + 1)) 0 = renTerm ρ (A.shift (Int.ofNat (ix + 1)) 0)

theorem renCtx_lift {ρ : Nat → Nat} {Γ Δ : List Term} (hρ : RenCtx ρ Γ Δ) (A : Term) :
    RenCtx (upRen ρ) (A :: Γ) (renTerm ρ A :: Δ) := by
  intro ix T hget
  cases ix with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    cases hget
    refine ⟨renTerm ρ A, rfl, ?_⟩
    simp only [upRen, shift_eq_renTerm, renTerm_comp]
    exact renTerm_ext (fun j => by simp [shiftRen, upRen]) A
  | succ ix =>
    simp only [List.getElem?_cons_succ] at hget
    rcases hρ ix T hget with ⟨B, hB, hEq⟩
    refine ⟨B, by simpa [upRen] using hB, ?_⟩
    simp only [upRen]
    have hshift : ∀ (k : Nat) (X : Term),
        X.shift (Int.ofNat (k + 1)) 0 = (X.shift (Int.ofNat k) 0).shift 1 0 := by
      intro k X
      have h1 : (1 : Int) = Int.ofNat 1 := rfl
      rw [h1, shift_add]
    rw [hshift (ρ ix + 1) B, hEq, hshift (ix + 1) T, renTerm_shift1_m]

/-- **THEOREM (Context Renaming for `DeclHasType`)**. -/
theorem declHasType_ren {ρ : Nat → Nat} {Γ Δ : List Term} {t A : Term}
    (hρ : RenCtx ρ Γ Δ) (h : DeclHasType Γ t A) :
    DeclHasType Δ (renTerm ρ t) (renTerm ρ A) := by
  induction h generalizing ρ Δ with
  | var hget =>
    rcases hρ _ _ hget with ⟨B, hB, hEq⟩
    rw [renTerm_var, ← hEq]
    exact .var hB
  | sort _ s => rw [renTerm_sort, renTerm_sort]; exact .sort Δ s
  | pi _ hds _ hcs ihA ihB =>
    rw [renTerm_pi, renTerm_sort]
    have ihA' := ihA hρ; rw [renTerm_sort] at ihA'
    have ihB' := ihB (renCtx_lift hρ _); rw [renTerm_sort] at ihB'
    exact .pi ihA' hds ihB' hcs
  | lam _ _ _ ihA ihB iht =>
    rw [renTerm_lam, renTerm_pi]
    have ihA' := ihA hρ; rw [renTerm_sort] at ihA'
    have ihB' := ihB (renCtx_lift hρ _); rw [renTerm_sort] at ihB'
    exact .lam ihA' ihB' (iht (renCtx_lift hρ _))
  | app _ _ ihf iha =>
    rw [renTerm_app, renTerm_subst0]
    have ihf' := ihf hρ; rw [renTerm_pi] at ihf'
    exact .app ihf' (iha hρ)
  | sigma _ hfs _ hss ihA ihB =>
    rw [renTerm_sigma, renTerm_sort]
    have ihA' := ihA hρ; rw [renTerm_sort] at ihA'
    have ihB' := ihB (renCtx_lift hρ _); rw [renTerm_sort] at ihB'
    exact .sigma ihA' hfs ihB' hss
  | pair _ _ _ ihS iha ihb =>
    rw [renTerm_pair, renTerm_sigma]
    have ihS' := ihS hρ; rw [renTerm_sigma, renTerm_sort] at ihS'
    have ihb' := ihb hρ; rw [renTerm_subst0] at ihb'
    exact .pair ihS' (iha hρ) ihb'
  | fst _ ihp =>
    rw [renTerm_fst]
    have ihp' := ihp hρ; rw [renTerm_sigma] at ihp'
    exact .fst ihp'
  | snd _ ihp =>
    rw [renTerm_snd, renTerm_subst0, renTerm_fst]
    have ihp' := ihp hρ; rw [renTerm_sigma] at ihp'
    exact .snd ihp'
  | unitS _ => rw [renTerm_unitS, renTerm_sort]; exact .unitS Δ
  | ttS _ => rw [renTerm_ttS, renTerm_unitS]; exact .ttS Δ
  | emptyS _ => rw [renTerm_emptyS, renTerm_sort]; exact .emptyS Δ
  | exfalso _ _ ihA ihp =>
    rw [renTerm_exfalso]
    have ihA' := ihA hρ; rw [renTerm_sort] at ihA'
    have ihp' := ihp hρ; rw [renTerm_emptyS] at ihp'
    exact .exfalso ihA' ihp'
  | obsEq _ hs _ _ ihA iha ihb =>
    rw [renTerm_obsEq, renTerm_sort]
    have ihA' := ihA hρ; rw [renTerm_sort] at ihA'
    exact .obsEq ihA' hs (iha hρ) (ihb hρ)
  | refl _ hs _ ihA iha =>
    rw [renTerm_refl, renTerm_obsEq]
    have ihA' := ihA hρ; rw [renTerm_sort] at ihA'
    exact .refl ihA' hs (iha hρ)
  | substS _ hs _ _ _ _ _ ihA ihP iha ihb ihe ihp =>
    rw [renTerm_substS, renTerm_app]
    have ihA' := ihA hρ; rw [renTerm_sort] at ihA'
    have ihP' := ihP hρ; rw [renTerm_pi, renTerm_sort] at ihP'
    have ihe' := ihe hρ; rw [renTerm_obsEq] at ihe'
    have ihp' := ihp hρ; rw [renTerm_app] at ihp'
    exact .substS ihA' hs ihP' (iha hρ) (ihb hρ) ihe' ihp'
  | cast _ hsA _ hsB _ _ ihA ihB ihe iha =>
    rw [renTerm_cast]
    have ihA' := ihA hρ; rw [renTerm_sort] at ihA'
    have ihB' := ihB hρ; rw [renTerm_sort] at ihB'
    have ihe' := ihe hρ; rw [renTerm_obsEq, renTerm_sort] at ihe'
    exact .cast ihA' hsA ihB' hsB ihe' (iha hρ)
  | castRefl _ hsA _ _ ihA ihe iha =>
    rw [renTerm_castRefl, renTerm_obsEq, renTerm_cast]
    have ihA' := ihA hρ; rw [renTerm_sort] at ihA'
    have ihe' := ihe hρ; rw [renTerm_obsEq, renTerm_sort] at ihe'
    exact .castRefl ihA' hsA ihe' (iha hρ)
  | conv _ hsub iht =>
    exact .conv (iht hρ) (declSub_ren ρ hsub)

/-- **THEOREM (Weakening for `DeclHasType`)**:
    Prepending an unused binder `B` to `Γ` preserves typing under `shift 1 0`. -/
theorem declHasType_weaken {Γ : List Term} {t A : Term} (B : Term)
    (h : DeclHasType Γ t A) :
    DeclHasType (B :: Γ) (t.shift 1 0) (A.shift 1 0) := by
  have h1 : (1 : Int) = Int.ofNat 1 := rfl
  rw [h1, shift_eq_renTerm, shift_eq_renTerm]
  apply declHasType_ren _ h
  intro ix T hget
  have hren : shiftRen 1 0 ix = ix + 1 := by simp [shiftRen]
  refine ⟨T, by simpa [hren] using hget, ?_⟩
  rw [hren, shift_eq_renTerm, shift_eq_renTerm, renTerm_comp]
  exact renTerm_ext (fun j => by simp [shiftRen]; omega) T

/-- Well-typed parallel substitution `Γ ⊢ σ : Δ` for `DeclHasType`. -/
def SubCtxDecl (σ : Nat → Term) (Γ Δ : List Term) : Prop :=
  ∀ ix A, Γ[ix]? = some A →
    DeclHasType Δ (σ ix) (subTerm σ (A.shift (Int.ofNat (ix + 1)) 0))

theorem subCtxDecl_lift {σ : Nat → Term} {Γ Δ : List Term}
    (hσ : SubCtxDecl σ Γ Δ) (A : Term) :
    SubCtxDecl (upSub σ) (A :: Γ) (subTerm σ A :: Δ) := by
  intro ix T hget
  cases ix with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    cases hget
    change DeclHasType (subTerm σ A :: Δ) (.var 0) (subTerm (upSub σ) (A.shift 1 0))
    rw [subTerm_shift1_m]
    exact .var rfl
  | succ ix =>
    simp only [List.getElem?_cons_succ] at hget
    have hprev := hσ ix T hget
    have hw := declHasType_weaken (subTerm σ A) hprev
    have h1 : (1 : Int) = Int.ofNat 1 := rfl
    have hshift : T.shift (Int.ofNat (ix + 2)) 0 = (T.shift (Int.ofNat (ix + 1)) 0).shift 1 0 := by
      rw [h1, shift_add]
    rw [hshift, subTerm_shift1_m]
    have hup : upSub σ (ix + 1) = (σ ix).shift 1 0 := by
      simp only [upSub, h1, shift_eq_renTerm]
      exact renTerm_ext (fun j => by simp [shiftRen]) _
    rw [hup]
    exact hw

/-- **THEOREM (Parallel Substitution for `DeclHasType`)**. -/
theorem declHasType_subTerm {σ : Nat → Term} {Γ Δ : List Term} {t A : Term}
    (hσ : SubCtxDecl σ Γ Δ) (h : DeclHasType Γ t A) :
    DeclHasType Δ (subTerm σ t) (subTerm σ A) := by
  induction h generalizing σ Δ with
  | var hget => exact hσ _ _ hget
  | sort _ s => rw [subTerm_sort, subTerm_sort]; exact .sort Δ s
  | pi _ hds _ hcs ihA ihB =>
    rw [subTerm_pi, subTerm_sort]
    have ihA' := ihA hσ; rw [subTerm_sort] at ihA'
    have ihB' := ihB (subCtxDecl_lift hσ _); rw [subTerm_sort] at ihB'
    exact .pi ihA' hds ihB' hcs
  | lam _ _ _ ihA ihB iht =>
    rw [subTerm_lam, subTerm_pi]
    have ihA' := ihA hσ; rw [subTerm_sort] at ihA'
    have ihB' := ihB (subCtxDecl_lift hσ _); rw [subTerm_sort] at ihB'
    exact .lam ihA' ihB' (iht (subCtxDecl_lift hσ _))
  | app _ _ ihf iha =>
    rw [subTerm_app, subTerm_subst0]
    have ihf' := ihf hσ; rw [subTerm_pi] at ihf'
    exact .app ihf' (iha hσ)
  | sigma _ hfs _ hss ihA ihB =>
    rw [subTerm_sigma, subTerm_sort]
    have ihA' := ihA hσ; rw [subTerm_sort] at ihA'
    have ihB' := ihB (subCtxDecl_lift hσ _); rw [subTerm_sort] at ihB'
    exact .sigma ihA' hfs ihB' hss
  | pair _ _ _ ihS iha ihb =>
    rw [subTerm_pair, subTerm_sigma]
    have ihS' := ihS hσ; rw [subTerm_sigma, subTerm_sort] at ihS'
    have ihb' := ihb hσ; rw [subTerm_subst0] at ihb'
    exact .pair ihS' (iha hσ) ihb'
  | fst _ ihp =>
    rw [subTerm_fst]
    have ihp' := ihp hσ; rw [subTerm_sigma] at ihp'
    exact .fst ihp'
  | snd _ ihp =>
    rw [subTerm_snd, subTerm_subst0, subTerm_fst]
    have ihp' := ihp hσ; rw [subTerm_sigma] at ihp'
    exact .snd ihp'
  | unitS _ => rw [subTerm_unitS, subTerm_sort]; exact .unitS Δ
  | ttS _ => rw [subTerm_ttS, subTerm_unitS]; exact .ttS Δ
  | emptyS _ => rw [subTerm_emptyS, subTerm_sort]; exact .emptyS Δ
  | exfalso _ _ ihA ihp =>
    rw [subTerm_exfalso]
    have ihA' := ihA hσ; rw [subTerm_sort] at ihA'
    have ihp' := ihp hσ; rw [subTerm_emptyS] at ihp'
    exact .exfalso ihA' ihp'
  | obsEq _ hs _ _ ihA iha ihb =>
    rw [subTerm_obsEq, subTerm_sort]
    have ihA' := ihA hσ; rw [subTerm_sort] at ihA'
    exact .obsEq ihA' hs (iha hσ) (ihb hσ)
  | refl _ hs _ ihA iha =>
    rw [subTerm_refl, subTerm_obsEq]
    have ihA' := ihA hσ; rw [subTerm_sort] at ihA'
    exact .refl ihA' hs (iha hσ)
  | substS _ hs _ _ _ _ _ ihA ihP iha ihb ihe ihp =>
    rw [subTerm_substS, subTerm_app]
    have ihA' := ihA hσ; rw [subTerm_sort] at ihA'
    have ihP' := ihP hσ; rw [subTerm_pi, subTerm_sort] at ihP'
    have ihe' := ihe hσ; rw [subTerm_obsEq] at ihe'
    have ihp' := ihp hσ; rw [subTerm_app] at ihp'
    exact .substS ihA' hs ihP' (iha hσ) (ihb hσ) ihe' ihp'
  | cast _ hsA _ hsB _ _ ihA ihB ihe iha =>
    rw [subTerm_cast]
    have ihA' := ihA hσ; rw [subTerm_sort] at ihA'
    have ihB' := ihB hσ; rw [subTerm_sort] at ihB'
    have ihe' := ihe hσ; rw [subTerm_obsEq, subTerm_sort] at ihe'
    exact .cast ihA' hsA ihB' hsB ihe' (iha hσ)
  | castRefl _ hsA _ _ ihA ihe iha =>
    rw [subTerm_castRefl, subTerm_obsEq, subTerm_cast]
    have ihA' := ihA hσ; rw [subTerm_sort] at ihA'
    have ihe' := ihe hσ; rw [subTerm_obsEq, subTerm_sort] at ihe'
    exact .castRefl ihA' hsA ihe' (iha hσ)
  | conv _ hsub iht =>
    exact .conv (iht hσ) (declSub_subTerm σ hsub)

/-- **THEOREM (Single Term Substitution for `DeclHasType`)**:
    If `B :: Γ ⊢ t : A` and `Γ ⊢ v : B`, then `Γ ⊢ t[v/0] : A[v/0]`! -/
theorem declHasType_subst {Γ : List Term} {B t A v : Term}
    (ht : DeclHasType (B :: Γ) t A) (hv : DeclHasType Γ v B) :
    DeclHasType Γ (t.subst 0 v) (A.subst 0 v) := by
  rw [subst_eq_subTerm, subst_eq_subTerm]
  apply declHasType_subTerm _ ht
  intro ix T hget
  cases ix with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    cases hget
    have hcancel : subTerm (substSub 0 v) (B.shift (Int.ofNat 1) 0) = B := by
      rw [← subst_eq_subTerm]; exact subst_shift_cancel B v 0
    rw [hcancel]
    exact hv
  | succ ix =>
    simp only [List.getElem?_cons_succ] at hget
    have hsub : substSub 0 v (ix + 1) = .var ix := by simp [substSub]
    have hsh : subTerm (substSub 0 v) (T.shift (Int.ofNat (ix + 2)) 0) = T.shift (Int.ofNat (ix + 1)) 0 := by
      have h1 : (1 : Int) = Int.ofNat 1 := rfl
      have hadd : T.shift (Int.ofNat (ix + 2)) 0 = (T.shift (Int.ofNat (ix + 1)) 0).shift 1 0 := by
        rw [h1, shift_add]
      rw [hadd, ← subst_eq_subTerm, subst_shift_cancel]
    rw [hsub, hsh]
    exact .var hget

-- ==================== 3. Extended Core OTT Typing `FullHasType` (with `Quot`, `QuotMk`, `QuotRec`, `SubConv`) ====================

/-- Canonical dependent quotient respect obligation (uses `Check.buildDepQuotRespBody`). -/
def quotDepRespProp (u : Level) (A R E : Term) (ms : USort) (m onMk : Term) : Term :=
  let su := USort.type u
  let mkA := Term.quotMk u (A.shift 3 0) (R.shift 3 0) (E.shift 3 0) (.var 2)
  let mkB := Term.quotMk u (A.shift 3 0) (R.shift 3 0) (E.shift 3 0) (.var 1)
  let pA := Term.app (m.shift 3 0) mkA
  let pB := Term.app (m.shift 3 0) mkB
  let fa := Term.app (onMk.shift 3 0) (.var 2)
  let fb := Term.app (onMk.shift 3 0) (.var 1)
  let body := match ms with
    | .sprop => .unitS
    | .type mvLvl => Check.buildDepQuotRespBody u A R E mvLvl ms m mkA mkB pA pB fa fb
  Term.pi "a" su .sprop A
    (Term.pi "b" su .sprop (A.shift 1 0)
      (Term.pi "r" .sprop .sprop (Term.apps (R.shift 2 0) [.var 1, .var 0]) body))

/-- Full core OTT declarative typing judgment `Γ ⊢ t : A` directly on `Aletheia.Term`,
    extending `DeclHasType` with `Quot`, `QuotMk`, `QuotRec` and confluent `SubConv`. -/
inductive FullHasType : List Term → Term → Term → Prop where
  | var {Γ : List Term} {ix : Nat} {A : Term} :
      Γ[ix]? = some A →
      FullHasType Γ (.var ix) (A.shift (Int.ofNat (ix + 1)) 0)
  | sort (Γ : List Term) (s : USort) :
      FullHasType Γ (.sort s) (.sort s.sortOf)
  | pi {Γ : List Term} {n : String} {ds ds' cs cs' : USort} {A B : Term} :
      FullHasType Γ A (.sort ds') → ds'.leq ds = true →
      FullHasType (A :: Γ) B (.sort cs') → cs'.leq cs = true →
      FullHasType Γ (.pi n ds cs A B) (.sort (USort.piSort ds cs))
  | lam {Γ : List Term} {n : String} {ds cs : USort} {A B t : Term} :
      FullHasType Γ A (.sort ds) →
      FullHasType (A :: Γ) B (.sort cs) →
      FullHasType (A :: Γ) t B →
      FullHasType Γ (.lam n A t) (.pi n ds cs A B)
  | app {Γ : List Term} {n : String} {ds cs : USort} {A B f a : Term} :
      FullHasType Γ f (.pi n ds cs A B) →
      FullHasType Γ a A →
      FullHasType Γ (.app f a) (B.subst 0 a)
  | sigma {Γ : List Term} {n : String} {fs fs' ss ss' : USort} {A B : Term} :
      FullHasType Γ A (.sort fs') → fs'.leq fs = true →
      FullHasType (A :: Γ) B (.sort ss') → ss'.leq ss = true →
      FullHasType Γ (.sigma n fs ss A B) (.sort (USort.sigmaSort fs ss))
  | pair {Γ : List Term} {n : String} {fs ss : USort} {A B a b : Term} :
      FullHasType Γ (.sigma n fs ss A B) (.sort (USort.sigmaSort fs ss)) →
      FullHasType Γ a A →
      FullHasType Γ b (B.subst 0 a) →
      FullHasType Γ (.pair a b (.sigma n fs ss A B)) (.sigma n fs ss A B)
  | fst {Γ : List Term} {n : String} {fs ss : USort} {A B p : Term} :
      FullHasType Γ p (.sigma n fs ss A B) →
      FullHasType Γ (.fst p) A
  | snd {Γ : List Term} {n : String} {fs ss : USort} {A B p : Term} :
      FullHasType Γ p (.sigma n fs ss A B) →
      FullHasType Γ (.snd p) (B.subst 0 (.fst p))
  | unitS (Γ : List Term) : FullHasType Γ .unitS (.sort .sprop)
  | ttS (Γ : List Term) : FullHasType Γ .ttS .unitS
  | emptyS (Γ : List Term) : FullHasType Γ .emptyS (.sort .sprop)
  | exfalso {Γ : List Term} {s : USort} {A p : Term} :
      FullHasType Γ A (.sort s) →
      FullHasType Γ p .emptyS →
      FullHasType Γ (.exfalso A p) A
  | obsEq {Γ : List Term} {s s' : USort} {A a b : Term} :
      FullHasType Γ A (.sort s') → s'.leq s = true →
      FullHasType Γ a A → FullHasType Γ b A →
      FullHasType Γ (.obsEq s A a b) (.sort .sprop)
  | refl {Γ : List Term} {s s' : USort} {A a : Term} :
      FullHasType Γ A (.sort s') → s'.leq s = true →
      FullHasType Γ a A →
      FullHasType Γ (.refl s A a) (.obsEq s A a a)
  | substS {Γ : List Term} {s s' : USort} {A P a b e prf : Term} :
      FullHasType Γ A (.sort s') → s'.leq s = true →
      FullHasType Γ P (.pi "_" s USort.type0 A (.sort .sprop)) →
      FullHasType Γ a A → FullHasType Γ b A →
      FullHasType Γ e (.obsEq s A a b) →
      FullHasType Γ prf (.app P a) →
      FullHasType Γ (.substS s A P a b e prf) (.app P b)
  | cast {Γ : List Term} {u : Level} {sA sB : USort} {A B e a : Term} :
      FullHasType Γ A (.sort sA) → sA.leq (.type u) = true →
      FullHasType Γ B (.sort sB) → sB.leq (.type u) = true →
      FullHasType Γ e (.obsEq (.type (.succ u)) (.sort (.type u)) A B) →
      FullHasType Γ a A →
      FullHasType Γ (.cast u A B e a) B
  | castRefl {Γ : List Term} {u : Level} {sA : USort} {A e a : Term} :
      FullHasType Γ A (.sort sA) → sA.leq (.type u) = true →
      FullHasType Γ e (.obsEq (.type (.succ u)) (.sort (.type u)) A A) →
      FullHasType Γ a A →
      FullHasType Γ (.castRefl u A e a) (.obsEq (.type u) A (.cast u A A e a) a)
  -- Quotient formation, introduction, and elimination (matching `KERNEL_SPEC.md` §4.5!)
  | quot {Γ : List Term} {u : Level} {sA : USort} {A R E : Term} :
      FullHasType Γ A (.sort sA) → sA.leq (.type u) = true →
      FullHasType Γ R (.pi "_" (.type u) (.type .zero) A (.pi "_" (.type u) (.type .zero) (A.shift 1 0) (.sort .sprop))) →
      FullHasType Γ E (Check.buildIsEquivRelType u A R) →
      FullHasType Γ (.quot u A R E) (.sort (.type u))
  | quotMk {Γ : List Term} {u : Level} {A R E a : Term} :
      FullHasType Γ (.quot u A R E) (.sort (.type u)) →
      FullHasType Γ a A →
      FullHasType Γ (.quotMk u A R E a) (.quot u A R E)
  | quotRec {Γ : List Term} {u : Level} {A R E : Term} {ms : USort} {m onMk resp sc : Term} :
      FullHasType Γ (.quot u A R E) (.sort (.type u)) →
      FullHasType Γ m (.pi "_" (.type u) ms.sortOf (.quot u A R E) (.sort ms)) →
      FullHasType Γ onMk (.pi "x" (.type u) ms A (.app (m.shift 1 0) (.quotMk u (A.shift 1 0) (R.shift 1 0) (E.shift 1 0) (.var 0)))) →
      FullHasType Γ resp (quotDepRespProp u A R E ms m onMk) →
      FullHasType Γ sc (.quot u A R E) →
      FullHasType Γ (.quotRec u A R E ms m onMk resp sc) (.app m sc)
  | conv {Γ : List Term} {t A B : Term} :
      FullHasType Γ t A → SubConv A B → FullHasType Γ t B

/-- Exact embedding of `DeclHasType` into `FullHasType` via `declSub_sound_subConv`. -/
theorem fullHasType_of_declHasType {Γ : List Term} {t A : Term} (h : DeclHasType Γ t A) :
    FullHasType Γ t A := by
  induction h with
  | var hget => exact .var hget
  | sort Γ s => exact .sort Γ s
  | pi _ hds _ hcs ihA ihB => exact .pi ihA hds ihB hcs
  | lam _ _ _ ihA ihB iht => exact .lam ihA ihB iht
  | app _ _ ihf iha => exact .app ihf iha
  | sigma _ hfs _ hss ihA ihB => exact .sigma ihA hfs ihB hss
  | pair _ _ _ ihS iha ihb => exact .pair ihS iha ihb
  | fst _ ihp => exact .fst ihp
  | snd _ ihp => exact .snd ihp
  | unitS Γ => exact .unitS Γ
  | ttS Γ => exact .ttS Γ
  | emptyS Γ => exact .emptyS Γ
  | exfalso _ _ ihA ihp => exact .exfalso ihA ihp
  | obsEq _ hs _ _ ihA iha ihb => exact .obsEq ihA hs iha ihb
  | refl _ hs _ ihA iha => exact .refl ihA hs iha
  | substS _ hs _ _ _ _ _ ihA ihP iha ihb ihe ihp => exact .substS ihA hs ihP iha ihb ihe ihp
  | cast _ hsA _ hsB _ _ ihA ihB ihe iha => exact .cast ihA hsA ihB hsB ihe iha
  | castRefl _ hsA _ _ ihA ihe iha => exact .castRefl ihA hsA ihe iha
  | conv _ hsub iht => exact .conv iht (declSub_sound_subConv hsub)

-- Helper lemmas: `renTerm` and `subTerm` commute with `Check.quotEquivProp` and `Check.quotRespProp`
private theorem renTerm_shiftK (k : Nat) (ρ : Nat → Nat) (t : Term) :
    renTerm (upRenN k ρ) (t.shift (Int.ofNat k) 0) = (renTerm ρ t).shift (Int.ofNat k) 0 := by
  rw [shift_eq_renTerm, shift_eq_renTerm, renTerm_comp, renTerm_comp]
  apply renTerm_ext; intro i
  simp only [Function.comp_apply, shiftRen, Nat.zero_le, ↓reduceIte, upRenN_spec]
  have hnot : ¬ (i + k < k) := by omega
  simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]

private theorem subTerm_shiftK (k : Nat) (σ : Nat → Term) (t : Term) :
    subTerm (upSubN k σ) (t.shift (Int.ofNat k) 0) = (subTerm σ t).shift (Int.ofNat k) 0 := by
  rw [shift_eq_renTerm, shift_eq_renTerm, subTerm_renTerm, renTerm_subTerm]
  apply subTerm_ext; intro i
  simp only [shiftRen, Nat.zero_le, ↓reduceIte, upSubN_spec]
  have hnot : ¬ (i + k < k) := by omega
  simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
  exact renTerm_ext (fun j => by simp [shiftRen]) _

private theorem renTerm_shift2_m (ρ : Nat → Nat) (t : Term) :
    renTerm (upRen (upRen ρ)) (t.shift 2 0) = (renTerm ρ t).shift 2 0 := renTerm_shiftK 2 ρ t
private theorem renTerm_shift3_m (ρ : Nat → Nat) (t : Term) :
    renTerm (upRen (upRen (upRen ρ))) (t.shift 3 0) = (renTerm ρ t).shift 3 0 := renTerm_shiftK 3 ρ t
private theorem renTerm_shift4_m (ρ : Nat → Nat) (t : Term) :
    renTerm (upRen (upRen (upRen (upRen ρ)))) (t.shift 4 0) = (renTerm ρ t).shift 4 0 := renTerm_shiftK 4 ρ t
private theorem renTerm_shift5_m (ρ : Nat → Nat) (t : Term) :
    renTerm (upRen (upRen (upRen (upRen (upRen ρ))))) (t.shift 5 0) = (renTerm ρ t).shift 5 0 := renTerm_shiftK 5 ρ t

private theorem subTerm_shift2_m (σ : Nat → Term) (t : Term) :
    subTerm (upSub (upSub σ)) (t.shift 2 0) = (subTerm σ t).shift 2 0 := subTerm_shiftK 2 σ t
private theorem subTerm_shift3_m (σ : Nat → Term) (t : Term) :
    subTerm (upSub (upSub (upSub σ))) (t.shift 3 0) = (subTerm σ t).shift 3 0 := subTerm_shiftK 3 σ t
private theorem subTerm_shift4_m (σ : Nat → Term) (t : Term) :
    subTerm (upSub (upSub (upSub (upSub σ)))) (t.shift 4 0) = (subTerm σ t).shift 4 0 := subTerm_shiftK 4 σ t
private theorem subTerm_shift5_m (σ : Nat → Term) (t : Term) :
    subTerm (upSub (upSub (upSub (upSub (upSub σ))))) (t.shift 5 0) = (subTerm σ t).shift 5 0 := subTerm_shiftK 5 σ t

private theorem renTerm_quotEquivProp (ρ : Nat → Nat) (u : Level) (A R : Term) :
    renTerm ρ (Check.buildIsEquivRelType u A R) = Check.buildIsEquivRelType u (renTerm ρ A) (renTerm ρ R) := by
  unfold Check.buildIsEquivRelType Term.apps
  simp only [List.foldl, renTerm_andS_m, renTerm_pi, renTerm_app, renTerm_var,
    renTerm_shift1_m, renTerm_shift2_m, renTerm_shift3_m, renTerm_shift4_m, renTerm_shift5_m, upRen]

private theorem subTerm_quotEquivProp (σ : Nat → Term) (u : Level) (A R : Term) :
    subTerm σ (Check.buildIsEquivRelType u A R) = Check.buildIsEquivRelType u (subTerm σ A) (subTerm σ R) := by
  unfold Check.buildIsEquivRelType Term.apps
  simp only [List.foldl, subTerm_andS_m, subTerm_pi, subTerm_app, subTerm_var,
    subTerm_shift1_m, subTerm_shift2_m, subTerm_shift3_m, subTerm_shift4_m, subTerm_shift5_m, upSub, renTerm_var]

private theorem renTerm_quotRespProp (ρ : Nat → Nat) (u : Level) (A R E : Term) (ms : USort) (m onMk : Term) :
    renTerm ρ (quotDepRespProp u A R E ms m onMk) =
      quotDepRespProp u (renTerm ρ A) (renTerm ρ R) (renTerm ρ E) ms (renTerm ρ m) (renTerm ρ onMk) := by
  unfold quotDepRespProp Check.buildDepQuotRespBody Term.apps
  cases ms with
  | sprop =>
    simp only [List.foldl, renTerm_pi, renTerm_app, renTerm_unitS, renTerm_var,
      renTerm_shift1_m, renTerm_shift2_m, upRen]
  | type ml =>
    simp only [List.foldl, renTerm_pi, renTerm_lam, renTerm_app, renTerm_obsEq, renTerm_sort,
      renTerm_substS, renTerm_refl, renTerm_cast, renTerm_quot, renTerm_quotMk, renTerm_var,
      renTerm_shift1_m, renTerm_shift2_m, renTerm_shift3_m, renTerm_shift4_m, upRen]

private theorem subTerm_quotRespProp (σ : Nat → Term) (u : Level) (A R E : Term) (ms : USort) (m onMk : Term) :
    subTerm σ (quotDepRespProp u A R E ms m onMk) =
      quotDepRespProp u (subTerm σ A) (subTerm σ R) (subTerm σ E) ms (subTerm σ m) (subTerm σ onMk) := by
  unfold quotDepRespProp Check.buildDepQuotRespBody Term.apps
  cases ms with
  | sprop =>
    simp only [List.foldl, subTerm_pi, subTerm_app, subTerm_unitS, subTerm_var,
      subTerm_shift1_m, subTerm_shift2_m, upSub, renTerm_var]
  | type ml =>
    simp only [List.foldl, subTerm_pi, subTerm_lam, subTerm_app, subTerm_obsEq, subTerm_sort,
      subTerm_substS, subTerm_refl, subTerm_cast, subTerm_quot, subTerm_quotMk, subTerm_var,
      subTerm_shift1_m, subTerm_shift2_m, subTerm_shift3_m, subTerm_shift4_m, upSub, renTerm_var]

/-- **THEOREM (Context Renaming for `FullHasType`)**. -/
theorem fullHasType_ren {ρ : Nat → Nat} {Γ Δ : List Term} {t A : Term}
    (hρ : RenCtx ρ Γ Δ) (h : FullHasType Γ t A) :
    FullHasType Δ (renTerm ρ t) (renTerm ρ A) := by
  induction h generalizing ρ Δ with
  | var hget =>
    rcases hρ _ _ hget with ⟨B, hB, hEq⟩
    rw [renTerm_var, ← hEq]; exact .var hB
  | sort _ s => rw [renTerm_sort, renTerm_sort]; exact .sort Δ s
  | pi _ hds _ hcs ihA ihB =>
    rw [renTerm_pi, renTerm_sort]
    have ihA' := ihA hρ; rw [renTerm_sort] at ihA'
    have ihB' := ihB (renCtx_lift hρ _); rw [renTerm_sort] at ihB'
    exact .pi ihA' hds ihB' hcs
  | lam _ _ _ ihA ihB iht =>
    rw [renTerm_lam, renTerm_pi]
    have ihA' := ihA hρ; rw [renTerm_sort] at ihA'
    have ihB' := ihB (renCtx_lift hρ _); rw [renTerm_sort] at ihB'
    exact .lam ihA' ihB' (iht (renCtx_lift hρ _))
  | app _ _ ihf iha =>
    rw [renTerm_app, renTerm_subst0]
    have ihf' := ihf hρ; rw [renTerm_pi] at ihf'
    exact .app ihf' (iha hρ)
  | sigma _ hfs _ hss ihA ihB =>
    rw [renTerm_sigma, renTerm_sort]
    have ihA' := ihA hρ; rw [renTerm_sort] at ihA'
    have ihB' := ihB (renCtx_lift hρ _); rw [renTerm_sort] at ihB'
    exact .sigma ihA' hfs ihB' hss
  | pair _ _ _ ihS iha ihb =>
    rw [renTerm_pair, renTerm_sigma]
    have ihS' := ihS hρ; rw [renTerm_sigma, renTerm_sort] at ihS'
    have ihb' := ihb hρ; rw [renTerm_subst0] at ihb'
    exact .pair ihS' (iha hρ) ihb'
  | fst _ ihp =>
    rw [renTerm_fst]; have ihp' := ihp hρ; rw [renTerm_sigma] at ihp'; exact .fst ihp'
  | snd _ ihp =>
    rw [renTerm_snd, renTerm_subst0, renTerm_fst]
    have ihp' := ihp hρ; rw [renTerm_sigma] at ihp'; exact .snd ihp'
  | unitS _ => rw [renTerm_unitS, renTerm_sort]; exact .unitS Δ
  | ttS _ => rw [renTerm_ttS, renTerm_unitS]; exact .ttS Δ
  | emptyS _ => rw [renTerm_emptyS, renTerm_sort]; exact .emptyS Δ
  | exfalso _ _ ihA ihp =>
    rw [renTerm_exfalso]
    have ihA' := ihA hρ; rw [renTerm_sort] at ihA'
    have ihp' := ihp hρ; rw [renTerm_emptyS] at ihp'
    exact .exfalso ihA' ihp'
  | obsEq _ hs _ _ ihA iha ihb =>
    rw [renTerm_obsEq, renTerm_sort]
    have ihA' := ihA hρ; rw [renTerm_sort] at ihA'
    exact .obsEq ihA' hs (iha hρ) (ihb hρ)
  | refl _ hs _ ihA iha =>
    rw [renTerm_refl, renTerm_obsEq]
    have ihA' := ihA hρ; rw [renTerm_sort] at ihA'
    exact .refl ihA' hs (iha hρ)
  | substS _ hs _ _ _ _ _ ihA ihP iha ihb ihe ihp =>
    rw [renTerm_substS, renTerm_app]
    have ihA' := ihA hρ; rw [renTerm_sort] at ihA'
    have ihP' := ihP hρ; rw [renTerm_pi, renTerm_sort] at ihP'
    have ihe' := ihe hρ; rw [renTerm_obsEq] at ihe'
    have ihp' := ihp hρ; rw [renTerm_app] at ihp'
    exact .substS ihA' hs ihP' (iha hρ) (ihb hρ) ihe' ihp'
  | cast _ hsA _ hsB _ _ ihA ihB ihe iha =>
    rw [renTerm_cast]
    have ihA' := ihA hρ; rw [renTerm_sort] at ihA'
    have ihB' := ihB hρ; rw [renTerm_sort] at ihB'
    have ihe' := ihe hρ; rw [renTerm_obsEq, renTerm_sort] at ihe'
    exact .cast ihA' hsA ihB' hsB ihe' (iha hρ)
  | castRefl _ hsA _ _ ihA ihe iha =>
    rw [renTerm_castRefl, renTerm_obsEq, renTerm_cast]
    have ihA' := ihA hρ; rw [renTerm_sort] at ihA'
    have ihe' := ihe hρ; rw [renTerm_obsEq, renTerm_sort] at ihe'
    exact .castRefl ihA' hsA ihe' (iha hρ)
  | quot _ hsA _ _ ihA ihR ihE =>
    rw [renTerm_quot, renTerm_sort]
    have ihA' := ihA hρ; rw [renTerm_sort] at ihA'
    have ihR' := ihR hρ; rw [renTerm_pi, renTerm_pi, renTerm_sort, renTerm_shift1_m] at ihR'
    have ihE' := ihE hρ; rw [renTerm_quotEquivProp] at ihE'
    exact .quot ihA' hsA ihR' ihE'
  | quotMk _ _ ihQ iha =>
    rw [renTerm_quotMk, renTerm_quot]
    have ihQ' := ihQ hρ; rw [renTerm_quot, renTerm_sort] at ihQ'
    exact .quotMk ihQ' (iha hρ)
  | quotRec _ _ _ _ _ ihQ ihm iho ihrp ihsc =>
    rw [renTerm_quotRec, renTerm_app]
    have ihQ' := ihQ hρ; rw [renTerm_quot, renTerm_sort] at ihQ'
    have ihm' := ihm hρ; rw [renTerm_pi, renTerm_quot, renTerm_sort] at ihm'
    have iho' := iho hρ
    rw [renTerm_pi, renTerm_app, renTerm_quotMk, renTerm_var, upRen,
        renTerm_shift1_m, renTerm_shift1_m, renTerm_shift1_m, renTerm_shift1_m] at iho'
    have ihrp' := ihrp hρ; rw [renTerm_quotRespProp] at ihrp'
    have ihsc' := ihsc hρ; rw [renTerm_quot] at ihsc'
    exact .quotRec ihQ' ihm' iho' ihrp' ihsc'
  | conv _ hsub iht =>
    exact .conv (iht hρ) (subConv_ren ρ hsub)

/-- **THEOREM (Weakening for `FullHasType`)**. -/
theorem fullHasType_weaken {Γ : List Term} {t A : Term} (B : Term)
    (h : FullHasType Γ t A) :
    FullHasType (B :: Γ) (t.shift 1 0) (A.shift 1 0) := by
  have h1 : (1 : Int) = Int.ofNat 1 := rfl
  rw [h1, shift_eq_renTerm, shift_eq_renTerm]
  apply fullHasType_ren _ h
  intro ix T hget
  have hren : shiftRen 1 0 ix = ix + 1 := by simp [shiftRen]
  refine ⟨T, by simpa [hren] using hget, ?_⟩
  rw [hren, shift_eq_renTerm, shift_eq_renTerm, renTerm_comp]
  exact renTerm_ext (fun j => by simp [shiftRen]; omega) T

def SubCtxFull (σ : Nat → Term) (Γ Δ : List Term) : Prop :=
  ∀ ix A, Γ[ix]? = some A →
    FullHasType Δ (σ ix) (subTerm σ (A.shift (Int.ofNat (ix + 1)) 0))

theorem subCtxFull_lift {σ : Nat → Term} {Γ Δ : List Term}
    (hσ : SubCtxFull σ Γ Δ) (A : Term) :
    SubCtxFull (upSub σ) (A :: Γ) (subTerm σ A :: Δ) := by
  intro ix T hget
  cases ix with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    cases hget
    change FullHasType (subTerm σ A :: Δ) (.var 0) (subTerm (upSub σ) (A.shift 1 0))
    rw [subTerm_shift1_m]
    exact .var rfl
  | succ ix =>
    simp only [List.getElem?_cons_succ] at hget
    have hprev := hσ ix T hget
    have hw := fullHasType_weaken (subTerm σ A) hprev
    have h1 : (1 : Int) = Int.ofNat 1 := rfl
    have hshift : T.shift (Int.ofNat (ix + 2)) 0 = (T.shift (Int.ofNat (ix + 1)) 0).shift 1 0 := by
      rw [h1, shift_add]
    rw [hshift, subTerm_shift1_m]
    have hup : upSub σ (ix + 1) = (σ ix).shift 1 0 := by
      simp only [upSub, h1, shift_eq_renTerm]
      exact renTerm_ext (fun j => by simp [shiftRen]) _
    rw [hup]
    exact hw

/-- **THEOREM (Parallel Substitution for `FullHasType`, including `Quot`/`QuotMk`/`QuotRec`)**. -/
theorem fullHasType_subTerm {σ : Nat → Term} {Γ Δ : List Term} {t A : Term}
    (hσ : SubCtxFull σ Γ Δ) (h : FullHasType Γ t A) :
    FullHasType Δ (subTerm σ t) (subTerm σ A) := by
  induction h generalizing σ Δ with
  | var hget => exact hσ _ _ hget
  | sort _ s => rw [subTerm_sort, subTerm_sort]; exact .sort Δ s
  | pi _ hds _ hcs ihA ihB =>
    rw [subTerm_pi, subTerm_sort]
    have ihA' := ihA hσ; rw [subTerm_sort] at ihA'
    have ihB' := ihB (subCtxFull_lift hσ _); rw [subTerm_sort] at ihB'
    exact .pi ihA' hds ihB' hcs
  | lam _ _ _ ihA ihB iht =>
    rw [subTerm_lam, subTerm_pi]
    have ihA' := ihA hσ; rw [subTerm_sort] at ihA'
    have ihB' := ihB (subCtxFull_lift hσ _); rw [subTerm_sort] at ihB'
    exact .lam ihA' ihB' (iht (subCtxFull_lift hσ _))
  | app _ _ ihf iha =>
    rw [subTerm_app, subTerm_subst0]
    have ihf' := ihf hσ; rw [subTerm_pi] at ihf'
    exact .app ihf' (iha hσ)
  | sigma _ hfs _ hss ihA ihB =>
    rw [subTerm_sigma, subTerm_sort]
    have ihA' := ihA hσ; rw [subTerm_sort] at ihA'
    have ihB' := ihB (subCtxFull_lift hσ _); rw [subTerm_sort] at ihB'
    exact .sigma ihA' hfs ihB' hss
  | pair _ _ _ ihS iha ihb =>
    rw [subTerm_pair, subTerm_sigma]
    have ihS' := ihS hσ; rw [subTerm_sigma, subTerm_sort] at ihS'
    have ihb' := ihb hσ; rw [subTerm_subst0] at ihb'
    exact .pair ihS' (iha hσ) ihb'
  | fst _ ihp =>
    rw [subTerm_fst]; have ihp' := ihp hσ; rw [subTerm_sigma] at ihp'; exact .fst ihp'
  | snd _ ihp =>
    rw [subTerm_snd, subTerm_subst0, subTerm_fst]
    have ihp' := ihp hσ; rw [subTerm_sigma] at ihp'; exact .snd ihp'
  | unitS _ => rw [subTerm_unitS, subTerm_sort]; exact .unitS Δ
  | ttS _ => rw [subTerm_ttS, subTerm_unitS]; exact .ttS Δ
  | emptyS _ => rw [subTerm_emptyS, subTerm_sort]; exact .emptyS Δ
  | exfalso _ _ ihA ihp =>
    rw [subTerm_exfalso]
    have ihA' := ihA hσ; rw [subTerm_sort] at ihA'
    have ihp' := ihp hσ; rw [subTerm_emptyS] at ihp'
    exact .exfalso ihA' ihp'
  | obsEq _ hs _ _ ihA iha ihb =>
    rw [subTerm_obsEq, subTerm_sort]
    have ihA' := ihA hσ; rw [subTerm_sort] at ihA'
    exact .obsEq ihA' hs (iha hσ) (ihb hσ)
  | refl _ hs _ ihA iha =>
    rw [subTerm_refl, subTerm_obsEq]
    have ihA' := ihA hσ; rw [subTerm_sort] at ihA'
    exact .refl ihA' hs (iha hσ)
  | substS _ hs _ _ _ _ _ ihA ihP iha ihb ihe ihp =>
    rw [subTerm_substS, subTerm_app]
    have ihA' := ihA hσ; rw [subTerm_sort] at ihA'
    have ihP' := ihP hσ; rw [subTerm_pi, subTerm_sort] at ihP'
    have ihe' := ihe hσ; rw [subTerm_obsEq] at ihe'
    have ihp' := ihp hσ; rw [subTerm_app] at ihp'
    exact .substS ihA' hs ihP' (iha hσ) (ihb hσ) ihe' ihp'
  | cast _ hsA _ hsB _ _ ihA ihB ihe iha =>
    rw [subTerm_cast]
    have ihA' := ihA hσ; rw [subTerm_sort] at ihA'
    have ihB' := ihB hσ; rw [subTerm_sort] at ihB'
    have ihe' := ihe hσ; rw [subTerm_obsEq, subTerm_sort] at ihe'
    exact .cast ihA' hsA ihB' hsB ihe' (iha hσ)
  | castRefl _ hsA _ _ ihA ihe iha =>
    rw [subTerm_castRefl, subTerm_obsEq, subTerm_cast]
    have ihA' := ihA hσ; rw [subTerm_sort] at ihA'
    have ihe' := ihe hσ; rw [subTerm_obsEq, subTerm_sort] at ihe'
    exact .castRefl ihA' hsA ihe' (iha hσ)
  | quot _ hsA _ _ ihA ihR ihE =>
    rw [subTerm_quot, subTerm_sort]
    have ihA' := ihA hσ; rw [subTerm_sort] at ihA'
    have ihR' := ihR hσ; rw [subTerm_pi, subTerm_pi, subTerm_sort, subTerm_shift1_m] at ihR'
    have ihE' := ihE hσ; rw [subTerm_quotEquivProp] at ihE'
    exact .quot ihA' hsA ihR' ihE'
  | quotMk _ _ ihQ iha =>
    rw [subTerm_quotMk, subTerm_quot]
    have ihQ' := ihQ hσ; rw [subTerm_quot, subTerm_sort] at ihQ'
    exact .quotMk ihQ' (iha hσ)
  | quotRec _ _ _ _ _ ihQ ihm iho ihrp ihsc =>
    rw [subTerm_quotRec, subTerm_app]
    have ihQ' := ihQ hσ; rw [subTerm_quot, subTerm_sort] at ihQ'
    have ihm' := ihm hσ; rw [subTerm_pi, subTerm_quot, subTerm_sort] at ihm'
    have iho' := iho hσ
    rw [subTerm_pi, subTerm_app, subTerm_quotMk, subTerm_var, upSub,
        subTerm_shift1_m, subTerm_shift1_m, subTerm_shift1_m, subTerm_shift1_m] at iho'
    have ihrp' := ihrp hσ; rw [subTerm_quotRespProp] at ihrp'
    have ihsc' := ihsc hσ; rw [subTerm_quot] at ihsc'
    exact .quotRec ihQ' ihm' iho' ihrp' ihsc'
  | conv _ hsub iht =>
    exact .conv (iht hσ) (subConv_subTerm σ hsub)

/-- **THEOREM (Single Term Substitution for `FullHasType`)**. -/
theorem fullHasType_subst {Γ : List Term} {B t A v : Term}
    (ht : FullHasType (B :: Γ) t A) (hv : FullHasType Γ v B) :
    FullHasType Γ (t.subst 0 v) (A.subst 0 v) := by
  rw [subst_eq_subTerm, subst_eq_subTerm]
  apply fullHasType_subTerm _ ht
  intro ix T hget
  cases ix with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    cases hget
    have hcancel : subTerm (substSub 0 v) (B.shift (Int.ofNat 1) 0) = B := by
      rw [← subst_eq_subTerm]; exact subst_shift_cancel B v 0
    rw [hcancel]; exact hv
  | succ ix =>
    simp only [List.getElem?_cons_succ] at hget
    have hsub : substSub 0 v (ix + 1) = .var ix := by simp [substSub]
    have hsh : subTerm (substSub 0 v) (T.shift (Int.ofNat (ix + 2)) 0) = T.shift (Int.ofNat (ix + 1)) 0 := by
      have h1 : (1 : Int) = Int.ofNat 1 := rfl
      have hadd : T.shift (Int.ofNat (ix + 2)) 0 = (T.shift (Int.ofNat (ix + 1)) 0).shift 1 0 := by
        rw [h1, shift_add]
      rw [hadd, ← subst_eq_subTerm, subst_shift_cancel]
    rw [hsub, hsh]; exact .var hget

-- ==================== 4. Generation / Inversion Lemmas for `FullHasType` ====================

theorem fullHasType_lam_inv {Γ : List Term} {n : String} {A t T : Term}
    (h : FullHasType Γ (.lam n A t) T) :
    ∃ ds cs B, FullHasType Γ A (.sort ds) ∧ FullHasType (A :: Γ) B (.sort cs) ∧
      FullHasType (A :: Γ) t B ∧ SubConv (.pi n ds cs A B) T := by
  generalize he : Term.lam n A t = e at h
  induction h with
  | lam hA hB ht =>
    cases he
    exact ⟨_, _, _, hA, hB, ht, .conv (parConv_refl _)⟩
  | conv _ hsub ih =>
    rcases ih he with ⟨ds, cs, B, hA, hB, ht, hsub0⟩
    exact ⟨ds, cs, B, hA, hB, ht, subConv_trans hsub0 hsub⟩
  | _ => cases he

theorem fullHasType_app_inv {Γ : List Term} {f a T : Term}
    (h : FullHasType Γ (.app f a) T) :
    ∃ n ds cs A B, FullHasType Γ f (.pi n ds cs A B) ∧ FullHasType Γ a A ∧
      SubConv (B.subst 0 a) T := by
  generalize he : Term.app f a = e at h
  induction h with
  | app hf ha =>
    cases he
    exact ⟨_, _, _, _, _, hf, ha, .conv (parConv_refl _)⟩
  | conv _ hsub ih =>
    rcases ih he with ⟨n, ds, cs, A, B, hf, ha, hsub0⟩
    exact ⟨n, ds, cs, A, B, hf, ha, subConv_trans hsub0 hsub⟩
  | _ => cases he

theorem fullHasType_pair_inv {Γ : List Term} {a b sigTy T : Term}
    (h : FullHasType Γ (.pair a b sigTy) T) :
    ∃ n fs ss A B, sigTy = .sigma n fs ss A B ∧
      FullHasType Γ sigTy (.sort (USort.sigmaSort fs ss)) ∧
      FullHasType Γ a A ∧ FullHasType Γ b (B.subst 0 a) ∧ SubConv sigTy T := by
  generalize he : Term.pair a b sigTy = e at h
  induction h with
  | pair hS ha hb =>
    cases he
    exact ⟨_, _, _, _, _, rfl, hS, ha, hb, .conv (parConv_refl _)⟩
  | conv _ hsub ih =>
    rcases ih he with ⟨n, fs, ss, A, B, hsig, hS, ha, hb, hsub0⟩
    exact ⟨n, fs, ss, A, B, hsig, hS, ha, hb, subConv_trans hsub0 hsub⟩
  | _ => cases he

theorem fullHasType_fst_inv {Γ : List Term} {p T : Term}
    (h : FullHasType Γ (.fst p) T) :
    ∃ n fs ss A B, FullHasType Γ p (.sigma n fs ss A B) ∧ SubConv A T := by
  generalize he : Term.fst p = e at h
  induction h with
  | fst hp =>
    cases he; exact ⟨_, _, _, _, _, hp, .conv (parConv_refl _)⟩
  | conv _ hsub ih =>
    rcases ih he with ⟨n, fs, ss, A, B, hp, hsub0⟩
    exact ⟨n, fs, ss, A, B, hp, subConv_trans hsub0 hsub⟩
  | _ => cases he

theorem fullHasType_snd_inv {Γ : List Term} {p T : Term}
    (h : FullHasType Γ (.snd p) T) :
    ∃ n fs ss A B, FullHasType Γ p (.sigma n fs ss A B) ∧ SubConv (B.subst 0 (.fst p)) T := by
  generalize he : Term.snd p = e at h
  induction h with
  | snd hp =>
    cases he; exact ⟨_, _, _, _, _, hp, .conv (parConv_refl _)⟩
  | conv _ hsub ih =>
    rcases ih he with ⟨n, fs, ss, A, B, hp, hsub0⟩
    exact ⟨n, fs, ss, A, B, hp, subConv_trans hsub0 hsub⟩
  | _ => cases he

theorem fullHasType_quotMk_inv {Γ : List Term} {u : Level} {A R E a T : Term}
    (h : FullHasType Γ (.quotMk u A R E a) T) :
    FullHasType Γ (.quot u A R E) (.sort (.type u)) ∧ FullHasType Γ a A ∧
      SubConv (.quot u A R E) T := by
  generalize he : Term.quotMk u A R E a = e at h
  induction h with
  | quotMk hQ ha =>
    cases he; exact ⟨hQ, ha, .conv (parConv_refl _)⟩
  | conv _ hsub ih =>
    rcases ih he with ⟨hQ, ha, hsub0⟩
    exact ⟨hQ, ha, subConv_trans hsub0 hsub⟩
  | _ => cases he

theorem fullHasType_quotRec_inv {Γ : List Term} {u : Level} {A R E : Term} {ms : USort}
    {m onMk resp sc T : Term}
    (h : FullHasType Γ (.quotRec u A R E ms m onMk resp sc) T) :
    FullHasType Γ (.quot u A R E) (.sort (.type u)) ∧
    FullHasType Γ m (.pi "_" (.type u) ms.sortOf (.quot u A R E) (.sort ms)) ∧
    FullHasType Γ onMk (.pi "x" (.type u) ms A (.app (m.shift 1 0) (.quotMk u (A.shift 1 0) (R.shift 1 0) (E.shift 1 0) (.var 0)))) ∧
    FullHasType Γ resp (quotDepRespProp u A R E ms m onMk) ∧
    FullHasType Γ sc (.quot u A R E) ∧
    SubConv (.app m sc) T := by
  generalize he : Term.quotRec u A R E ms m onMk resp sc = e at h
  induction h with
  | quotRec hQ hm ho hrp hsc =>
    cases he; exact ⟨hQ, hm, ho, hrp, hsc, .conv (parConv_refl _)⟩
  | conv _ hsub ih =>
    rcases ih he with ⟨hQ, hm, ho, hrp, hsc, hsub0⟩
    exact ⟨hQ, hm, ho, hrp, hsc, subConv_trans hsub0 hsub⟩
  | _ => cases he

theorem fullHasType_ttS_inv {Γ : List Term} {T : Term} (h : FullHasType Γ .ttS T) :
    SubConv .unitS T := by
  generalize he : Term.ttS = e at h
  induction h with
  | ttS _ => exact .conv (parConv_refl _)
  | conv _ hsub ih => exact subConv_trans (ih he) hsub
  | _ => cases he

theorem fullHasType_sort_inv {Γ : List Term} {s : USort} {T : Term} (h : FullHasType Γ (.sort s) T) :
    SubConv (.sort s.sortOf) T := by
  generalize he : Term.sort s = e at h
  induction h with
  | sort _ _ => cases he; exact .conv (parConv_refl _)
  | conv _ hsub ih => exact subConv_trans (ih he) hsub
  | _ => cases he

-- ==================== 5. `SubConv` Injectivity Helpers ====================

private theorem subConv_pi_inj {n1 n2 : String} {ds1 ds2 cs1 cs2 : USort} {d1 d2 c1 c2 : Term}
    (h : SubConv (.pi n1 ds1 cs1 d1 c1) (.pi n2 ds2 cs2 d2 c2)) :
    SubConv d1 d2 ∧ SubConv d2 d1 ∧ SubConv c1 c2 := by
  cases h with
  | conv hc =>
    rcases parConv_pi_inj hc with ⟨_, _, _, hd, hc'⟩
    exact ⟨.conv hd, .conv (.symm hd), .conv hc'⟩
  | sort h1 _ _ => exact absurd (.symm h1) parConv_sort_neq_pi
  | pi h1 h2 _ _ hd12 hd21 hc12 =>
    rcases parConv_pi_inj h1 with ⟨_, _, _, hd1, hc1⟩
    rcases parConv_pi_inj h2 with ⟨_, _, _, hd2, hc2⟩
    exact ⟨subConv_conv_right (subConv_conv_left hd1 hd12) (.symm hd2),
      subConv_conv_right (subConv_conv_left hd2 hd21) (.symm hd1),
      subConv_conv_right (subConv_conv_left hc1 hc12) (.symm hc2)⟩
  | sigma h1 _ _ _ _ _ => exact absurd h1 parConv_pi_neq_sigma

private theorem subConv_sigma_inj {n1 n2 : String} {fs1 fs2 ss1 ss2 : USort} {a1 a2 b1 b2 : Term}
    (h : SubConv (.sigma n1 fs1 ss1 a1 b1) (.sigma n2 fs2 ss2 a2 b2)) :
    SubConv a1 a2 ∧ SubConv b1 b2 := by
  cases h with
  | conv hc =>
    rcases parConv_sigma_inj hc with ⟨_, _, _, ha, hb⟩
    exact ⟨.conv ha, .conv hb⟩
  | sort h1 _ _ => exact absurd (.symm h1) parConv_sort_neq_sigma
  | pi h1 _ _ _ _ _ _ => exact absurd (.symm h1) parConv_pi_neq_sigma
  | sigma h1 h2 _ _ ha12 hb12 =>
    rcases parConv_sigma_inj h1 with ⟨_, _, _, ha1, hb1⟩
    rcases parConv_sigma_inj h2 with ⟨_, _, _, ha2, hb2⟩
    exact ⟨subConv_conv_right (subConv_conv_left ha1 ha12) (.symm ha2),
      subConv_conv_right (subConv_conv_left hb1 hb12) (.symm hb2)⟩

private theorem subConv_quot_inj {u1 u2 : Level} {t1 t2 r1 r2 e1 e2 : Term}
    (h : SubConv (.quot u1 t1 r1 e1) (.quot u2 t2 r2 e2)) :
    u1 = u2 ∧ ParConv t1 t2 ∧ ParConv r1 r2 ∧ ParConv e1 e2 := by
  cases h with
  | conv hc => exact parConv_quot_inj hc
  | sort h1 _ _ =>
    rcases parConv_joinable h1 with ⟨w, hq, hs⟩
    rcases parRedStar_quot hq with ⟨_, _, _, ew, _, _, _⟩
    rw [parRedStar_sort hs] at ew; cases ew
  | pi h1 _ _ _ _ _ _ =>
    rcases parConv_joinable h1 with ⟨w, hq, hp⟩
    rcases parRedStar_quot hq with ⟨_, _, _, ew1, _, _, _⟩
    rcases parRedStar_pi hp with ⟨_, _, ew2, _, _⟩
    rw [ew1] at ew2; cases ew2
  | sigma h1 _ _ _ _ _ =>
    rcases parConv_joinable h1 with ⟨w, hq, hs⟩
    rcases parRedStar_quot hq with ⟨_, _, _, ew1, _, _, _⟩
    rcases parRedStar_sigma hs with ⟨_, _, ew2, _, _⟩
    rw [ew1] at ew2; cases ew2

-- ==================== 6. Subject Reduction Theorems ====================

/-- **THEOREM (Subject Reduction for β-Pi)**:
    If `Γ ⊢ (λ x:A. t) a : T`, then `Γ ⊢ t[a/0] : T`! -/
theorem fullHasType_betaPi_sr {Γ : List Term} {n : String} {A t a T : Term}
    (h : FullHasType Γ (.app (.lam n A t) a) T) :
    FullHasType Γ (t.subst 0 a) T := by
  rcases fullHasType_app_inv h with ⟨n2, ds2, cs2, A2, B2, hlam, ha, hsubT⟩
  rcases fullHasType_lam_inv hlam with ⟨ds1, cs1, B1, _, _, ht, hsubPi⟩
  rcases subConv_pi_inj hsubPi with ⟨_, hA21, hB12⟩
  have ha1 : FullHasType Γ a A := .conv ha hA21
  have hsubt : FullHasType Γ (t.subst 0 a) (B1.subst 0 a) := fullHasType_subst ht ha1
  exact .conv hsubt (subConv_trans (subConv_subst 0 a hB12) hsubT)

/-- **THEOREM (Subject Reduction for β-Fst)**:
    If `Γ ⊢ fst (a, b : sigTy) : T`, then `Γ ⊢ a : T`! -/
theorem fullHasType_betaFst_sr {Γ : List Term} {a b sigTy T : Term}
    (h : FullHasType Γ (.fst (.pair a b sigTy)) T) :
    FullHasType Γ a T := by
  rcases fullHasType_fst_inv h with ⟨n2, fs2, ss2, A2, B2, hpair, hsubT⟩
  rcases fullHasType_pair_inv hpair with ⟨n1, fs1, ss1, A1, B1, rfl, _, ha, _, hsubSig⟩
  rcases subConv_sigma_inj hsubSig with ⟨hA12, _⟩
  exact .conv ha (subConv_trans hA12 hsubT)

/-- **THEOREM (Subject Reduction for β-Snd)**:
    If `Γ ⊢ snd (a, b : sigTy) : T`, then `Γ ⊢ b : T`! -/
theorem fullHasType_betaSnd_sr {Γ : List Term} {a b sigTy T : Term}
    (h : FullHasType Γ (.snd (.pair a b sigTy)) T) :
    FullHasType Γ b T := by
  rcases fullHasType_snd_inv h with ⟨n2, fs2, ss2, A2, B2, hpair, hsubT⟩
  rcases fullHasType_pair_inv hpair with ⟨n1, fs1, ss1, A1, B1, rfl, _, _, hb, hsubSig⟩
  rcases subConv_sigma_inj hsubSig with ⟨_, hB12⟩
  have hfstConv : ParConv a (.fst (.pair a b (.sigma n1 fs1 ss1 A1 B1))) :=
    .symm (.red (.betaFst (parRed_refl a)))
  have hargConv : SubConv (B1.subst 0 a) (B1.subst 0 (.fst (.pair a b (.sigma n1 fs1 ss1 A1 B1)))) :=
    .conv (parConv_subst_arg B1 0 hfstConv)
  have hBsub : SubConv (B1.subst 0 (.fst (.pair a b (.sigma n1 fs1 ss1 A1 B1))))
                       (B2.subst 0 (.fst (.pair a b (.sigma n1 fs1 ss1 A1 B1)))) :=
    subConv_subst 0 _ hB12
  exact .conv hb (subConv_trans (subConv_trans hargConv hBsub) hsubT)

/-- **THEOREM (Subject Reduction for β-QuotRec)**:
    If `Γ ⊢ quotRec ... onMk resp (quotMk ... x) : T`, then `Γ ⊢ onMk x : T`! -/
theorem fullHasType_betaQuotRec_sr {Γ : List Term} {u1 u2 : Level} {A1 R1 E1 A2 R2 E2 : Term}
    {ms : USort} {m onMk resp x T : Term}
    (h : FullHasType Γ (.quotRec u1 A1 R1 E1 ms m onMk resp (.quotMk u2 A2 R2 E2 x)) T) :
    FullHasType Γ (.app onMk x) T := by
  rcases fullHasType_quotRec_inv h with ⟨_, _, honMk, _, hsc, hsubT⟩
  rcases fullHasType_quotMk_inv hsc with ⟨_, hx, hsubQ⟩
  rcases subConv_quot_inj hsubQ with ⟨hu, hA, hR, hE⟩
  cases hu
  have hx1 : FullHasType Γ x A1 := .conv hx (.conv hA)
  have happ := FullHasType.app honMk hx1
  have hcod :
      (Term.app (m.shift 1 0)
        (.quotMk u1 (A1.shift 1 0) (R1.shift 1 0) (E1.shift 1 0) (.var 0))).subst 0 x =
      .app m (.quotMk u1 A1 R1 E1 x) := by
    rw [subst_eq_subTerm, subTerm_app, subTerm_quotMk, subTerm_var]
    simp only [substSub, beq_self_eq_true, ↓reduceIte, ← subst_eq_subTerm, subst_shift_cancel]
  rw [hcod] at happ
  have hmkConv : ParConv (.quotMk u1 A1 R1 E1 x) (.quotMk u1 A2 R2 E2 x) := by
    have hqA : ∀ {t1 t2 : Term}, ParConv t1 t2 → ∀ r e v, ParConv (.quotMk u1 t1 r e v) (.quotMk u1 t2 r e v) := by
      intro t1 t2 hc; induction hc with
      | red hr => intro r e v; exact .red (.quotMk hr (parRed_refl r) (parRed_refl e) (parRed_refl v))
      | symm _ ih => intro r e v; exact .symm (ih r e v)
      | trans _ _ ih1 ih2 => intro r e v; exact .trans (ih1 r e v) (ih2 r e v)
    have hqR : ∀ {r1 r2 : Term}, ParConv r1 r2 → ∀ t e v, ParConv (.quotMk u1 t r1 e v) (.quotMk u1 t r2 e v) := by
      intro r1 r2 hc; induction hc with
      | red hr => intro t e v; exact .red (.quotMk (parRed_refl t) hr (parRed_refl e) (parRed_refl v))
      | symm _ ih => intro t e v; exact .symm (ih t e v)
      | trans _ _ ih1 ih2 => intro t e v; exact .trans (ih1 t e v) (ih2 t e v)
    have hqE : ∀ {e1 e2 : Term}, ParConv e1 e2 → ∀ t r v, ParConv (.quotMk u1 t r e1 v) (.quotMk u1 t r e2 v) := by
      intro e1 e2 hc; induction hc with
      | red hr => intro t r v; exact .red (.quotMk (parRed_refl t) (parRed_refl r) hr (parRed_refl v))
      | symm _ ih => intro t r v; exact .symm (ih t r v)
      | trans _ _ ih1 ih2 => intro t r v; exact .trans (ih1 t r v) (ih2 t r v)
    exact .trans (hqA (.symm hA) R1 E1 x) (.trans (hqR (.symm hR) A2 E1 x) (hqE (.symm hE) A2 R2 x))
  have happCong : ∀ {q1 q2 : Term}, ParConv q1 q2 → ParConv (.app m q1) (.app m q2) := by
    intro q1 q2 hc
    induction hc with
    | red hr => exact .red (.app (parRed_refl m) hr)
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  have happConv := happCong hmkConv
  exact .conv happ (subConv_trans (.conv happConv) hsubT)

-- ==================== 7. Canonical-Form Non-Confusion Theorems ====================

private theorem subConv_not_emptyS_of_unitS (h : SubConv .unitS .emptyS) : False := by
  cases h with
  | conv hc => exact parConv_unitS_neq_emptyS hc
  | sort _ h2 _ => exact parConv_sort_neq_emptyS (.symm h2)
  | pi _ h2 _ _ _ _ _ => exact parConv_pi_neq_emptyS (.symm h2)
  | sigma _ h2 _ _ _ _ => exact parConv_sigma_neq_emptyS (.symm h2)

private theorem subConv_not_emptyS_of_sort {s : USort} (h : SubConv (.sort s) .emptyS) : False := by
  cases h with
  | conv hc => exact parConv_sort_neq_emptyS hc
  | sort _ h2 _ => exact parConv_sort_neq_emptyS (.symm h2)
  | pi h1 _ _ _ _ _ _ => exact parConv_sort_neq_pi h1
  | sigma h1 _ _ _ _ _ => exact parConv_sort_neq_sigma h1

private theorem subConv_not_emptyS_of_pi {n ds cs d c} (h : SubConv (.pi n ds cs d c) .emptyS) : False := by
  cases h with
  | conv hc => exact parConv_pi_neq_emptyS hc
  | sort _ h2 _ => exact parConv_sort_neq_emptyS (.symm h2)
  | pi _ h2 _ _ _ _ _ => exact parConv_pi_neq_emptyS (.symm h2)
  | sigma h1 _ _ _ _ _ => exact parConv_pi_neq_sigma h1

private theorem subConv_not_emptyS_of_sigma {n fs ss a b} (h : SubConv (.sigma n fs ss a b) .emptyS) : False := by
  cases h with
  | conv hc => exact parConv_sigma_neq_emptyS hc
  | sort _ h2 _ => exact parConv_sort_neq_emptyS (.symm h2)
  | pi _ h2 _ _ _ _ _ => exact parConv_pi_neq_emptyS (.symm h2)
  | sigma _ h2 _ _ _ _ => exact parConv_sigma_neq_emptyS (.symm h2)

private theorem subConv_not_emptyS_of_quot {u t r e} (h : SubConv (.quot u t r e) .emptyS) : False := by
  cases h with
  | conv hc => exact parConv_quot_neq_emptyS hc
  | sort _ h2 _ => exact parConv_sort_neq_emptyS (.symm h2)
  | pi _ h2 _ _ _ _ _ => exact parConv_pi_neq_emptyS (.symm h2)
  | sigma _ h2 _ _ _ _ => exact parConv_sigma_neq_emptyS (.symm h2)

/-- No canonical `ttS` can ever be typed as `EmptyS` (in ANY context `Γ`). -/
theorem fullHasType_ttS_not_emptyS (Γ : List Term) : ¬ FullHasType Γ .ttS .emptyS :=
  fun h => subConv_not_emptyS_of_unitS (fullHasType_ttS_inv h)

/-- No universe `Sort s` can ever be typed as `EmptyS`. -/
theorem fullHasType_sort_not_emptyS (Γ : List Term) (s : USort) : ¬ FullHasType Γ (.sort s) .emptyS :=
  fun h => subConv_not_emptyS_of_sort (fullHasType_sort_inv h)

/-- No lambda abstraction can ever be typed as `EmptyS`. -/
theorem fullHasType_lam_not_emptyS (Γ : List Term) (n : String) (A t : Term) :
    ¬ FullHasType Γ (.lam n A t) .emptyS := by
  intro h
  rcases fullHasType_lam_inv h with ⟨_, _, _, _, _, _, hsub⟩
  exact subConv_not_emptyS_of_pi hsub

/-- No dependent pair can ever be typed as `EmptyS`. -/
theorem fullHasType_pair_not_emptyS (Γ : List Term) (a b sigTy : Term) :
    ¬ FullHasType Γ (.pair a b sigTy) .emptyS := by
  intro h
  rcases fullHasType_pair_inv h with ⟨_, _, _, _, _, rfl, _, _, _, hsub⟩
  exact subConv_not_emptyS_of_sigma hsub

/-- No quotient representative `quotMk` can ever be typed as `EmptyS`. -/
theorem fullHasType_quotMk_not_emptyS (Γ : List Term) (u : Level) (A R E a : Term) :
    ¬ FullHasType Γ (.quotMk u A R E a) .emptyS := by
  intro h
  rcases fullHasType_quotMk_inv h with ⟨_, _, hsub⟩
  exact subConv_not_emptyS_of_quot hsub

end Aletheia.Proofs
