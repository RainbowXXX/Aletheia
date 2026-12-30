import Aletheia.Proofs.LevelSoundness
import Aletheia.Proofs.Confluence
import Aletheia.Proofs.CheckerSoundness

namespace Aletheia.Proofs

/-!
# Core Metatheory of Aletheia-Reset (`MetaTheory.lean`)

Proves core structural metatheorems directly on `Aletheia.Term`, `ParRed`, `HasType`, `DefEq`, `DefEqNeu`:
1. **Context Renaming & Weakening** (`hasType_ren`, `defEq_ren`, `defEqNeu_ren`, `hasType_weaken`, `defEq_weaken`)
   for any `ClosedTyEnv env`.
2. **Universe Substitution Algebra & Stability** (`substLevels_shift`, `substLevels_subst`,
   `parRed_substLevels`, `parRedStar_substLevels`).
3. **Universe Polymorphism Preservation** (`hasType_substLevels`, `defEq_substLevels`, `defEqNeu_substLevels`)
   over `Env.empty`.
4. **Canonical Head & OTT Discrimination Corollaries** (`parRedStar_sort_inj`, `obsEq_bool_disj_not_unitS`,
   `obsEq_ty_disj_not_unitS`).
-/

-- ==================== 1. Context Renaming & Weakening ====================

/-- A global environment where all declaration types and definition bodies are closed
    (holds trivially for `Env.empty`). -/
structure ClosedTyEnv (env : Env) : Prop where
  closedBodies : ClosedEnv env
  closedTypes : ∀ n d, env.lookup n = some d → ∀ ls ρ,
    renTerm ρ ((Env.declType d).substLevels (Env.levelMap (Env.declUnivParams d) ls)) =
      (Env.declType d).substLevels (Env.levelMap (Env.declUnivParams d) ls)

theorem closedTyEnv_empty : ClosedTyEnv Env.empty :=
  ⟨closedEnv_empty, fun _ _ h => by simp [Env.empty, Env.lookup] at h⟩

/-- Context renaming relation: `ρ` maps every binding in `Γ` to a matching binding in `Δ`
    such that the shifted type matches under `renTerm ρ`. -/
def RenCtx (ρ : Nat → Nat) (Γ Δ : Ctx) : Prop :=
  ∀ i A, Γ[i]? = some A → ∃ B, Δ[ρ i]? = some B ∧ renTerm ρ (A.shift (i + 1) 0) = B.shift (ρ i + 1) 0

theorem renCtx_up {ρ : Nat → Nat} {Γ Δ : Ctx} {T : Term} (h : RenCtx ρ Γ Δ) :
    RenCtx (upRen ρ) (T :: Γ) (renTerm ρ T :: Δ) := by
  intro i A hget
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    refine ⟨renTerm ρ T, by simp [upRen], ?_⟩
    simp only [upRen, shift_eq_renTerm, renTerm_comp]
    apply renTerm_ext; intro k; rfl
  | succ i =>
    simp only [List.getElem?_cons_succ] at hget
    rcases h i A hget with ⟨B, hB, heq⟩
    refine ⟨B, by simpa [upRen] using hB, ?_⟩
    have hstep1 : A.shift (i + 1 + 1) 0 = renTerm (· + 1) (A.shift (i + 1) 0) := by
      simp only [shift_eq_renTerm, renTerm_comp]
      apply renTerm_ext; intro k; simp [shiftRen]; omega
    have hstep2 : B.shift (ρ i + 1 + 1) 0 = renTerm (· + 1) (B.shift (ρ i + 1) 0) := by
      simp only [shift_eq_renTerm, renTerm_comp]
      apply renTerm_ext; intro k; simp [shiftRen]; omega
    simp only [upRen]
    rw [hstep1, hstep2, ← heq, renTerm_comp, renTerm_comp]
    apply renTerm_ext; intro k; rfl

theorem renCtx_shift1 (Γ : Ctx) (T : Term) : RenCtx (· + 1) Γ (T :: Γ) := by
  intro i A hget
  refine ⟨A, by simpa using hget, ?_⟩
  simp only [shift_eq_renTerm, renTerm_comp]
  apply renTerm_ext; intro k; simp [shiftRen]; omega

theorem parRedStar_ren {env : Env} (hclosed : ClosedEnv env) (ρ : Nat → Nat) {t t' : Term}
    (h : ParRedStar env t t') : ParRedStar env (renTerm ρ t) (renTerm ρ t') := by
  induction h with
  | refl _ => exact .refl _
  | step hab _ ih => exact .step (parRed_ren hclosed ρ hab) ih

private theorem renTerm_upRenN_shift (ρ : Nat → Nat) (k : Nat) (t : Term) :
    renTerm (upRenN k ρ) (t.shift k 0) = (renTerm ρ t).shift k 0 := by
  simp only [shift_eq_renTerm, renTerm_comp]
  apply renTerm_ext; intro i
  dsimp only [Function.comp, shiftRen]
  simp only [Nat.zero_le, ↓reduceIte]
  induction k with
  | zero => rfl
  | succ k ih =>
    change upRen (upRenN k ρ) (i + k + 1) = ρ i + (k + 1)
    simp only [upRen, ih]; omega

private theorem renTerm_shift1 (ρ : Nat → Nat) (t : Term) :
    renTerm (upRen ρ) (t.shift 1 0) = (renTerm ρ t).shift 1 0 :=
  renTerm_upRenN_shift ρ 1 t

private theorem renTerm_shift2 (ρ : Nat → Nat) (t : Term) :
    renTerm (upRen (upRen ρ)) (t.shift 2 0) = (renTerm ρ t).shift 2 0 :=
  renTerm_upRenN_shift ρ 2 t

private theorem renTerm_shift3 (ρ : Nat → Nat) (t : Term) :
    renTerm (upRen (upRen (upRen ρ))) (t.shift 3 0) = (renTerm ρ t).shift 3 0 :=
  renTerm_upRenN_shift ρ 3 t

private theorem renTerm_shift4 (ρ : Nat → Nat) (t : Term) :
    renTerm (upRen (upRen (upRen (upRen ρ)))) (t.shift 4 0) = (renTerm ρ t).shift 4 0 :=
  renTerm_upRenN_shift ρ 4 t

theorem renTerm_wStepType (ρ : Nat → Nat) (u : Level) (A B : Term) (ms : USort) (m : Term) :
    renTerm ρ (Term.wStepType u A B ms m) =
      Term.wStepType u (renTerm ρ A) (renTerm ρ B) ms (renTerm ρ m) := by
  unfold Term.wStepType
  simp only [renTerm_pi, renTerm_app, renTerm_wType, renTerm_sup, renTerm_var, upRen,
    renTerm_shift1, renTerm_shift2, renTerm_shift3]

private theorem renTerm_andS (ρ : Nat → Nat) (p q : Term) :
    renTerm ρ (Term.andS p q) = Term.andS (renTerm ρ p) (renTerm ρ q) := by
  unfold Term.andS; rw [renTerm_sigma, renTerm_shift1]

theorem renTerm_isEquivType (ρ : Nat → Nat) (u : Level) (A R : Term) :
    renTerm ρ (Term.isEquivType u A R) = Term.isEquivType u (renTerm ρ A) (renTerm ρ R) := by
  unfold Term.isEquivType
  have hsh5 : ∀ t : Term,
      renTerm (upRen (upRen (upRen (upRen (upRen ρ))))) (t.shift 5 0) = (renTerm ρ t).shift 5 0 :=
    fun t => renTerm_upRenN_shift ρ 5 t
  dsimp only
  rw [renTerm_andS, renTerm_andS]
  simp only [renTerm_pi, renTerm_app, renTerm_var, upRen,
    renTerm_shift1, renTerm_shift2, renTerm_shift3, renTerm_shift4, hsh5]

theorem renTerm_quotOnMkType (ρ : Nat → Nat) (u : Level) (A R E : Term) (ms : USort) (m : Term) :
    renTerm ρ (Term.quotOnMkType u A R E ms m) =
      Term.quotOnMkType u (renTerm ρ A) (renTerm ρ R) (renTerm ρ E) ms (renTerm ρ m) := by
  unfold Term.quotOnMkType
  simp only [renTerm_pi, renTerm_app, renTerm_quotMk, renTerm_var, upRen, renTerm_shift1]

theorem renTerm_quotRespType (ρ : Nat → Nat) (u : Level) (A R E : Term) (ms : USort) (m onMk : Term) :
    renTerm ρ (Term.quotRespType u A R E ms m onMk) =
      Term.quotRespType u (renTerm ρ A) (renTerm ρ R) (renTerm ρ E) ms (renTerm ρ m) (renTerm ρ onMk) := by
  unfold Term.quotRespType
  cases ms with
  | sprop => exact renTerm_unitS ρ
  | type ml =>
    dsimp only
    simp only [renTerm_pi, renTerm_app, renTerm_obsEq, renTerm_cast, renTerm_substS, renTerm_lam,
      renTerm_refl, renTerm_quot, renTerm_quotMk, renTerm_sort, renTerm_var, upRen,
      renTerm_shift1, renTerm_shift2, renTerm_shift3, renTerm_shift4]

mutual

/-- **Typing Renaming Theorem**. -/
theorem hasType_ren {env : Env} (hclosed : ClosedTyEnv env) {ρ : Nat → Nat} {Γ Δ : Ctx}
    (hρ : RenCtx ρ Γ Δ) {t A : Term} :
    HasType env Γ t A → HasType env Δ (renTerm ρ t) (renTerm ρ A)
  | .var hget => by
    rcases hρ _ _ hget with ⟨B, hB, heq⟩
    rw [renTerm_var, heq]; exact .var hB
  | .const hlu hlen => by
    rw [renTerm_const, hclosed.closedTypes _ _ hlu]; exact .const hlu hlen
  | .sort _ s => by rw [renTerm_sort, renTerm_sort]; exact .sort Δ s
  | .ulift hA => by rw [renTerm_ulift, renTerm_sort]; exact .ulift (by simpa [renTerm_sort] using hasType_ren hclosed hρ hA)
  | .uliftMk hA hx => by
    rw [renTerm_uliftMk, renTerm_ulift]
    exact .uliftMk (by simpa [renTerm_sort] using hasType_ren hclosed hρ hA) (hasType_ren hclosed hρ hx)
  | .uliftDown hA hx => by
    rw [renTerm_uliftDown]
    exact .uliftDown (by simpa [renTerm_sort] using hasType_ren hclosed hρ hA)
      (by simpa [renTerm_ulift] using hasType_ren hclosed hρ hx)
  | .pi hA hB => by
    rw [renTerm_pi, renTerm_sort]
    exact .pi (by simpa [renTerm_sort] using hasType_ren hclosed hρ hA)
      (by simpa [renTerm_sort] using hasType_ren hclosed (renCtx_up hρ) hB)
  | .lam hA hb hB => by
    rw [renTerm_lam, renTerm_pi]
    exact .lam (by simpa [renTerm_sort] using hasType_ren hclosed hρ hA)
      (hasType_ren hclosed (renCtx_up hρ) hb)
      (by simpa [renTerm_sort] using hasType_ren hclosed (renCtx_up hρ) hB)
  | .app hf ha => by
    rw [renTerm_app, renTerm_subst0]
    exact .app (by simpa [renTerm_pi] using hasType_ren hclosed hρ hf) (hasType_ren hclosed hρ ha)
  | .sigma hA hB => by
    rw [renTerm_sigma, renTerm_sort]
    exact .sigma (by simpa [renTerm_sort] using hasType_ren hclosed hρ hA)
      (by simpa [renTerm_sort] using hasType_ren hclosed (renCtx_up hρ) hB)
  | .pair hs ha hb => by
    rw [renTerm_pair, renTerm_sigma]
    exact .pair (by simpa [renTerm_sigma, renTerm_sort] using hasType_ren hclosed hρ hs)
      (hasType_ren hclosed hρ ha) (by simpa [renTerm_subst0] using hasType_ren hclosed hρ hb)
  | .fst hp => by rw [renTerm_fst]; exact .fst (by simpa [renTerm_sigma] using hasType_ren hclosed hρ hp)
  | .snd hp => by
    rw [renTerm_snd, renTerm_subst0, renTerm_fst]
    exact .snd (by simpa [renTerm_sigma] using hasType_ren hclosed hρ hp)
  | .unitS _ => by rw [renTerm_unitS, renTerm_sort]; exact .unitS Δ
  | .ttS _ => by rw [renTerm_ttS, renTerm_unitS]; exact .ttS Δ
  | .emptyS _ => by rw [renTerm_emptyS, renTerm_sort]; exact .emptyS Δ
  | .exfalso hA hp => by
    rw [renTerm_exfalso]
    exact .exfalso (by simpa [renTerm_sort] using hasType_ren hclosed hρ hA)
      (by simpa [renTerm_emptyS] using hasType_ren hclosed hρ hp)
  | .unit _ => by rw [renTerm_unit, renTerm_sort]; exact .unit Δ
  | .tt _ => by rw [renTerm_tt, renTerm_unit]; exact .tt Δ
  | .unitRec hm ho hsc => by
    rw [renTerm_unitRec, renTerm_app]
    exact .unitRec (by simpa [renTerm_pi, renTerm_unit, renTerm_sort] using hasType_ren hclosed hρ hm)
      (by simpa [renTerm_app, renTerm_tt] using hasType_ren hclosed hρ ho)
      (by simpa [renTerm_unit] using hasType_ren hclosed hρ hsc)
  | .empty _ => by rw [renTerm_empty, renTerm_sort]; exact .empty Δ
  | .emptyRec hm hsc => by
    rw [renTerm_emptyRec, renTerm_app]
    exact .emptyRec (by simpa [renTerm_pi, renTerm_empty, renTerm_sort] using hasType_ren hclosed hρ hm)
      (by simpa [renTerm_empty] using hasType_ren hclosed hρ hsc)
  | .bool _ => by rw [renTerm_bool, renTerm_sort]; exact .bool Δ
  | .btrue _ => by rw [renTerm_btrue, renTerm_bool]; exact .btrue Δ
  | .bfalse _ => by rw [renTerm_bfalse, renTerm_bool]; exact .bfalse Δ
  | .boolRec hm ht hf hsc => by
    rw [renTerm_boolRec, renTerm_app]
    exact .boolRec (by simpa [renTerm_pi, renTerm_bool, renTerm_sort] using hasType_ren hclosed hρ hm)
      (by simpa [renTerm_app, renTerm_btrue] using hasType_ren hclosed hρ ht)
      (by simpa [renTerm_app, renTerm_bfalse] using hasType_ren hclosed hρ hf)
      (by simpa [renTerm_bool] using hasType_ren hclosed hρ hsc)
  | .wType hA hB => by
    rw [renTerm_wType, renTerm_sort]
    exact .wType (by simpa [renTerm_sort] using hasType_ren hclosed hρ hA)
      (by simpa [renTerm_pi, renTerm_sort] using hasType_ren hclosed hρ hB)
  | .sup hw ha hf => by
    rw [renTerm_sup, renTerm_wType]
    exact .sup (by simpa [renTerm_wType, renTerm_sort] using hasType_ren hclosed hρ hw)
      (hasType_ren hclosed hρ ha)
      (by simpa [renTerm_pi, renTerm_app, renTerm_shift1, renTerm_wType] using hasType_ren hclosed hρ hf)
  | .wRec hw hm hst hsc => by
    rw [renTerm_wRec, renTerm_app]
    exact .wRec (by simpa [renTerm_wType, renTerm_sort] using hasType_ren hclosed hρ hw)
      (by simpa [renTerm_pi, renTerm_wType, renTerm_sort] using hasType_ren hclosed hρ hm)
      (by simpa [renTerm_wStepType] using hasType_ren hclosed hρ hst)
      (by simpa [renTerm_wType] using hasType_ren hclosed hρ hsc)
  | .quot hA hR hE => by
    rw [renTerm_quot, renTerm_sort]
    exact .quot (by simpa [renTerm_sort] using hasType_ren hclosed hρ hA)
      (by simpa [renTerm_pi, renTerm_shift1, renTerm_sort] using hasType_ren hclosed hρ hR)
      (by simpa [renTerm_isEquivType] using hasType_ren hclosed hρ hE)
  | .quotMk hq ha => by
    rw [renTerm_quotMk, renTerm_quot]
    exact .quotMk (by simpa [renTerm_quot, renTerm_sort] using hasType_ren hclosed hρ hq)
      (hasType_ren hclosed hρ ha)
  | .quotRec hq hm ho hrp hsc => by
    rw [renTerm_quotRec, renTerm_app]
    exact .quotRec (by simpa [renTerm_quot, renTerm_sort] using hasType_ren hclosed hρ hq)
      (by simpa [renTerm_pi, renTerm_quot, renTerm_sort] using hasType_ren hclosed hρ hm)
      (by simpa [renTerm_quotOnMkType] using hasType_ren hclosed hρ ho)
      (by simpa [renTerm_quotRespType] using hasType_ren hclosed hρ hrp)
      (by simpa [renTerm_quot] using hasType_ren hclosed hρ hsc)
  | .obsEq hA hl hr => by
    rw [renTerm_obsEq, renTerm_sort]
    exact .obsEq (by simpa [renTerm_sort] using hasType_ren hclosed hρ hA)
      (hasType_ren hclosed hρ hl) (hasType_ren hclosed hρ hr)
  | .refl hA ha => by
    rw [renTerm_refl, renTerm_obsEq]
    exact .refl (by simpa [renTerm_sort] using hasType_ren hclosed hρ hA) (hasType_ren hclosed hρ ha)
  | .substS hA hP ha hb he hp => by
    rw [renTerm_substS, renTerm_app]
    exact .substS (by simpa [renTerm_sort] using hasType_ren hclosed hρ hA)
      (by simpa [renTerm_pi, renTerm_sort] using hasType_ren hclosed hρ hP)
      (hasType_ren hclosed hρ ha) (hasType_ren hclosed hρ hb)
      (by simpa [renTerm_obsEq] using hasType_ren hclosed hρ he)
      (by simpa [renTerm_app] using hasType_ren hclosed hρ hp)
  | .cast hA hB he hv => by
    rw [renTerm_cast]
    exact .cast (by simpa [renTerm_sort] using hasType_ren hclosed hρ hA)
      (by simpa [renTerm_sort] using hasType_ren hclosed hρ hB)
      (by simpa [renTerm_obsEq, renTerm_sort] using hasType_ren hclosed hρ he)
      (hasType_ren hclosed hρ hv)
  | .castRefl hA he hv => by
    rw [renTerm_castRefl, renTerm_obsEq, renTerm_cast]
    exact .castRefl (by simpa [renTerm_sort] using hasType_ren hclosed hρ hA)
      (by simpa [renTerm_obsEq, renTerm_sort] using hasType_ren hclosed hρ he)
      (hasType_ren hclosed hρ hv)
  | .conv ht hB heq =>
    .conv (hasType_ren hclosed hρ ht) (by simpa [renTerm_sort] using hasType_ren hclosed hρ hB)
      (by simpa [renTerm_sort] using defEq_ren hclosed hρ heq)
  | .convRed ht hred =>
    .convRed (hasType_ren hclosed hρ ht) (parRedStar_ren hclosed.closedBodies ρ hred)

/-- **Definitional Equality Renaming Theorem**. -/
theorem defEq_ren {env : Env} (hclosed : ClosedTyEnv env) {ρ : Nat → Nat} {Γ Δ : Ctx}
    (hρ : RenCtx ρ Γ Δ) {t1 t2 A : Term} :
    DefEq env Γ t1 t2 A → DefEq env Δ (renTerm ρ t1) (renTerm ρ t2) (renTerm ρ A)
  | .refl _ _ _ => .refl Δ _ _
  | .redL hred h => .redL (parRedStar_ren hclosed.closedBodies ρ hred) (defEq_ren hclosed hρ h)
  | .redR hred h => .redR (parRedStar_ren hclosed.closedBodies ρ hred) (defEq_ren hclosed hρ h)
  | .redTy hred h => .redTy (parRedStar_ren hclosed.closedBodies ρ hred) (defEq_ren hclosed hρ h)
  | .spropIrrel hA => .spropIrrel (by simpa [renTerm_sort] using hasType_ren hclosed hρ hA)
  | .etaPi h => by
    rw [renTerm_pi]
    exact .etaPi (by simpa [renTerm_app, renTerm_shift1, renTerm_var, upRen] using defEq_ren hclosed (renCtx_up hρ) h)
  | .etaSigma h1 h2 => by
    rw [renTerm_sigma]
    exact .etaSigma (by simpa [renTerm_fst] using defEq_ren hclosed hρ h1)
      (by simpa [renTerm_snd, renTerm_subst0, renTerm_fst] using defEq_ren hclosed hρ h2)
  | .etaULift h => by
    rw [renTerm_ulift]; exact .etaULift (by simpa [renTerm_uliftDown] using defEq_ren hclosed hρ h)
  | .etaUnit _ _ => by rw [renTerm_unit]; exact .etaUnit _ _
  | .etaEmpty _ _ => by rw [renTerm_empty]; exact .etaEmpty _ _
  | .btrueEq _ => by rw [renTerm_btrue, renTerm_bool]; exact .btrueEq Δ
  | .bfalseEq _ => by rw [renTerm_bfalse, renTerm_bool]; exact .bfalseEq Δ
  | .supEq ha hf => by
    rw [renTerm_sup, renTerm_sup, renTerm_wType]
    exact .supEq (defEq_ren hclosed hρ ha)
      (by simpa [renTerm_pi, renTerm_app, renTerm_shift1, renTerm_wType] using defEq_ren hclosed hρ hf)
  | .quotMkEq ha => by
    rw [renTerm_quotMk, renTerm_quotMk, renTerm_quot]; exact .quotMkEq (defEq_ren hclosed hρ ha)
  | .sortEq hs => by rw [renTerm_sort, renTerm_sort, renTerm_sort]; exact .sortEq hs
  | .uliftEq hu hv hA => by
    rw [renTerm_ulift, renTerm_ulift, renTerm_sort]
    exact .uliftEq hu hv (by simpa [renTerm_sort] using defEq_ren hclosed hρ hA)
  | .piEq hd hc hA hB => by
    rw [renTerm_pi, renTerm_pi, renTerm_sort]
    exact .piEq hd hc (by simpa [renTerm_sort] using defEq_ren hclosed hρ hA)
      (by simpa [renTerm_sort] using defEq_ren hclosed (renCtx_up hρ) hB)
  | .sigmaEq hf hs hA hB => by
    rw [renTerm_sigma, renTerm_sigma, renTerm_sort]
    exact .sigmaEq hf hs (by simpa [renTerm_sort] using defEq_ren hclosed hρ hA)
      (by simpa [renTerm_sort] using defEq_ren hclosed (renCtx_up hρ) hB)
  | .unitSEq _ _ => by rw [renTerm_unitS, renTerm_sort]; exact .unitSEq Δ _
  | .emptySEq _ _ => by rw [renTerm_emptyS, renTerm_sort]; exact .emptySEq Δ _
  | .unitEq _ _ => by rw [renTerm_unit, renTerm_sort]; exact .unitEq Δ _
  | .emptyEq _ _ => by rw [renTerm_empty, renTerm_sort]; exact .emptyEq Δ _
  | .boolEq _ _ => by rw [renTerm_bool, renTerm_sort]; exact .boolEq Δ _
  | .wTypeEq hu hA hB => by
    rw [renTerm_wType, renTerm_wType, renTerm_sort]
    exact .wTypeEq hu (by simpa [renTerm_sort] using defEq_ren hclosed hρ hA)
      (by simpa [renTerm_pi, renTerm_sort] using defEq_ren hclosed hρ hB)
  | .quotEq hu hA hR => by
    rw [renTerm_quot, renTerm_quot, renTerm_sort]
    exact .quotEq hu (by simpa [renTerm_sort] using defEq_ren hclosed hρ hA)
      (by simpa [renTerm_pi, renTerm_shift1, renTerm_sort] using defEq_ren hclosed hρ hR)
  | .obsEqCong hs hA hl hr => by
    rw [renTerm_obsEq, renTerm_obsEq, renTerm_sort]
    exact .obsEqCong hs (by simpa [renTerm_sort] using defEq_ren hclosed hρ hA)
      (defEq_ren hclosed hρ hl) (defEq_ren hclosed hρ hr)
  | .neu h => .neu (defEqNeu_ren hclosed hρ h)

/-- **Neutral Definitional Equality Renaming Theorem**. -/
theorem defEqNeu_ren {env : Env} (hclosed : ClosedTyEnv env) {ρ : Nat → Nat} {Γ Δ : Ctx}
    (hρ : RenCtx ρ Γ Δ) {n1 n2 T : Term} :
    DefEqNeu env Γ n1 n2 T → DefEqNeu env Δ (renTerm ρ n1) (renTerm ρ n2) (renTerm ρ T)
  | .var hget => by
    rcases hρ _ _ hget with ⟨B, hB, heq⟩
    rw [renTerm_var, heq]; exact .var hB
  | .const hlu hlen hls => by
    rw [renTerm_const, renTerm_const, hclosed.closedTypes _ _ hlu]; exact .const hlu hlen hls
  | .app hf hred ha => by
    rw [renTerm_app, renTerm_app, renTerm_subst0]
    exact .app (defEqNeu_ren hclosed hρ hf)
      (by simpa [renTerm_pi] using parRedStar_ren hclosed.closedBodies ρ hred)
      (defEq_ren hclosed hρ ha)
  | .fst hp hred => by
    rw [renTerm_fst, renTerm_fst]
    exact .fst (defEqNeu_ren hclosed hρ hp)
      (by simpa [renTerm_sigma] using parRedStar_ren hclosed.closedBodies ρ hred)
  | .snd hp hred => by
    rw [renTerm_snd, renTerm_snd, renTerm_subst0, renTerm_fst]
    exact .snd (defEqNeu_ren hclosed hρ hp)
      (by simpa [renTerm_sigma] using parRedStar_ren hclosed.closedBodies ρ hred)
  | .uliftDown hu hv hA hx => by
    rw [renTerm_uliftDown, renTerm_uliftDown]
    exact .uliftDown hu hv (by simpa [renTerm_sort] using defEq_ren hclosed hρ hA)
      (by simpa [renTerm_ulift] using defEq_ren hclosed hρ hx)
  | .exfalso hA heq => by
    rw [renTerm_exfalso, renTerm_exfalso]
    exact .exfalso (by simpa [renTerm_sort] using hasType_ren hclosed hρ hA)
      (by simpa [renTerm_sort] using defEq_ren hclosed hρ heq)
  | .unitRec hms hm ho hsc => by
    rw [renTerm_unitRec, renTerm_unitRec, renTerm_app]
    exact .unitRec hms (by simpa [renTerm_pi, renTerm_unit, renTerm_sort] using defEq_ren hclosed hρ hm)
      (by simpa [renTerm_app, renTerm_tt] using defEq_ren hclosed hρ ho)
      (by simpa [renTerm_unit] using defEq_ren hclosed hρ hsc)
  | .emptyRec hms hm hsc => by
    rw [renTerm_emptyRec, renTerm_emptyRec, renTerm_app]
    exact .emptyRec hms (by simpa [renTerm_pi, renTerm_empty, renTerm_sort] using defEq_ren hclosed hρ hm)
      (by simpa [renTerm_empty] using defEq_ren hclosed hρ hsc)
  | .boolRec hms hm ht hf hsc => by
    rw [renTerm_boolRec, renTerm_boolRec, renTerm_app]
    exact .boolRec hms (by simpa [renTerm_pi, renTerm_bool, renTerm_sort] using defEq_ren hclosed hρ hm)
      (by simpa [renTerm_app, renTerm_btrue] using defEq_ren hclosed hρ ht)
      (by simpa [renTerm_app, renTerm_bfalse] using defEq_ren hclosed hρ hf)
      (by simpa [renTerm_bool] using defEq_ren hclosed hρ hsc)
  | .wRec hu hms hA hB hm hst hsc => by
    rw [renTerm_wRec, renTerm_wRec, renTerm_app]
    exact .wRec hu hms (by simpa [renTerm_sort] using defEq_ren hclosed hρ hA)
      (by simpa [renTerm_pi, renTerm_sort] using defEq_ren hclosed hρ hB)
      (by simpa [renTerm_pi, renTerm_wType, renTerm_sort] using defEq_ren hclosed hρ hm)
      (by simpa [renTerm_wStepType] using defEq_ren hclosed hρ hst)
      (by simpa [renTerm_wType] using defEq_ren hclosed hρ hsc)
  | .quotRec hu hms hA hR hm ho hsc => by
    rw [renTerm_quotRec, renTerm_quotRec, renTerm_app]
    exact .quotRec hu hms (by simpa [renTerm_sort] using defEq_ren hclosed hρ hA)
      (by simpa [renTerm_pi, renTerm_shift1, renTerm_sort] using defEq_ren hclosed hρ hR)
      (by simpa [renTerm_pi, renTerm_quot, renTerm_sort] using defEq_ren hclosed hρ hm)
      (by simpa [renTerm_quotOnMkType] using defEq_ren hclosed hρ ho)
      (by simpa [renTerm_quot] using defEq_ren hclosed hρ hsc)
  | .cast hu hf ht hv => by
    rw [renTerm_cast, renTerm_cast]
    exact .cast hu (by simpa [renTerm_sort] using defEq_ren hclosed hρ hf)
      (by simpa [renTerm_sort] using defEq_ren hclosed hρ ht) (defEq_ren hclosed hρ hv)

end

/-- **Context Weakening Theorem** (`Γ ⊢ t : A → B :: Γ ⊢ shift 1 t : shift 1 A`). -/
theorem hasType_weaken {env : Env} (hclosed : ClosedTyEnv env) {Γ : Ctx} {t A B : Term}
    (h : HasType env Γ t A) : HasType env (B :: Γ) (t.shift 1 0) (A.shift 1 0) := by
  have hfun : shiftRen 1 0 = (· + 1) := funext fun _ => rfl
  rw [shift_eq_renTerm, shift_eq_renTerm, hfun]
  exact hasType_ren hclosed (renCtx_shift1 Γ B) h

/-- **Definitional Equality Weakening Theorem**. -/
theorem defEq_weaken {env : Env} (hclosed : ClosedTyEnv env) {Γ : Ctx} {t1 t2 A B : Term}
    (h : DefEq env Γ t1 t2 A) : DefEq env (B :: Γ) (t1.shift 1 0) (t2.shift 1 0) (A.shift 1 0) := by
  have hfun : shiftRen 1 0 = (· + 1) := funext fun _ => rfl
  rw [shift_eq_renTerm, shift_eq_renTerm, shift_eq_renTerm, hfun]
  exact defEq_ren hclosed (renCtx_shift1 Γ B) h

-- ==================== 2. Universe Substitution Algebra & Stability ====================

private theorem mapSort_id_local (s : USort) : Term.mapSort id s = s := by
  cases s <;> rfl

theorem mapSort_levelSubst (m : List (String × Level)) (s : USort) :
    Term.mapSort (Level.subst m) s = s.subst m := by
  cases s <;> rfl

private theorem substLevels_nil (t : Term) : t.substLevels [] = t := rfl

private theorem substLevels_cons_eq (p : String × Level) (ps : List (String × Level)) (t : Term) :
    t.substLevels (p :: ps) = Term.mapTerm (fun i _ => .var i) (Level.subst (p :: ps)) 0 t := rfl

private theorem mapTerm_substLevels_depth (m : List (String × Level)) :
    ∀ (d1 d2 : Nat) (t : Term),
      Term.mapTerm (fun i _ => .var i) (Level.subst m) d1 t =
        Term.mapTerm (fun i _ => .var i) (Level.subst m) d2 t := by
  intro d1 d2 t
  induction t generalizing d1 d2 with
  | var _ => rfl
  | const _ _ => rfl
  | sort _ => rfl
  | ulift _ _ _ ih => simp [Term.mapTerm, ih d1 d2]
  | uliftMk _ _ _ _ ih1 ih2 => simp [Term.mapTerm, ih1 d1 d2, ih2 d1 d2]
  | uliftDown _ _ _ _ ih1 ih2 => simp [Term.mapTerm, ih1 d1 d2, ih2 d1 d2]
  | pi _ _ _ _ _ ih1 ih2 => simp [Term.mapTerm, ih1 d1 d2, ih2 (d1 + 1) (d2 + 1)]
  | lam _ _ _ ih1 ih2 => simp [Term.mapTerm, ih1 d1 d2, ih2 (d1 + 1) (d2 + 1)]
  | app _ _ ih1 ih2 => simp [Term.mapTerm, ih1 d1 d2, ih2 d1 d2]
  | sigma _ _ _ _ _ ih1 ih2 => simp [Term.mapTerm, ih1 d1 d2, ih2 (d1 + 1) (d2 + 1)]
  | pair _ _ _ ih1 ih2 ih3 => simp [Term.mapTerm, ih1 d1 d2, ih2 d1 d2, ih3 d1 d2]
  | fst _ ih => simp [Term.mapTerm, ih d1 d2]
  | snd _ ih => simp [Term.mapTerm, ih d1 d2]
  | unitS => rfl
  | ttS => rfl
  | emptyS => rfl
  | exfalso _ _ ih1 ih2 => simp [Term.mapTerm, ih1 d1 d2, ih2 d1 d2]
  | unit => rfl
  | tt => rfl
  | unitRec _ _ _ _ ih1 ih2 ih3 => simp [Term.mapTerm, ih1 d1 d2, ih2 d1 d2, ih3 d1 d2]
  | empty => rfl
  | emptyRec _ _ _ ih1 ih2 => simp [Term.mapTerm, ih1 d1 d2, ih2 d1 d2]
  | bool => rfl
  | btrue => rfl
  | bfalse => rfl
  | boolRec _ _ _ _ _ ih1 ih2 ih3 ih4 => simp [Term.mapTerm, ih1 d1 d2, ih2 d1 d2, ih3 d1 d2, ih4 d1 d2]
  | wType _ _ _ ih1 ih2 => simp [Term.mapTerm, ih1 d1 d2, ih2 d1 d2]
  | sup _ _ _ _ _ ih1 ih2 ih3 ih4 => simp [Term.mapTerm, ih1 d1 d2, ih2 d1 d2, ih3 d1 d2, ih4 d1 d2]
  | wRec _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 => simp [Term.mapTerm, ih1 d1 d2, ih2 d1 d2, ih3 d1 d2, ih4 d1 d2, ih5 d1 d2]
  | quot _ _ _ _ ih1 ih2 ih3 => simp [Term.mapTerm, ih1 d1 d2, ih2 d1 d2, ih3 d1 d2]
  | quotMk _ _ _ _ _ ih1 ih2 ih3 ih4 => simp [Term.mapTerm, ih1 d1 d2, ih2 d1 d2, ih3 d1 d2, ih4 d1 d2]
  | quotRec _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    simp [Term.mapTerm, ih1 d1 d2, ih2 d1 d2, ih3 d1 d2, ih4 d1 d2, ih5 d1 d2, ih6 d1 d2, ih7 d1 d2]
  | obsEq _ _ _ _ ih1 ih2 ih3 => simp [Term.mapTerm, ih1 d1 d2, ih2 d1 d2, ih3 d1 d2]
  | refl _ _ _ ih1 ih2 => simp [Term.mapTerm, ih1 d1 d2, ih2 d1 d2]
  | substS _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 => simp [Term.mapTerm, ih1 d1 d2, ih2 d1 d2, ih3 d1 d2, ih4 d1 d2, ih5 d1 d2, ih6 d1 d2]
  | cast _ _ _ _ _ ih1 ih2 ih3 ih4 => simp [Term.mapTerm, ih1 d1 d2, ih2 d1 d2, ih3 d1 d2, ih4 d1 d2]
  | castRefl _ _ _ _ ih1 ih2 ih3 => simp [Term.mapTerm, ih1 d1 d2, ih2 d1 d2, ih3 d1 d2]

theorem substLevels_shift (m : List (String × Level)) (k c : Nat) (t : Term) :
    (t.shift k c).substLevels m = (t.substLevels m).shift k c := by
  cases m with
  | nil => rfl
  | cons p ps =>
    by_cases hk : k = 0
    · subst hk; rfl
    · have hk' : (k == 0) = false := beq_false_of_ne hk
      unfold Term.shift
      simp only [hk', Bool.false_eq_true, ↓reduceIte, substLevels_cons_eq]
      have h : ∀ (d : Nat) (t : Term),
          Term.mapTerm (fun i _ => .var i) (Level.subst (p :: ps)) d
            (Term.mapTerm (fun i d' => if i ≥ c + d' then .var (i + k) else .var i) id d t) =
          Term.mapTerm (fun i d' => if i ≥ c + d' then .var (i + k) else .var i) id d
            (Term.mapTerm (fun i _ => .var i) (Level.subst (p :: ps)) d t) := by
        intro d t
        induction t generalizing d with
        | var i => dsimp only [Term.mapTerm]; split <;> rfl
        | const _ ls => simp only [Term.mapTerm, List.map_map, Function.id_comp, List.map_id]
        | sort _ => simp only [Term.mapTerm, mapSort_id_local]
        | ulift _ _ _ ih => simp only [Term.mapTerm, id_eq, ih]
        | uliftMk _ _ _ _ ih1 ih2 => simp only [Term.mapTerm, id_eq, ih1, ih2]
        | uliftDown _ _ _ _ ih1 ih2 => simp only [Term.mapTerm, id_eq, ih1, ih2]
        | pi _ _ _ _ _ ih1 ih2 => simp only [Term.mapTerm, mapSort_id_local, ih1, ih2]
        | lam _ _ _ ih1 ih2 => simp only [Term.mapTerm, ih1, ih2]
        | app _ _ ih1 ih2 => simp only [Term.mapTerm, ih1, ih2]
        | sigma _ _ _ _ _ ih1 ih2 => simp only [Term.mapTerm, mapSort_id_local, ih1, ih2]
        | pair _ _ _ ih1 ih2 ih3 => simp only [Term.mapTerm, ih1, ih2, ih3]
        | fst _ ih => simp only [Term.mapTerm, ih]
        | snd _ ih => simp only [Term.mapTerm, ih]
        | unitS => rfl
        | ttS => rfl
        | emptyS => rfl
        | exfalso _ _ ih1 ih2 => simp only [Term.mapTerm, ih1, ih2]
        | unit => rfl
        | tt => rfl
        | unitRec _ _ _ _ ih1 ih2 ih3 => simp only [Term.mapTerm, mapSort_id_local, ih1, ih2, ih3]
        | empty => rfl
        | emptyRec _ _ _ ih1 ih2 => simp only [Term.mapTerm, mapSort_id_local, ih1, ih2]
        | bool => rfl
        | btrue => rfl
        | bfalse => rfl
        | boolRec _ _ _ _ _ ih1 ih2 ih3 ih4 => simp only [Term.mapTerm, mapSort_id_local, ih1, ih2, ih3, ih4]
        | wType _ _ _ ih1 ih2 => simp only [Term.mapTerm, id_eq, ih1, ih2]
        | sup _ _ _ _ _ ih1 ih2 ih3 ih4 => simp only [Term.mapTerm, id_eq, ih1, ih2, ih3, ih4]
        | wRec _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 => simp only [Term.mapTerm, id_eq, mapSort_id_local, ih1, ih2, ih3, ih4, ih5]
        | quot _ _ _ _ ih1 ih2 ih3 => simp only [Term.mapTerm, id_eq, ih1, ih2, ih3]
        | quotMk _ _ _ _ _ ih1 ih2 ih3 ih4 => simp only [Term.mapTerm, id_eq, ih1, ih2, ih3, ih4]
        | quotRec _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
          simp only [Term.mapTerm, id_eq, mapSort_id_local, ih1, ih2, ih3, ih4, ih5, ih6, ih7]
        | obsEq _ _ _ _ ih1 ih2 ih3 => simp only [Term.mapTerm, mapSort_id_local, ih1, ih2, ih3]
        | refl _ _ _ ih1 ih2 => simp only [Term.mapTerm, mapSort_id_local, ih1, ih2]
        | substS _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 => simp only [Term.mapTerm, mapSort_id_local, ih1, ih2, ih3, ih4, ih5, ih6]
        | cast _ _ _ _ _ ih1 ih2 ih3 ih4 => simp only [Term.mapTerm, id_eq, ih1, ih2, ih3, ih4]
        | castRefl _ _ _ _ ih1 ih2 ih3 => simp only [Term.mapTerm, id_eq, ih1, ih2, ih3]
      exact h 0 t

theorem substLevels_subst (m : List (String × Level)) (k : Nat) (val t : Term) :
    (t.subst k val).substLevels m = (t.substLevels m).subst k (val.substLevels m) := by
  cases m with
  | nil => rfl
  | cons p ps =>
    unfold Term.subst
    rw [substLevels_cons_eq, substLevels_cons_eq]
    have h : ∀ (d : Nat) (t : Term),
        Term.mapTerm (fun i _ => .var i) (Level.subst (p :: ps)) d
          (Term.mapTerm (fun i d' =>
            if i == k + d' then val.shift d' 0 else if i > k + d' then .var (i - 1) else .var i) id d t) =
        Term.mapTerm (fun i d' =>
          if i == k + d' then (val.substLevels (p :: ps)).shift d' 0 else if i > k + d' then .var (i - 1) else .var i) id d
          (Term.mapTerm (fun i _ => .var i) (Level.subst (p :: ps)) d t) := by
      intro d t
      induction t generalizing d with
      | var i =>
        dsimp only [Term.mapTerm]
        split
        · rw [mapTerm_substLevels_depth (p :: ps) d 0 (val.shift d 0)]
          exact substLevels_shift (p :: ps) d 0 val
        · split <;> rfl
      | const _ ls => simp only [Term.mapTerm, List.map_map, Function.id_comp, List.map_id]
      | sort _ => simp only [Term.mapTerm, mapSort_id_local]
      | ulift _ _ _ ih => simp only [Term.mapTerm, id_eq, ih]
      | uliftMk _ _ _ _ ih1 ih2 => simp only [Term.mapTerm, id_eq, ih1, ih2]
      | uliftDown _ _ _ _ ih1 ih2 => simp only [Term.mapTerm, id_eq, ih1, ih2]
      | pi _ _ _ _ _ ih1 ih2 => simp only [Term.mapTerm, mapSort_id_local, ih1, ih2]
      | lam _ _ _ ih1 ih2 => simp only [Term.mapTerm, ih1, ih2]
      | app _ _ ih1 ih2 => simp only [Term.mapTerm, ih1, ih2]
      | sigma _ _ _ _ _ ih1 ih2 => simp only [Term.mapTerm, mapSort_id_local, ih1, ih2]
      | pair _ _ _ ih1 ih2 ih3 => simp only [Term.mapTerm, ih1, ih2, ih3]
      | fst _ ih => simp only [Term.mapTerm, ih]
      | snd _ ih => simp only [Term.mapTerm, ih]
      | unitS => rfl
      | ttS => rfl
      | emptyS => rfl
      | exfalso _ _ ih1 ih2 => simp only [Term.mapTerm, ih1, ih2]
      | unit => rfl
      | tt => rfl
      | unitRec _ _ _ _ ih1 ih2 ih3 => simp only [Term.mapTerm, mapSort_id_local, ih1, ih2, ih3]
      | empty => rfl
      | emptyRec _ _ _ ih1 ih2 => simp only [Term.mapTerm, mapSort_id_local, ih1, ih2]
      | bool => rfl
      | btrue => rfl
      | bfalse => rfl
      | boolRec _ _ _ _ _ ih1 ih2 ih3 ih4 => simp only [Term.mapTerm, mapSort_id_local, ih1, ih2, ih3, ih4]
      | wType _ _ _ ih1 ih2 => simp only [Term.mapTerm, id_eq, ih1, ih2]
      | sup _ _ _ _ _ ih1 ih2 ih3 ih4 => simp only [Term.mapTerm, id_eq, ih1, ih2, ih3, ih4]
      | wRec _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 => simp only [Term.mapTerm, id_eq, mapSort_id_local, ih1, ih2, ih3, ih4, ih5]
      | quot _ _ _ _ ih1 ih2 ih3 => simp only [Term.mapTerm, id_eq, ih1, ih2, ih3]
      | quotMk _ _ _ _ _ ih1 ih2 ih3 ih4 => simp only [Term.mapTerm, id_eq, ih1, ih2, ih3, ih4]
      | quotRec _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
        simp only [Term.mapTerm, id_eq, mapSort_id_local, ih1, ih2, ih3, ih4, ih5, ih6, ih7]
      | obsEq _ _ _ _ ih1 ih2 ih3 => simp only [Term.mapTerm, mapSort_id_local, ih1, ih2, ih3]
      | refl _ _ _ ih1 ih2 => simp only [Term.mapTerm, mapSort_id_local, ih1, ih2]
      | substS _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 => simp only [Term.mapTerm, mapSort_id_local, ih1, ih2, ih3, ih4, ih5, ih6]
      | cast _ _ _ _ _ ih1 ih2 ih3 ih4 => simp only [Term.mapTerm, id_eq, ih1, ih2, ih3, ih4]
      | castRefl _ _ _ _ ih1 ih2 ih3 => simp only [Term.mapTerm, id_eq, ih1, ih2, ih3]
    exact h 0 t

theorem substLevels_typeHeadTag? (m : List (String × Level)) {t : Term} {tag : Term.TypeHeadTag}
    (h : Term.typeHeadTag? t = some tag) : Term.typeHeadTag? (t.substLevels m) = some tag := by
  cases m with
  | nil => exact h
  | cons p ps =>
    cases t <;> simp [Term.typeHeadTag?, substLevels_cons_eq, Term.mapTerm] at h ⊢
    all_goals exact h

private theorem sl_cons_var (p : String × Level) (ps : List (String × Level)) (i : Ix) :
    (Term.var i).substLevels (p :: ps) = .var i := rfl

private theorem sl_cons_app (p : String × Level) (ps : List (String × Level)) (f a : Term) :
    (Term.app f a).substLevels (p :: ps) = .app (f.substLevels (p :: ps)) (a.substLevels (p :: ps)) := rfl

private theorem sl_cons_pair (p : String × Level) (ps : List (String × Level)) (a b s : Term) :
    (Term.pair a b s).substLevels (p :: ps) =
      .pair (a.substLevels (p :: ps)) (b.substLevels (p :: ps)) (s.substLevels (p :: ps)) := rfl

private theorem sl_cons_fst (p : String × Level) (ps : List (String × Level)) (pr : Term) :
    (Term.fst pr).substLevels (p :: ps) = .fst (pr.substLevels (p :: ps)) := rfl

private theorem sl_cons_snd (p : String × Level) (ps : List (String × Level)) (pr : Term) :
    (Term.snd pr).substLevels (p :: ps) = .snd (pr.substLevels (p :: ps)) := rfl

private theorem sl_cons_wType (p : String × Level) (ps : List (String × Level)) (u : Level) (A B : Term) :
    (Term.wType u A B).substLevels (p :: ps) =
      .wType (u.subst (p :: ps)) (A.substLevels (p :: ps)) (B.substLevels (p :: ps)) := rfl

private theorem sl_cons_sup (p : String × Level) (ps : List (String × Level)) (u : Level) (A B a f : Term) :
    (Term.sup u A B a f).substLevels (p :: ps) =
      .sup (u.subst (p :: ps)) (A.substLevels (p :: ps)) (B.substLevels (p :: ps))
        (a.substLevels (p :: ps)) (f.substLevels (p :: ps)) := rfl

private theorem sl_cons_cast (p : String × Level) (ps : List (String × Level)) (u : Level) (f t e v : Term) :
    (Term.cast u f t e v).substLevels (p :: ps) =
      .cast (u.subst (p :: ps)) (f.substLevels (p :: ps)) (t.substLevels (p :: ps))
        (e.substLevels (p :: ps)) (v.substLevels (p :: ps)) := rfl

private theorem sl_cons_quot (p : String × Level) (ps : List (String × Level)) (u : Level) (A R E : Term) :
    (Term.quot u A R E).substLevels (p :: ps) =
      .quot (u.subst (p :: ps)) (A.substLevels (p :: ps)) (R.substLevels (p :: ps)) (E.substLevels (p :: ps)) := rfl

private theorem sl_cons_quotMk (p : String × Level) (ps : List (String × Level)) (u : Level) (A R E a : Term) :
    (Term.quotMk u A R E a).substLevels (p :: ps) =
      .quotMk (u.subst (p :: ps)) (A.substLevels (p :: ps)) (R.substLevels (p :: ps))
        (E.substLevels (p :: ps)) (a.substLevels (p :: ps)) := rfl

private theorem sl_cons_sort (p : String × Level) (ps : List (String × Level)) (s : USort) :
    (Term.sort s).substLevels (p :: ps) = .sort (s.subst (p :: ps)) := by
  rw [substLevels_cons_eq]; simp only [Term.mapTerm, mapSort_levelSubst]

private theorem sl_cons_pi (p : String × Level) (ps : List (String × Level)) (nm : String) (ds cs : USort) (A B : Term) :
    (Term.pi nm ds cs A B).substLevels (p :: ps) =
      .pi nm (ds.subst (p :: ps)) (cs.subst (p :: ps)) (A.substLevels (p :: ps)) (B.substLevels (p :: ps)) := by
  rw [substLevels_cons_eq]; simp only [Term.mapTerm, mapSort_levelSubst, mapTerm_substLevels_depth (p :: ps) 1 0]; rfl

private theorem sl_cons_lam (p : String × Level) (ps : List (String × Level)) (nm : String) (A b : Term) :
    (Term.lam nm A b).substLevels (p :: ps) = .lam nm (A.substLevels (p :: ps)) (b.substLevels (p :: ps)) := by
  rw [substLevels_cons_eq]; simp only [Term.mapTerm, mapTerm_substLevels_depth (p :: ps) 1 0]; rfl

private theorem sl_cons_sigma (p : String × Level) (ps : List (String × Level)) (nm : String) (fs ss : USort) (A B : Term) :
    (Term.sigma nm fs ss A B).substLevels (p :: ps) =
      .sigma nm (fs.subst (p :: ps)) (ss.subst (p :: ps)) (A.substLevels (p :: ps)) (B.substLevels (p :: ps)) := by
  rw [substLevels_cons_eq]; simp only [Term.mapTerm, mapSort_levelSubst, mapTerm_substLevels_depth (p :: ps) 1 0]; rfl

private theorem sl_cons_obsEq (p : String × Level) (ps : List (String × Level)) (s : USort) (A l r : Term) :
    (Term.obsEq s A l r).substLevels (p :: ps) =
      .obsEq (s.subst (p :: ps)) (A.substLevels (p :: ps)) (l.substLevels (p :: ps)) (r.substLevels (p :: ps)) := by
  rw [substLevels_cons_eq]; simp only [Term.mapTerm, mapSort_levelSubst]; rfl

private theorem sl_cons_refl (p : String × Level) (ps : List (String × Level)) (s : USort) (A a : Term) :
    (Term.refl s A a).substLevels (p :: ps) =
      .refl (s.subst (p :: ps)) (A.substLevels (p :: ps)) (a.substLevels (p :: ps)) := by
  rw [substLevels_cons_eq]; simp only [Term.mapTerm, mapSort_levelSubst]; rfl

private theorem sl_cons_substS (p : String × Level) (ps : List (String × Level)) (s : USort) (A P a b e pr : Term) :
    (Term.substS s A P a b e pr).substLevels (p :: ps) =
      .substS (s.subst (p :: ps)) (A.substLevels (p :: ps)) (P.substLevels (p :: ps))
        (a.substLevels (p :: ps)) (b.substLevels (p :: ps)) (e.substLevels (p :: ps)) (pr.substLevels (p :: ps)) := by
  rw [substLevels_cons_eq]; simp only [Term.mapTerm, mapSort_levelSubst]; rfl

private theorem sl_cons_unitRec (p : String × Level) (ps : List (String × Level)) (ms : USort) (m o sc : Term) :
    (Term.unitRec ms m o sc).substLevels (p :: ps) =
      .unitRec (ms.subst (p :: ps)) (m.substLevels (p :: ps)) (o.substLevels (p :: ps)) (sc.substLevels (p :: ps)) := by
  rw [substLevels_cons_eq]; simp only [Term.mapTerm, mapSort_levelSubst]; rfl

private theorem sl_cons_emptyRec (p : String × Level) (ps : List (String × Level)) (ms : USort) (m sc : Term) :
    (Term.emptyRec ms m sc).substLevels (p :: ps) =
      .emptyRec (ms.subst (p :: ps)) (m.substLevels (p :: ps)) (sc.substLevels (p :: ps)) := by
  rw [substLevels_cons_eq]; simp only [Term.mapTerm, mapSort_levelSubst]; rfl

private theorem sl_cons_boolRec (p : String × Level) (ps : List (String × Level)) (ms : USort) (m t f sc : Term) :
    (Term.boolRec ms m t f sc).substLevels (p :: ps) =
      .boolRec (ms.subst (p :: ps)) (m.substLevels (p :: ps)) (t.substLevels (p :: ps))
        (f.substLevels (p :: ps)) (sc.substLevels (p :: ps)) := by
  rw [substLevels_cons_eq]; simp only [Term.mapTerm, mapSort_levelSubst]; rfl

private theorem sl_cons_wRec (p : String × Level) (ps : List (String × Level)) (u : Level) (A B : Term)
    (ms : USort) (m st sc : Term) :
    (Term.wRec u A B ms m st sc).substLevels (p :: ps) =
      .wRec (u.subst (p :: ps)) (A.substLevels (p :: ps)) (B.substLevels (p :: ps))
        (ms.subst (p :: ps)) (m.substLevels (p :: ps)) (st.substLevels (p :: ps)) (sc.substLevels (p :: ps)) := by
  rw [substLevels_cons_eq]; simp only [Term.mapTerm, mapSort_levelSubst]; rfl

private theorem sl_cons_quotRec (p : String × Level) (ps : List (String × Level)) (u : Level) (A R E : Term)
    (ms : USort) (m o rp sc : Term) :
    (Term.quotRec u A R E ms m o rp sc).substLevels (p :: ps) =
      .quotRec (u.subst (p :: ps)) (A.substLevels (p :: ps)) (R.substLevels (p :: ps)) (E.substLevels (p :: ps))
        (ms.subst (p :: ps)) (m.substLevels (p :: ps)) (o.substLevels (p :: ps))
        (rp.substLevels (p :: ps)) (sc.substLevels (p :: ps)) := by
  rw [substLevels_cons_eq]; simp only [Term.mapTerm, mapSort_levelSubst]; rfl

private theorem usort_eqv_subst {s1 s2 : USort} (m : List (String × Level)) (h : s1.eqv s2 = true) :
    (s1.subst m).eqv (s2.subst m) = true := by
  cases s1 <;> cases s2 <;> simp [USort.eqv, USort.subst] at h ⊢
  exact Level.eqv_subst m h

private theorem usort_isSProp_subst (m : List (String × Level)) (s : USort) :
    (s.subst m).isSProp = s.isSProp := by
  cases s <;> rfl

private theorem usort_sortOf_subst (m : List (String × Level)) (s : USort) :
    (s.sortOf).subst m = (s.subst m).sortOf := by
  cases s <;> rfl

private theorem sl_cons_transportSort (p : String × Level) (ps : List (String × Level))
    (s : USort) (f t e v : Term) :
    (Term.transportSort s f t e v).substLevels (p :: ps) =
      Term.transportSort (s.subst (p :: ps)) (f.substLevels (p :: ps))
        (t.substLevels (p :: ps)) (e.substLevels (p :: ps)) (v.substLevels (p :: ps)) := by
  cases s <;> rfl

/-- **Universe Substitution Stability of `ParRed Env.empty`**:
    parallel reduction (including ALL value-level & type-level OTT rules!) commutes with
    universe parameter instantiation `Term.substLevels m`. -/
theorem parRed_substLevels (m : List (String × Level)) {t t' : Term} (h : ParRed Env.empty t t') :
    ParRed Env.empty (t.substLevels m) (t'.substLevels m) := by
  cases m with
  | nil => exact h
  | cons p ps =>
    induction h with
    | var i => exact .var i
    | const n ls => exact .const n (ls.map (Level.subst (p :: ps)))
    | delta hlu => simp [Env.empty, Env.lookup] at hlu
    | sort s => rw [sl_cons_sort]; exact .sort (s.subst (p :: ps))
    | ulift _ ih => exact .ulift ih
    | uliftMk _ _ ih1 ih2 => exact .uliftMk ih1 ih2
    | uliftDown _ _ ih1 ih2 => exact .uliftDown ih1 ih2
    | betaULift _ ih => exact .betaULift ih
    | pi _ _ ih1 ih2 => rw [sl_cons_pi, sl_cons_pi]; exact .pi ih1 ih2
    | lam _ _ ih1 ih2 => rw [sl_cons_lam, sl_cons_lam]; exact .lam ih1 ih2
    | app _ _ ih1 ih2 => exact .app ih1 ih2
    | betaPi _ _ ih1 ih2 =>
      rw [sl_cons_app, sl_cons_lam, substLevels_subst]
      exact .betaPi ih1 ih2
    | sigma _ _ ih1 ih2 => rw [sl_cons_sigma, sl_cons_sigma]; exact .sigma ih1 ih2
    | pair _ _ _ ih1 ih2 ih3 => exact .pair ih1 ih2 ih3
    | fst _ ih => exact .fst ih
    | betaFst _ ih => exact .betaFst ih
    | snd _ ih => exact .snd ih
    | betaSnd _ ih => exact .betaSnd ih
    | unitS => exact .unitS
    | ttS => exact .ttS
    | emptyS => exact .emptyS
    | exfalso _ _ ih1 ih2 => exact .exfalso ih1 ih2
    | unit => exact .unit
    | tt => exact .tt
    | unitRec _ _ _ ih1 ih2 ih3 => rw [sl_cons_unitRec, sl_cons_unitRec]; exact .unitRec ih1 ih2 ih3
    | betaUnitRec _ ih => rw [sl_cons_unitRec]; exact .betaUnitRec ih
    | empty => exact .empty
    | emptyRec _ _ ih1 ih2 => rw [sl_cons_emptyRec, sl_cons_emptyRec]; exact .emptyRec ih1 ih2
    | bool => exact .bool
    | btrue => exact .btrue
    | bfalse => exact .bfalse
    | boolRec _ _ _ _ ih1 ih2 ih3 ih4 => rw [sl_cons_boolRec, sl_cons_boolRec]; exact .boolRec ih1 ih2 ih3 ih4
    | betaBoolTrue _ ih => rw [sl_cons_boolRec]; exact .betaBoolTrue ih
    | betaBoolFalse _ ih => rw [sl_cons_boolRec]; exact .betaBoolFalse ih
    | wType _ _ ih1 ih2 => exact .wType ih1 ih2
    | sup _ _ _ _ ih1 ih2 ih3 ih4 => exact .sup ih1 ih2 ih3 ih4
    | wRec _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 => rw [sl_cons_wRec, sl_cons_wRec]; exact .wRec ih1 ih2 ih3 ih4 ih5
    | betaWRec _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      rw [sl_cons_wRec]
      have hrhs : ∀ u A B ms mo st a f,
          (Term.wRecSupRHS u A B ms mo st a f).substLevels (p :: ps) =
            Term.wRecSupRHS (u.subst (p :: ps)) (A.substLevels (p :: ps)) (B.substLevels (p :: ps))
              (ms.subst (p :: ps)) (mo.substLevels (p :: ps)) (st.substLevels (p :: ps))
              (a.substLevels (p :: ps)) (f.substLevels (p :: ps)) := by
        intros; unfold Term.wRecSupRHS
        simp only [sl_cons_app, sl_cons_lam, sl_cons_wRec, sl_cons_var, substLevels_shift]
      rw [hrhs]
      exact .betaWRec ih1 ih2 ih3 ih4 ih5 ih6
    | quot _ _ _ ih1 ih2 ih3 => exact .quot ih1 ih2 ih3
    | quotMk _ _ _ _ ih1 ih2 ih3 ih4 => exact .quotMk ih1 ih2 ih3 ih4
    | quotRec _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
      rw [sl_cons_quotRec, sl_cons_quotRec]; exact .quotRec ih1 ih2 ih3 ih4 ih5 ih6 ih7
    | betaQuotRec _ _ ih1 ih2 => rw [sl_cons_quotRec]; exact .betaQuotRec ih1 ih2
    | obsEq _ _ _ ih1 ih2 ih3 => rw [sl_cons_obsEq, sl_cons_obsEq]; exact .obsEq ih1 ih2 ih3
    | obsEqSProp _ _ _ => rw [sl_cons_obsEq]; exact .obsEqSProp _ _ _
    | obsEqPropExt hu _ _ ih1 ih2 =>
      rw [sl_cons_obsEq, sl_cons_sort]
      have hrhs : ∀ P Q, (Term.andS (Term.impS P Q) (Term.impS Q P)).substLevels (p :: ps) =
          Term.andS (Term.impS (P.substLevels (p :: ps)) (Q.substLevels (p :: ps)))
            (Term.impS (Q.substLevels (p :: ps)) (P.substLevels (p :: ps))) := by
        intros; unfold Term.andS Term.impS
        rw [sl_cons_sigma, substLevels_shift, sl_cons_pi, sl_cons_pi, substLevels_shift, substLevels_shift]; rfl
      rw [hrhs]
      exact .obsEqPropExt (Level.eqv_subst (p :: ps) hu) ih1 ih2
    | obsEqULiftVal _ _ _ ih1 ih2 ih3 =>
      rw [sl_cons_obsEq, sl_cons_obsEq]; exact .obsEqULiftVal ih1 ih2 ih3
    | obsEqPiVal hcs _ _ _ _ ih1 ih2 ih3 ih4 =>
      rw [sl_cons_obsEq, sl_cons_pi]
      have hrhs : ∀ nm ds cs A B f g,
          (Term.obsEqPiValRHS nm ds cs A B f g).substLevels (p :: ps) =
            Term.obsEqPiValRHS nm (ds.subst (p :: ps)) (cs.subst (p :: ps)) (A.substLevels (p :: ps))
              (B.substLevels (p :: ps)) (f.substLevels (p :: ps)) (g.substLevels (p :: ps)) := by
        intros; unfold Term.obsEqPiValRHS
        simp only [sl_cons_pi, sl_cons_obsEq, sl_cons_app, sl_cons_var, substLevels_shift]; rfl
      rw [hrhs]
      exact .obsEqPiVal (by rw [usort_isSProp_subst]; exact hcs) ih1 ih2 ih3 ih4
    | obsEqSigmaVal hfs _ _ _ _ ih1 ih2 ih3 ih4 =>
      rw [sl_cons_obsEq, sl_cons_sigma]
      have hrhs : ∀ fs ss A B pr q,
          (Term.obsEqSigmaValRHS fs ss A B pr q).substLevels (p :: ps) =
            Term.obsEqSigmaValRHS (fs.subst (p :: ps)) (ss.subst (p :: ps)) (A.substLevels (p :: ps))
              (B.substLevels (p :: ps)) (pr.substLevels (p :: ps)) (q.substLevels (p :: ps)) := by
        intro fs ss A B pr q; unfold Term.obsEqSigmaValRHS Term.obsCongFam
        cases ss with
        | sprop => rw [sl_cons_obsEq]; rfl
        | type su =>
          dsimp only [USort.subst]
          simp only [sl_cons_sigma, sl_cons_obsEq, sl_cons_cast, sl_cons_substS, sl_cons_lam,
            sl_cons_refl, sl_cons_sort, sl_cons_fst, sl_cons_snd, sl_cons_var,
            substLevels_shift, substLevels_subst, usort_sortOf_subst]
          rfl
      rw [hrhs]
      exact .obsEqSigmaVal (by simp only [usort_isSProp_subst]; exact hfs) ih1 ih2 ih3 ih4
    | obsEqUnitVal _ _ => rw [sl_cons_obsEq]; exact .obsEqUnitVal _ _
    | obsEqEmptyVal _ _ => rw [sl_cons_obsEq]; exact .obsEqEmptyVal _ _
    | obsEqBoolTT => rw [sl_cons_obsEq]; exact .obsEqBoolTT
    | obsEqBoolFF => rw [sl_cons_obsEq]; exact .obsEqBoolFF
    | obsEqBoolTF => rw [sl_cons_obsEq]; exact .obsEqBoolTF
    | obsEqBoolFT => rw [sl_cons_obsEq]; exact .obsEqBoolFT
    | obsEqWVal _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      rw [sl_cons_obsEq]
      have hrhs : ∀ u A B a1 f1 a2 f2,
          (Term.obsEqWValRHS u A B a1 f1 a2 f2).substLevels (p :: ps) =
            Term.obsEqWValRHS (u.subst (p :: ps)) (A.substLevels (p :: ps)) (B.substLevels (p :: ps))
              (a1.substLevels (p :: ps)) (f1.substLevels (p :: ps)) (a2.substLevels (p :: ps)) (f2.substLevels (p :: ps)) := by
        intros; unfold Term.obsEqWValRHS Term.obsCongFam
        simp only [sl_cons_sigma, sl_cons_obsEq, sl_cons_pi, sl_cons_app, sl_cons_wType,
          sl_cons_cast, sl_cons_substS, sl_cons_lam, sl_cons_refl, sl_cons_sort, sl_cons_var,
          substLevels_shift, substLevels_subst, usort_sortOf_subst]
        rfl
      rw [hrhs]
      exact .obsEqWVal ih1 ih2 ih3 ih4 ih5 ih6
    | obsEqQuotVal _ _ _ ih1 ih2 ih3 => rw [sl_cons_obsEq]; exact .obsEqQuotVal ih1 ih2 ih3
    | obsEqSortEq hlu hd =>
      rw [sl_cons_obsEq, sl_cons_sort, sl_cons_sort, sl_cons_sort]
      exact .obsEqSortEq (Level.eqv_subst (p :: ps) hlu) (USort.decideEq_equal_subst (p :: ps) hd)
    | obsEqSortDisj hlu hd =>
      rw [sl_cons_obsEq, sl_cons_sort, sl_cons_sort, sl_cons_sort]
      exact .obsEqSortDisj (Level.eqv_subst (p :: ps) hlu) (USort.decideEq_disjoint_subst (p :: ps) hd)
    | obsEqUnitTy hlu => rw [sl_cons_obsEq, sl_cons_sort]; exact .obsEqUnitTy (Level.eqv_subst (p :: ps) hlu)
    | obsEqEmptyTy hlu => rw [sl_cons_obsEq, sl_cons_sort]; exact .obsEqEmptyTy (Level.eqv_subst (p :: ps) hlu)
    | obsEqBoolTy hlu => rw [sl_cons_obsEq, sl_cons_sort]; exact .obsEqBoolTy (Level.eqv_subst (p :: ps) hlu)
    | obsEqULiftTyEq hlu hu hv _ _ ih1 ih2 =>
      rw [sl_cons_obsEq, sl_cons_sort, sl_cons_obsEq, sl_cons_sort]
      exact .obsEqULiftTyEq (Level.eqv_subst (p :: ps) hlu) (Level.decideEq_equal_subst (p :: ps) hu)
        (Level.decideEq_equal_subst (p :: ps) hv) ih1 ih2
    | obsEqULiftTyDisj hlu hd =>
      rw [sl_cons_obsEq, sl_cons_sort]
      exact .obsEqULiftTyDisj (Level.eqv_subst (p :: ps) hlu)
        (hd.imp (Level.decideEq_disjoint_subst (p :: ps)) (Level.decideEq_disjoint_subst (p :: ps)))
    | obsEqPiTyEq hlu hd hc _ _ _ _ ih1 ih2 ih3 ih4 =>
      rw [sl_cons_obsEq, sl_cons_sort, sl_cons_pi, sl_cons_pi]
      have hrhs : ∀ ds cs A1 B1 A2 B2,
          (Term.obsEqPiTyRHS ds cs A1 B1 A2 B2).substLevels (p :: ps) =
            Term.obsEqPiTyRHS (ds.subst (p :: ps)) (cs.subst (p :: ps)) (A1.substLevels (p :: ps))
              (B1.substLevels (p :: ps)) (A2.substLevels (p :: ps)) (B2.substLevels (p :: ps)) := by
        intros; unfold Term.obsEqPiTyRHS
        simp only [sl_cons_sigma, sl_cons_obsEq, sl_cons_sort, sl_cons_pi, sl_cons_var,
          substLevels_shift, substLevels_subst, usort_sortOf_subst, sl_cons_transportSort]
        rfl
      rw [hrhs]
      exact .obsEqPiTyEq (Level.eqv_subst (p :: ps) hlu) (USort.decideEq_equal_subst (p :: ps) hd)
        (USort.decideEq_equal_subst (p :: ps) hc) ih1 ih2 ih3 ih4
    | obsEqPiTyDisj hlu hd =>
      rw [sl_cons_obsEq, sl_cons_sort, sl_cons_pi, sl_cons_pi]
      exact .obsEqPiTyDisj (Level.eqv_subst (p :: ps) hlu)
        (hd.imp (USort.decideEq_disjoint_subst (p :: ps)) (USort.decideEq_disjoint_subst (p :: ps)))
    | obsEqSigmaTyEq hlu hf hs _ _ _ _ ih1 ih2 ih3 ih4 =>
      rw [sl_cons_obsEq, sl_cons_sort, sl_cons_sigma, sl_cons_sigma]
      have hrhs : ∀ fs ss A1 B1 A2 B2,
          (Term.obsEqSigmaTyRHS fs ss A1 B1 A2 B2).substLevels (p :: ps) =
            Term.obsEqSigmaTyRHS (fs.subst (p :: ps)) (ss.subst (p :: ps)) (A1.substLevels (p :: ps))
              (B1.substLevels (p :: ps)) (A2.substLevels (p :: ps)) (B2.substLevels (p :: ps)) := by
        intros; unfold Term.obsEqSigmaTyRHS
        simp only [sl_cons_sigma, sl_cons_obsEq, sl_cons_sort, sl_cons_pi, sl_cons_var,
          substLevels_shift, substLevels_subst, usort_sortOf_subst, sl_cons_transportSort]
        rfl
      rw [hrhs]
      exact .obsEqSigmaTyEq (Level.eqv_subst (p :: ps) hlu) (USort.decideEq_equal_subst (p :: ps) hf)
        (USort.decideEq_equal_subst (p :: ps) hs) ih1 ih2 ih3 ih4
    | obsEqSigmaTyDisj hlu hd =>
      rw [sl_cons_obsEq, sl_cons_sort, sl_cons_sigma, sl_cons_sigma]
      exact .obsEqSigmaTyDisj (Level.eqv_subst (p :: ps) hlu)
        (hd.imp (USort.decideEq_disjoint_subst (p :: ps)) (USort.decideEq_disjoint_subst (p :: ps)))
    | obsEqWTyEq hlu hu _ _ _ _ ih1 ih2 ih3 ih4 =>
      rw [sl_cons_obsEq, sl_cons_sort]
      have hrhs : ∀ u1 A1 B1 A2 B2,
          (Term.obsEqWTyRHS u1 A1 B1 A2 B2).substLevels (p :: ps) =
            Term.obsEqWTyRHS (u1.subst (p :: ps)) (A1.substLevels (p :: ps)) (B1.substLevels (p :: ps))
              (A2.substLevels (p :: ps)) (B2.substLevels (p :: ps)) := by
        intros; unfold Term.obsEqWTyRHS
        simp only [sl_cons_sigma, sl_cons_obsEq, sl_cons_sort, sl_cons_pi, sl_cons_app,
          sl_cons_cast, sl_cons_var, substLevels_shift]
        rfl
      rw [hrhs]
      exact .obsEqWTyEq (Level.eqv_subst (p :: ps) hlu) (Level.decideEq_equal_subst (p :: ps) hu) ih1 ih2 ih3 ih4
    | obsEqWTyDisj hlu hu =>
      rw [sl_cons_obsEq, sl_cons_sort]
      exact .obsEqWTyDisj (Level.eqv_subst (p :: ps) hlu) (Level.decideEq_disjoint_subst (p :: ps) hu)
    | obsEqQuotTyEq hlu hu _ _ _ _ ih1 ih2 ih3 ih4 =>
      rw [sl_cons_obsEq, sl_cons_sort]
      have hrhs : ∀ u1 A1 R1 A2 R2,
          (Term.obsEqQuotTyRHS u1 A1 R1 A2 R2).substLevels (p :: ps) =
            Term.obsEqQuotTyRHS (u1.subst (p :: ps)) (A1.substLevels (p :: ps)) (R1.substLevels (p :: ps))
              (A2.substLevels (p :: ps)) (R2.substLevels (p :: ps)) := by
        intros; unfold Term.obsEqQuotTyRHS
        simp only [sl_cons_sigma, sl_cons_obsEq, sl_cons_sort, sl_cons_pi, sl_cons_app,
          sl_cons_cast, sl_cons_var, substLevels_shift]
        rfl
      rw [hrhs]
      exact .obsEqQuotTyEq (Level.eqv_subst (p :: ps) hlu) (Level.decideEq_equal_subst (p :: ps) hu) ih1 ih2 ih3 ih4
    | obsEqQuotTyDisj hlu hu =>
      rw [sl_cons_obsEq, sl_cons_sort]
      exact .obsEqQuotTyDisj (Level.eqv_subst (p :: ps) hlu) (Level.decideEq_disjoint_subst (p :: ps) hu)
    | obsEqTyDisj hlu ht1 ht2 hne =>
      rw [sl_cons_obsEq, sl_cons_sort]
      exact .obsEqTyDisj (Level.eqv_subst (p :: ps) hlu) (substLevels_typeHeadTag? (p :: ps) ht1)
        (substLevels_typeHeadTag? (p :: ps) ht2) hne
    | refl _ _ ih1 ih2 => rw [sl_cons_refl, sl_cons_refl]; exact .refl ih1 ih2
    | substS _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      rw [sl_cons_substS, sl_cons_substS]; exact .substS ih1 ih2 ih3 ih4 ih5 ih6
    | cast _ _ _ _ ih1 ih2 ih3 ih4 => exact .cast ih1 ih2 ih3 ih4
    | castSort hs _ ih => rw [sl_cons_cast, sl_cons_sort, sl_cons_sort]; exact .castSort (usort_eqv_subst (p :: ps) hs) ih
    | castUnit _ ih => exact .castUnit ih
    | castEmpty _ ih => exact .castEmpty ih
    | castBool _ ih => exact .castBool ih
    | castULift hu hv _ _ _ _ ih1 ih2 ih3 ih4 =>
      exact .castULift (Level.eqv_subst (p :: ps) hu) (Level.eqv_subst (p :: ps) hv) ih1 ih2 ih3 ih4
    | castPi hd hc _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      rw [sl_cons_cast, sl_cons_pi, sl_cons_pi]
      have hrhs : ∀ nm ds cs A1 B1 A2 B2 e f,
          (Term.castPiRHS nm ds cs A1 B1 A2 B2 e f).substLevels (p :: ps) =
            Term.castPiRHS nm (ds.subst (p :: ps)) (cs.subst (p :: ps)) (A1.substLevels (p :: ps))
              (B1.substLevels (p :: ps)) (A2.substLevels (p :: ps)) (B2.substLevels (p :: ps))
              (e.substLevels (p :: ps)) (f.substLevels (p :: ps)) := by
        intros; unfold Term.castPiRHS
        simp only [sl_cons_lam, sl_cons_transportSort, sl_cons_app, sl_cons_fst, sl_cons_snd,
          sl_cons_var, substLevels_subst, substLevels_shift]
      rw [hrhs]
      exact .castPi (usort_eqv_subst (p :: ps) hd) (usort_eqv_subst (p :: ps) hc) ih1 ih2 ih3 ih4 ih5 ih6
    | castSigma hf hs _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      rw [sl_cons_cast, sl_cons_sigma, sl_cons_sigma]
      have hrhs : ∀ nm fs ss A1 B1 A2 B2 e pr,
          (Term.castSigmaRHS nm fs ss A1 B1 A2 B2 e pr).substLevels (p :: ps) =
            Term.castSigmaRHS nm (fs.subst (p :: ps)) (ss.subst (p :: ps)) (A1.substLevels (p :: ps))
              (B1.substLevels (p :: ps)) (A2.substLevels (p :: ps)) (B2.substLevels (p :: ps))
              (e.substLevels (p :: ps)) (pr.substLevels (p :: ps)) := by
        intros; unfold Term.castSigmaRHS
        simp only [sl_cons_pair, sl_cons_sigma, sl_cons_transportSort, sl_cons_app, sl_cons_fst,
          sl_cons_snd, substLevels_subst]
      rw [hrhs]
      exact .castSigma (usort_eqv_subst (p :: ps) hf) (usort_eqv_subst (p :: ps) hs) ih1 ih2 ih3 ih4 ih5 ih6
    | castW hu _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
      have hrhs : ∀ u u1 u2 A1 B1 A2 B2 e a f,
          (Term.castWRHS u u1 u2 A1 B1 A2 B2 e a f).substLevels (p :: ps) =
            Term.castWRHS (u.subst (p :: ps)) (u1.subst (p :: ps)) (u2.subst (p :: ps))
              (A1.substLevels (p :: ps)) (B1.substLevels (p :: ps)) (A2.substLevels (p :: ps))
              (B2.substLevels (p :: ps)) (e.substLevels (p :: ps)) (a.substLevels (p :: ps)) (f.substLevels (p :: ps)) := by
        intros; unfold Term.castWRHS
        simp only [sl_cons_sup, sl_cons_lam, sl_cons_cast, sl_cons_wType, sl_cons_app,
          sl_cons_fst, sl_cons_snd, sl_cons_var, substLevels_shift]
      rw [hrhs]
      exact .castW (Level.eqv_subst (p :: ps) hu) ih1 ih2 ih3 ih4 ih5 ih6 ih7
    | castQuot hu _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      exact .castQuot (Level.eqv_subst (p :: ps) hu) ih1 ih2 ih3 ih4 ih5 ih6
    | castRefl _ _ _ ih1 ih2 ih3 => exact .castRefl ih1 ih2 ih3

theorem parRedStar_substLevels (m : List (String × Level)) {t t' : Term}
    (h : ParRedStar Env.empty t t') : ParRedStar Env.empty (t.substLevels m) (t'.substLevels m) := by
  induction h with
  | refl _ => exact .refl _
  | step hab _ ih => exact .step (parRed_substLevels m hab) ih

-- ==================== 3. Canonical Head & OTT Discrimination Corollaries ====================

/-- Distinct sorts are never joinable under `ParRedStar env`. -/
theorem parRedStar_sort_inj {env : Env} {s1 s2 w : Term} {u1 u2 : USort}
    (h1 : s1 = .sort u1) (h2 : s2 = .sort u2)
    (hr1 : ParRedStar env s1 w) (hr2 : ParRedStar env s2 w) : u1 = u2 := by
  subst h1; subst h2
  have e1 := parRedStar_sort hr1
  have e2 := parRedStar_sort hr2
  rw [e1] at e2; injection e2

/-- `obsEq (Type 0) Bool true false` reduces to `emptyS` and is never joinable with `unitS`. -/
theorem obsEq_bool_disj_not_unitS {env : Env} (hclosed : ClosedEnv env) :
    ¬ (∃ w, ParRedStar env (.obsEq .type0 .bool .btrue .bfalse) w ∧ ParRedStar env .unitS w) := by
  rintro ⟨w, h1, h2⟩
  have h1' : ParRedStar env (.obsEq .type0 .bool .btrue .bfalse) .emptyS := parRedStar_single .obsEqBoolTF
  rcases parRedStar_confluence hclosed h1 h1' with ⟨w2, hww2, hew2⟩
  have e1 := parRedStar_unitS (parRedStar_trans h2 hww2)
  have e2 := parRedStar_emptyS hew2
  rw [e1] at e2; cases e2

/-- `obsEq (Type 1) (Type 0) Bool Unit` reduces to `emptyS` and is never joinable with `unitS`. -/
theorem obsEq_ty_disj_not_unitS {env : Env} (hclosed : ClosedEnv env) :
    ¬ (∃ w, ParRedStar env (.obsEq (.type (.succ .zero)) (.sort .type0) .bool .unit) w ∧
            ParRedStar env .unitS w) := by
  rintro ⟨w, h1, h2⟩
  have h1' : ParRedStar env (.obsEq (.type (.succ .zero)) (.sort .type0) .bool .unit) .emptyS :=
    parRedStar_single (.obsEqTyDisj (Level.eqv_refl _) rfl rfl (by decide))
  rcases parRedStar_confluence hclosed h1 h1' with ⟨w2, hww2, hew2⟩
  have e1 := parRedStar_unitS (parRedStar_trans h2 hww2)
  have e2 := parRedStar_emptyS hew2
  rw [e1] at e2; cases e2

end Aletheia.Proofs
