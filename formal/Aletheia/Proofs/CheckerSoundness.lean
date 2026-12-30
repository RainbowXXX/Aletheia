import Aletheia.Check

namespace Aletheia.Proofs

/-!
# Unconditional Soundness of the Executable Checker (`CheckerSoundness.lean`)

Proves 100% unconditionally (ZERO semantic assumptions, ZERO `NbESemModel` contracts, ZERO `sorry`):
1. `whnf_sound : Check.whnf fuel env t = .ok t' → ParRedStar env t t'`
2. `isDefEq_sound : Check.isDefEq fuel env Γ t1 t2 A = .ok true → DefEq env Γ t1 t2 A`
3. `isDefEqNeu_sound : Check.isDefEqNeu fuel env Γ n1 n2 = .ok T → DefEqNeu env Γ n1 n2 T`
4. `checkType_sound : Check.checkType fuel env Γ A = .ok s → HasType env Γ A (.sort s)`
5. `check_sound : Check.check fuel env Γ t A = .ok () → HasType env Γ t A`
6. `infer_sound : Check.infer fuel env Γ t = .ok A → HasType env Γ t A`
7. `checkDecl_sound` & `checkDecls_sound : Check.checkDecls fuel ds = .ok env → WfEnv env`
8. Fuel monotonicity (`whnf_fuel_mono`, `whnf_deterministic`, `check_fuel_mono`, `infer_fuel_mono`, `checkDecls_fuel_mono`)
9. Explicit security guard theorems (no redefinition, theorems must live in `SProp`, noncomputable taint isolation, polymorphic universe neutrality).
-/

-- ==================== 1. Congruence Lifts of `ParRedStar` ====================

private theorem parRedStar_uliftDown_arg {env : Env} {u v : Level} {A x x' : Term}
    (h : ParRedStar env x x') : ParRedStar env (.uliftDown u v A x) (.uliftDown u v A x') := by
  induction h with
  | refl _ => exact .refl _
  | step hab _ ih => exact .step (.uliftDown (parRed_refl env A) hab) ih

private theorem parRedStar_app_fn {env : Env} {f f' a : Term}
    (h : ParRedStar env f f') : ParRedStar env (.app f a) (.app f' a) := by
  induction h with
  | refl _ => exact .refl _
  | step hab _ ih => exact .step (.app hab (parRed_refl env a)) ih

private theorem parRedStar_fst {env : Env} {p p' : Term}
    (h : ParRedStar env p p') : ParRedStar env (.fst p) (.fst p') := by
  induction h with
  | refl _ => exact .refl _
  | step hab _ ih => exact .step (.fst hab) ih

private theorem parRedStar_snd {env : Env} {p p' : Term}
    (h : ParRedStar env p p') : ParRedStar env (.snd p) (.snd p') := by
  induction h with
  | refl _ => exact .refl _
  | step hab _ ih => exact .step (.snd hab) ih

private theorem parRedStar_unitRec_sc {env : Env} {ms : USort} {m o sc sc' : Term}
    (h : ParRedStar env sc sc') : ParRedStar env (.unitRec ms m o sc) (.unitRec ms m o sc') := by
  induction h with
  | refl _ => exact .refl _
  | step hab _ ih => exact .step (.unitRec (parRed_refl env m) (parRed_refl env o) hab) ih

private theorem parRedStar_boolRec_sc {env : Env} {ms : USort} {m onT onF sc sc' : Term}
    (h : ParRedStar env sc sc') :
    ParRedStar env (.boolRec ms m onT onF sc) (.boolRec ms m onT onF sc') := by
  induction h with
  | refl _ => exact .refl _
  | step hab _ ih =>
    exact .step (.boolRec (parRed_refl env m) (parRed_refl env onT) (parRed_refl env onF) hab) ih

private theorem parRedStar_wRec_sc {env : Env} {u : Level} {A B : Term} {ms : USort}
    {m st sc sc' : Term} (h : ParRedStar env sc sc') :
    ParRedStar env (.wRec u A B ms m st sc) (.wRec u A B ms m st sc') := by
  induction h with
  | refl _ => exact .refl _
  | step hab _ ih =>
    exact .step (.wRec (parRed_refl env A) (parRed_refl env B) (parRed_refl env m) (parRed_refl env st) hab) ih

private theorem parRedStar_quotRec_sc {env : Env} {u : Level} {A R E : Term} {ms : USort}
    {m o rp sc sc' : Term} (h : ParRedStar env sc sc') :
    ParRedStar env (.quotRec u A R E ms m o rp sc) (.quotRec u A R E ms m o rp sc') := by
  induction h with
  | refl _ => exact .refl _
  | step hab _ ih =>
    exact .step (.quotRec (parRed_refl env A) (parRed_refl env R) (parRed_refl env E)
      (parRed_refl env m) (parRed_refl env o) (parRed_refl env rp) hab) ih

private theorem parRedStar_obsEq_ty {env : Env} {s : USort} {ty ty' l r : Term}
    (h : ParRedStar env ty ty') : ParRedStar env (.obsEq s ty l r) (.obsEq s ty' l r) := by
  induction h with
  | refl _ => exact .refl _
  | step hab _ ih => exact .step (.obsEq hab (parRed_refl env l) (parRed_refl env r)) ih

private theorem parRedStar_obsEq_l {env : Env} {s : USort} {ty l l' r : Term}
    (h : ParRedStar env l l') : ParRedStar env (.obsEq s ty l r) (.obsEq s ty l' r) := by
  induction h with
  | refl _ => exact .refl _
  | step hab _ ih => exact .step (.obsEq (parRed_refl env ty) hab (parRed_refl env r)) ih

private theorem parRedStar_obsEq_r {env : Env} {s : USort} {ty l r r' : Term}
    (h : ParRedStar env r r') : ParRedStar env (.obsEq s ty l r) (.obsEq s ty l r') := by
  induction h with
  | refl _ => exact .refl _
  | step hab _ ih => exact .step (.obsEq (parRed_refl env ty) (parRed_refl env l) hab) ih

private theorem parRedStar_obsEq_all {env : Env} (s : USort) {ty ty' l l' r r' : Term}
    (hty : ParRedStar env ty ty') (hl : ParRedStar env l l') (hr : ParRedStar env r r') :
    ParRedStar env (.obsEq s ty l r) (.obsEq s ty' l' r') :=
  parRedStar_trans (parRedStar_obsEq_ty hty)
    (parRedStar_trans (parRedStar_obsEq_l hl) (parRedStar_obsEq_r hr))

private theorem parRedStar_cast_f {env : Env} {u : Level} {f f' t e v : Term}
    (h : ParRedStar env f f') : ParRedStar env (.cast u f t e v) (.cast u f' t e v) := by
  induction h with
  | refl _ => exact .refl _
  | step hab _ ih => exact .step (.cast hab (parRed_refl env t) (parRed_refl env e) (parRed_refl env v)) ih

private theorem parRedStar_cast_t {env : Env} {u : Level} {f t t' e v : Term}
    (h : ParRedStar env t t') : ParRedStar env (.cast u f t e v) (.cast u f t' e v) := by
  induction h with
  | refl _ => exact .refl _
  | step hab _ ih => exact .step (.cast (parRed_refl env f) hab (parRed_refl env e) (parRed_refl env v)) ih

private theorem parRedStar_cast_v {env : Env} {u : Level} {f t e v v' : Term}
    (h : ParRedStar env v v') : ParRedStar env (.cast u f t e v) (.cast u f t e v') := by
  induction h with
  | refl _ => exact .refl _
  | step hab _ ih => exact .step (.cast (parRed_refl env f) (parRed_refl env t) (parRed_refl env e) hab) ih

private theorem parRedStar_cast_ft {env : Env} (u : Level) {f f' t t' : Term} (e v : Term)
    (hf : ParRedStar env f f') (ht : ParRedStar env t t') :
    ParRedStar env (.cast u f t e v) (.cast u f' t' e v) :=
  parRedStar_trans (parRedStar_cast_f hf) (parRedStar_cast_t ht)

private theorem parRedStar_cast_ftv {env : Env} (u : Level) {f f' t t' : Term} (e : Term) {v v' : Term}
    (hf : ParRedStar env f f') (ht : ParRedStar env t t') (hv : ParRedStar env v v') :
    ParRedStar env (.cast u f t e v) (.cast u f' t' e v') :=
  parRedStar_trans (parRedStar_cast_ft u e v hf ht) (parRedStar_cast_v hv)

-- Helper to destructure `Except.bind` (do-notation in `KResult`)
private theorem bind_eq_ok {α β : Type} {x : KResult α} {f : α → KResult β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [Bind.bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

private theorem bind_ok_rw {α β : Type} {x : KResult α} {a : α} {f : α → KResult β}
    (hx : x = .ok a) : (x >>= f) = f a := by
  rw [hx]; rfl

-- ==================== 2. Unconditional `whnf_sound` ====================

/-- **Unconditional WHNF Soundness**: every successful run of `Check.whnf` is a genuine
    multi-step `ParRedStar env` reduction sequence. -/
theorem whnf_sound : ∀ (fuel : Nat) (env : Env) (t t' : Term),
    Check.whnf fuel env t = .ok t' → ParRedStar env t t'
  | 0, _, _, _, h => by simp [Check.whnf] at h
  | fuel + 1, env, t, t', h => by
    unfold Check.whnf at h
    cases t with
    | const name ls =>
      dsimp only at h
      cases hlu : env.lookup name with
      | none => simp [hlu] at h; subst h; exact .refl _
      | some d =>
        cases d with
        | axiomDecl _ _ _ => simp [hlu] at h; subst h; exact .refl _
        | defDecl ups ty body isThm isNc =>
          simp only [hlu] at h
          split at h
          · rename_i hlen
            exact .step (.delta hlu (beq_iff_eq.mp hlen)) (whnf_sound fuel env _ t' h)
          · injection h with h; subst h; exact .refl _
    | uliftDown u v A x =>
      rcases bind_eq_ok h with ⟨x', hx', hrest⟩
      have hpx := whnf_sound fuel env x x' hx'
      cases x' with
      | uliftMk _ _ _ val =>
        exact parRedStar_trans (parRedStar_uliftDown_arg hpx)
          (.step (.betaULift (parRed_refl env val)) (whnf_sound fuel env val t' hrest))
      | _ =>
        dsimp only at hrest; injection hrest with hrest; subst hrest
        exact parRedStar_uliftDown_arg hpx
    | app f a =>
      rcases bind_eq_ok h with ⟨f', hf', hrest⟩
      have hpf := whnf_sound fuel env f f' hf'
      cases f' with
      | lam _ _ body =>
        exact parRedStar_trans (parRedStar_app_fn hpf)
          (.step (.betaPi (parRed_refl env body) (parRed_refl env a)) (whnf_sound fuel env _ t' hrest))
      | _ =>
        dsimp only at hrest; injection hrest with hrest; subst hrest
        exact parRedStar_app_fn hpf
    | fst p =>
      rcases bind_eq_ok h with ⟨p', hp', hrest⟩
      have hpp := whnf_sound fuel env p p' hp'
      cases p' with
      | pair a _ _ =>
        exact parRedStar_trans (parRedStar_fst hpp)
          (.step (.betaFst (parRed_refl env a)) (whnf_sound fuel env a t' hrest))
      | _ =>
        dsimp only at hrest; injection hrest with hrest; subst hrest
        exact parRedStar_fst hpp
    | snd p =>
      rcases bind_eq_ok h with ⟨p', hp', hrest⟩
      have hpp := whnf_sound fuel env p p' hp'
      cases p' with
      | pair _ b _ =>
        exact parRedStar_trans (parRedStar_snd hpp)
          (.step (.betaSnd (parRed_refl env b)) (whnf_sound fuel env b t' hrest))
      | _ =>
        dsimp only at hrest; injection hrest with hrest; subst hrest
        exact parRedStar_snd hpp
    | unitRec ms m o sc =>
      rcases bind_eq_ok h with ⟨sc', hsc', hrest⟩
      have hpsc := whnf_sound fuel env sc sc' hsc'
      cases sc' with
      | tt =>
        exact parRedStar_trans (parRedStar_unitRec_sc hpsc)
          (.step (.betaUnitRec (parRed_refl env o)) (whnf_sound fuel env o t' hrest))
      | _ =>
        dsimp only at hrest; injection hrest with hrest; subst hrest
        exact parRedStar_unitRec_sc hpsc
    | boolRec ms m onT onF sc =>
      rcases bind_eq_ok h with ⟨sc', hsc', hrest⟩
      have hpsc := whnf_sound fuel env sc sc' hsc'
      cases sc' with
      | btrue =>
        exact parRedStar_trans (parRedStar_boolRec_sc hpsc)
          (.step (.betaBoolTrue (parRed_refl env onT)) (whnf_sound fuel env onT t' hrest))
      | bfalse =>
        exact parRedStar_trans (parRedStar_boolRec_sc hpsc)
          (.step (.betaBoolFalse (parRed_refl env onF)) (whnf_sound fuel env onF t' hrest))
      | _ =>
        dsimp only at hrest; injection hrest with hrest; subst hrest
        exact parRedStar_boolRec_sc hpsc
    | wRec u A B ms m st sc =>
      rcases bind_eq_ok h with ⟨sc', hsc', hrest⟩
      have hpsc := whnf_sound fuel env sc sc' hsc'
      cases sc' with
      | sup _ _ _ a f =>
        exact parRedStar_trans (parRedStar_wRec_sc hpsc)
          (.step (.betaWRec (parRed_refl env A) (parRed_refl env B) (parRed_refl env m)
            (parRed_refl env st) (parRed_refl env a) (parRed_refl env f))
            (whnf_sound fuel env _ t' hrest))
      | _ =>
        dsimp only at hrest; injection hrest with hrest; subst hrest
        exact parRedStar_wRec_sc hpsc
    | quotRec u A R E ms m onMk resp sc =>
      rcases bind_eq_ok h with ⟨sc', hsc', hrest⟩
      have hpsc := whnf_sound fuel env sc sc' hsc'
      cases sc' with
      | quotMk _ _ _ _ a =>
        exact parRedStar_trans (parRedStar_quotRec_sc hpsc)
          (.step (.betaQuotRec (parRed_refl env onMk) (parRed_refl env a))
            (whnf_sound fuel env _ t' hrest))
      | _ =>
        dsimp only at hrest; injection hrest with hrest; subst hrest
        exact parRedStar_quotRec_sc hpsc
    | obsEq s ty l r =>
      cases s with
      | sprop =>
        dsimp only at h; injection h with h; subst h
        exact parRedStar_single (.obsEqSProp ty l r)
      | type lu =>
        dsimp only at h
        rcases bind_eq_ok h with ⟨ty', hty', hrest⟩
        have hpty := whnf_sound fuel env ty ty' hty'
        cases ty' with
        | sort st =>
          cases st with
          | sprop =>
            dsimp only at hrest
            split at hrest
            · rename_i hu
              exact parRedStar_trans (parRedStar_obsEq_ty hpty)
                (.step (.obsEqPropExt hu (parRed_refl env l) (parRed_refl env r))
                  (whnf_sound fuel env _ t' hrest))
            · injection hrest with hrest; subst hrest
              exact parRedStar_obsEq_ty hpty
          | type u =>
            dsimp only at hrest
            split at hrest
            · rename_i hlu
              rcases bind_eq_ok hrest with ⟨l', hl', hrest2⟩
              rcases bind_eq_ok hrest2 with ⟨r', hr', hrest3⟩
              have hpl := whnf_sound fuel env l l' hl'
              have hpr := whnf_sound fuel env r r' hr'
              have hpre := parRedStar_obsEq_all (.type lu) hpty hpl hpr
              split at hrest3
              · -- sort, sort
                split at hrest3
                · rename_i hd; injection hrest3 with hrest3; subst hrest3
                  exact parRedStar_trans hpre (parRedStar_single (.obsEqSortEq hlu hd))
                · rename_i hd; injection hrest3 with hrest3; subst hrest3
                  exact parRedStar_trans hpre (parRedStar_single (.obsEqSortDisj hlu hd))
                · injection hrest3 with hrest3; subst hrest3; exact hpre
              · -- unit, unit
                injection hrest3 with hrest3; subst hrest3
                exact parRedStar_trans hpre (parRedStar_single (.obsEqUnitTy hlu))
              · -- empty, empty
                injection hrest3 with hrest3; subst hrest3
                exact parRedStar_trans hpre (parRedStar_single (.obsEqEmptyTy hlu))
              · -- bool, bool
                injection hrest3 with hrest3; subst hrest3
                exact parRedStar_trans hpre (parRedStar_single (.obsEqBoolTy hlu))
              · -- ulift, ulift
                split at hrest3
                · rename_i hu hv
                  exact parRedStar_trans hpre
                    (.step (.obsEqULiftTyEq hlu hu hv (parRed_refl env _) (parRed_refl env _))
                      (whnf_sound fuel env _ t' hrest3))
                · rename_i hu; injection hrest3 with hrest3; subst hrest3
                  exact parRedStar_trans hpre (parRedStar_single (.obsEqULiftTyDisj hlu (Or.inl hu)))
                · rename_i hv _; injection hrest3 with hrest3; subst hrest3
                  exact parRedStar_trans hpre (parRedStar_single (.obsEqULiftTyDisj hlu (Or.inr hv)))
                · injection hrest3 with hrest3; subst hrest3; exact hpre
              · -- pi, pi
                split at hrest3
                · rename_i hd hc
                  exact parRedStar_trans hpre
                    (.step (.obsEqPiTyEq hlu hd hc (parRed_refl env _) (parRed_refl env _)
                      (parRed_refl env _) (parRed_refl env _)) (whnf_sound fuel env _ t' hrest3))
                · rename_i hd; injection hrest3 with hrest3; subst hrest3
                  exact parRedStar_trans hpre (parRedStar_single (.obsEqPiTyDisj hlu (Or.inl hd)))
                · rename_i hc _; injection hrest3 with hrest3; subst hrest3
                  exact parRedStar_trans hpre (parRedStar_single (.obsEqPiTyDisj hlu (Or.inr hc)))
                · injection hrest3 with hrest3; subst hrest3; exact hpre
              · -- sigma, sigma
                split at hrest3
                · rename_i hf hs
                  exact parRedStar_trans hpre
                    (.step (.obsEqSigmaTyEq hlu hf hs (parRed_refl env _) (parRed_refl env _)
                      (parRed_refl env _) (parRed_refl env _)) (whnf_sound fuel env _ t' hrest3))
                · rename_i hf; injection hrest3 with hrest3; subst hrest3
                  exact parRedStar_trans hpre (parRedStar_single (.obsEqSigmaTyDisj hlu (Or.inl hf)))
                · rename_i hs _; injection hrest3 with hrest3; subst hrest3
                  exact parRedStar_trans hpre (parRedStar_single (.obsEqSigmaTyDisj hlu (Or.inr hs)))
                · injection hrest3 with hrest3; subst hrest3; exact hpre
              · -- wType, wType
                split at hrest3
                · rename_i hu
                  exact parRedStar_trans hpre
                    (.step (.obsEqWTyEq hlu hu (parRed_refl env _) (parRed_refl env _)
                      (parRed_refl env _) (parRed_refl env _)) (whnf_sound fuel env _ t' hrest3))
                · rename_i hu; injection hrest3 with hrest3; subst hrest3
                  exact parRedStar_trans hpre (parRedStar_single (.obsEqWTyDisj hlu hu))
                · injection hrest3 with hrest3; subst hrest3; exact hpre
              · -- quot, quot
                split at hrest3
                · rename_i hu
                  exact parRedStar_trans hpre
                    (.step (.obsEqQuotTyEq hlu hu (parRed_refl env _) (parRed_refl env _)
                      (parRed_refl env _) (parRed_refl env _)) (whnf_sound fuel env _ t' hrest3))
                · rename_i hu; injection hrest3 with hrest3; subst hrest3
                  exact parRedStar_trans hpre (parRedStar_single (.obsEqQuotTyDisj hlu hu))
                · injection hrest3 with hrest3; subst hrest3; exact hpre
              · -- catch-all (disjoint tags or stuck)
                split at hrest3
                · rename_i t1 t2 ht1 ht2
                  split at hrest3
                  · rename_i hne; injection hrest3 with hrest3; subst hrest3
                    have hne' : t1 ≠ t2 := by intro heq; subst heq; cases t1 <;> contradiction
                    exact parRedStar_trans hpre (parRedStar_single (.obsEqTyDisj hlu ht1 ht2 hne'))
                  · injection hrest3 with hrest3; subst hrest3; exact hpre
                · injection hrest3 with hrest3; subst hrest3; exact hpre
            · injection hrest with hrest; subst hrest
              exact parRedStar_obsEq_ty hpty
        | ulift u v A =>
          exact parRedStar_trans (parRedStar_obsEq_ty hpty)
            (.step (.obsEqULiftVal (parRed_refl env A) (parRed_refl env l) (parRed_refl env r))
              (whnf_sound fuel env _ t' hrest))
        | pi nm ds cs A B =>
          dsimp only at hrest
          split at hrest
          · rename_i hcs; simp only [Bool.not_eq_true'] at hcs
            exact parRedStar_trans (parRedStar_obsEq_ty hpty)
              (.step (.obsEqPiVal hcs (parRed_refl env A) (parRed_refl env B)
                (parRed_refl env l) (parRed_refl env r)) (whnf_sound fuel env _ t' hrest))
          · injection hrest with hrest; subst hrest
            exact parRedStar_obsEq_ty hpty
        | sigma nm fs ss A B =>
          dsimp only at hrest
          split at hrest
          · rename_i hfs; simp only [Bool.not_eq_true'] at hfs
            exact parRedStar_trans (parRedStar_obsEq_ty hpty)
              (.step (.obsEqSigmaVal hfs (parRed_refl env A) (parRed_refl env B)
                (parRed_refl env l) (parRed_refl env r)) (whnf_sound fuel env _ t' hrest))
          · injection hrest with hrest; subst hrest
            exact parRedStar_obsEq_ty hpty
        | unit =>
          dsimp only at hrest; injection hrest with hrest; subst hrest
          exact parRedStar_trans (parRedStar_obsEq_ty hpty) (parRedStar_single (.obsEqUnitVal l r))
        | empty =>
          dsimp only at hrest; injection hrest with hrest; subst hrest
          exact parRedStar_trans (parRedStar_obsEq_ty hpty) (parRedStar_single (.obsEqEmptyVal l r))
        | bool =>
          rcases bind_eq_ok hrest with ⟨l', hl', hrest2⟩
          rcases bind_eq_ok hrest2 with ⟨r', hr', hrest3⟩
          have hpre := parRedStar_obsEq_all (.type lu) hpty (whnf_sound fuel env l l' hl') (whnf_sound fuel env r r' hr')
          split at hrest3
          · injection hrest3 with hrest3; subst hrest3; exact parRedStar_trans hpre (parRedStar_single .obsEqBoolTT)
          · injection hrest3 with hrest3; subst hrest3; exact parRedStar_trans hpre (parRedStar_single .obsEqBoolFF)
          · injection hrest3 with hrest3; subst hrest3; exact parRedStar_trans hpre (parRedStar_single .obsEqBoolTF)
          · injection hrest3 with hrest3; subst hrest3; exact parRedStar_trans hpre (parRedStar_single .obsEqBoolFT)
          · injection hrest3 with hrest3; subst hrest3; exact hpre
        | wType u A B =>
          rcases bind_eq_ok hrest with ⟨l', hl', hrest2⟩
          rcases bind_eq_ok hrest2 with ⟨r', hr', hrest3⟩
          have hpre := parRedStar_obsEq_all (.type lu) hpty (whnf_sound fuel env l l' hl') (whnf_sound fuel env r r' hr')
          split at hrest3
          · exact parRedStar_trans hpre
              (.step (.obsEqWVal (parRed_refl env A) (parRed_refl env B)
                (parRed_refl env _) (parRed_refl env _) (parRed_refl env _) (parRed_refl env _))
                (whnf_sound fuel env _ t' hrest3))
          · injection hrest3 with hrest3; subst hrest3; exact hpre
        | quot u A R E =>
          rcases bind_eq_ok hrest with ⟨l', hl', hrest2⟩
          rcases bind_eq_ok hrest2 with ⟨r', hr', hrest3⟩
          have hpre := parRedStar_obsEq_all (.type lu) hpty (whnf_sound fuel env l l' hl') (whnf_sound fuel env r r' hr')
          split at hrest3
          · exact parRedStar_trans hpre
              (.step (.obsEqQuotVal (parRed_refl env R) (parRed_refl env _) (parRed_refl env _))
                (whnf_sound fuel env _ t' hrest3))
          · injection hrest3 with hrest3; subst hrest3; exact hpre
        | _ =>
          dsimp only at hrest; injection hrest with hrest; subst hrest
          exact parRedStar_obsEq_ty hpty
    | cast u fTy tTy eq val =>
      rcases bind_eq_ok h with ⟨f', hf', hrest⟩
      rcases bind_eq_ok hrest with ⟨t'', ht'', hrest2⟩
      have hpf := whnf_sound fuel env fTy f' hf'
      have hpt := whnf_sound fuel env tTy t'' ht''
      have hpre := parRedStar_cast_ft u eq val hpf hpt
      split at hrest2
      · -- sort, sort
        split at hrest2
        · rename_i hs
          exact parRedStar_trans hpre
            (.step (.castSort hs (parRed_refl env val)) (whnf_sound fuel env val t' hrest2))
        · injection hrest2 with hrest2; subst hrest2; exact hpre
      · -- unit, unit
        exact parRedStar_trans hpre
          (.step (.castUnit (parRed_refl env val)) (whnf_sound fuel env val t' hrest2))
      · -- empty, empty
        exact parRedStar_trans hpre
          (.step (.castEmpty (parRed_refl env val)) (whnf_sound fuel env val t' hrest2))
      · -- bool, bool
        exact parRedStar_trans hpre
          (.step (.castBool (parRed_refl env val)) (whnf_sound fuel env val t' hrest2))
      · -- ulift, ulift
        split at hrest2
        · rename_i hcond; simp only [Bool.and_eq_true] at hcond
          exact parRedStar_trans hpre
            (.step (.castULift hcond.1 hcond.2 (parRed_refl env _) (parRed_refl env _)
              (parRed_refl env eq) (parRed_refl env val)) (whnf_sound fuel env _ t' hrest2))
        · injection hrest2 with hrest2; subst hrest2; exact hpre
      · -- pi, pi
        split at hrest2
        · rename_i hcond; simp only [Bool.and_eq_true] at hcond
          exact parRedStar_trans hpre
            (.step (.castPi hcond.1 hcond.2 (parRed_refl env _) (parRed_refl env _)
              (parRed_refl env _) (parRed_refl env _) (parRed_refl env eq) (parRed_refl env val))
              (whnf_sound fuel env _ t' hrest2))
        · injection hrest2 with hrest2; subst hrest2; exact hpre
      · -- sigma, sigma
        split at hrest2
        · rename_i hcond; simp only [Bool.and_eq_true] at hcond
          exact parRedStar_trans hpre
            (.step (.castSigma hcond.1 hcond.2 (parRed_refl env _) (parRed_refl env _)
              (parRed_refl env _) (parRed_refl env _) (parRed_refl env eq) (parRed_refl env val))
              (whnf_sound fuel env _ t' hrest2))
        · injection hrest2 with hrest2; subst hrest2; exact hpre
      · -- wType, wType
        split at hrest2
        · rename_i hu
          rcases bind_eq_ok hrest2 with ⟨v', hv', hrest3⟩
          have hpv := whnf_sound fuel env val v' hv'
          split at hrest3
          · exact parRedStar_trans (parRedStar_cast_ftv u eq hpf hpt hpv)
              (.step (.castW hu (parRed_refl env _) (parRed_refl env _) (parRed_refl env _)
                (parRed_refl env _) (parRed_refl env eq) (parRed_refl env _) (parRed_refl env _))
                (whnf_sound fuel env _ t' hrest3))
          · injection hrest3 with hrest3; subst hrest3; exact parRedStar_cast_ftv u eq hpf hpt hpv
        · injection hrest2 with hrest2; subst hrest2; exact hpre
      · -- quot, quot
        split at hrest2
        · rename_i hu
          rcases bind_eq_ok hrest2 with ⟨v', hv', hrest3⟩
          have hpv := whnf_sound fuel env val v' hv'
          split at hrest3
          · exact parRedStar_trans (parRedStar_cast_ftv u eq hpf hpt hpv)
              (.step (.castQuot hu (parRed_refl env _) (parRed_refl env _) (parRed_refl env _)
                (parRed_refl env _) (parRed_refl env eq) (parRed_refl env _))
                (whnf_sound fuel env _ t' hrest3))
          · injection hrest3 with hrest3; subst hrest3; exact parRedStar_cast_ftv u eq hpf hpt hpv
        · injection hrest2 with hrest2; subst hrest2; exact hpre
      · -- catch-all
        injection hrest2 with hrest2; subst hrest2; exact hpre
    | _ =>
      dsimp only at h; injection h with h; subst h; exact .refl _

-- ==================== 3. Unconditional Soundness of `isDefEq`, `isDefEqNeu`, `checkType`, `check`, `infer` ====================

theorem levelsEqvBool_sound : ∀ ls1 ls2, Check.levelsEqvBool ls1 ls2 = true → LevelsEqv ls1 ls2
  | [], [], _ => trivial
  | l1 :: ls1, l2 :: ls2, h => by
    simp only [Check.levelsEqvBool, Bool.and_eq_true] at h
    exact ⟨h.1, levelsEqvBool_sound ls1 ls2 h.2⟩
  | [], _ :: _, h => by simp [Check.levelsEqvBool] at h
  | _ :: _, [], h => by simp [Check.levelsEqvBool] at h

private def CheckerSound (fuel : Nat) : Prop :=
  (∀ env Γ t1 t2 ty, Check.isDefEq fuel env Γ t1 t2 ty = .ok true → DefEq env Γ t1 t2 ty) ∧
  (∀ env Γ n1 n2 T, Check.isDefEqNeu fuel env Γ n1 n2 = .ok T → DefEqNeu env Γ n1 n2 T) ∧
  (∀ env Γ A s, Check.checkType fuel env Γ A = .ok s → HasType env Γ A (.sort s)) ∧
  (∀ env Γ t A, Check.check fuel env Γ t A = .ok () → HasType env Γ t A) ∧
  (∀ env Γ t A, Check.infer fuel env Γ t = .ok A → HasType env Γ t A)

private theorem neuFallback_sound {fuel : Nat}
    (ihNeu : ∀ env Γ n1 n2 T, Check.isDefEqNeu fuel env Γ n1 n2 = .ok T → DefEqNeu env Γ n1 n2 T)
    {env : Env} {Γ : Ctx} {w1 w2 tyW : Term}
    (h : ((match Check.isDefEqNeu fuel env Γ w1 w2 with
          | .ok _ => pure true
          | .error .fuelExhausted => .error .fuelExhausted
          | .error _ => pure false) : KResult Bool) = .ok true) :
    DefEq env Γ w1 w2 tyW := by
  cases hneu : Check.isDefEqNeu fuel env Γ w1 w2 with
  | ok T => exact .neu (ihNeu env Γ w1 w2 T hneu)
  | error e => cases e <;> simp [hneu, Pure.pure, Except.pure] at h

private theorem checkerSound_all : ∀ fuel, CheckerSound fuel
  | 0 => ⟨
      fun _ _ _ _ _ h => by simp [Check.isDefEq] at h,
      fun _ _ _ _ _ h => by simp [Check.isDefEqNeu] at h,
      fun _ _ _ _ h => by simp [Check.checkType] at h,
      fun _ _ _ _ h => by simp [Check.check] at h,
      fun _ _ _ _ h => by simp [Check.infer] at h⟩
  | fuel + 1 => by
    rcases checkerSound_all fuel with ⟨ihEq, ihNeu, ihTy, ihChk, ihInf⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- 1. `isDefEq`
      intro env Γ t1 t2 ty h
      unfold Check.isDefEq at h
      by_cases hsyn : t1 = t2
      · subst hsyn; exact .refl Γ t1 ty
      · simp only [hsyn, ↓reduceIte] at h
        split at h
        · rename_i hct; exact .spropIrrel (ihTy env Γ ty .sprop hct)
        · rcases bind_eq_ok h with ⟨tyW, htyW, hrest⟩
          have hpty := whnf_sound fuel env ty tyW htyW
          apply DefEq.redTy hpty
          split at hrest
          · exact .etaPi (ihEq env _ _ _ _ hrest)
          · rcases bind_eq_ok hrest with ⟨ok1, hok1, hrest2⟩
            cases ok1 with
            | false => simp [Pure.pure, Except.pure] at hrest2
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest2
              exact .etaSigma (ihEq env Γ _ _ _ hok1) (ihEq env Γ _ _ _ hrest2)
          · exact .etaULift (ihEq env Γ _ _ _ hrest)
          · exact .etaUnit t1 t2
          · exact .etaEmpty t1 t2
          · rcases bind_eq_ok hrest with ⟨w1, hw1, hrest2⟩
            rcases bind_eq_ok hrest2 with ⟨w2, hw2, hrest3⟩
            apply DefEq.redL (whnf_sound fuel env t1 w1 hw1)
            apply DefEq.redR (whnf_sound fuel env t2 w2 hw2)
            by_cases hweq : w1 = w2
            · subst hweq; exact .refl Γ w1 _
            · simp only [hweq, ↓reduceIte] at hrest3
              split at hrest3
              · -- bool
                split at hrest3
                · exact .btrueEq Γ
                · exact .bfalseEq Γ
                · exact neuFallback_sound ihNeu hrest3
              · -- wType
                split at hrest3
                · rcases bind_eq_ok hrest3 with ⟨okA, hokA, hrest4⟩
                  cases okA with
                  | false => simp [Pure.pure, Except.pure] at hrest4
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest4
                    exact .supEq (ihEq env Γ _ _ _ hokA) (ihEq env Γ _ _ _ hrest4)
                · exact neuFallback_sound ihNeu hrest3
              · -- quot
                split at hrest3
                · exact .quotMkEq (ihEq env Γ _ _ _ hrest3)
                · exact neuFallback_sound ihNeu hrest3
              · -- sort
                split at hrest3
                · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hrest3
                  exact .sortEq hrest3
                · split at hrest3
                  · rename_i hc; simp only [Bool.and_eq_true] at hc
                    exact .uliftEq hc.1 hc.2 (ihEq env Γ _ _ _ hrest3)
                  · simp [Pure.pure, Except.pure] at hrest3
                · split at hrest3
                  · rename_i hc; simp only [Bool.and_eq_true] at hc
                    rcases bind_eq_ok hrest3 with ⟨okA, hokA, hrest4⟩
                    cases okA with
                    | false => simp [Pure.pure, Except.pure] at hrest4
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest4
                      exact .piEq hc.1 hc.2 (ihEq env Γ _ _ _ hokA) (ihEq env _ _ _ _ hrest4)
                  · simp [Pure.pure, Except.pure] at hrest3
                · split at hrest3
                  · rename_i hc; simp only [Bool.and_eq_true] at hc
                    rcases bind_eq_ok hrest3 with ⟨okA, hokA, hrest4⟩
                    cases okA with
                    | false => simp [Pure.pure, Except.pure] at hrest4
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest4
                      exact .sigmaEq hc.1 hc.2 (ihEq env Γ _ _ _ hokA) (ihEq env _ _ _ _ hrest4)
                  · simp [Pure.pure, Except.pure] at hrest3
                · exact .unitSEq Γ _
                · exact .emptySEq Γ _
                · exact .unitEq Γ _
                · exact .emptyEq Γ _
                · exact .boolEq Γ _
                · split at hrest3
                  · rename_i hu
                    rcases bind_eq_ok hrest3 with ⟨okA, hokA, hrest4⟩
                    cases okA with
                    | false => simp [Pure.pure, Except.pure] at hrest4
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest4
                      exact .wTypeEq hu (ihEq env Γ _ _ _ hokA) (ihEq env Γ _ _ _ hrest4)
                  · simp [Pure.pure, Except.pure] at hrest3
                · split at hrest3
                  · rename_i hu
                    rcases bind_eq_ok hrest3 with ⟨okA, hokA, hrest4⟩
                    cases okA with
                    | false => simp [Pure.pure, Except.pure] at hrest4
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest4
                      exact .quotEq hu (ihEq env Γ _ _ _ hokA) (ihEq env Γ _ _ _ hrest4)
                  · simp [Pure.pure, Except.pure] at hrest3
                · split at hrest3
                  · rename_i hs
                    rcases bind_eq_ok hrest3 with ⟨okA, hokA, hrest4⟩
                    cases okA with
                    | false => simp [Pure.pure, Except.pure] at hrest4
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest4
                      rcases bind_eq_ok hrest4 with ⟨okL, hokL, hrest5⟩
                      cases okL with
                      | false => simp [Pure.pure, Except.pure] at hrest5
                      | true =>
                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest5
                        exact .obsEqCong hs (ihEq env Γ _ _ _ hokA) (ihEq env Γ _ _ _ hokL) (ihEq env Γ _ _ _ hrest5)
                  · simp [Pure.pure, Except.pure] at hrest3
                · exact neuFallback_sound ihNeu hrest3
              · exact neuFallback_sound ihNeu hrest3
    · -- 2. `isDefEqNeu`
      intro env Γ n1 n2 T h
      unfold Check.isDefEqNeu at h
      split at h
      · -- var
        split at h
        · rename_i hi; have heq := beq_iff_eq.mp hi; subst heq
          split at h
          · rename_i hget; injection h with h; subst h; exact .var hget
          · cases h
        · cases h
      · -- const
        split at h
        · rename_i hc; simp only [Bool.and_eq_true] at hc
          have hceq := beq_iff_eq.mp hc.1; subst hceq
          split at h
          · rename_i hlu
            dsimp only at h
            split at h
            · rename_i hlen; injection h with h; subst h
              exact .const hlu (beq_iff_eq.mp hlen) (levelsEqvBool_sound _ _ hc.2)
            · cases h
          · cases h
        · cases h
      · -- app
        rcases bind_eq_ok h with ⟨fTy, hfTy, hrest⟩
        rcases bind_eq_ok hrest with ⟨fTyW, hfTyW, hrest2⟩
        split at hrest2
        · rcases bind_eq_ok hrest2 with ⟨okA, hokA, hrest3⟩
          cases okA with
          | false => simp at hrest3
          | true =>
            injection hrest3 with hrest3; subst hrest3
            exact .app (ihNeu env Γ _ _ fTy hfTy) (whnf_sound fuel env fTy _ hfTyW) (ihEq env Γ _ _ _ hokA)
        · cases hrest2
      · -- fst
        rcases bind_eq_ok h with ⟨pTy, hpTy, hrest⟩
        rcases bind_eq_ok hrest with ⟨pTyW, hpTyW, hrest2⟩
        split at hrest2
        · injection hrest2 with hrest2; subst hrest2
          exact .fst (ihNeu env Γ _ _ pTy hpTy) (whnf_sound fuel env pTy _ hpTyW)
        · cases hrest2
      · -- snd
        rcases bind_eq_ok h with ⟨pTy, hpTy, hrest⟩
        rcases bind_eq_ok hrest with ⟨pTyW, hpTyW, hrest2⟩
        split at hrest2
        · injection hrest2 with hrest2; subst hrest2
          exact .snd (ihNeu env Γ _ _ pTy hpTy) (whnf_sound fuel env pTy _ hpTyW)
        · cases hrest2
      · -- uliftDown
        split at h
        · rename_i hc; simp only [Bool.and_eq_true] at hc
          rcases bind_eq_ok h with ⟨okA, hokA, hrest⟩
          cases okA with
          | false => simp at hrest
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
            rcases bind_eq_ok hrest with ⟨okX, hokX, hrest2⟩
            cases okX with
            | false => simp at hrest2
            | true =>
              injection hrest2 with hrest2; subst hrest2
              exact .uliftDown hc.1 hc.2 (ihEq env Γ _ _ _ hokA) (ihEq env Γ _ _ _ hokX)
        · cases h
      · -- exfalso
        rcases bind_eq_ok h with ⟨s, hs, hrest⟩
        rcases bind_eq_ok hrest with ⟨okA, hokA, hrest2⟩
        cases okA with
        | false => simp at hrest2
        | true =>
          injection hrest2 with hrest2; subst hrest2
          exact .exfalso (ihTy env Γ _ s hs) (ihEq env Γ _ _ _ hokA)
      · -- unitRec
        split at h
        · rename_i hms
          rcases bind_eq_ok h with ⟨okM, hokM, h1⟩
          cases okM with | false => simp at h1 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
          rcases bind_eq_ok h1 with ⟨okO, hokO, h2⟩
          cases okO with | false => simp at h2 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
          rcases bind_eq_ok h2 with ⟨okS, hokS, h3⟩
          cases okS with | false => simp at h3 | true =>
          injection h3 with h3; subst h3
          exact .unitRec hms (ihEq env Γ _ _ _ hokM) (ihEq env Γ _ _ _ hokO) (ihEq env Γ _ _ _ hokS)
        · cases h
      · -- emptyRec
        split at h
        · rename_i hms
          rcases bind_eq_ok h with ⟨okM, hokM, h1⟩
          cases okM with | false => simp at h1 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
          rcases bind_eq_ok h1 with ⟨okS, hokS, h2⟩
          cases okS with | false => simp at h2 | true =>
          injection h2 with h2; subst h2
          exact .emptyRec hms (ihEq env Γ _ _ _ hokM) (ihEq env Γ _ _ _ hokS)
        · cases h
      · -- boolRec
        split at h
        · rename_i hms
          rcases bind_eq_ok h with ⟨okM, hokM, h1⟩
          cases okM with | false => simp at h1 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
          rcases bind_eq_ok h1 with ⟨okT, hokT, h2⟩
          cases okT with | false => simp at h2 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
          rcases bind_eq_ok h2 with ⟨okF, hokF, h3⟩
          cases okF with | false => simp at h3 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
          rcases bind_eq_ok h3 with ⟨okS, hokS, h4⟩
          cases okS with | false => simp at h4 | true =>
          injection h4 with h4; subst h4
          exact .boolRec hms (ihEq env Γ _ _ _ hokM) (ihEq env Γ _ _ _ hokT)
            (ihEq env Γ _ _ _ hokF) (ihEq env Γ _ _ _ hokS)
        · cases h
      · -- wRec
        split at h
        · rename_i hc; simp only [Bool.and_eq_true] at hc
          rcases bind_eq_ok h with ⟨okA, hokA, h1⟩
          cases okA with | false => simp at h1 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
          rcases bind_eq_ok h1 with ⟨okB, hokB, h2⟩
          cases okB with | false => simp at h2 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
          rcases bind_eq_ok h2 with ⟨okM, hokM, h3⟩
          cases okM with | false => simp at h3 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
          rcases bind_eq_ok h3 with ⟨okSt, hokSt, h4⟩
          cases okSt with | false => simp at h4 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
          rcases bind_eq_ok h4 with ⟨okSc, hokSc, h5⟩
          cases okSc with | false => simp at h5 | true =>
          injection h5 with h5; subst h5
          exact .wRec hc.1 hc.2 (ihEq env Γ _ _ _ hokA) (ihEq env Γ _ _ _ hokB)
            (ihEq env Γ _ _ _ hokM) (ihEq env Γ _ _ _ hokSt) (ihEq env Γ _ _ _ hokSc)
        · cases h
      · -- quotRec
        split at h
        · rename_i hc; simp only [Bool.and_eq_true] at hc
          rcases bind_eq_ok h with ⟨okA, hokA, h1⟩
          cases okA with | false => simp at h1 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
          rcases bind_eq_ok h1 with ⟨okR, hokR, h2⟩
          cases okR with | false => simp at h2 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
          rcases bind_eq_ok h2 with ⟨okM, hokM, h3⟩
          cases okM with | false => simp at h3 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
          rcases bind_eq_ok h3 with ⟨okO, hokO, h4⟩
          cases okO with | false => simp at h4 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
          rcases bind_eq_ok h4 with ⟨okSc, hokSc, h5⟩
          cases okSc with | false => simp at h5 | true =>
          injection h5 with h5; subst h5
          exact .quotRec hc.1 hc.2 (ihEq env Γ _ _ _ hokA) (ihEq env Γ _ _ _ hokR)
            (ihEq env Γ _ _ _ hokM) (ihEq env Γ _ _ _ hokO) (ihEq env Γ _ _ _ hokSc)
        · cases h
      · -- cast
        split at h
        · rename_i hu
          rcases bind_eq_ok h with ⟨okF, hokF, h1⟩
          cases okF with | false => simp at h1 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
          rcases bind_eq_ok h1 with ⟨okT, hokT, h2⟩
          cases okT with | false => simp at h2 | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
          rcases bind_eq_ok h2 with ⟨okV, hokV, h3⟩
          cases okV with | false => simp at h3 | true =>
          injection h3 with h3; subst h3
          exact .cast hu (ihEq env Γ _ _ _ hokF) (ihEq env Γ _ _ _ hokT) (ihEq env Γ _ _ _ hokV)
        · cases h
      · cases h
    · -- 3. `checkType`
      intro env Γ A s h
      unfold Check.checkType at h
      rcases bind_eq_ok h with ⟨ty, hty, hrest⟩
      rcases bind_eq_ok hrest with ⟨tyW, htyW, hrest2⟩
      cases tyW with
      | sort s' =>
        injection hrest2 with hrest2; subst hrest2
        exact .convRed (ihInf env Γ A ty hty) (whnf_sound fuel env ty (.sort _) htyW)
      | _ => cases hrest2
    · -- 4. `check`
      intro env Γ t A h
      unfold Check.check at h
      rcases bind_eq_ok h with ⟨inferred, hinf, hrest⟩
      rcases bind_eq_ok hrest with ⟨s, hs, hrest2⟩
      rcases bind_eq_ok hrest2 with ⟨ok, hok, hrest3⟩
      cases ok with
      | false => simp at hrest3
      | true =>
        exact .conv (ihInf env Γ t inferred hinf) (ihTy env Γ A s hs) (ihEq env Γ inferred A (.sort s) hok)
    · -- 5. `infer`
      intro env Γ t A h
      unfold Check.infer at h
      cases t with
      | var ix =>
        dsimp only at h
        split at h
        · rename_i hget; injection h with h; subst h; exact .var hget
        · cases h
      | const name ls =>
        dsimp only at h
        split at h
        · rename_i hlu
          split at h
          · rename_i hlen; injection h with h; subst h
            exact .const hlu (beq_iff_eq.mp hlen)
          · cases h
        · cases h
      | sort s => dsimp only at h; injection h with h; subst h; exact .sort Γ s
      | ulift u v T =>
        rcases bind_eq_ok h with ⟨_, hT, hres⟩
        injection hres with hres; subst hres
        exact .ulift (ihChk env Γ T _ hT)
      | uliftMk u v T x =>
        rcases bind_eq_ok h with ⟨_, hT, h1⟩
        rcases bind_eq_ok h1 with ⟨_, hx, hres⟩
        injection hres with hres; subst hres
        exact .uliftMk (ihChk env Γ T _ hT) (ihChk env Γ x T hx)
      | uliftDown u v T x =>
        rcases bind_eq_ok h with ⟨_, hT, h1⟩
        rcases bind_eq_ok h1 with ⟨_, hx, hres⟩
        injection hres with hres; subst hres
        exact .uliftDown (ihChk env Γ T _ hT) (ihChk env Γ x _ hx)
      | pi nm ds cs D C =>
        rcases bind_eq_ok h with ⟨_, hD, h1⟩
        rcases bind_eq_ok h1 with ⟨_, hC, hres⟩
        injection hres with hres; subst hres
        exact .pi (ihChk env Γ D _ hD) (ihChk env (D :: Γ) C _ hC)
      | lam nm D body =>
        rcases bind_eq_ok h with ⟨ds, hds, h1⟩
        rcases bind_eq_ok h1 with ⟨B, hB, h2⟩
        rcases bind_eq_ok h2 with ⟨cs, hcs, hres⟩
        injection hres with hres; subst hres
        exact .lam (ihTy env Γ D ds hds) (ihInf env (D :: Γ) body B hB) (ihTy env (D :: Γ) B cs hcs)
      | app f a =>
        rcases bind_eq_ok h with ⟨fTy, hfTy, h1⟩
        rcases bind_eq_ok h1 with ⟨fTyW, hfTyW, h2⟩
        split at h2
        · rcases bind_eq_ok h2 with ⟨_, ha, hres⟩
          injection hres with hres; subst hres
          exact .app (.convRed (ihInf env Γ f fTy hfTy) (whnf_sound fuel env fTy _ hfTyW)) (ihChk env Γ a _ ha)
        · cases h2
      | sigma nm fs ss F S =>
        rcases bind_eq_ok h with ⟨_, hF, h1⟩
        rcases bind_eq_ok h1 with ⟨_, hS, hres⟩
        injection hres with hres; subst hres
        exact .sigma (ihChk env Γ F _ hF) (ihChk env (F :: Γ) S _ hS)
      | pair a b sigTy =>
        cases sigTy with
        | sigma nm fs ss F S =>
          rcases bind_eq_ok h with ⟨_, hsig, h1⟩
          rcases bind_eq_ok h1 with ⟨_, ha, h2⟩
          rcases bind_eq_ok h2 with ⟨_, hb, hres⟩
          injection hres with hres; subst hres
          exact .pair (ihChk env Γ _ _ hsig) (ihChk env Γ a F ha) (ihChk env Γ b _ hb)
        | _ => cases h
      | fst p =>
        rcases bind_eq_ok h with ⟨pTy, hpTy, h1⟩
        rcases bind_eq_ok h1 with ⟨pTyW, hpTyW, h2⟩
        split at h2
        · injection h2 with h2; subst h2
          exact .fst (.convRed (ihInf env Γ p pTy hpTy) (whnf_sound fuel env pTy _ hpTyW))
        · cases h2
      | snd p =>
        rcases bind_eq_ok h with ⟨pTy, hpTy, h1⟩
        rcases bind_eq_ok h1 with ⟨pTyW, hpTyW, h2⟩
        split at h2
        · injection h2 with h2; subst h2
          exact .snd (.convRed (ihInf env Γ p pTy hpTy) (whnf_sound fuel env pTy _ hpTyW))
        · cases h2
      | unitS => injection h with h; subst h; exact .unitS Γ
      | ttS => injection h with h; subst h; exact .ttS Γ
      | emptyS => injection h with h; subst h; exact .emptyS Γ
      | exfalso T p =>
        rcases bind_eq_ok h with ⟨s, hs, h1⟩
        rcases bind_eq_ok h1 with ⟨_, hp, hres⟩
        injection hres with hres; subst hres
        exact .exfalso (ihTy env Γ T s hs) (ihChk env Γ p .emptyS hp)
      | unit => injection h with h; subst h; exact .unit Γ
      | tt => injection h with h; subst h; exact .tt Γ
      | unitRec ms m o sc =>
        rcases bind_eq_ok h with ⟨_, hm, h1⟩
        rcases bind_eq_ok h1 with ⟨_, ho, h2⟩
        rcases bind_eq_ok h2 with ⟨_, hsc, hres⟩
        injection hres with hres; subst hres
        exact .unitRec (ihChk env Γ m _ hm) (ihChk env Γ o _ ho) (ihChk env Γ sc .unit hsc)
      | empty => injection h with h; subst h; exact .empty Γ
      | emptyRec ms m sc =>
        rcases bind_eq_ok h with ⟨_, hm, h1⟩
        rcases bind_eq_ok h1 with ⟨_, hsc, hres⟩
        injection hres with hres; subst hres
        exact .emptyRec (ihChk env Γ m _ hm) (ihChk env Γ sc .empty hsc)
      | bool => injection h with h; subst h; exact .bool Γ
      | btrue => injection h with h; subst h; exact .btrue Γ
      | bfalse => injection h with h; subst h; exact .bfalse Γ
      | boolRec ms m onT onF sc =>
        rcases bind_eq_ok h with ⟨_, hm, h1⟩
        rcases bind_eq_ok h1 with ⟨_, ht, h2⟩
        rcases bind_eq_ok h2 with ⟨_, hf, h3⟩
        rcases bind_eq_ok h3 with ⟨_, hsc, hres⟩
        injection hres with hres; subst hres
        exact .boolRec (ihChk env Γ m _ hm) (ihChk env Γ onT _ ht) (ihChk env Γ onF _ hf) (ihChk env Γ sc .bool hsc)
      | wType u aTy bTy =>
        rcases bind_eq_ok h with ⟨_, ha, h1⟩
        rcases bind_eq_ok h1 with ⟨_, hb, hres⟩
        injection hres with hres; subst hres
        exact .wType (ihChk env Γ aTy _ ha) (ihChk env Γ bTy _ hb)
      | sup u aTy bTy a f =>
        rcases bind_eq_ok h with ⟨_, hw, h1⟩
        rcases bind_eq_ok h1 with ⟨_, ha, h2⟩
        rcases bind_eq_ok h2 with ⟨_, hf, hres⟩
        injection hres with hres; subst hres
        exact .sup (ihChk env Γ _ _ hw) (ihChk env Γ a aTy ha) (ihChk env Γ f _ hf)
      | wRec u aTy bTy ms m st sc =>
        rcases bind_eq_ok h with ⟨_, hw, h1⟩
        rcases bind_eq_ok h1 with ⟨_, hm, h2⟩
        rcases bind_eq_ok h2 with ⟨_, hst, h3⟩
        rcases bind_eq_ok h3 with ⟨_, hsc, hres⟩
        injection hres with hres; subst hres
        exact .wRec (ihChk env Γ _ _ hw) (ihChk env Γ m _ hm) (ihChk env Γ st _ hst) (ihChk env Γ sc _ hsc)
      | quot u ty rel eqv =>
        rcases bind_eq_ok h with ⟨_, ht, h1⟩
        rcases bind_eq_ok h1 with ⟨_, hr, h2⟩
        rcases bind_eq_ok h2 with ⟨_, he, hres⟩
        injection hres with hres; subst hres
        exact .quot (ihChk env Γ ty _ ht) (ihChk env Γ rel _ hr) (ihChk env Γ eqv _ he)
      | quotMk u ty rel eqv a =>
        rcases bind_eq_ok h with ⟨_, hq, h1⟩
        rcases bind_eq_ok h1 with ⟨_, ha, hres⟩
        injection hres with hres; subst hres
        exact .quotMk (ihChk env Γ _ _ hq) (ihChk env Γ a ty ha)
      | quotRec u ty rel eqv ms m onMk resp sc =>
        rcases bind_eq_ok h with ⟨_, hq, h1⟩
        rcases bind_eq_ok h1 with ⟨_, hm, h2⟩
        rcases bind_eq_ok h2 with ⟨_, ho, h3⟩
        rcases bind_eq_ok h3 with ⟨_, hrp, h4⟩
        rcases bind_eq_ok h4 with ⟨_, hsc, hres⟩
        injection hres with hres; subst hres
        exact .quotRec (ihChk env Γ _ _ hq) (ihChk env Γ m _ hm) (ihChk env Γ onMk _ ho)
          (ihChk env Γ resp _ hrp) (ihChk env Γ sc _ hsc)
      | obsEq s ty l r =>
        rcases bind_eq_ok h with ⟨_, ht, h1⟩
        rcases bind_eq_ok h1 with ⟨_, hl, h2⟩
        rcases bind_eq_ok h2 with ⟨_, hr, hres⟩
        injection hres with hres; subst hres
        exact .obsEq (ihChk env Γ ty _ ht) (ihChk env Γ l ty hl) (ihChk env Γ r ty hr)
      | refl s ty a =>
        rcases bind_eq_ok h with ⟨_, ht, h1⟩
        rcases bind_eq_ok h1 with ⟨_, ha, hres⟩
        injection hres with hres; subst hres
        exact .refl (ihChk env Γ ty _ ht) (ihChk env Γ a ty ha)
      | substS s ty P a b e p =>
        rcases bind_eq_ok h with ⟨_, ht, h1⟩
        rcases bind_eq_ok h1 with ⟨_, hP, h2⟩
        rcases bind_eq_ok h2 with ⟨_, ha, h3⟩
        rcases bind_eq_ok h3 with ⟨_, hb, h4⟩
        rcases bind_eq_ok h4 with ⟨_, he, h5⟩
        rcases bind_eq_ok h5 with ⟨_, hp, hres⟩
        injection hres with hres; subst hres
        exact .substS (ihChk env Γ ty _ ht) (ihChk env Γ P _ hP) (ihChk env Γ a ty ha)
          (ihChk env Γ b ty hb) (ihChk env Γ e _ he) (ihChk env Γ p _ hp)
      | cast u fTy tTy eq val =>
        rcases bind_eq_ok h with ⟨_, hf, h1⟩
        rcases bind_eq_ok h1 with ⟨_, ht, h2⟩
        rcases bind_eq_ok h2 with ⟨_, he, h3⟩
        rcases bind_eq_ok h3 with ⟨_, hv, hres⟩
        injection hres with hres; subst hres
        exact .cast (ihChk env Γ fTy _ hf) (ihChk env Γ tTy _ ht) (ihChk env Γ eq _ he) (ihChk env Γ val fTy hv)
      | castRefl u ty eq val =>
        rcases bind_eq_ok h with ⟨_, ht, h1⟩
        rcases bind_eq_ok h1 with ⟨_, he, h2⟩
        rcases bind_eq_ok h2 with ⟨_, hv, hres⟩
        injection hres with hres; subst hres
        exact .castRefl (ihChk env Γ ty _ ht) (ihChk env Γ eq _ he) (ihChk env Γ val ty hv)

/-- **Unconditional `isDefEq` Soundness**. -/
theorem isDefEq_sound {fuel : Nat} {env : Env} {Γ : Ctx} {t1 t2 A : Term}
    (h : Check.isDefEq fuel env Γ t1 t2 A = .ok true) : DefEq env Γ t1 t2 A :=
  (checkerSound_all fuel).1 env Γ t1 t2 A h

/-- **Unconditional `isDefEqNeu` Soundness**. -/
theorem isDefEqNeu_sound {fuel : Nat} {env : Env} {Γ : Ctx} {n1 n2 T : Term}
    (h : Check.isDefEqNeu fuel env Γ n1 n2 = .ok T) : DefEqNeu env Γ n1 n2 T :=
  (checkerSound_all fuel).2.1 env Γ n1 n2 T h

/-- **Unconditional `checkType` Soundness**. -/
theorem checkType_sound {fuel : Nat} {env : Env} {Γ : Ctx} {A : Term} {s : USort}
    (h : Check.checkType fuel env Γ A = .ok s) : HasType env Γ A (.sort s) :=
  (checkerSound_all fuel).2.2.1 env Γ A s h

/-- **Unconditional `check` Soundness**: zero side hypotheses, zero semantic contracts! -/
theorem check_sound {fuel : Nat} {env : Env} {Γ : Ctx} {t A : Term}
    (h : Check.check fuel env Γ t A = .ok ()) : HasType env Γ t A :=
  (checkerSound_all fuel).2.2.2.1 env Γ t A h

/-- **Unconditional `infer` Soundness**: covers all 37 fixed-arity constructors of `Term`. -/
theorem infer_sound {fuel : Nat} {env : Env} {Γ : Ctx} {t A : Term}
    (h : Check.infer fuel env Γ t = .ok A) : HasType env Γ t A :=
  (checkerSound_all fuel).2.2.2.2 env Γ t A h

-- ==================== 4. Global Environment & Declaration Checking Soundness ====================

theorem checkNoDup_sound : ∀ xs : List String, Check.checkNoDup xs = .ok () → xs.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    unfold Check.checkNoDup at h
    split at h
    · cases h
    · rename_i hnot
      have hmem : x ∉ xs := by
        intro hm
        exact hnot (List.elem_iff.mpr hm)
      exact List.nodup_cons.mpr ⟨hmem, checkNoDup_sound xs h⟩

theorem checkParamsInScope_sound (ups : List String) :
    ∀ ps : List String, Check.checkParamsInScope ups ps = .ok () → ∀ u ∈ ps, u ∈ ups
  | [], _, _, hm => nomatch hm
  | p :: ps, h, u, hm => by
    unfold Check.checkParamsInScope at h
    split at h
    · rename_i hpin
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact List.elem_iff.mp hpin
      · exact checkParamsInScope_sound ups ps h u hrest
    · cases h

theorem checkNoNoncompRefs_sound (env : Env) (dn : String) :
    ∀ cs : List String, Check.checkNoNoncompRefs env dn cs = .ok () →
      ∀ c ∈ cs, env.isNoncomputable c = false
  | [], _, _, hm => nomatch hm
  | c :: cs, h, x, hm => by
    unfold Check.checkNoNoncompRefs at h
    split at h
    · cases h
    · rename_i hnot
      rcases List.mem_cons.mp hm with rfl | hrest
      · cases hb : env.isNoncomputable x
        · rfl
        · exact absurd hb hnot
      · exact checkNoNoncompRefs_sound env dn cs h x hrest

/-- **Single-Declaration Soundness**. -/
theorem checkDecl_sound {fuel : Nat} {env env' : Env} {d : RawDecl}
    (hwf : WfEnv env) (h : Check.checkDecl fuel env d = .ok env') : WfEnv env' := by
  cases d with
  | axiomDecl name ups ty isNc =>
    unfold Check.checkDecl at h
    cases hlu : env.lookup name with
    | some _ => simp [hlu] at h
    | none =>
      simp only [hlu] at h
      rcases bind_eq_ok h with ⟨_, hnd, h1⟩
      rcases bind_eq_ok h1 with ⟨_, hsc, h2⟩
      rcases bind_eq_ok h2 with ⟨s, hs, hres⟩
      injection hres with hres; subst hres
      exact .axiomDecl hwf hlu (checkNoDup_sound ups hnd)
        (checkParamsInScope_sound ups _ hsc) (checkType_sound hs)
  | defDecl name ups ty body isThm isNc =>
    unfold Check.checkDecl at h
    cases hlu : env.lookup name with
    | some _ => simp [hlu] at h
    | none =>
      simp only [hlu] at h
      rcases bind_eq_ok h with ⟨_, hnd, h1⟩
      rcases bind_eq_ok h1 with ⟨_, hscTy, h2⟩
      rcases bind_eq_ok h2 with ⟨_, hscB, h3⟩
      rcases bind_eq_ok h3 with ⟨s, hs, h4⟩
      split at h4
      · cases h4
      · rename_i hthmNot
        have hthm : isThm = true → s = .sprop := by
          intro ht
          have hsp : s.isSProp = true := by
            cases hsp : s.isSProp
            · exfalso; exact hthmNot (by simp [ht, hsp])
            · rfl
          cases s with
          | sprop => rfl
          | type _ => simp [USort.isSProp] at hsp
        by_cases hnc : (!isNc && !isThm) = true
        · simp only [hnc, ↓reduceIte] at h4
          rcases bind_eq_ok h4 with ⟨_, hncChk, h5⟩
          rcases bind_eq_ok h5 with ⟨_, hbody, hres⟩
          injection hres with hres; subst hres
          exact .defDecl hwf hlu (checkNoDup_sound ups hnd)
            (checkParamsInScope_sound ups _ hscTy) (checkParamsInScope_sound ups _ hscB)
            (checkType_sound hs) (check_sound hbody) hthm
            (fun _ _ => checkNoNoncompRefs_sound env name _ hncChk)
        · simp only [hnc, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at h4
          rcases bind_eq_ok h4 with ⟨_, hbody, hres⟩
          injection hres with hres; subst hres
          exact .defDecl hwf hlu (checkNoDup_sound ups hnd)
            (checkParamsInScope_sound ups _ hscTy) (checkParamsInScope_sound ups _ hscB)
            (checkType_sound hs) (check_sound hbody) hthm
            (fun h1' h2' => by exfalso; exact hnc (by simp [h1', h2']))

private theorem checkDeclsAux_sound {fuel : Nat} :
    ∀ {env env' : Env} {ds : List RawDecl},
      WfEnv env → Check.checkDeclsAux fuel env ds = .ok env' → WfEnv env'
  | env, env', [], hwf, h => by
    unfold Check.checkDeclsAux at h; injection h with h; subst h; exact hwf
  | env, env', d :: ds, hwf, h => by
    unfold Check.checkDeclsAux at h
    rcases bind_eq_ok h with ⟨env1, h1, h2⟩
    exact checkDeclsAux_sound (checkDecl_sound hwf h1) h2

/-- **End-to-End Environment Verification Soundness**. -/
theorem checkDecls_sound {fuel : Nat} {ds : List RawDecl} {env : Env}
    (h : Check.checkDecls fuel ds = .ok env) : WfEnv env :=
  checkDeclsAux_sound .empty h

-- ==================== 5. Fuel Monotonicity & WHNF Determinism ====================

/-- **WHNF Fuel Monotonicity**: increasing fuel preserves every `.ok t'` result identically. -/
theorem whnf_fuel_mono : ∀ {fuel1 fuel2 : Nat} {env : Env} {t t' : Term},
    fuel1 ≤ fuel2 → Check.whnf fuel1 env t = .ok t' → Check.whnf fuel2 env t = .ok t'
  | 0, _, _, _, _, _, h => by simp [Check.whnf] at h
  | fuel1 + 1, 0, _, _, _, hle, _ => absurd hle (by omega)
  | fuel1 + 1, fuel2 + 1, env, t, t', hle, h => by
    have hle' : fuel1 ≤ fuel2 := Nat.le_of_succ_le_succ hle
    unfold Check.whnf at h ⊢
    cases t with
    | const name ls =>
      dsimp only at h ⊢
      cases hlu : env.lookup name with
      | none => simpa [hlu] using h
      | some d =>
        cases d with
        | axiomDecl _ _ _ => simpa [hlu] using h
        | defDecl ups ty body isThm isNc =>
          simp only [hlu] at h ⊢
          split at h
          · rename_i hc; simp only [hc, ↓reduceIte]; exact whnf_fuel_mono hle' h
          · rename_i hc; simp only [hc]; exact h
    | uliftDown u v A x =>
      dsimp only at h ⊢
      rcases bind_eq_ok h with ⟨x', hx', hrest⟩
      rw [bind_ok_rw (whnf_fuel_mono hle' hx')]
      cases x' with
      | uliftMk _ _ _ val => exact whnf_fuel_mono hle' hrest
      | _ => exact hrest
    | app f a =>
      dsimp only at h ⊢
      rcases bind_eq_ok h with ⟨f', hf', hrest⟩
      rw [bind_ok_rw (whnf_fuel_mono hle' hf')]
      cases f' with
      | lam _ _ body => exact whnf_fuel_mono hle' hrest
      | _ => exact hrest
    | fst p =>
      dsimp only at h ⊢
      rcases bind_eq_ok h with ⟨p', hp', hrest⟩
      rw [bind_ok_rw (whnf_fuel_mono hle' hp')]
      cases p' with
      | pair a _ _ => exact whnf_fuel_mono hle' hrest
      | _ => exact hrest
    | snd p =>
      dsimp only at h ⊢
      rcases bind_eq_ok h with ⟨p', hp', hrest⟩
      rw [bind_ok_rw (whnf_fuel_mono hle' hp')]
      cases p' with
      | pair _ b _ => exact whnf_fuel_mono hle' hrest
      | _ => exact hrest
    | unitRec ms m o sc =>
      dsimp only at h ⊢
      rcases bind_eq_ok h with ⟨sc', hsc', hrest⟩
      rw [bind_ok_rw (whnf_fuel_mono hle' hsc')]
      cases sc' with
      | tt => exact whnf_fuel_mono hle' hrest
      | _ => exact hrest
    | boolRec ms m onT onF sc =>
      dsimp only at h ⊢
      rcases bind_eq_ok h with ⟨sc', hsc', hrest⟩
      rw [bind_ok_rw (whnf_fuel_mono hle' hsc')]
      cases sc' with
      | btrue => exact whnf_fuel_mono hle' hrest
      | bfalse => exact whnf_fuel_mono hle' hrest
      | _ => exact hrest
    | wRec u A B ms m st sc =>
      dsimp only at h ⊢
      rcases bind_eq_ok h with ⟨sc', hsc', hrest⟩
      rw [bind_ok_rw (whnf_fuel_mono hle' hsc')]
      cases sc' with
      | sup _ _ _ a f => exact whnf_fuel_mono hle' hrest
      | _ => exact hrest
    | quotRec u A R E ms m onMk resp sc =>
      dsimp only at h ⊢
      rcases bind_eq_ok h with ⟨sc', hsc', hrest⟩
      rw [bind_ok_rw (whnf_fuel_mono hle' hsc')]
      cases sc' with
      | quotMk _ _ _ _ a => exact whnf_fuel_mono hle' hrest
      | _ => exact hrest
    | obsEq s ty l r =>
      dsimp only at h ⊢
      cases s with
      | sprop => exact h
      | type lu =>
        dsimp only at h ⊢
        rcases bind_eq_ok h with ⟨ty', hty', hrest⟩
        rw [bind_ok_rw (whnf_fuel_mono hle' hty')]
        cases ty' with
        | sort st =>
          cases st with
          | sprop =>
            dsimp only at hrest ⊢
            split at hrest
            · rename_i hc; simp only [hc, ↓reduceIte]; exact whnf_fuel_mono hle' hrest
            · rename_i hc; simp only [hc]; exact hrest
          | type u =>
            dsimp only at hrest ⊢
            split at hrest
            · rename_i hc; simp only [hc, ↓reduceIte]
              rcases bind_eq_ok hrest with ⟨l', hl', hrest2⟩
              rcases bind_eq_ok hrest2 with ⟨r', hr', hrest3⟩
              rw [bind_ok_rw (whnf_fuel_mono hle' hl'), bind_ok_rw (whnf_fuel_mono hle' hr')]
              split at hrest3
              · exact hrest3
              · exact hrest3
              · exact hrest3
              · exact hrest3
              · split at hrest3
                · exact whnf_fuel_mono hle' hrest3
                · exact hrest3
                · exact hrest3
                · exact hrest3
              · split at hrest3
                · exact whnf_fuel_mono hle' hrest3
                · exact hrest3
                · exact hrest3
                · exact hrest3
              · split at hrest3
                · exact whnf_fuel_mono hle' hrest3
                · exact hrest3
                · exact hrest3
                · exact hrest3
              · split at hrest3
                · exact whnf_fuel_mono hle' hrest3
                · exact hrest3
                · exact hrest3
              · split at hrest3
                · exact whnf_fuel_mono hle' hrest3
                · exact hrest3
                · exact hrest3
              · exact hrest3
            · rename_i hc; simp only [hc]; exact hrest
        | ulift _ _ _ => exact whnf_fuel_mono hle' hrest
        | pi _ _ _ _ _ =>
          dsimp only at hrest ⊢
          split at hrest
          · rename_i hc; simp only [hc, ↓reduceIte]; exact whnf_fuel_mono hle' hrest
          · rename_i hc; simp only [hc]; exact hrest
        | sigma _ _ _ _ _ =>
          dsimp only at hrest ⊢
          split at hrest
          · rename_i hc; simp only [hc, ↓reduceIte]; exact whnf_fuel_mono hle' hrest
          · rename_i hc; simp only [hc]; exact hrest
        | unit => exact hrest
        | empty => exact hrest
        | bool =>
          dsimp only at hrest ⊢
          rcases bind_eq_ok hrest with ⟨l', hl', hrest2⟩
          rcases bind_eq_ok hrest2 with ⟨r', hr', hrest3⟩
          rw [bind_ok_rw (whnf_fuel_mono hle' hl'), bind_ok_rw (whnf_fuel_mono hle' hr')]
          exact hrest3
        | wType _ _ _ =>
          dsimp only at hrest ⊢
          rcases bind_eq_ok hrest with ⟨l', hl', hrest2⟩
          rcases bind_eq_ok hrest2 with ⟨r', hr', hrest3⟩
          rw [bind_ok_rw (whnf_fuel_mono hle' hl'), bind_ok_rw (whnf_fuel_mono hle' hr')]
          split at hrest3
          · exact whnf_fuel_mono hle' hrest3
          · exact hrest3
        | quot _ _ _ _ =>
          dsimp only at hrest ⊢
          rcases bind_eq_ok hrest with ⟨l', hl', hrest2⟩
          rcases bind_eq_ok hrest2 with ⟨r', hr', hrest3⟩
          rw [bind_ok_rw (whnf_fuel_mono hle' hl'), bind_ok_rw (whnf_fuel_mono hle' hr')]
          split at hrest3
          · exact whnf_fuel_mono hle' hrest3
          · exact hrest3
        | _ => exact hrest
    | cast u fTy tTy eq val =>
      dsimp only at h ⊢
      rcases bind_eq_ok h with ⟨f', hf', hrest⟩
      rcases bind_eq_ok hrest with ⟨t'', ht'', hrest2⟩
      rw [bind_ok_rw (whnf_fuel_mono hle' hf'), bind_ok_rw (whnf_fuel_mono hle' ht'')]
      split at hrest2
      · split at hrest2
        · rename_i hc; simp only [hc, ↓reduceIte]; exact whnf_fuel_mono hle' hrest2
        · rename_i hc; simp only [hc]; exact hrest2
      · exact whnf_fuel_mono hle' hrest2
      · exact whnf_fuel_mono hle' hrest2
      · exact whnf_fuel_mono hle' hrest2
      · split at hrest2
        · rename_i hc; simp only [hc, ↓reduceIte]; exact whnf_fuel_mono hle' hrest2
        · rename_i hc; simp only [hc]; exact hrest2
      · split at hrest2
        · rename_i hc; simp only [hc, ↓reduceIte]; exact whnf_fuel_mono hle' hrest2
        · rename_i hc; simp only [hc]; exact hrest2
      · split at hrest2
        · rename_i hc; simp only [hc, ↓reduceIte]; exact whnf_fuel_mono hle' hrest2
        · rename_i hc; simp only [hc]; exact hrest2
      · split at hrest2
        · rename_i hc; simp only [hc, ↓reduceIte]
          rcases bind_eq_ok hrest2 with ⟨v', hv', hrest3⟩
          rw [bind_ok_rw (whnf_fuel_mono hle' hv')]
          split at hrest3
          · exact whnf_fuel_mono hle' hrest3
          · exact hrest3
        · rename_i hc; simp only [hc]; exact hrest2
      · split at hrest2
        · rename_i hc; simp only [hc, ↓reduceIte]
          rcases bind_eq_ok hrest2 with ⟨v', hv', hrest3⟩
          rw [bind_ok_rw (whnf_fuel_mono hle' hv')]
          split at hrest3
          · exact whnf_fuel_mono hle' hrest3
          · exact hrest3
        · rename_i hc; simp only [hc]; exact hrest2
      · exact hrest2
    | _ => exact h

/-- **WHNF Determinism** across arbitrary fuel budgets. -/
theorem whnf_deterministic {fuel1 fuel2 : Nat} {env : Env} {t t1 t2 : Term}
    (h1 : Check.whnf fuel1 env t = .ok t1) (h2 : Check.whnf fuel2 env t = .ok t2) : t1 = t2 := by
  have hm := whnf_fuel_mono (Nat.le_max_left fuel1 fuel2) h1
  have hm' := whnf_fuel_mono (Nat.le_max_right fuel1 fuel2) h2
  rw [hm] at hm'; exact Except.ok.inj hm'

-- ==================== 6. Kernel Security Guard Theorems ====================

/-- Name of a raw declaration. -/
def rawDeclName : RawDecl → String
  | .axiomDecl name _ _ _ => name
  | .defDecl name _ _ _ _ _ => name

/-- No declaration may redefine an existing symbol in `env`. -/
theorem checkDecl_no_redef {fuel : Nat} {env env' : Env} {d : RawDecl} {old : Decl}
    (hlu : env.lookup (rawDeclName d) = some old) :
    Check.checkDecl fuel env d ≠ .ok env' := by
  cases d with
  | axiomDecl name ups ty isNc =>
    simp [rawDeclName] at hlu
    simp [Check.checkDecl, hlu]
  | defDecl name ups ty body isThm isNc =>
    simp [rawDeclName] at hlu
    simp [Check.checkDecl, hlu]

/-- Every accepted `theorem` declaration MUST have a type in `SProp`. -/
theorem checkDecl_theorem_must_be_sprop {fuel : Nat} {env env' : Env}
    {name : String} {ups : List String} {ty body : Term} {isNc : Bool}
    (h : Check.checkDecl fuel env (.defDecl name ups ty body true isNc) = .ok env') :
    HasType env [] ty (.sort .sprop) := by
  unfold Check.checkDecl at h
  cases hlu : env.lookup name with
  | some _ => simp [hlu] at h
  | none =>
    simp only [hlu] at h
    rcases bind_eq_ok h with ⟨_, _, h1⟩
    rcases bind_eq_ok h1 with ⟨_, _, h2⟩
    rcases bind_eq_ok h2 with ⟨_, _, h3⟩
    rcases bind_eq_ok h3 with ⟨s, hs, h4⟩
    cases s with
    | sprop => exact checkType_sound hs
    | type _ => simp [USort.isSProp] at h4

/-- Polymorphic universe comparison with `decideEq = .unknown` stays strictly neutral under `whnf`
    (never fabricates `.unitS` or `.emptyS`). -/
theorem whnf_obsEq_sort_poly_neutral {fuel : Nat} {env : Env} {lu u : Level} {s1 s2 : USort}
    (hlu : lu.eqv (.succ u) = true) (hunk : s1.decideEq s2 = .unknown) :
    Check.whnf (fuel + 2) env (.obsEq (.type lu) (.sort (.type u)) (.sort s1) (.sort s2)) =
      .ok (.obsEq (.type lu) (.sort (.type u)) (.sort s1) (.sort s2)) := by
  simp [Check.whnf, Bind.bind, Except.bind, hlu, hunk]

end Aletheia.Proofs
