import Aletheia.Check

namespace Aletheia.Proofs

open Aletheia

/-!
# Complete Fuel Monotonicity & Determinism of Executable `NbE` and `Check`

Proves directly over ALL 22 mutual functions in `Aletheia.NbE` and ALL functions in
`Aletheia.Check` (`synth`, `check`, `checkType`, `checkAxiom`, `checkDef`, `checkInductive`,
`checkDecls`) with **zero `sorry`**:

1. **Fuel Monotonicity**: increasing the fuel budget `f1 ≤ f2` can NEVER alter an `.ok` result.
2. **Determinism**: any two successful runs with arbitrary fuel budgets `f1`, `f2` produce
   the **exact same** value / type / conversion verdict / verified environment!
-/

-- ==================== Combinator Lemmas for `Except String` ====================

private theorem bind_ok_mono {α β : Type} {m1 m2 : Except String α}
    {f1 f2 : α → Except String β} {b : β}
    (h1 : (m1 >>= f1) = .ok b)
    (hm : ∀ a, m1 = .ok a → m2 = .ok a)
    (hf : ∀ a, m1 = .ok a → f1 a = .ok b → f2 a = .ok b) :
    (m2 >>= f2) = .ok b := by
  cases hm1 : m1 with
  | error e => simp [hm1, Bind.bind, Except.bind] at h1
  | ok a =>
    simp only [hm1, Bind.bind, Except.bind] at h1
    have hm2 := hm a hm1
    simp only [hm2, Bind.bind, Except.bind]
    exact hf a hm1 h1

private theorem bind_ok_same {α β : Type} {m : Except String α}
    {f1 f2 : α → Except String β} {b : β}
    (h1 : (m >>= f1) = .ok b)
    (hf : ∀ a, m = .ok a → f1 a = .ok b → f2 a = .ok b) :
    (m >>= f2) = .ok b :=
  bind_ok_mono h1 (fun _ h => h) hf

private theorem ite_mono {P : Prop} [Decidable P] {α : Type} {t1 t2 e1 e2 : Except String α} {r : α}
    (h : (if P then t1 else e1) = .ok r)
    (ht : P → t1 = .ok r → t2 = .ok r)
    (he : ¬ P → e1 = .ok r → e2 = .ok r) :
    (if P then t2 else e2) = .ok r := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h ⊢; exact ht hp h
  · simp only [hp, ↓reduceIte] at h ⊢; exact he hp h

-- ==================== 1. Complete Fuel Monotonicity for `Aletheia.NbE` ====================

/-- Conjunction of fuel-monotonicity statements for all 22 mutual functions in `Aletheia.NbE`. -/
def NbEMonoAt (f1 f2 : Nat) : Prop :=
  (∀ genv venv t v, NbE.eval f1 genv venv t = .ok v → NbE.eval f2 genv venv t = .ok v) ∧
  (∀ genv venv ts vs, NbE.evalList f1 genv venv ts = .ok vs → NbE.evalList f2 genv venv ts = .ok vs) ∧
  (∀ genv n ls v, NbE.evalConst f1 genv n ls = .ok v → NbE.evalConst f2 genv n ls = .ok v) ∧
  (∀ genv s a b e x v, NbE.transportVal f1 genv s a b e x = .ok v → NbE.transportVal f2 genv s a b e x = .ok v) ∧
  (∀ genv cl a v, NbE.applyClosure f1 genv cl a = .ok v → NbE.applyClosure f2 genv cl a = .ok v) ∧
  (∀ genv f a v, NbE.apply f1 genv f a = .ok v → NbE.apply f2 genv f a = .ok v) ∧
  (∀ genv penv specs r, NbE.packTelescopeStages f1 genv penv specs = .ok r → NbE.packTelescopeStages f2 genv penv specs = .ok r) ∧
  (∀ genv penv specs v1 v2 r, NbE.evalObsEqTelescope f1 genv penv specs v1 v2 = .ok r → NbE.evalObsEqTelescope f2 genv penv specs v1 v2 = .ok r) ∧
  (∀ genv s ty l r v, NbE.evalObsEq f1 genv s ty l r = .ok v → NbE.evalObsEq f2 genv s ty l r = .ok v) ∧
  (∀ genv lvl l r v, NbE.evalObsEqType f1 genv lvl l r = .ok v → NbE.evalObsEqType f2 genv lvl l r = .ok v) ∧
  (∀ genv lvl a b e x v, NbE.evalCast f1 genv lvl a b e x = .ok v → NbE.evalCast f2 genv lvl a b e x = .ok v) ∧
  (∀ genv cn lmap tf fs rem sp ss st p1 p2 ce e1 e2 nf r,
    NbE.evalCastIndCtorLoop f1 genv cn lmap tf fs rem sp ss st p1 p2 ce e1 e2 nf = .ok r →
    NbE.evalCastIndCtorLoop f2 genv cn lmap tf fs rem sp ss st p1 p2 ce e1 e2 nf = .ok r) ∧
  (∀ genv n ls1 ls2 p1 p2 e x r,
    NbE.evalCastIndCtor f1 genv n ls1 ls2 p1 p2 e x = .ok r →
    NbE.evalCastIndCtor f2 genv n ls1 ls2 p1 p2 e x = .ok r) ∧
  (∀ genv lvl ty rel eqv ms m o rp sc v,
    NbE.evalQuotRec f1 genv lvl ty rel eqv ms m o rp sc = .ok v →
    NbE.evalQuotRec f2 genv lvl ty rel eqv ms m o rp sc = .ok v) ∧
  (∀ genv ind cn ls ms ps m bs lmap fs rem acc fe v,
    NbE.evalIndRecLoop f1 genv ind cn ls ms ps m bs lmap fs rem acc fe = .ok v →
    NbE.evalIndRecLoop f2 genv ind cn ls ms ps m bs lmap fs rem acc fe = .ok v) ∧
  (∀ genv ind ls ms ps m bs sc v,
    NbE.evalIndRec f1 genv ind ls ms ps m bs sc = .ok v →
    NbE.evalIndRec f2 genv ind ls ms ps m bs sc = .ok v) ∧
  (∀ genv lvl h ls args t, NbE.quoteHeadApps f1 genv lvl h ls args = .ok t → NbE.quoteHeadApps f2 genv lvl h ls args = .ok t) ∧
  (∀ genv lvl vs ts, NbE.quoteList f1 genv lvl vs = .ok ts → NbE.quoteList f2 genv lvl vs = .ok ts) ∧
  (∀ genv lvl v t, NbE.quote f1 genv lvl v = .ok t → NbE.quote f2 genv lvl v = .ok t) ∧
  (∀ genv lvl n t, NbE.quoteNeutral f1 genv lvl n = .ok t → NbE.quoteNeutral f2 genv lvl n = .ok t) ∧
  (∀ genv vt n r, NbE.inferNeutralTy f1 genv vt n = .ok r → NbE.inferNeutralTy f2 genv vt n = .ok r) ∧
  (∀ genv vt ty b, NbE.isSPropType f1 genv vt ty = .ok b → NbE.isSPropType f2 genv vt ty = .ok b) ∧
  (∀ genv lvl vt ty v1 v2 b, NbE.convTyped f1 genv lvl vt ty v1 v2 = .ok b → NbE.convTyped f2 genv lvl vt ty v1 v2 = .ok b) ∧
  (∀ genv lvl vt v1 v2 ac b, NbE.convVal f1 genv lvl vt v1 v2 ac = .ok b → NbE.convVal f2 genv lvl vt v1 v2 ac = .ok b) ∧
  (∀ genv lvl vt ps b, NbE.convValPairs f1 genv lvl vt ps = .ok b → NbE.convValPairs f2 genv lvl vt ps = .ok b) ∧
  (∀ genv lvl vt lmap env ps b, NbE.convTypedSpecPairs f1 genv lvl vt lmap env ps = .ok b → NbE.convTypedSpecPairs f2 genv lvl vt lmap env ps = .ok b) ∧
  (∀ genv lvl vt ind ls p1 p2 b, NbE.convIndParams f1 genv lvl vt ind ls p1 p2 = .ok b → NbE.convIndParams f2 genv lvl vt ind ls p1 p2 = .ok b) ∧
  (∀ genv lvl vt ind ci ls ps f1s f2s req b, NbE.convCtorFields f1 genv lvl vt ind ci ls ps f1s f2s req = .ok b → NbE.convCtorFields f2 genv lvl vt ind ci ls ps f1s f2s req = .ok b) ∧
  (∀ genv lvl vt n1 n2 b, NbE.convNeutral f1 genv lvl vt n1 n2 = .ok b → NbE.convNeutral f2 genv lvl vt n1 n2 = .ok b)

theorem nbe_fuel_mono : ∀ (f1 : Nat) {f2 : Nat}, f1 ≤ f2 → NbEMonoAt f1 f2
  | 0, _, _ => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (intros; rename_i h; first | contradiction | (simp only [NbE.quoteHeadApps, NbE.quoteList, NbE.quote, NbE.quoteNeutral, NbE.convTyped, NbE.convVal, NbE.convValPairs, NbE.convTypedSpecPairs, NbE.convIndParams, NbE.convCtorFields, NbE.convNeutral] at h; cases h))
  | f1 + 1, f2, hle => by
    cases f2 with
    | zero => omega
    | succ f2 =>
      have hsub : f1 ≤ f2 := Nat.le_of_succ_le_succ hle
      have ⟨hEval, hEvalList, hEvalConst, hTransport, hApplyCl, hApply, hPack, hObsTel,
            hObsEq, hObsEqTy, hCast, hCastLoop, hCastInd, hQuotRec, hIndLoop, hIndRec,
            hQuoteHead, hQuoteList, hQuote, hQuoteNeu, hInferNeu, hIsSProp,
            hConvTyped, hConvVal, hConvPairs, hConvSpec, hConvIndP, hConvCtorF, hConvNeu⟩ :=
        nbe_fuel_mono f1 hsub
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      -- 1. eval
      · intro genv venv t v h
        unfold NbE.eval at h ⊢
        cases t with
        | var ix => exact h
        | const n ls => exact hEvalConst genv n ls v h
        | sort s => exact h
        | pi n ds cs dom cod =>
          exact bind_ok_mono h (hEval genv venv dom) (fun _ _ h2 => h2)
        | lam n dom body =>
          exact bind_ok_mono h (hEval genv venv dom) (fun _ _ h2 => h2)
        | app f a =>
          exact bind_ok_mono h (hEval genv venv f) fun fv _ h1 =>
            bind_ok_mono h1 (hEval genv venv a) fun av _ h2 =>
              hApply genv fv av v h2
        | sigma n fs ss fst snd =>
          exact bind_ok_mono h (hEval genv venv fst) (fun _ _ h2 => h2)
        | pair fst snd sigTy =>
          exact bind_ok_mono h (hEval genv venv fst) fun _ _ h1 =>
            bind_ok_mono h1 (hEval genv venv snd) fun _ _ h2 =>
              bind_ok_mono h2 (hEval genv venv sigTy) (fun _ _ h3 => h3)
        | fst p => exact bind_ok_mono h (hEval genv venv p) (fun _ _ h1 => h1)
        | snd p => exact bind_ok_mono h (hEval genv venv p) (fun _ _ h1 => h1)
        | unitS | ttS | emptyS => exact h
        | exfalso t p =>
          exact bind_ok_mono h (hEval genv venv t) fun _ _ h1 =>
            bind_ok_mono h1 (hEval genv venv p) (fun _ _ h2 => h2)
        | obsEq s ty l r =>
          exact bind_ok_mono h (hEval genv venv ty) fun tyv _ h1 =>
            bind_ok_mono h1 (hEval genv venv l) fun lv _ h2 =>
              bind_ok_mono h2 (hEval genv venv r) fun rv _ h3 =>
                hObsEq genv s tyv lv rv v h3
        | refl s ty val =>
          exact bind_ok_mono h (hEval genv venv ty) fun _ _ h1 =>
            bind_ok_mono h1 (hEval genv venv val) (fun _ _ h2 => h2)
        | substS s ty m l r e p =>
          exact bind_ok_mono h (hEval genv venv ty) fun _ _ h1 =>
            bind_ok_mono h1 (hEval genv venv m) fun _ _ h2 =>
              bind_ok_mono h2 (hEval genv venv l) fun _ _ h3 =>
                bind_ok_mono h3 (hEval genv venv r) fun _ _ h4 =>
                  bind_ok_mono h4 (hEval genv venv e) fun _ _ h5 =>
                    bind_ok_mono h5 (hEval genv venv p) (fun _ _ h6 => h6)
        | cast lvl f t e val =>
          exact bind_ok_mono h (hEval genv venv f) fun fv _ h1 =>
            bind_ok_mono h1 (hEval genv venv t) fun tv _ h2 =>
              bind_ok_mono h2 (hEval genv venv e) fun ev _ h3 =>
                bind_ok_mono h3 (hEval genv venv val) fun vv _ h4 =>
                  hCast genv lvl fv tv ev vv v h4
        | castRefl lvl ty e val =>
          exact bind_ok_mono h (hEval genv venv ty) fun _ _ h1 =>
            bind_ok_mono h1 (hEval genv venv e) fun _ _ h2 =>
              bind_ok_mono h2 (hEval genv venv val) (fun _ _ h3 => h3)
        | quot lvl ty rel eqv =>
          exact bind_ok_mono h (hEval genv venv ty) fun _ _ h1 =>
            bind_ok_mono h1 (hEval genv venv rel) fun _ _ h2 =>
              bind_ok_mono h2 (hEval genv venv eqv) (fun _ _ h3 => h3)
        | quotMk lvl ty rel eqv val =>
          exact bind_ok_mono h (hEval genv venv ty) fun _ _ h1 =>
            bind_ok_mono h1 (hEval genv venv rel) fun _ _ h2 =>
              bind_ok_mono h2 (hEval genv venv eqv) fun _ _ h3 =>
                bind_ok_mono h3 (hEval genv venv val) (fun _ _ h4 => h4)
        | quotRec lvl ty rel eqv ms m onMk resp sc =>
          exact bind_ok_mono h (hEval genv venv ty) fun tyv _ h1 =>
            bind_ok_mono h1 (hEval genv venv rel) fun rv _ h2 =>
              bind_ok_mono h2 (hEval genv venv eqv) fun ev _ h3 =>
                bind_ok_mono h3 (hEval genv venv m) fun mv _ h4 =>
                  bind_ok_mono h4 (hEval genv venv onMk) fun ov _ h5 =>
                    bind_ok_mono h5 (hEval genv venv resp) fun rpv _ h6 =>
                      bind_ok_mono h6 (hEval genv venv sc) fun sv _ h7 =>
                        hQuotRec genv lvl tyv rv ev ms mv ov rpv sv v h7
        | indRec ind ls ms ps m bs sc =>
          exact bind_ok_mono h (hEvalList genv venv ps) fun pvs _ h1 =>
            bind_ok_mono h1 (hEval genv venv m) fun mv _ h2 =>
              bind_ok_mono h2 (hEvalList genv venv bs) fun bvs _ h3 =>
                bind_ok_mono h3 (hEval genv venv sc) fun sv _ h4 =>
                  hIndRec genv ind ls ms pvs mv bvs sv v h4
      -- 2. evalList
      · intro genv venv ts vs h
        cases ts with
        | nil => exact h
        | cons t rest =>
          unfold NbE.evalList at h ⊢
          exact bind_ok_mono h (hEval genv venv t) fun _ _ h1 =>
            bind_ok_mono h1 (hEvalList genv venv rest) (fun _ _ h2 => h2)
      -- 3. evalConst
      · intro genv n ls v h
        unfold NbE.evalConst at h ⊢
        cases hg : genv.get n with
        | none => simp only [hg] at h ⊢; exact h
        | some e =>
          simp only [hg] at h ⊢
          cases e with
          | defn ups _ _ body isThm _ =>
            exact ite_mono h (fun _ h1 => h1) (fun _ h1 => hEval genv [] (body.substLevels (ups.zip ls)) v h1)
          | axiomDecl _ _ _ _ => exact h
          | inductiveDecl _ => exact h
          | ctorDecl _ _ _ _ _ => exact h
      -- 4. transportVal
      · intro genv s a b e x v h
        unfold NbE.transportVal at h ⊢
        cases s with
        | sprop => exact bind_ok_same h fun fwd _ h1 => hApply genv fwd x v h1
        | type lvl => exact hCast genv lvl a b e x v h
      -- 5. applyClosure
      · intro genv cl a v h
        unfold NbE.applyClosure at h ⊢
        cases cl with
        | term env body => exact hEval genv (env ++ [a]) body v h
        | const _ => exact h
        | obsEqPi cs cod lhs rhs =>
          exact bind_ok_mono h (hApplyCl genv cod a) fun codX _ h1 =>
            bind_ok_mono h1 (hApply genv lhs a) fun lx _ h2 =>
              bind_ok_mono h2 (hApply genv rhs a) fun rx _ h3 =>
                hObsEq genv cs codX lx rx v h3
        | obsEqSigma fs ss dom cod l1 r1 l2 r2 =>
          cases ss with
          | sprop => exact h
          | type sndLvl =>
            exact bind_ok_mono h (hApplyCl genv cod l1) fun bLhs _ h1 =>
              bind_ok_mono h1 (hApplyCl genv cod r1) fun bRhs _ h2 =>
                bind_ok_mono h2 (hCast genv sndLvl bLhs bRhs _ l2) fun casted _ h3 =>
                  hObsEq genv (.type sndLvl) bRhs casted r2 v h3
        | obsEqTypePiOuter _ _ _ _ _ _ => exact h
        | obsEqTypePiInner ds cs d1 c1 d2 c2 eqD =>
          exact bind_ok_mono h (hTransport genv ds d2 d1 eqD a) fun x1 _ h1 =>
            bind_ok_mono h1 (hApplyCl genv c1 x1) fun v1 _ h2 =>
              bind_ok_mono h2 (hApplyCl genv c2 a) fun v2 _ h3 =>
                hObsEq genv cs.sortOf (.sort cs) v1 v2 v h3
        | obsEqTypeSigmaOuter _ _ _ _ _ _ => exact h
        | obsEqTypeSigmaInner fs ss f1 s1 f2 s2 eqF =>
          exact bind_ok_mono h (hTransport genv fs f1 f2 eqF a) fun x2 _ h1 =>
            bind_ok_mono h1 (hApplyCl genv s1 a) fun v1 _ h2 =>
              bind_ok_mono h2 (hApplyCl genv s2 x2) fun v2 _ h3 =>
                hObsEq genv ss.sortOf (.sort ss) v1 v2 v h3
        | obsEqTypeQuotOuter _ _ _ _ _ => exact h
        | obsEqTypeQuotX _ _ _ _ _ _ => exact h
        | obsEqTypeQuotY lvl t1 r1 t2 r2 eqT x =>
          exact bind_ok_mono h (hApply genv r1 x) fun r1x _ h1 =>
            bind_ok_mono h1 (hApply genv r1x a) fun lhs _ h2 =>
              bind_ok_mono h2 (hCast genv lvl t1 t2 eqT x) fun x2 _ h3 =>
                bind_ok_mono h3 (hCast genv lvl t1 t2 eqT a) fun y2 _ h4 =>
                  bind_ok_mono h4 (hApply genv r2 x2) fun r2x _ h5 =>
                    bind_ok_mono h5 (hApply genv r2x y2) fun rhs _ h6 =>
                      hObsEq genv USort.type0 (.sort .sprop) lhs rhs v h6
        | castPi ds clvl d1 c1 d2 c2 eq fn =>
          exact bind_ok_same h fun eqD _ h1 =>
            bind_ok_same h1 fun eqCF _ h2 =>
              bind_ok_mono h2 (hTransport genv ds d2 d1 eqD a) fun x1 _ h3 =>
                bind_ok_mono h3 (hApplyCl genv c1 x1) fun v1 _ h4 =>
                  bind_ok_mono h4 (hApplyCl genv c2 a) fun v2 _ h5 =>
                    bind_ok_mono h5 (hApply genv eqCF a) fun eqC _ h6 =>
                      bind_ok_mono h6 (hApply genv fn x1) fun fx _ h7 =>
                        hCast genv clvl v1 v2 eqC fx v h7
        | indRecIH ind ls ms ps m bs ffn remD denv =>
          exact bind_ok_mono h (hApply genv ffn a) fun nextFn _ h1 =>
            match remD with
            | [] => hIndRec genv ind ls ms ps m bs nextFn v h1
            | (_, nextDomT) :: _ =>
              bind_ok_mono h1 (hEval genv (denv ++ [a]) nextDomT) (fun _ _ h2 => h2)
        | unpackTupleEval penv arity body =>
          exact bind_ok_same h fun unp _ h1 => hEval genv (penv ++ unp) body v h1
        | congMotive cs cty flhs fcl =>
          exact bind_ok_mono h (hApplyCl genv fcl a) fun fz _ h1 =>
            hObsEq genv cs cty flhs fz v h1
      -- 6. apply
      · intro genv f a v h
        unfold NbE.apply at h ⊢
        cases f with
        | lam _ _ body => exact hApplyCl genv body a v h
        | _ => exact h
      -- 7. packTelescopeStages
      · intro genv penv specs r h
        unfold NbE.packTelescopeStages at h ⊢
        cases specs with
        | nil => exact h
        | cons hd _ =>
          exact bind_ok_mono h (hEval genv penv hd.2.2) (fun _ _ h1 => h1)
      -- 8. evalObsEqTelescope
      · intro genv penv specs v1 v2 r h
        unfold NbE.evalObsEqTelescope at h ⊢
        exact bind_ok_mono h (hPack genv penv specs) fun pair _ h1 => by
          cases h1g : pair.1.getLast? with
          | none => simp only [h1g] at h1 ⊢; exact h1
          | some ps =>
            simp only [h1g] at h1 ⊢
            cases h2g : pair.2.getLast? with
            | none => simp only [h2g] at h1 ⊢; exact h1
            | some pt =>
              simp only [h2g] at h1 ⊢
              exact bind_ok_same h1 fun lp _ h2 =>
                bind_ok_same h2 fun rp _ h3 =>
                  hObsEq genv ps pt lp rp r h3
      -- 9. evalObsEq
      · intro genv s ty l r v h
        unfold NbE.evalObsEq at h ⊢
        refine ite_mono h (fun _ h1 => h1) fun _ h1 => ?_
        cases ty with
        | sort s' =>
          cases s' with
          | sprop => exact h1
          | type u => exact hObsEqTy genv u l r v h1
        | pi _ _ _ _ _ => exact h1
        | sigma _ fs ss fst snd =>
          exact bind_ok_same h1 fun l1 _ h2 =>
            bind_ok_same h2 fun r1 _ h3 =>
              bind_ok_same h3 fun l2 _ h4 =>
                bind_ok_same h4 fun r2 _ h5 =>
                  bind_ok_mono h5 (hObsEq genv fs fst l1 r1) (fun _ _ h6 => h6)
        | quot _ _ rel _ =>
          cases l with
          | quotMk _ _ _ _ a =>
            cases r with
            | quotMk _ _ _ _ b =>
              exact bind_ok_mono h1 (hApply genv rel a) fun ra _ h2 => hApply genv ra b v h2
            | _ => exact h1
          | _ => exact h1
        | ind name ls ps =>
          cases l with
          | ctor n1 ci _ _ f1s =>
            cases r with
            | ctor n2 cj _ _ f2s =>
              refine ite_mono h1 (fun _ h2 => ?_) (fun _ h2 => h2)
              refine ite_mono h2 (fun _ h3 => h3) fun _ h3 => ?_
              cases hgi : genv.getInductive name with
              | none => simp only [hgi] at h3 ⊢; exact h3
              | some ind =>
                simp only [hgi] at h3 ⊢
                cases hci : ind.ctors[ci]? with
                | none => simp only [hci] at h3 ⊢; exact h3
                | some ctor =>
                  simp only [hci] at h3 ⊢
                  exact ite_mono h3 (fun _ h4 => h4) fun _ h4 =>
                    hObsTel genv ps _ f1s f2s v h4
            | _ => exact h1
          | _ => exact h1
        | _ => exact h1
      -- 10. evalObsEqType
      · intro genv lvl l r v h
        unfold NbE.evalObsEqType at h ⊢
        cases l with
        | pi _ ds1 cs1 d1 c1 =>
          cases r with
          | pi _ ds2 cs2 d2 c2 =>
            cases hjd : USort.join ds1 ds2 with
            | none => simp only [hjd] at h ⊢; exact h
            | some ds =>
              simp only [hjd] at h ⊢
              cases hjc : USort.join cs1 cs2 with
              | none => simp only [hjc] at h ⊢; exact h
              | some cs =>
                simp only [hjc] at h ⊢
                exact bind_ok_mono h (hObsEq genv ds.sortOf (.sort ds) d2 d1) (fun _ _ h1 => h1)
          | _ => exact h
        | sigma _ fs1 ss1 f1 s1 =>
          cases r with
          | sigma _ fs2 ss2 f2 s2 =>
            cases hjf : USort.join fs1 fs2 with
            | none => simp only [hjf] at h ⊢; exact h
            | some fs =>
              simp only [hjf] at h ⊢
              cases hjs : USort.join ss1 ss2 with
              | none => simp only [hjs] at h ⊢; exact h
              | some ss =>
                simp only [hjs] at h ⊢
                exact bind_ok_mono h (hObsEq genv fs.sortOf (.sort fs) f1 f2) (fun _ _ h1 => h1)
          | _ => exact h
        | quot l1 t1 r1 _ =>
          cases r with
          | quot l2 t2 r2 _ =>
            exact bind_ok_mono h (hObsEq genv (.type (.succ (Level.mkMax l1 l2))) (.sort (.type (Level.mkMax l1 l2))) t1 t2)
              (fun _ _ h1 => h1)
          | _ => exact h
        | ind n1 ls1 p1 =>
          cases r with
          | ind n2 ls2 p2 =>
            refine ite_mono h (fun _ h1 => h1) fun _ h1 => ?_
            cases hdl : NbE.decideLevelListEq ls1 ls2 with
            | disjoint => simp only [hdl] at h1 ⊢; exact h1
            | unknown => simp only [hdl] at h1 ⊢; exact h1
            | equal =>
              simp only [hdl] at h1 ⊢
              refine ite_mono h1 (fun _ h2 => h2) fun _ h2 => ?_
              cases hgi : genv.getInductive n1 with
              | none => simp only [hgi] at h2 ⊢; exact h2
              | some ind =>
                simp only [hgi] at h2 ⊢
                exact hObsTel genv [] _ p1 p2 v h2
          | _ => exact h
        | _ => cases r <;> exact h
      -- 11. evalCast
      · intro genv lvl a b e x v h
        unfold NbE.evalCast at h ⊢
        cases a with
        | ind n1 ls1 p1 =>
          cases b with
          | ind n2 ls2 p2 =>
            cases p1 with
            | nil =>
              cases p2 with
              | nil => exact h
              | cons _ _ =>
                refine ite_mono h (fun _ h1 => ?_) (fun _ h1 => h1)
                exact bind_ok_mono h1 (hCastInd genv n1 ls1 ls2 _ _ e x) (fun _ _ h2 => h2)
            | cons _ _ =>
              refine ite_mono h (fun _ h1 => ?_) (fun _ h1 => h1)
              exact bind_ok_mono h1 (hCastInd genv n1 ls1 ls2 _ _ e x) (fun _ _ h2 => h2)
          | _ => cases p1 <;> exact h
        | sigma _ fs1 ss1 f1 s1 =>
          cases b with
          | sigma _ fs2 ss2 f2 s2 =>
            cases hjf : USort.join fs1 fs2 with
            | none => simp only [hjf] at h ⊢; exact h
            | some fs =>
              simp only [hjf] at h ⊢
              cases hjs : USort.join ss1 ss2 with
              | none => simp only [hjs] at h ⊢; exact h
              | some ss =>
                simp only [hjs] at h ⊢
                refine ite_mono h (fun _ h1 => ?_) (fun _ h1 => h1)
                exact bind_ok_same h1 fun p1 _ h2 =>
                  bind_ok_same h2 fun p2 _ h3 =>
                    bind_ok_same h3 fun eq1 _ h4 =>
                      bind_ok_same h4 fun eq2Fn _ h5 =>
                        bind_ok_mono h5 (hTransport genv fs f1 f2 eq1 p1) fun np1 _ h6 =>
                          bind_ok_mono h6 (hApplyCl genv s1 p1) fun b1 _ h7 =>
                            bind_ok_mono h7 (hApplyCl genv s2 np1) fun b2 _ h8 =>
                              bind_ok_mono h8 (hApply genv eq2Fn p1) fun eq2 _ h9 =>
                                bind_ok_mono h9 (hTransport genv ss b1 b2 eq2 p2) (fun _ _ h10 => h10)
          | _ => exact h
        | quot ql1 t1 _ _ =>
          cases b with
          | quot ql2 t2 r2 e2 =>
            cases x with
            | quotMk _ _ _ _ a =>
              exact bind_ok_same h fun eq1 _ h1 =>
                bind_ok_mono h1 (hCast genv (Level.mkMax ql1 ql2) t1 t2 eq1 a) (fun _ _ h2 => h2)
            | _ => exact h
          | _ => exact h
        | pi _ _ cs1 _ _ =>
          cases cs1 <;> cases b with
          | pi _ _ cs2 _ _ => cases cs2 <;> exact h
          | _ => exact h
        | _ => cases b <;> exact h
      -- 12. evalCastIndCtorLoop
      · intro genv cn lmap tf fs rem sp ss st p1 p2 ce e1 e2 nf r h
        cases rem with
        | nil => exact h
        | cons hd rest =>
          rcases hd with ⟨field, i⟩
          unfold NbE.evalCastIndCtorLoop at h ⊢
          cases hfi : fs[i]? with
          | none => simp only [hfi] at h ⊢; exact h
          | some fval =>
            simp only [hfi] at h ⊢
            exact bind_ok_mono h (hEval genv e1 (field.ty.substLevels lmap)) fun fty1 _ h1 =>
              bind_ok_mono h1 (hEval genv e2 (field.ty.substLevels lmap)) fun fty2 _ h2 => by
                cases hss : ss.getLast? with
                | none => simp only [hss] at h2 ⊢; exact h2
                | some packS =>
                  simp only [hss] at h2 ⊢
                  cases hst : st.getLast? with
                  | none => simp only [hst] at h2 ⊢; exact h2
                  | some packT =>
                    simp only [hst] at h2 ⊢
                    exact bind_ok_mono h2 (hTransport genv (field.sort.subst lmap) fty1 fty2 _ fval) fun newF _ h3 =>
                      ite_mono h3
                        (fun _ h4 => bind_ok_mono h4 (hObsEq genv _ _ _ _) fun eqSig _ h5 =>
                          hCastLoop genv cn lmap tf fs rest _ _ _ _ _ _ _ _ _ r h5)
                        (fun _ h4 => hCastLoop genv cn lmap tf fs rest _ _ _ _ _ _ _ _ _ r h4)
      -- 13. evalCastIndCtor
      · intro genv n ls1 ls2 p1 p2 e x r h
        unfold NbE.evalCastIndCtor at h ⊢
        cases x with
        | ctor indName ctorIdx _ _ fields =>
          refine ite_mono h (fun _ h1 => h1) fun _ h1 => ?_
          cases hgi : genv.getInductive n with
          | none => simp only [hgi] at h1 ⊢; exact h1
          | some ind =>
            simp only [hgi] at h1 ⊢
            cases hci : ind.ctors[ctorIdx]? with
            | none => simp only [hci] at h1 ⊢; exact h1
            | some ctor =>
              simp only [hci] at h1 ⊢
              exact bind_ok_mono h1 (hPack genv [] _) fun pair _ h2 =>
                bind_ok_same h2 fun pk1 _ h3 =>
                  bind_ok_same h3 fun pk2 _ h4 =>
                    bind_ok_mono h4 (hCastLoop genv ctor.name _ ctor.fields.length fields _ _ pair.1 pair.2 pk1 pk2 e p1 p2 [])
                      (fun _ _ h5 => h5)
        | _ => exact h
      -- 14. evalQuotRec
      · intro genv lvl ty rel eqv ms m o rp sc v h
        unfold NbE.evalQuotRec at h ⊢
        cases sc with
        | quotMk _ _ _ _ x => exact hApply genv o x v h
        | _ => exact h
      -- 15. evalIndRecLoop
      · intro genv ind cn ls ms ps m bs lmap fs rem acc fe v h
        cases rem with
        | nil => exact h
        | cons hd rest =>
          rcases hd with ⟨field, i⟩
          unfold NbE.evalIndRecLoop at h ⊢
          cases hfi : fs[i]? with
          | none => simp only [hfi] at h ⊢; exact h
          | some fv =>
            simp only [hfi] at h ⊢
            exact bind_ok_mono h (hApply genv acc fv) fun acc1 _ h1 => by
              cases hr : field.recShape with
              | nonRec =>
                simp only [hr] at h1 ⊢
                exact bind_ok_same h1 fun acc2 _ h2 =>
                  hIndLoop genv ind cn ls ms ps m bs lmap fs rest acc2 (fe ++ [fv]) v h2
              | recField doms =>
                cases doms with
                | nil =>
                  simp only [hr] at h1 ⊢
                  exact bind_ok_mono h1 (hIndRec genv ind ls ms ps m bs fv) fun ih _ h2 =>
                    bind_ok_mono h2 (hApply genv acc1 ih) fun acc2 _ h3 =>
                      hIndLoop genv ind cn ls ms ps m bs lmap fs rest acc2 (fe ++ [fv]) v h3
                | cons d0 restD =>
                  simp only [hr] at h1 ⊢
                  exact bind_ok_mono h1 (hEval genv fe (d0.2.2.substLevels lmap)) fun d0v _ h2 =>
                    bind_ok_mono h2 (hApply genv acc1 _) fun acc2 _ h3 =>
                      hIndLoop genv ind cn ls ms ps m bs lmap fs rest acc2 (fe ++ [fv]) v h3
      -- 16. evalIndRec
      · intro genv ind ls ms ps m bs sc v h
        unfold NbE.evalIndRec at h ⊢
        cases sc with
        | ctor cn ci _ _ fs =>
          refine ite_mono h (fun _ h1 => h1) fun _ h1 => ?_
          cases hgi : genv.getInductive ind with
          | none => simp only [hgi] at h1 ⊢; exact h1
          | some decl =>
            simp only [hgi] at h1 ⊢
            cases hci : decl.ctors[ci]? with
            | none => simp only [hci] at h1 ⊢; exact h1
            | some ctor =>
              simp only [hci] at h1 ⊢
              cases hbi : bs[ci]? with
              | none => simp only [hbi] at h1 ⊢; exact h1
              | some branch =>
                simp only [hbi] at h1 ⊢
                exact hIndLoop genv ind ctor.name ls ms ps m bs (decl.levelMap ls) fs ctor.fields.zipIdx branch ps v h1
        | _ => exact h
      -- 17. quoteHeadApps
      · intro genv lvl hd ls args t h
        unfold NbE.quoteHeadApps at h ⊢
        exact bind_ok_mono h (hQuoteList genv lvl args) (fun _ _ h1 => h1)
      -- 18. quoteList
      · intro genv lvl vs ts h
        cases vs with
        | nil => simp only [NbE.quoteList] at h ⊢; exact h
        | cons v rest =>
          unfold NbE.quoteList at h ⊢
          exact bind_ok_mono h (hQuote genv lvl v) fun _ _ h1 =>
            bind_ok_mono h1 (hQuoteList genv lvl rest) (fun _ _ h2 => h2)
      -- 19. quote
      · intro genv lvl v t h
        unfold NbE.quote at h ⊢
        cases v with
        | neu n => exact hQuoteNeu genv lvl n t h
        | sort _ | unitS | ttS | emptyS => exact h
        | pi _ _ _ dom cod =>
          exact bind_ok_mono h (hQuote genv lvl dom) fun _ _ h1 =>
            bind_ok_mono h1 (hApplyCl genv cod (Val.var lvl)) fun cv _ h2 =>
              bind_ok_mono h2 (hQuote genv (lvl + 1) cv) (fun _ _ h3 => h3)
        | lam _ dom body =>
          exact bind_ok_mono h (hQuote genv lvl dom) fun _ _ h1 =>
            bind_ok_mono h1 (hApplyCl genv body (Val.var lvl)) fun bv _ h2 =>
              bind_ok_mono h2 (hQuote genv (lvl + 1) bv) (fun _ _ h3 => h3)
        | sigma _ _ _ fst snd =>
          exact bind_ok_mono h (hQuote genv lvl fst) fun _ _ h1 =>
            bind_ok_mono h1 (hApplyCl genv snd (Val.var lvl)) fun sv _ h2 =>
              bind_ok_mono h2 (hQuote genv (lvl + 1) sv) (fun _ _ h3 => h3)
        | pair fst snd sigTy =>
          exact bind_ok_mono h (hQuote genv lvl fst) fun _ _ h1 =>
            bind_ok_mono h1 (hQuote genv lvl snd) fun _ _ h2 =>
              bind_ok_mono h2 (hQuote genv lvl sigTy) (fun _ _ h3 => h3)
        | quot _ ty rel eqv =>
          exact bind_ok_mono h (hQuote genv lvl ty) fun _ _ h1 =>
            bind_ok_mono h1 (hQuote genv lvl rel) fun _ _ h2 =>
              bind_ok_mono h2 (hQuote genv lvl eqv) (fun _ _ h3 => h3)
        | quotMk _ ty rel eqv val =>
          exact bind_ok_mono h (hQuote genv lvl ty) fun _ _ h1 =>
            bind_ok_mono h1 (hQuote genv lvl rel) fun _ _ h2 =>
              bind_ok_mono h2 (hQuote genv lvl eqv) fun _ _ h3 =>
                bind_ok_mono h3 (hQuote genv lvl val) (fun _ _ h4 => h4)
        | ind n ls ps => exact hQuoteHead genv lvl n ls ps t h
        | partialInd n ls _ args => exact hQuoteHead genv lvl n ls args t h
        | ctor ind ci ls ps fs => exact hQuoteHead genv lvl (NbE.ctorNameOf genv ind ci) ls (ps ++ fs) t h
        | partialCtor ind ci ls _ _ args => exact hQuoteHead genv lvl (NbE.ctorNameOf genv ind ci) ls args t h
      -- 20. quoteNeutral
      · intro genv lvl n t h
        unfold NbE.quoteNeutral at h ⊢
        cases n with
        | var _ | const _ _ => exact h
        | app f a =>
          exact bind_ok_mono h (hQuoteNeu genv lvl f) fun _ _ h1 =>
            bind_ok_mono h1 (hQuote genv lvl a) (fun _ _ h2 => h2)
        | fst p => exact bind_ok_mono h (hQuoteNeu genv lvl p) (fun _ _ h1 => h1)
        | snd p => exact bind_ok_mono h (hQuoteNeu genv lvl p) (fun _ _ h1 => h1)
        | exfalso tt pp =>
          exact bind_ok_mono h (hQuote genv lvl tt) fun _ _ h1 =>
            bind_ok_mono h1 (hQuote genv lvl pp) (fun _ _ h2 => h2)
        | obsEq _ tt l r =>
          exact bind_ok_mono h (hQuote genv lvl tt) fun _ _ h1 =>
            bind_ok_mono h1 (hQuote genv lvl l) fun _ _ h2 =>
              bind_ok_mono h2 (hQuote genv lvl r) (fun _ _ h3 => h3)
        | refl _ tt val =>
          exact bind_ok_mono h (hQuote genv lvl tt) fun _ _ h1 =>
            bind_ok_mono h1 (hQuote genv lvl val) (fun _ _ h2 => h2)
        | substS _ tt m l r e p =>
          exact bind_ok_mono h (hQuote genv lvl tt) fun _ _ h1 =>
            bind_ok_mono h1 (hQuote genv lvl m) fun _ _ h2 =>
              bind_ok_mono h2 (hQuote genv lvl l) fun _ _ h3 =>
                bind_ok_mono h3 (hQuote genv lvl r) fun _ _ h4 =>
                  bind_ok_mono h4 (hQuote genv lvl e) fun _ _ h5 =>
                    bind_ok_mono h5 (hQuote genv lvl p) (fun _ _ h6 => h6)
        | cast _ f tt e val =>
          exact bind_ok_mono h (hQuote genv lvl f) fun _ _ h1 =>
            bind_ok_mono h1 (hQuote genv lvl tt) fun _ _ h2 =>
              bind_ok_mono h2 (hQuote genv lvl e) fun _ _ h3 =>
                bind_ok_mono h3 (hQuote genv lvl val) (fun _ _ h4 => h4)
        | castRefl _ tt e val =>
          exact bind_ok_mono h (hQuote genv lvl tt) fun _ _ h1 =>
            bind_ok_mono h1 (hQuote genv lvl e) fun _ _ h2 =>
              bind_ok_mono h2 (hQuote genv lvl val) (fun _ _ h3 => h3)
        | quotRec _ tt rel eqv _ m o rp sc =>
          exact bind_ok_mono h (hQuote genv lvl tt) fun _ _ h1 =>
            bind_ok_mono h1 (hQuote genv lvl rel) fun _ _ h2 =>
              bind_ok_mono h2 (hQuote genv lvl eqv) fun _ _ h3 =>
                bind_ok_mono h3 (hQuote genv lvl m) fun _ _ h4 =>
                  bind_ok_mono h4 (hQuote genv lvl o) fun _ _ h5 =>
                    bind_ok_mono h5 (hQuote genv lvl rp) fun _ _ h6 =>
                      bind_ok_mono h6 (hQuoteNeu genv lvl sc) (fun _ _ h7 => h7)
        | indRec _ _ _ ps m bs sc =>
          exact bind_ok_mono h (hQuoteList genv lvl ps) fun _ _ h1 =>
            bind_ok_mono h1 (hQuote genv lvl m) fun _ _ h2 =>
              bind_ok_mono h2 (hQuoteList genv lvl bs) fun _ _ h3 =>
                bind_ok_mono h3 (hQuoteNeu genv lvl sc) (fun _ _ h4 => h4)
      -- 21. inferNeutralTy
      · intro genv vt n r h
        unfold NbE.inferNeutralTy at h ⊢
        cases n with
        | var _ => exact h
        | exfalso _ _ => exact h
        | obsEq _ _ _ _ => exact h
        | cast _ _ _ _ _ => exact h
        | const name ls =>
          cases hgn : genv.get name with
          | none => simp only [hgn] at h ⊢; exact h
          | some e =>
            simp only [hgn] at h ⊢
            refine ite_mono h (fun _ h1 => h1) fun _ h1 =>
              bind_ok_mono h1 (hEval genv [] _) (fun _ _ h2 => h2)
        | app f a =>
          exact bind_ok_mono h (hInferNeu genv vt f) fun opt _ h1 => by
            cases opt with
            | some v =>
              cases v with
              | pi _ _ _ _ cod => exact bind_ok_mono h1 (hApplyCl genv cod a) (fun _ _ h2 => h2)
              | _ => exact h1
            | none => exact h1
        | fst p =>
          exact bind_ok_mono h (hInferNeu genv vt p) (fun _ _ h1 => h1)
        | snd p =>
          exact bind_ok_mono h (hInferNeu genv vt p) fun opt _ h1 => by
            cases opt with
            | some v =>
              cases v with
              | sigma _ _ _ _ snd => exact bind_ok_mono h1 (hApplyCl genv snd (.neu (.fst p))) (fun _ _ h2 => h2)
              | _ => exact h1
            | none => exact h1
        | refl s ty val =>
          exact bind_ok_mono h (hObsEq genv s ty val val) (fun _ _ h1 => h1)
        | substS _ _ m _ rhs _ _ =>
          exact bind_ok_mono h (hApply genv m rhs) (fun _ _ h1 => h1)
        | castRefl lvl ty eq val =>
          exact bind_ok_mono h (hCast genv lvl ty ty eq val) fun casted _ h1 =>
            bind_ok_mono h1 (hObsEq genv (.type lvl) ty casted val) (fun _ _ h2 => h2)
        | quotRec _ _ _ _ _ m _ _ sc =>
          exact bind_ok_mono h (hApply genv m (.neu sc)) (fun _ _ h1 => h1)
        | indRec _ _ _ _ m _ sc =>
          exact bind_ok_mono h (hApply genv m (.neu sc)) (fun _ _ h1 => h1)
      -- 22. isSPropType
      · intro genv vt ty b h
        unfold NbE.isSPropType at h ⊢
        cases ty with
        | neu n => exact bind_ok_mono h (hInferNeu genv vt n) (fun _ _ h1 => h1)
        | _ => exact h
      -- 23. convTyped
      · intro genv lvl vt ty v1 v2 b h
        unfold NbE.convTyped at h ⊢
        exact bind_ok_mono h (hIsSProp genv vt ty) fun isS _ h1 =>
          ite_mono h1 (fun _ h2 => h2) fun _ h2 => by
            cases ty with
            | pi _ _ _ dom cod =>
              exact bind_ok_mono h2 (hApplyCl genv cod (Val.var lvl)) fun codX _ h3 =>
                bind_ok_mono h3 (hApply genv v1 (Val.var lvl)) fun a1 _ h4 =>
                  bind_ok_mono h4 (hApply genv v2 (Val.var lvl)) fun a2 _ h5 =>
                    hConvTyped genv (lvl + 1) (vt ++ [dom]) codX a1 a2 b h5
            | sigma _ _ _ fst snd =>
              exact bind_ok_same h2 fun a1 _ h3 =>
                bind_ok_same h3 fun a2 _ h4 =>
                  bind_ok_mono h4 (hConvTyped genv lvl vt fst a1 a2) fun ok1 _ h5 =>
                    ite_mono h5 (fun _ h6 => h6) fun _ h6 =>
                      bind_ok_mono h6 (hApplyCl genv snd a1) fun bTy _ h7 =>
                        bind_ok_same h7 fun b1 _ h8 =>
                          bind_ok_same h8 fun b2 _ h9 =>
                            hConvTyped genv lvl vt bTy b1 b2 b h9
            | _ => exact hConvVal genv lvl vt v1 v2 false b h2
      -- 24. convVal
      · intro genv lvl vt v1 v2 ac b h
        unfold NbE.convVal at h ⊢
        have hLamR : ∀ (name : String) (dom : Val) (body : Closure) (other : Val),
            (let x := Val.var lvl
             if NbE.isCallable other then do
               let r1 ← NbE.applyClosure f1 genv body x
               let r2 ← NbE.apply f1 genv other x
               NbE.convVal f1 genv (lvl + 1) (vt ++ [dom]) r1 r2 false
             else .ok false) = .ok b →
            (let x := Val.var lvl
             if NbE.isCallable other then do
               let r1 ← NbE.applyClosure f2 genv body x
               let r2 ← NbE.apply f2 genv other x
               NbE.convVal f2 genv (lvl + 1) (vt ++ [dom]) r1 r2 false
             else .ok false) = .ok b := by
          intro _ dom body other h0
          exact ite_mono h0
            (fun _ h1 => bind_ok_mono h1 (hApplyCl genv body (Val.var lvl)) fun r1 _ h2 =>
              bind_ok_mono h2 (hApply genv other (Val.var lvl)) fun r2 _ h3 =>
                hConvVal genv (lvl + 1) (vt ++ [dom]) r1 r2 false b h3)
            (fun _ h1 => h1)
        have hLamL : ∀ (other : Val) (name : String) (dom : Val) (body : Closure),
            (let x := Val.var lvl
             if NbE.isCallable other then do
               let r1 ← NbE.apply f1 genv other x
               let r2 ← NbE.applyClosure f1 genv body x
               NbE.convVal f1 genv (lvl + 1) (vt ++ [dom]) r1 r2 false
             else .ok false) = .ok b →
            (let x := Val.var lvl
             if NbE.isCallable other then do
               let r1 ← NbE.apply f2 genv other x
               let r2 ← NbE.applyClosure f2 genv body x
               NbE.convVal f2 genv (lvl + 1) (vt ++ [dom]) r1 r2 false
             else .ok false) = .ok b := by
          intro other _ dom body h0
          exact ite_mono h0
            (fun _ h1 => bind_ok_mono h1 (hApply genv other (Val.var lvl)) fun r1 _ h2 =>
              bind_ok_mono h2 (hApplyCl genv body (Val.var lvl)) fun r2 _ h3 =>
                hConvVal genv (lvl + 1) (vt ++ [dom]) r1 r2 false b h3)
            (fun _ h1 => h1)
        cases v1 with
        | lam n dom b1 =>
          cases v2 with
          | lam _ _ b2 =>
            exact bind_ok_mono h (hApplyCl genv b1 (Val.var lvl)) fun r1 _ h1 =>
              bind_ok_mono h1 (hApplyCl genv b2 (Val.var lvl)) fun r2 _ h2 =>
                hConvVal genv (lvl + 1) (vt ++ [dom]) r1 r2 false b h2
          | _ => exact hLamR n dom b1 _ h
        | neu n1 =>
          cases v2 with
          | neu n2 => exact hConvNeu genv lvl vt n1 n2 b h
          | lam n dom b2 => exact hLamL (.neu n1) n dom b2 h
          | _ => exact h
        | pi _ ds1 cs1 d1 c1 =>
          cases v2 with
          | pi _ ds2 cs2 d2 c2 =>
            refine ite_mono h (fun _ h1 => h1) fun _ h1 => ?_
            exact bind_ok_mono h1 (hConvVal genv lvl vt d1 d2 false) fun _ _ h2 =>
              ite_mono h2 (fun _ h3 => h3) fun _ h3 =>
                bind_ok_mono h3 (hApplyCl genv c1 (Val.var lvl)) fun b1 _ h4 =>
                  bind_ok_mono h4 (hApplyCl genv c2 (Val.var lvl)) fun b2 _ h5 =>
                    hConvVal genv (lvl + 1) (vt ++ [d1]) b1 b2 ac b h5
          | lam n dom b2 => exact hLamL _ n dom b2 h
          | _ => exact h
        | sigma _ fs1 ss1 f1 s1 =>
          cases v2 with
          | sigma _ fs2 ss2 f2 s2 =>
            refine ite_mono h (fun _ h1 => h1) fun _ h1 => ?_
            exact bind_ok_mono h1 (hConvVal genv lvl vt f1 f2 ac) fun _ _ h2 =>
              ite_mono h2 (fun _ h3 => h3) fun _ h3 =>
                bind_ok_mono h3 (hApplyCl genv s1 (Val.var lvl)) fun b1 _ h4 =>
                  bind_ok_mono h4 (hApplyCl genv s2 (Val.var lvl)) fun b2 _ h5 =>
                    hConvVal genv (lvl + 1) (vt ++ [f1]) b1 b2 ac b h5
          | lam n dom b2 => exact hLamL _ n dom b2 h
          | _ => exact h
        | pair a1 b1 sigTy =>
          cases v2 with
          | pair a2 b2 _ =>
            cases sigTy with
            | sigma _ _ _ fst snd =>
              exact bind_ok_mono h (hConvTyped genv lvl vt fst a1 a2) fun _ _ h1 =>
                ite_mono h1 (fun _ h2 => h2) fun _ h2 =>
                  bind_ok_mono h2 (hApplyCl genv snd a1) fun bTy _ h3 =>
                    hConvTyped genv lvl vt bTy b1 b2 b h3
            | _ =>
              exact bind_ok_mono h (hConvVal genv lvl vt a1 a2 false) fun _ _ h1 =>
                ite_mono h1 (fun _ h2 => h2) fun _ h2 =>
                  hConvVal genv lvl vt b1 b2 false b h2
          | lam n dom b2 => exact hLamL _ n dom b2 h
          | _ => exact h
        | quot l1 t1 r1 e1 =>
          cases v2 with
          | quot l2 t2 r2 _ =>
            refine ite_mono h (fun _ h1 => h1) fun _ h1 => ?_
            exact bind_ok_mono h1 (hConvVal genv lvl vt t1 t2 false) fun _ _ h2 =>
              ite_mono h2 (fun _ h3 => h3) fun _ h3 =>
                hConvVal genv lvl vt r1 r2 false b h3
          | lam n dom b2 => exact hLamL _ n dom b2 h
          | _ => exact h
        | quotMk l1 t1 r1 e1 x1 =>
          cases v2 with
          | quotMk _ t2 r2 _ x2 =>
            exact bind_ok_mono h (hConvVal genv lvl vt t1 t2 false) fun _ _ h1 =>
              ite_mono h1 (fun _ h2 => h2) fun _ h2 =>
                bind_ok_mono h2 (hConvVal genv lvl vt r1 r2 false) fun _ _ h3 =>
                  ite_mono h3 (fun _ h4 => h4) fun _ h4 =>
                    hConvTyped genv lvl vt t1 x1 x2 b h4
          | lam n dom b2 => exact hLamL _ n dom b2 h
          | _ => exact h
        | ind n1 ls1 p1 =>
          cases v2 with
          | ind n2 ls2 p2 =>
            exact ite_mono h (fun _ h1 => h1) fun _ h1 => hConvIndP genv lvl vt n1 ls1 p1 p2 b h1
          | lam n dom b2 => exact hLamL _ n dom b2 h
          | _ => exact h
        | partialInd n1 ls1 k1 p1 =>
          cases v2 with
          | partialInd n2 ls2 _ p2 =>
            exact ite_mono h (fun _ h1 => h1) fun _ h1 => hConvIndP genv lvl vt n1 ls1 p1 p2 b h1
          | lam n dom b2 => exact hLamL _ n dom b2 h
          | _ => exact h
        | ctor n1 c1 ls1 p1 f1s =>
          cases v2 with
          | ctor n2 c2 ls2 p2 f2s =>
            refine ite_mono h (fun _ h1 => h1) fun _ h1 => ?_
            exact bind_ok_mono h1 (hConvIndP genv lvl vt n1 ls1 p1 p2) fun _ _ h2 =>
              ite_mono h2 (fun _ h3 => h3) fun _ h3 =>
                hConvCtorF genv lvl vt n1 c1 ls1 p1 f1s f2s true b h3
          | lam n dom b2 => exact hLamL _ n dom b2 h
          | _ => exact h
        | partialCtor n1 c1 ls1 nP k1 a1 =>
          cases v2 with
          | partialCtor n2 c2 ls2 _ _ a2 =>
            refine ite_mono h (fun _ h1 => h1) fun _ h1 => ?_
            exact bind_ok_mono h1 (hConvIndP genv lvl vt n1 ls1 _ _) fun _ _ h2 =>
              ite_mono h2 (fun _ h3 => h3) fun _ h3 =>
                ite_mono h3 (fun _ h4 => h4) fun _ h4 =>
                  hConvCtorF genv lvl vt n1 c1 ls1 _ _ _ false b h4
          | lam n dom b2 => exact hLamL _ n dom b2 h
          | _ => exact h
        | sort _ | unitS | ttS | emptyS =>
          cases v2 with
          | lam n dom b2 => exact hLamL _ n dom b2 h
          | _ => exact h
      -- 25. convValPairs
      · intro genv lvl vt ps b h
        cases ps with
        | nil => simp only [NbE.convValPairs] at h ⊢; exact h
        | cons xy rest =>
          unfold NbE.convValPairs at h ⊢
          exact bind_ok_mono h (hConvVal genv lvl vt xy.1 xy.2 false) fun _ _ h1 =>
            ite_mono h1 (fun _ h2 => h2) fun _ h2 => hConvPairs genv lvl vt rest b h2
      -- 26. convTypedSpecPairs
      · intro genv lvl vt lmap env ps b h
        cases ps with
        | nil => simp only [NbE.convTypedSpecPairs] at h ⊢; exact h
        | cons hd rest =>
          rcases hd with ⟨⟨s, t⟩, ⟨x, y⟩⟩
          unfold NbE.convTypedSpecPairs at h ⊢
          refine ite_mono h
            (fun _ h1 => hConvSpec genv lvl vt lmap (env ++ [x]) rest b h1)
            (fun _ h1 => bind_ok_mono h1 (hEval genv env (t.substLevels lmap)) fun ty _ h2 =>
              bind_ok_mono h2 (hConvTyped genv lvl vt ty x y) fun _ _ h3 =>
                ite_mono h3 (fun _ h4 => h4) fun _ h4 =>
                  hConvSpec genv lvl vt lmap (env ++ [x]) rest b h4)
      -- 27. convIndParams
      · intro genv lvl vt ind ls p1 p2 b h
        unfold NbE.convIndParams at h ⊢
        refine ite_mono h (fun _ h1 => h1) fun _ h1 => ?_
        cases hgi : genv.getInductive ind with
        | none => simp only [hgi] at h1 ⊢; exact hConvPairs genv lvl vt (p1.zip p2) b h1
        | some decl => simp only [hgi] at h1 ⊢; exact hConvSpec genv lvl vt (decl.levelMap ls) [] _ b h1
      -- 28. convCtorFields
      · intro genv lvl vt ind ci ls ps f1s f2s req b h
        unfold NbE.convCtorFields at h ⊢
        cases hgi : genv.getInductive ind with
        | none => simp only [hgi] at h ⊢; exact hConvPairs genv lvl vt (f1s.zip f2s) b h
        | some decl =>
          simp only [hgi] at h ⊢
          cases hci : decl.ctors[ci]? with
          | none => simp only [hci] at h ⊢; exact h
          | some ctor =>
            simp only [hci] at h ⊢
            refine ite_mono h (fun _ h1 => h1) fun _ h1 =>
              ite_mono h1 (fun _ h2 => h2) fun _ h2 =>
                hConvSpec genv lvl vt (decl.levelMap ls) ps _ b h2
      -- 29. convNeutral
      · intro genv lvl vt n1 n2 b h
        unfold NbE.convNeutral at h ⊢
        cases n1 <;> cases n2
        all_goals try exact h
        · rename_i fn1 a1 fn2 a2
          exact bind_ok_mono h (hConvNeu genv lvl vt fn1 fn2) fun _ _ h1 =>
            ite_mono h1 (fun _ h2 => h2) fun _ h2 =>
              bind_ok_mono h2 (hInferNeu genv vt fn1) fun opt _ h3 => by
                cases opt with
                | some v =>
                  cases v with
                  | pi _ _ _ dom _ => exact hConvTyped genv lvl vt dom a1 a2 b h3
                  | _ => exact hConvVal genv lvl vt a1 a2 false b h3
                | none => exact hConvVal genv lvl vt a1 a2 false b h3
        · rename_i p1 p2; exact hConvNeu genv lvl vt p1 p2 b h
        · rename_i p1 p2; exact hConvNeu genv lvl vt p1 p2 b h
        · rename_i t1 _ t2 _; exact hConvVal genv lvl vt t1 t2 false b h
        · rename_i _ t1 l1 r1 _ t2 l2 r2
          refine ite_mono h (fun _ h1 => h1) fun _ h1 => ?_
          exact bind_ok_mono h1 (hConvVal genv lvl vt t1 t2 false) fun _ _ h2 =>
            ite_mono h2 (fun _ h3 => h3) fun _ h3 =>
              bind_ok_mono h3 (hConvTyped genv lvl vt t1 l1 l2) fun _ _ h4 =>
                ite_mono h4 (fun _ h5 => h5) fun _ h5 =>
                  hConvTyped genv lvl vt t1 r1 r2 b h5
        · rename_i _ t1 v1 _ t2 v2
          refine ite_mono h (fun _ h1 => h1) fun _ h1 => ?_
          exact bind_ok_mono h1 (hConvVal genv lvl vt t1 t2 false) fun _ _ h2 =>
            ite_mono h2 (fun _ h3 => h3) fun _ h3 =>
              hConvTyped genv lvl vt t1 v1 v2 b h3
        · rename_i _ t1 m1 l1 r1 _ _ _ t2 m2 l2 r2 _ _
          refine ite_mono h (fun _ h1 => h1) fun _ h1 => ?_
          exact bind_ok_mono h1 (hConvVal genv lvl vt t1 t2 false) fun _ _ h2 =>
            ite_mono h2 (fun _ h3 => h3) fun _ h3 =>
              bind_ok_mono h3 (hConvVal genv lvl vt m1 m2 false) fun _ _ h4 =>
                ite_mono h4 (fun _ h5 => h5) fun _ h5 =>
                  bind_ok_mono h5 (hConvTyped genv lvl vt t1 l1 l2) fun _ _ h6 =>
                    ite_mono h6 (fun _ h7 => h7) fun _ h7 =>
                      hConvTyped genv lvl vt t1 r1 r2 b h7
        · rename_i _ fn1 t1 _ v1 _ fn2 t2 _ v2
          refine ite_mono h (fun _ h1 => h1) fun _ h1 => ?_
          exact bind_ok_mono h1 (hConvVal genv lvl vt fn1 fn2 false) fun _ _ h2 =>
            ite_mono h2 (fun _ h3 => h3) fun _ h3 =>
              bind_ok_mono h3 (hConvVal genv lvl vt t1 t2 false) fun _ _ h4 =>
                ite_mono h4 (fun _ h5 => h5) fun _ h5 =>
                  hConvTyped genv lvl vt fn1 v1 v2 b h5
        · rename_i _ t1 _ v1 _ t2 _ v2
          refine ite_mono h (fun _ h1 => h1) fun _ h1 => ?_
          exact bind_ok_mono h1 (hConvVal genv lvl vt t1 t2 false) fun _ _ h2 =>
            ite_mono h2 (fun _ h3 => h3) fun _ h3 =>
              hConvTyped genv lvl vt t1 v1 v2 b h3
        · rename_i _ t1 r1 _ _ m1 fn1 _ sc1 _ t2 r2 _ _ m2 fn2 _ sc2
          refine ite_mono h (fun _ h1 => h1) fun _ h1 => ?_
          exact bind_ok_mono h1 (hConvVal genv lvl vt t1 t2 false) fun _ _ h2 =>
            ite_mono h2 (fun _ h3 => h3) fun _ h3 =>
              bind_ok_mono h3 (hConvVal genv lvl vt r1 r2 false) fun _ _ h4 =>
                ite_mono h4 (fun _ h5 => h5) fun _ h5 =>
                  bind_ok_mono h5 (hConvVal genv lvl vt m1 m2 false) fun _ _ h6 =>
                    ite_mono h6 (fun _ h7 => h7) fun _ h7 =>
                      bind_ok_mono h7 (hConvNeu genv lvl vt sc1 sc2) fun _ _ h8 =>
                        ite_mono h8 (fun _ h9 => h9) fun _ h9 =>
                          ite_mono h9 (fun _ h10 => h10) fun _ h10 =>
                            hConvVal genv lvl vt fn1 fn2 false b h10
        · rename_i i1 ls1 _ p1 m1 b1 sc1 _ _ _ p2 m2 b2 sc2
          refine ite_mono h (fun _ h1 => h1) fun _ h1 => ?_
          exact bind_ok_mono h1 (hConvIndP genv lvl vt i1 ls1 p1 p2) fun _ _ h2 =>
            ite_mono h2 (fun _ h3 => h3) fun _ h3 =>
              bind_ok_mono h3 (hConvVal genv lvl vt m1 m2 false) fun _ _ h4 =>
                ite_mono h4 (fun _ h5 => h5) fun _ h5 =>
                  bind_ok_mono h5 (hConvNeu genv lvl vt sc1 sc2) fun _ _ h6 =>
                    ite_mono h6 (fun _ h7 => h7) fun _ h7 =>
                      ite_mono h7 (fun _ h8 => h8) fun _ h8 =>
                        hConvPairs genv lvl vt (b1.zip b2) b h8

-- Clean individual projections for NbE fuel monotonicity
theorem nbe_eval_mono {f1 f2 : Nat} (hle : f1 ≤ f2) {genv venv t v}
    (h : NbE.eval f1 genv venv t = .ok v) : NbE.eval f2 genv venv t = .ok v :=
  (nbe_fuel_mono f1 hle).1 genv venv t v h

theorem nbe_apply_mono {f1 f2 : Nat} (hle : f1 ≤ f2) {genv f a v}
    (h : NbE.apply f1 genv f a = .ok v) : NbE.apply f2 genv f a = .ok v :=
  (nbe_fuel_mono f1 hle).2.2.2.2.2.1 genv f a v h

theorem nbe_applyClosure_mono {f1 f2 : Nat} (hle : f1 ≤ f2) {genv cl a v}
    (h : NbE.applyClosure f1 genv cl a = .ok v) : NbE.applyClosure f2 genv cl a = .ok v :=
  (nbe_fuel_mono f1 hle).2.2.2.2.1 genv cl a v h

theorem nbe_evalObsEq_mono {f1 f2 : Nat} (hle : f1 ≤ f2) {genv s ty l r v}
    (h : NbE.evalObsEq f1 genv s ty l r = .ok v) : NbE.evalObsEq f2 genv s ty l r = .ok v :=
  (nbe_fuel_mono f1 hle).2.2.2.2.2.2.2.2.1 genv s ty l r v h

theorem nbe_evalCast_mono {f1 f2 : Nat} (hle : f1 ≤ f2) {genv lvl a b e x v}
    (h : NbE.evalCast f1 genv lvl a b e x = .ok v) : NbE.evalCast f2 genv lvl a b e x = .ok v :=
  (nbe_fuel_mono f1 hle).2.2.2.2.2.2.2.2.2.2.1 genv lvl a b e x v h

theorem nbe_quote_mono {f1 f2 : Nat} (hle : f1 ≤ f2) {genv lvl v t}
    (h : NbE.quote f1 genv lvl v = .ok t) : NbE.quote f2 genv lvl v = .ok t :=
  (nbe_fuel_mono f1 hle).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 genv lvl v t h

theorem nbe_convSubtype_mono {f1 f2 : Nat} (hle : f1 ≤ f2) {genv lvl vt v1 v2 b}
    (h : NbE.convSubtype f1 genv lvl vt v1 v2 = .ok b) :
    NbE.convSubtype f2 genv lvl vt v1 v2 = .ok b :=
  (nbe_fuel_mono f1 hle).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 genv lvl vt v1 v2 true b h

-- ==================== 2. Complete Fuel Monotonicity for `Aletheia.Check` ====================

def CheckMonoAt (f1 f2 : Nat) : Prop :=
  (∀ genv ctx t s, Check.checkType f1 genv ctx t = .ok s → Check.checkType f2 genv ctx t = .ok s) ∧
  (∀ genv ctx t exp, Check.check f1 genv ctx t exp = .ok () → Check.check f2 genv ctx t exp = .ok ()) ∧
  (∀ genv ctx lmap pvs ps r, Check.checkIndRecParams f1 genv ctx lmap pvs ps = .ok r → Check.checkIndRecParams f2 genv ctx lmap pvs ps = .ok r) ∧
  (∀ genv ctx ind ls ps ms m bs, Check.checkIndRecBranches f1 genv ctx ind ls ps ms m bs = .ok () → Check.checkIndRecBranches f2 genv ctx ind ls ps ms m bs = .ok ()) ∧
  (∀ genv ctx lvl ty rel eqv r, Check.checkQuotParts f1 genv ctx lvl ty rel eqv = .ok r → Check.checkQuotParts f2 genv ctx lvl ty rel eqv = .ok r) ∧
  (∀ genv ctx t v, Check.synth f1 genv ctx t = .ok v → Check.synth f2 genv ctx t = .ok v)

theorem check_fuel_mono : ∀ (f1 : Nat) {f2 : Nat}, f1 ≤ f2 → CheckMonoAt f1 f2
  | 0, _, _ => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intros; contradiction
  | f1 + 1, f2, hle => by
    cases f2 with
    | zero => omega
    | succ f2 =>
      have hsub : f1 ≤ f2 := Nat.le_of_succ_le_succ hle
      have ⟨hCT, hChk, hIndP, hIndB, hQP, hSynth⟩ := check_fuel_mono f1 hsub
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      -- 1. checkType
      · intro genv ctx t s h
        unfold Check.checkType at h ⊢
        exact bind_ok_mono h (hSynth genv ctx t) (fun _ _ h1 => h1)
      -- 2. check
      · intro genv ctx t exp h
        unfold Check.check at h ⊢
        exact bind_ok_mono h (hSynth genv ctx t) fun inf _ h1 =>
          bind_ok_mono h1 (fun _ hc => nbe_convSubtype_mono hsub hc) (fun _ _ h2 => h2)
      -- 3. checkIndRecParams
      · intro genv ctx lmap pvs ps r h
        cases ps with
        | nil => exact h
        | cons hd rest =>
          unfold Check.checkIndRecParams at h ⊢
          exact bind_ok_mono h (fun _ he => nbe_eval_mono hsub he) fun expTy _ h1 =>
            bind_ok_mono h1 (fun _ hc => hChk genv ctx hd.2 expTy hc) fun _ _ h2 =>
              bind_ok_mono h2 (fun _ he => nbe_eval_mono hsub he) fun pv _ h3 =>
                hIndP genv ctx lmap (pvs ++ [pv]) rest r h3
      -- 4. checkIndRecBranches
      · intro genv ctx ind ls ps ms m bs h
        cases bs with
        | nil => exact h
        | cons hd rest =>
          unfold Check.checkIndRecBranches at h ⊢
          cases hb : Env.indBranchType ind ls ps ms m hd.2 with
          | none => simp only [hb] at h ⊢; exact h
          | some btyT =>
            simp only [hb] at h ⊢
            exact bind_ok_mono h (fun _ he => nbe_eval_mono hsub he) fun btyV _ h1 =>
              bind_ok_mono h1 (fun _ hc => hChk genv ctx hd.1 btyV hc) fun _ _ h2 =>
                hIndB genv ctx ind ls ps ms m rest h2
      -- 5. checkQuotParts
      · intro genv ctx lvl ty rel eqv r h
        unfold Check.checkQuotParts at h ⊢
        exact bind_ok_mono h (hCT genv ctx ty) fun actS _ h1 =>
          ite_mono h1 (fun _ h2 => h2) fun _ h2 =>
            bind_ok_mono h2 (fun _ he => nbe_eval_mono hsub he) fun tyV _ h3 =>
              bind_ok_mono h3 (fun _ hc => hChk genv ctx rel _ hc) fun _ _ h4 =>
                bind_ok_mono h4 (fun _ he => nbe_eval_mono hsub he) fun _ _ h5 =>
                  bind_ok_mono h5 (fun _ he => nbe_eval_mono hsub he) fun eqTyV _ h6 =>
                    bind_ok_mono h6 (fun _ hc => hChk genv ctx eqv eqTyV hc) fun _ _ h7 =>
                      bind_ok_mono h7 (fun _ he => nbe_eval_mono hsub he) (fun _ _ h8 => h8)
      -- 6. synth
      · intro genv ctx t v h
        unfold Check.synth at h ⊢
        cases t with
        | var _ | sort _ | unitS | ttS | emptyS => exact h
        | const name ls =>
          cases hg : genv.get name with
          | none => simp only [hg] at h ⊢; exact h
          | some _ =>
            simp only [hg] at h ⊢
            exact ite_mono h (fun _ h1 => h1) fun _ h1 => nbe_eval_mono hsub h1
        | pi _ ds cs dom cod =>
          exact bind_ok_mono h (hCT genv ctx dom) fun _ _ h1 =>
            ite_mono h1 (fun _ h2 => h2) fun _ h2 =>
              bind_ok_mono h2 (fun _ he => nbe_eval_mono hsub he) fun domV _ h3 =>
                bind_ok_mono h3 (hCT genv (ctx.push domV) cod) (fun _ _ h4 => h4)
        | lam _ dom body =>
          exact bind_ok_mono h (hCT genv ctx dom) fun _ _ h1 =>
            bind_ok_mono h1 (fun _ he => nbe_eval_mono hsub he) fun domV _ h2 =>
              bind_ok_mono h2 (hSynth genv (ctx.push domV) body) fun bTy _ h3 =>
                bind_ok_mono h3 (fun _ hq => nbe_quote_mono hsub hq) fun bTyT _ h4 =>
                  bind_ok_mono h4 (hCT genv (ctx.push domV) bTyT) (fun _ _ h5 => h5)
        | app f a =>
          exact bind_ok_mono h (hSynth genv ctx f) fun fTy _ h1 => by
            cases fTy with
            | pi _ _ _ dom cod =>
              exact bind_ok_mono h1 (fun _ hc => hChk genv ctx a dom hc) fun _ _ h2 =>
                bind_ok_mono h2 (fun _ he => nbe_eval_mono hsub he) fun aV _ h3 =>
                  nbe_applyClosure_mono hsub h3
            | _ => exact h1
        | sigma _ fs ss fst snd =>
          exact bind_ok_mono h (hCT genv ctx fst) fun _ _ h1 =>
            ite_mono h1 (fun _ h2 => h2) fun _ h2 =>
              bind_ok_mono h2 (fun _ he => nbe_eval_mono hsub he) fun fstV _ h3 =>
                bind_ok_mono h3 (hCT genv (ctx.push fstV) snd) (fun _ _ h4 => h4)
        | pair fst snd sigTy =>
          exact bind_ok_mono h (hCT genv ctx sigTy) fun _ _ h1 =>
            bind_ok_mono h1 (fun _ he => nbe_eval_mono hsub he) fun sigV _ h2 => by
              cases sigV with
              | sigma _ _ _ aTy bCl =>
                exact bind_ok_mono h2 (fun _ hc => hChk genv ctx fst aTy hc) fun _ _ h3 =>
                  bind_ok_mono h3 (fun _ he => nbe_eval_mono hsub he) fun fstV _ h4 =>
                    bind_ok_mono h4 (fun _ ha => nbe_applyClosure_mono hsub ha) fun bTy _ h5 =>
                      bind_ok_mono h5 (fun _ hc => hChk genv ctx snd bTy hc) (fun _ _ h6 => h6)
              | _ => exact h2
        | fst p =>
          exact bind_ok_mono h (hSynth genv ctx p) (fun _ _ h1 => h1)
        | snd p =>
          exact bind_ok_mono h (hSynth genv ctx p) fun pTy _ h1 => by
            cases pTy with
            | sigma _ _ _ _ snd =>
              exact bind_ok_mono h1 (fun _ he => nbe_eval_mono hsub he) fun _ _ h2 =>
                bind_ok_same h2 fun pf _ h3 => nbe_applyClosure_mono hsub h3
            | _ => exact h1
        | exfalso tt pp =>
          exact bind_ok_mono h (hCT genv ctx tt) fun _ _ h1 =>
            bind_ok_mono h1 (fun _ hc => hChk genv ctx pp .emptyS hc) fun _ _ h2 =>
              nbe_eval_mono hsub h2
        | obsEq s ty l r =>
          exact bind_ok_mono h (hCT genv ctx ty) fun _ _ h1 =>
            ite_mono h1 (fun _ h2 => h2) fun _ h2 =>
              bind_ok_mono h2 (fun _ he => nbe_eval_mono hsub he) fun tyV _ h3 =>
                bind_ok_mono h3 (fun _ hc => hChk genv ctx l tyV hc) fun _ _ h4 =>
                  bind_ok_mono h4 (fun _ hc => hChk genv ctx r tyV hc) (fun _ _ h5 => h5)
        | refl s ty val =>
          exact bind_ok_mono h (hCT genv ctx ty) fun _ _ h1 =>
            ite_mono h1 (fun _ h2 => h2) fun _ h2 =>
              bind_ok_mono h2 (fun _ he => nbe_eval_mono hsub he) fun tyV _ h3 =>
                bind_ok_mono h3 (fun _ hc => hChk genv ctx val tyV hc) fun _ _ h4 =>
                  bind_ok_mono h4 (fun _ he => nbe_eval_mono hsub he) fun valV _ h5 =>
                    nbe_evalObsEq_mono hsub h5
        | substS s ty m l r e p =>
          exact bind_ok_mono h (hCT genv ctx ty) fun _ _ h1 =>
            ite_mono h1 (fun _ h2 => h2) fun _ h2 =>
              bind_ok_mono h2 (fun _ he => nbe_eval_mono hsub he) fun tyV _ h3 =>
                bind_ok_mono h3 (fun _ hc => hChk genv ctx l tyV hc) fun _ _ h4 =>
                  bind_ok_mono h4 (fun _ hc => hChk genv ctx r tyV hc) fun _ _ h5 =>
                    bind_ok_mono h5 (fun _ hc => hChk genv ctx m _ hc) fun _ _ h6 =>
                      bind_ok_mono h6 (fun _ he => nbe_eval_mono hsub he) fun lV _ h7 =>
                        bind_ok_mono h7 (fun _ he => nbe_eval_mono hsub he) fun rV _ h8 =>
                          bind_ok_mono h8 (fun _ ho => nbe_evalObsEq_mono hsub ho) fun eqTy _ h9 =>
                            bind_ok_mono h9 (fun _ hc => hChk genv ctx e eqTy hc) fun _ _ h10 =>
                              bind_ok_mono h10 (fun _ he => nbe_eval_mono hsub he) fun mV _ h11 =>
                                bind_ok_mono h11 (fun _ ha => nbe_apply_mono hsub ha) fun pL _ h12 =>
                                  bind_ok_mono h12 (fun _ hc => hChk genv ctx p pL hc) fun _ _ h13 =>
                                    nbe_apply_mono hsub h13
        | cast lvl f tt e val =>
          exact bind_ok_mono h (hCT genv ctx f) fun _ _ h1 =>
            bind_ok_mono h1 (hCT genv ctx tt) fun _ _ h2 =>
              ite_mono h2 (fun _ h3 => h3) fun _ h3 =>
                bind_ok_mono h3 (fun _ he => nbe_eval_mono hsub he) fun fV _ h4 =>
                  bind_ok_mono h4 (fun _ he => nbe_eval_mono hsub he) fun tV _ h5 =>
                    bind_ok_mono h5 (fun _ ho => nbe_evalObsEq_mono hsub ho) fun eqTy _ h6 =>
                      bind_ok_mono h6 (fun _ hc => hChk genv ctx e eqTy hc) fun _ _ h7 =>
                        bind_ok_mono h7 (fun _ hc => hChk genv ctx val fV hc) (fun _ _ h8 => h8)
        | castRefl lvl ty e val =>
          exact bind_ok_mono h (hCT genv ctx ty) fun _ _ h1 =>
            ite_mono h1 (fun _ h2 => h2) fun _ h2 =>
              bind_ok_mono h2 (fun _ he => nbe_eval_mono hsub he) fun tyV _ h3 =>
                bind_ok_mono h3 (fun _ ho => nbe_evalObsEq_mono hsub ho) fun eqTy _ h4 =>
                  bind_ok_mono h4 (fun _ hc => hChk genv ctx e eqTy hc) fun _ _ h5 =>
                    bind_ok_mono h5 (fun _ hc => hChk genv ctx val tyV hc) fun _ _ h6 =>
                      bind_ok_mono h6 (fun _ he => nbe_eval_mono hsub he) fun eV _ h7 =>
                        bind_ok_mono h7 (fun _ he => nbe_eval_mono hsub he) fun vV _ h8 =>
                          bind_ok_mono h8 (fun _ hc => nbe_evalCast_mono hsub hc) fun casted _ h9 =>
                            nbe_evalObsEq_mono hsub h9
        | quot lvl ty rel eqv =>
          exact bind_ok_mono h (hQP genv ctx lvl ty rel eqv) (fun _ _ h1 => h1)
        | quotMk lvl ty rel eqv val =>
          exact bind_ok_mono h (hQP genv ctx lvl ty rel eqv) fun p _ h1 =>
            bind_ok_mono h1 (fun _ hc => hChk genv ctx val p.1 hc) (fun _ _ h2 => h2)
        | quotRec lvl ty rel eqv ms m onMk resp sc =>
          exact bind_ok_mono h (hQP genv ctx lvl ty rel eqv) fun p _ h1 =>
            bind_ok_mono h1 (fun _ hc => hChk genv ctx m _ hc) fun _ _ h2 =>
              bind_ok_mono h2 (fun _ he => nbe_eval_mono hsub he) fun mV _ h3 =>
                bind_ok_mono h3 (fun _ hc => hChk genv ctx onMk _ hc) fun _ _ h4 =>
                  bind_ok_mono h4 (fun _ he => nbe_eval_mono hsub he) fun rTy _ h5 =>
                    bind_ok_mono h5 (fun _ hc => hChk genv ctx resp rTy hc) fun _ _ h6 =>
                      bind_ok_mono h6 (fun _ hc => hChk genv ctx sc _ hc) fun _ _ h7 =>
                        bind_ok_mono h7 (fun _ he => nbe_eval_mono hsub he) fun scV _ h8 =>
                          nbe_apply_mono hsub h8
        | indRec indName ls ms ps m bs sc =>
          cases hg : genv.getInductive indName with
          | none => simp only [hg] at h ⊢; exact h
          | some ind =>
            simp only [hg] at h ⊢
            refine ite_mono h (fun _ h1 => h1) fun _ h1 =>
              ite_mono h1 (fun _ h2 => h2) fun _ h2 =>
                ite_mono h2 (fun _ h3 => h3) fun _ h3 =>
                  ite_mono h3 (fun _ h4 => h4) fun _ h4 => ?_
            exact bind_ok_mono h4 (hIndP genv ctx _ [] _) fun pVs _ h5 =>
              bind_ok_mono h5 (fun _ hc => hChk genv ctx m _ hc) fun _ _ h6 =>
                bind_ok_mono h6 (fun _ he => nbe_eval_mono hsub he) fun mV _ h7 =>
                  bind_ok_mono h7 (fun _ hb => hIndB genv ctx ind ls ps ms m bs.zipIdx hb) fun _ _ h8 =>
                    bind_ok_mono h8 (fun _ hc => hChk genv ctx sc _ hc) fun _ _ h9 =>
                      bind_ok_mono h9 (fun _ he => nbe_eval_mono hsub he) fun scV _ h10 =>
                        nbe_apply_mono hsub h10

-- ==================== 3. Top-Level Declaration Replay Fuel Monotonicity & Determinism ====================

theorem checkType_mono {f1 f2 : Nat} (hle : f1 ≤ f2) {genv ctx t s}
    (h : Check.checkType f1 genv ctx t = .ok s) : Check.checkType f2 genv ctx t = .ok s :=
  (check_fuel_mono f1 hle).1 genv ctx t s h

theorem check_mono {f1 f2 : Nat} (hle : f1 ≤ f2) {genv ctx t exp}
    (h : Check.check f1 genv ctx t exp = .ok ()) : Check.check f2 genv ctx t exp = .ok () :=
  (check_fuel_mono f1 hle).2.1 genv ctx t exp h

theorem synth_mono {f1 f2 : Nat} (hle : f1 ≤ f2) {genv ctx t v}
    (h : Check.synth f1 genv ctx t = .ok v) : Check.synth f2 genv ctx t = .ok v :=
  (check_fuel_mono f1 hle).2.2.2.2.2 genv ctx t v h

theorem checkAxiom_mono {f1 f2 : Nat} (hle : f1 ≤ f2) {genv name ups ty nc env'}
    (h : Check.checkAxiom f1 genv name ups ty nc = .ok env') :
    Check.checkAxiom f2 genv name ups ty nc = .ok env' := by
  unfold Check.checkAxiom at h ⊢
  refine ite_mono h (fun _ h1 => h1) fun _ h1 =>
    bind_ok_same h1 fun _ _ h2 =>
      bind_ok_same h2 fun _ _ h3 =>
        bind_ok_mono h3 (fun _ hc => checkType_mono hle hc) (fun _ _ h4 => h4)

theorem checkDef_mono {f1 f2 : Nat} (hle : f1 ≤ f2) {genv name ups ty body isThm nc env'}
    (h : Check.checkDef f1 genv name ups ty body isThm nc = .ok env') :
    Check.checkDef f2 genv name ups ty body isThm nc = .ok env' := by
  unfold Check.checkDef at h ⊢
  refine ite_mono h (fun _ h1 => h1) fun _ h1 =>
    bind_ok_same h1 fun _ _ h2 =>
      bind_ok_same h2 fun _ _ h3 =>
        bind_ok_same h3 fun _ _ h4 =>
          bind_ok_mono h4 (fun _ hc => checkType_mono hle hc) fun _ _ h5 =>
            ite_mono h5 (fun _ h6 => h6) fun _ h6 =>
              bind_ok_mono h6 (fun _ he => nbe_eval_mono hle he) fun _ _ h7 =>
                bind_ok_mono h7 (fun _ hc => check_mono hle hc) (fun _ _ h8 => h8)

private theorem checkIndParams_mono {f1 f2 : Nat} (hle : f1 ≤ f2)
    (genv : Env) (name : String) (ups : List String) :
    ∀ ctx ps r,
      Check.checkIndParams f1 genv name ups ctx ps = .ok r →
      Check.checkIndParams f2 genv name ups ctx ps = .ok r
  | _, [], _, h => h
  | ctx, p :: rest, r, h => by
    unfold Check.checkIndParams at h ⊢
    exact bind_ok_same h fun _ _ h1 =>
      bind_ok_same h1 fun _ _ h2 =>
        bind_ok_mono h2 (fun _ hc => checkType_mono hle hc) fun _ _ h3 =>
          ite_mono h3 (fun _ h4 => h4) fun _ h4 =>
            bind_ok_mono h4 (fun _ he => nbe_eval_mono hle he) fun pv _ h5 =>
              checkIndParams_mono hle genv name ups (ctx.push pv) rest r h5

private theorem checkCtorFields_mono {f1 f2 : Nat} (hle : f1 ≤ f2)
    (checkEnv : Env) (indName cname : String) (ups : List String)
    (expLs : List Level) (nP : Nat) (indS : USort) :
    ∀ fctx fi rfs out,
      Check.checkCtorFields f1 checkEnv indName cname ups expLs nP indS fctx fi rfs = .ok out →
      Check.checkCtorFields f2 checkEnv indName cname ups expLs nP indS fctx fi rfs = .ok out
  | _, _, [], _, h => h
  | fctx, fi, (fname, fty, fsort) :: rest, out, h => by
    unfold Check.checkCtorFields at h ⊢
    refine bind_ok_same h fun _ _ h1 =>
      bind_ok_same h1 fun _ _ h2 => ?_
    cases hv : Check.verifyStrictPositivityAndShape indName expLs nP fi fty with
    | error _ => simp only [hv] at h2; cases h2
    | ok recShape =>
      simp only [hv] at h2 ⊢
      refine bind_ok_same h2 fun _ _ h3 =>
        bind_ok_mono h3 (fun _ hc => checkType_mono hle hc) fun _ _ h4 =>
          ite_mono h4 (fun _ h5 => h5) fun _ h5 => ?_
      cases hind : indS with
      | sprop =>
        simp only [hind] at h5 ⊢
        exact bind_ok_mono h5 (fun _ he => nbe_eval_mono hle he) fun fv _ h6 =>
          bind_ok_mono h6 (fun _ ht => checkCtorFields_mono hle checkEnv indName cname ups expLs nP .sprop (fctx.push fv) (fi + 1) rest _ ht)
            (fun _ _ h7 => h7)
      | type indU =>
        cases hfs : fsort with
        | sprop =>
          simp only [hind, hfs] at h5 ⊢
          exact bind_ok_mono h5 (fun _ he => nbe_eval_mono hle he) fun fv _ h6 =>
            bind_ok_mono h6 (fun _ ht => checkCtorFields_mono hle checkEnv indName cname ups expLs nP (.type indU) (fctx.push fv) (fi + 1) rest _ ht)
              (fun _ _ h7 => h7)
        | type fU =>
          simp only [hind, hfs] at h5 ⊢
          exact ite_mono h5 (fun _ h6 => h6) fun _ h6 =>
            bind_ok_mono h6 (fun _ he => nbe_eval_mono hle he) fun fv _ h7 =>
              bind_ok_mono h7 (fun _ ht => checkCtorFields_mono hle checkEnv indName cname ups expLs nP (.type indU) (fctx.push fv) (fi + 1) rest _ ht)
                (fun _ _ h8 => h8)

private theorem checkIndCtors_mono {f1 f2 : Nat} (hle : f1 ≤ f2)
    (checkEnv : Env) (indName : String) (ups : List String)
    (expLs : List Level) (nP : Nat) (indS : USort) (ctx : Check.LocalCtx) :
    ∀ rcs out,
      Check.checkIndCtors f1 checkEnv indName ups expLs nP indS ctx rcs = .ok out →
      Check.checkIndCtors f2 checkEnv indName ups expLs nP indS ctx rcs = .ok out
  | [], _, h => h
  | (cname, rfs) :: rest, out, h => by
    unfold Check.checkIndCtors at h ⊢
    exact bind_ok_mono h (fun _ hf => checkCtorFields_mono hle checkEnv indName cname ups expLs nP indS ctx 0 rfs _ hf) fun _ _ h1 =>
      bind_ok_mono h1 (fun _ ht => checkIndCtors_mono hle checkEnv indName ups expLs nP indS ctx rest _ ht)
        (fun _ _ h2 => h2)

theorem checkInductive_mono {f1 f2 : Nat} (hle : f1 ≤ f2)
    {genv name ups params sort rawCtors env'}
    (h : Check.checkInductive f1 genv name ups params sort rawCtors = .ok env') :
    Check.checkInductive f2 genv name ups params sort rawCtors = .ok env' := by
  unfold Check.checkInductive at h ⊢
  exact ite_mono h (fun _ h1 => h1) fun _ h1 =>
    bind_ok_same h1 fun _ _ h2 =>
      bind_ok_same h2 fun _ _ h3 =>
        bind_ok_same h3 fun _ _ h4 =>
          bind_ok_mono h4 (fun _ hp => checkIndParams_mono hle genv name ups _ params _ hp) fun ctx _ h5 =>
            bind_ok_mono h5 (fun _ hc => checkIndCtors_mono hle _ name ups _ params.length sort ctx rawCtors _ hc)
              (fun _ _ h6 => h6)

private theorem checkDeclsAux_mono {f1 f2 : Nat} (hle : f1 ≤ f2) :
    ∀ decls env count r,
      Check.checkDeclsAux f1 decls env count = .ok r →
      Check.checkDeclsAux f2 decls env count = .ok r
  | [], _, _, _, h => h
  | d :: rest, env, count, r, h => by
    unfold Check.checkDeclsAux at h ⊢
    cases d with
    | axiomDecl n ups ty nc =>
      simp only at h ⊢
      cases h1 : Check.checkAxiom f1 env n ups ty nc with
      | error _ => simp [h1] at h
      | ok nextEnv =>
        simp only [h1] at h
        rw [checkAxiom_mono hle h1]
        exact checkDeclsAux_mono hle rest nextEnv (count + 1) r h
    | defn n ups ty body isThm nc =>
      simp only at h ⊢
      cases h1 : Check.checkDef f1 env n ups ty body isThm nc with
      | error _ => simp [h1] at h
      | ok nextEnv =>
        simp only [h1] at h
        rw [checkDef_mono hle h1]
        exact checkDeclsAux_mono hle rest nextEnv (count + 1) r h
    | inductiveDecl n ups ps s cs =>
      simp only at h ⊢
      cases h1 : Check.checkInductive f1 env n ups ps s cs with
      | error _ => simp [h1] at h
      | ok nextEnv =>
        simp only [h1] at h
        rw [checkInductive_mono hle h1]
        exact checkDeclsAux_mono hle rest nextEnv (count + 1) r h

/-- **THEOREM (Global Fuel Monotonicity of `Check.checkDecls`)**:
    if a `.alecore` file verifies with fuel `f1`, it yields the **exact same** verified
    environment and declaration count for EVERY larger fuel `f2 ≥ f1`! -/
theorem checkDecls_mono {f1 f2 : Nat} (hle : f1 ≤ f2) {decls r}
    (h : Check.checkDecls decls f1 = .ok r) :
    Check.checkDecls decls f2 = .ok r :=
  checkDeclsAux_mono hle decls Env.empty 0 r h

/-- **THEOREM (Determinism of `Check.checkDecls` across arbitrary fuel budgets)**. -/
theorem checkDecls_deterministic {f1 f2 : Nat} {decls r1 r2}
    (h1 : Check.checkDecls decls f1 = .ok r1)
    (h2 : Check.checkDecls decls f2 = .ok r2) : r1 = r2 := by
  rcases Nat.le_total f1 f2 with hle | hle
  · have h1' := checkDecls_mono hle h1
    rw [h1'] at h2
    exact Except.ok.inj h2
  · have h2' := checkDecls_mono hle h2
    rw [h2'] at h1
    exact (Except.ok.inj h1).symm

/-- **THEOREM (Determinism of `Check.synth` across arbitrary fuel budgets)**. -/
theorem synth_deterministic {f1 f2 : Nat} {genv ctx t v1 v2}
    (h1 : Check.synth f1 genv ctx t = .ok v1)
    (h2 : Check.synth f2 genv ctx t = .ok v2) : v1 = v2 := by
  rcases Nat.le_total f1 f2 with hle | hle
  · have h1' := synth_mono hle h1
    rw [h1'] at h2
    exact Except.ok.inj h2
  · have h2' := synth_mono hle h2
    rw [h2'] at h1
    exact (Except.ok.inj h1).symm

end Aletheia.Proofs
