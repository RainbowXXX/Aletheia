import Aletheia.Check
import Aletheia.Proofs.LevelSoundness
import Aletheia.Proofs.SyntaxSoundness

namespace Aletheia.Proofs

open Aletheia

/-!
# Formal Verification of Executable NbE & Kernel Guards (`Aletheia.NbE`, `Aletheia.Check`)

Every theorem here is proved **directly** over the 100% total executable functions
`NbE.eval`, `NbE.evalObsEq`, `NbE.evalObsEqType`, `NbE.evalCast`, `NbE.transportVal`,
`NbE.convTyped`, `NbE.convVal`, `Check.synth`, `Check.checkDef`, `Check.checkAxiom`,
and `Check.checkInductive` — with **zero `sorry`**.
-/

-- ==================== 1. Universe List 3-Valued Equality (`NbE.decideLevelListEq`) ====================

theorem decideLevelListEq_equal_sound :
    ∀ {ls1 ls2 : List Level},
      NbE.decideLevelListEq ls1 ls2 = .equal →
      ls1.length = ls2.length ∧ ∀ σ, ls1.map (Level.eval σ) = ls2.map (Level.eval σ)
  | [], [], _ => ⟨rfl, fun _ => rfl⟩
  | [], _ :: _, h => by simp [NbE.decideLevelListEq] at h
  | _ :: _, [], h => by simp [NbE.decideLevelListEq] at h
  | l1 :: r1, l2 :: r2, h => by
    unfold NbE.decideLevelListEq at h
    cases hd : Level.decideEq l1 l2 with
    | disjoint => simp [hd] at h
    | unknown =>
      simp only [hd] at h
      cases htail : NbE.decideLevelListEq r1 r2 <;> rw [htail] at h <;> cases h
    | equal =>
      simp only [hd] at h
      have hhead := Level.decideEq_equal_sound hd
      have ⟨hlen, htail⟩ := decideLevelListEq_equal_sound h
      exact ⟨by simp [hlen], fun σ => by simp [hhead σ, htail σ]⟩

theorem decideLevelListEq_disjoint_sound :
    ∀ {ls1 ls2 : List Level},
      NbE.decideLevelListEq ls1 ls2 = .disjoint →
      ∀ σ, ls1.map (Level.eval σ) ≠ ls2.map (Level.eval σ)
  | [], [], h => by simp [NbE.decideLevelListEq] at h
  | [], _ :: _, _ => fun _ h => by cases h
  | _ :: _, [], _ => fun _ h => by cases h
  | l1 :: r1, l2 :: r2, h => by
    unfold NbE.decideLevelListEq at h
    cases hd : Level.decideEq l1 l2 with
    | disjoint =>
      intro σ heq
      simp only [List.map_cons, List.cons.injEq] at heq
      exact Level.decideEq_disjoint_sound hd σ heq.1
    | unknown =>
      simp only [hd] at h
      cases htail : NbE.decideLevelListEq r1 r2 with
      | disjoint =>
        intro σ heq
        simp only [List.map_cons, List.cons.injEq] at heq
        exact decideLevelListEq_disjoint_sound htail σ heq.2
      | equal | unknown => simp [htail] at h
    | equal =>
      simp only [hd] at h
      intro σ heq
      simp only [List.map_cons, List.cons.injEq] at heq
      exact decideLevelListEq_disjoint_sound h σ heq.2

theorem decideLevelListEq_equal_subst (env : List (String × Level)) :
    ∀ {ls1 ls2 : List Level},
      NbE.decideLevelListEq ls1 ls2 = .equal →
      NbE.decideLevelListEq (ls1.map (Level.subst env)) (ls2.map (Level.subst env)) = .equal
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [NbE.decideLevelListEq] at h
  | _ :: _, [], h => by simp [NbE.decideLevelListEq] at h
  | l1 :: r1, l2 :: r2, h => by
    unfold NbE.decideLevelListEq at h ⊢
    cases hd : Level.decideEq l1 l2 with
    | disjoint => simp [hd] at h
    | unknown =>
      simp only [hd] at h
      cases htail : NbE.decideLevelListEq r1 r2 <;> rw [htail] at h <;> cases h
    | equal =>
      simp only [hd] at h
      simp only [List.map_cons, Level.decideEq_equal_subst env hd]
      exact decideLevelListEq_equal_subst env h

theorem decideLevelListEq_disjoint_subst (env : List (String × Level)) :
    ∀ {ls1 ls2 : List Level},
      NbE.decideLevelListEq ls1 ls2 = .disjoint →
      NbE.decideLevelListEq (ls1.map (Level.subst env)) (ls2.map (Level.subst env)) = .disjoint
  | [], [], h => by simp [NbE.decideLevelListEq] at h
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | l1 :: r1, l2 :: r2, h => by
    unfold NbE.decideLevelListEq at h ⊢
    cases hd : Level.decideEq l1 l2 with
    | disjoint =>
      simp only [List.map_cons, Level.decideEq_disjoint_subst env hd]
    | unknown =>
      simp only [hd] at h
      cases htail : NbE.decideLevelListEq r1 r2 with
      | disjoint =>
        have ih := decideLevelListEq_disjoint_subst env htail
        simp only [List.map_cons, ih]
        cases Level.decideEq (l1.subst env) (l2.subst env) <;> rfl
      | equal | unknown => simp [htail] at h
    | equal =>
      simp only [hd] at h
      simp only [List.map_cons, Level.decideEq_equal_subst env hd]
      exact decideLevelListEq_disjoint_subst env h

-- ==================== 2. Executable OTT NbE Reduction Laws ====================

theorem transportVal_sprop (fuel : Nat) (genv : Env) (fromTy toTy eq val : Val) :
    NbE.transportVal (fuel + 1) genv .sprop fromTy toTy eq val =
    (do let fwd ← NbE.projFst eq; NbE.apply fuel genv fwd val) := rfl

theorem transportVal_type (fuel : Nat) (genv : Env) (lvl : Level) (fromTy toTy eq val : Val) :
    NbE.transportVal (fuel + 1) genv (.type lvl) fromTy toTy eq val =
    NbE.evalCast fuel genv lvl fromTy toTy eq val := rfl

theorem evalObsEq_sprop_unit (fuel : Nat) (genv : Env) (ty lhs rhs : Val) :
    NbE.evalObsEq (fuel + 1) genv .sprop ty lhs rhs = .ok .unitS := rfl

theorem evalObsEq_propext (fuel : Nat) (genv : Env) (u : Level) (P Q : Val) :
    NbE.evalObsEq (fuel + 1) genv (.type u) (.sort .sprop) P Q =
    .ok (Val.andS (.pi "_" .sprop .sprop P (.const Q)) (.pi "_" .sprop .sprop Q (.const P))) := rfl

theorem evalObsEq_funext (fuel : Nat) (genv : Env) (u : Level)
    (name : String) (ds cs : USort) (dom : Val) (cod : Closure) (f g : Val) :
    NbE.evalObsEq (fuel + 1) genv (.type u) (.pi name ds cs dom cod) f g =
    .ok (.pi name ds .sprop dom (.obsEqPi cs cod f g)) := rfl

theorem evalObsEq_quot_mk (fuel : Nat) (genv : Env) (u l1 l2 l3 : Level)
    (ty rel eqv ty1 r1 e1 a ty2 r2 e2 b : Val) :
    NbE.evalObsEq (fuel + 1) genv (.type u) (.quot l1 ty rel eqv)
      (.quotMk l2 ty1 r1 e1 a) (.quotMk l3 ty2 r2 e2 b) =
    (do let ra ← NbE.apply fuel genv rel a; NbE.apply fuel genv ra b) := rfl

theorem evalObsEq_ctor_disjoint (fuel : Nat) (genv : Env) (u : Level)
    (name : String) (ls ls1 ls2 : List Level) (ps p1 p2 f1 f2 : List Val)
    (ci cj : Nat) (hne : ci ≠ cj) :
    NbE.evalObsEq (fuel + 1) genv (.type u) (.ind name ls ps)
      (.ctor name ci ls1 p1 f1) (.ctor name cj ls2 p2 f2) = .ok .emptyS := by
  have hbne : (ci != cj) = true := by simp [hne]
  simp [NbE.evalObsEq, USort.isSProp, hbne]

/-- Soundness of `Sort ~ Sort` reducing to `⊤_s` in `NbE.evalObsEqType`. -/
theorem evalObsEqType_sort_unit_sound {fuel : Nat} {genv : Env} {lvl : Level} {s1 s2 : USort}
    (h : NbE.evalObsEqType (fuel + 1) genv lvl (.sort s1) (.sort s2) = .ok .unitS) :
    ∀ σ, USort.evalSort σ s1 = USort.evalSort σ s2 := by
  unfold NbE.evalObsEqType at h
  cases hd : s1.decideEq s2 with
  | equal => exact USort.decideEq_equal_sound hd
  | disjoint => simp [hd] at h
  | unknown => simp [hd, NbE.neutralTypeEq] at h

/-- Soundness of `Sort ~ Sort` reducing to `⊥_s` in `NbE.evalObsEqType`. -/
theorem evalObsEqType_sort_empty_sound {fuel : Nat} {genv : Env} {lvl : Level} {s1 s2 : USort}
    (h : NbE.evalObsEqType (fuel + 1) genv lvl (.sort s1) (.sort s2) = .ok .emptyS) :
    ∀ σ, USort.evalSort σ s1 ≠ USort.evalSort σ s2 := by
  unfold NbE.evalObsEqType at h
  cases hd : s1.decideEq s2 with
  | equal => simp [hd] at h
  | disjoint => exact USort.decideEq_disjoint_sound hd
  | unknown => simp [hd, NbE.neutralTypeEq] at h

/-- Helper: distinct universe parameters `u ≠ v` always yield `Level.decideEq = .unknown`. -/
theorem decideEq_distinct_params {u v : String} (hne : u ≠ v) :
    Level.decideEq (.param u) (.param v) = .unknown := by
  have h1 : (Level.param u).leq (.param v) = false := by
    cases hc : (Level.param u).leq (.param v)
    · rfl
    · exfalso
      have h := Level.leq_sound hc (fun x => if x == u then 1 else 0)
      have hne' : (v == u) = false := by
        cases hvb : (v == u)
        · rfl
        · exact absurd (by simpa using hvb) hne.symm
      simp [Level.eval, hne'] at h
  have h2 : (Level.succ (.param u)).leq (.param v) = false := by
    cases hc : (Level.succ (.param u)).leq (.param v)
    · rfl
    · exfalso
      have h := Level.leq_sound hc (fun x => if x == u then 1 else 0)
      have hne' : (v == u) = false := by
        cases hvb : (v == u)
        · rfl
        · exact absurd (by simpa using hvb) hne.symm
      simp [Level.eval, hne'] at h
  have h3 : (Level.succ (.param v)).leq (.param u) = false := by
    cases hc : (Level.succ (.param v)).leq (.param u)
    · rfl
    · exfalso
      have h := Level.leq_sound hc (fun x => if x == v then 1 else 0)
      have hne' : (u == v) = false := by
        cases hub : (u == v)
        · rfl
        · exact absurd (by simpa using hub) hne
      simp [Level.eval, hne'] at h
  simp [Level.decideEq, Level.eqv, h1, h2, h3]

/-- **P0 #1 Mechanized Guarantee (directly on executable `NbE.evalObsEqType`)**:
    for distinct universe parameters `u ≠ v`, `(Type u ~ Type v)` ALWAYS stays neutral (never `⊥_s`)! -/
theorem p0_sort_poly_neutral (fuel : Nat) (genv : Env) (lvl : Level) {u v : String} (hne : u ≠ v) :
    NbE.evalObsEqType (fuel + 1) genv lvl (.sort (.type (.param u))) (.sort (.type (.param v))) =
    .ok (NbE.neutralTypeEq lvl (.sort (.type (.param u))) (.sort (.type (.param v)))) := by
  simp [NbE.evalObsEqType, USort.decideEq, decideEq_distinct_params hne]

/-- **P0 #2 Mechanized Guarantee (directly on executable `NbE.evalObsEqType`)**:
    for distinct universe parameters `u ≠ v`, `(Ind.{u} ps ~ Ind.{v} ps)` ALWAYS stays neutral (never `⊥_s`)! -/
theorem p0_ind_poly_neutral (fuel : Nat) (genv : Env) (lvl : Level)
    (name : String) {u v : String} (hne : u ≠ v) (ps : List Val) :
    NbE.evalObsEqType (fuel + 1) genv lvl (.ind name [.param u] ps) (.ind name [.param v] ps) =
    .ok (NbE.neutralTypeEq lvl (.ind name [.param u] ps) (.ind name [.param v] ps)) := by
  simp [NbE.evalObsEqType, NbE.decideLevelListEq, decideEq_distinct_params hne]

/-- Cast on identical sorts reduces to identity and NEVER inspects proof `e`. -/
theorem evalCast_sort_refl (fuel : Nat) (genv : Env) (lvl : Level) (s1 s2 : USort)
    (heq : (s1 == s2) = true) (e1 e2 val : Val) :
    NbE.evalCast (fuel + 1) genv lvl (.sort s1) (.sort s2) e1 val = .ok val ∧
    NbE.evalCast (fuel + 1) genv lvl (.sort s1) (.sort s2) e1 val =
    NbE.evalCast (fuel + 1) genv lvl (.sort s1) (.sort s2) e2 val := by
  simp [NbE.evalCast, heq]

/-- Parameterless inductive cast reduces to identity iff universe levels match (certifies `668c90a`). -/
theorem evalCast_ind0_level_guard (fuel : Nat) (genv : Env) (lvl : Level)
    (name : String) (ls1 ls2 : List Level) (e val : Val) :
    NbE.evalCast (fuel + 1) genv lvl (.ind name ls1 []) (.ind name ls2 []) e val =
    if ls1 == ls2 then .ok val else .ok (.neu (.cast lvl (.ind name ls1 []) (.ind name ls2 []) e val)) := by
  simp [NbE.evalCast]

-- ==================== 3. Conversion & Proof Irrelevance Laws (`NbE.convTyped`, `NbE.convVal`) ====================

/-- **Definitional `SProp` Proof Irrelevance (directly on executable `NbE.convTyped`)**:
    any two values inhabiting a type classified as `SProp` are definitionally convertible! -/
theorem convTyped_sprop_irrel (fuel : Nat) (genv : Env) (lvl : Lvl) (vt : List Val)
    (ty v1 v2 : Val) (hs : NbE.isSPropType fuel genv vt ty = .ok true) :
    NbE.convTyped (fuel + 1) genv lvl vt ty v1 v2 = .ok true := by
  unfold NbE.convTyped
  simp [hs, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- **Cumulativity Isolation (directly on executable `NbE.convVal`)**:
    `SProp` is never a subtype of `Type u` and `Type u` is never a subtype of `SProp`. -/
theorem convVal_sprop_type_isolated (fuel : Nat) (genv : Env) (lvl : Lvl) (vt : List Val)
    (u : Level) (allowCumul : Bool) :
    NbE.convVal (fuel + 1) genv lvl vt (.sort .sprop) (.sort (.type u)) allowCumul = .ok false ∧
    NbE.convVal (fuel + 1) genv lvl vt (.sort (.type u)) (.sort .sprop) allowCumul = .ok false := by
  cases allowCumul <;> simp [NbE.convVal, USort.leq, BEq.beq, USort.eqv]

/-- **Semantic Characterization of Cumulativity on `Type` (directly on executable `NbE.convVal`)**. -/
theorem convVal_type_cumul_iff (fuel : Nat) (genv : Env) (lvl : Lvl) (vt : List Val)
    (u v : Level) :
    NbE.convVal (fuel + 1) genv lvl vt (.sort (.type u)) (.sort (.type v)) true = .ok true ↔
    ∀ σ, u.eval σ ≤ v.eval σ := by
  simp [NbE.convVal, USort.leq, Level.leq_iff_eval]

/-- **One-Sided η Guard (directly on executable `NbE.convVal`)**:
    non-callable canonical values (`Sort`, `UnitS`, `Ctor`) never trigger one-sided η with `Lam`. -/
theorem convVal_eta_non_callable_rejected (fuel : Nat) (genv : Env) (lvl : Lvl) (vt : List Val)
    (n : String) (dom : Val) (body : Closure) (s : USort) (allowCumul : Bool) :
    NbE.convVal (fuel + 1) genv lvl vt (.lam n dom body) (.sort s) allowCumul = .ok false ∧
    NbE.convVal (fuel + 1) genv lvl vt (.sort s) (.lam n dom body) allowCumul = .ok false := by
  simp [NbE.convVal, NbE.isCallable]

-- ==================== 4. Kernel Soundness Guards (`Check.*`) ====================

/-- **No Type:Type**: `Type u` strictly synthesizes `Type (u + 1)`. -/
theorem synth_type_strict_hierarchy (fuel : Nat) (genv : Env) (ctx : Check.LocalCtx) (u : Level) :
    Check.synth (fuel + 1) genv ctx (.sort (.type u)) = .ok (.sort (.type (.succ u))) := rfl

/-- **Append-Only Environment**: `checkAxiom` / `checkDef` / `checkInductive` NEVER overwrite an existing name. -/
theorem checkAxiom_no_redef (fuel : Nat) (genv : Env) (name : String) (ups : List String)
    (ty : Term) (nc : Bool) {e : DeclEntry} (hex : genv.get name = some e) :
    ∃ msg, Check.checkAxiom fuel genv name ups ty nc = .error msg := by
  unfold Check.checkAxiom
  simp [hex]

theorem checkDef_no_redef (fuel : Nat) (genv : Env) (name : String) (ups : List String)
    (ty body : Term) (isThm nc : Bool) {e : DeclEntry} (hex : genv.get name = some e) :
    ∃ msg, Check.checkDef fuel genv name ups ty body isThm nc = .error msg := by
  unfold Check.checkDef
  simp [hex]

theorem checkInductive_no_redef (fuel : Nat) (genv : Env) (name : String) (ups : List String)
    (params : List ParamDecl) (sort : USort) (ctors : List (String × List (String × Term × USort)))
    {e : DeclEntry} (hex : genv.get name = some e) :
    ∃ msg, Check.checkInductive fuel genv name ups params sort ctors = .error msg := by
  unfold Check.checkInductive
  simp [hex]

/-- **Theorem `SProp` Enforcement**: any accepted `isTheorem = true` definition MUST have type in `SProp`. -/
theorem checkDef_theorem_must_be_sprop {fuel : Nat} {genv env' : Env} {name : String}
    {ups : List String} {ty body : Term} {nc : Bool}
    (hok : Check.checkDef fuel genv name ups ty body true nc = .ok env') :
    Check.checkType fuel genv Check.LocalCtx.empty ty = .ok .sprop := by
  unfold Check.checkDef at hok
  split at hok
  · cases hok
  · cases h1 : Check.checkUniqueUnivParams name ups with
    | error _ => simp [h1, Bind.bind, Except.bind] at hok
    | ok _ =>
      cases h2 : Check.checkTermUnivScope name ups ty with
      | error _ => simp [h1, h2, Bind.bind, Except.bind] at hok
      | ok _ =>
        cases h3 : Check.checkTermUnivScope name ups body with
        | error _ => simp [h1, h2, h3, Bind.bind, Except.bind] at hok
        | ok _ =>
          cases hty : Check.checkType fuel genv Check.LocalCtx.empty ty with
          | error _ => simp [h1, h2, h3, hty, Bind.bind, Except.bind] at hok
          | ok s =>
            cases s with
            | sprop => rfl
            | type l => simp [h1, h2, h3, hty, USort.isSProp, Bind.bind, Except.bind] at hok

/-- **Noncomputable Taint Guard**: any accepted computable computational `def` (`isTheorem = false`,
    `markedNc = false`, `ty : Type u`) contains ZERO references to noncomputable declarations. -/
theorem checkDef_computable_no_noncomp_taint {fuel : Nat} {genv env' : Env} {name : String}
    {ups : List String} {ty body : Term} {u : Level}
    (hty : Check.checkType fuel genv Check.LocalCtx.empty ty = .ok (.type u))
    (hok : Check.checkDef fuel genv name ups ty body false false = .ok env') :
    ∀ c ∈ body.collectConsts, genv.isNoncomputable c = false := by
  unfold Check.checkDef at hok
  split at hok
  · cases hok
  · cases h1 : Check.checkUniqueUnivParams name ups with
    | error _ => simp [h1, Bind.bind, Except.bind] at hok
    | ok _ =>
      cases h2 : Check.checkTermUnivScope name ups ty with
      | error _ => simp [h1, h2, Bind.bind, Except.bind] at hok
      | ok _ =>
        cases h3 : Check.checkTermUnivScope name ups body with
        | error _ => simp [h1, h2, h3, Bind.bind, Except.bind] at hok
        | ok _ =>
          simp only [h1, h2, h3, hty, USort.isSProp, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            Bind.bind, Except.bind] at hok
          cases hev : NbE.eval fuel genv [] ty with
          | error _ => simp [hev] at hok
          | ok tyVal =>
            simp only [hev] at hok
            cases hchk : Check.check fuel genv Check.LocalCtx.empty body tyVal with
            | error _ => simp [hchk] at hok
            | ok _ =>
              simp only [hchk] at hok
              by_cases hany : body.collectConsts.any genv.isNoncomputable = true
              · simp [hany] at hok
              · have hanyf : body.collectConsts.any genv.isNoncomputable = false :=
                  Bool.eq_false_iff.mpr hany
                intro c hc
                cases hnc : genv.isNoncomputable c
                · rfl
                · exfalso
                  have : body.collectConsts.any genv.isNoncomputable = true :=
                    List.any_eq_true.mpr ⟨c, hc, hnc⟩
                  rw [hanyf] at this
                  cases this

/-- **`SProp` Elimination Restriction (directly on executable `Check.synth`)**:
    any non-empty `SProp` inductive CANNOT be eliminated into a computational sort `Type v`. -/
theorem synth_indRec_sprop_elim_forbidden (fuel : Nat) (genv : Env) (ctx : Check.LocalCtx)
    (indName : String) (levels : List Level) (v : Level)
    (params : List Term) (motive : Term) (branches : List Term) (scrut : Term)
    {ind : InductiveDecl}
    (hind : genv.getInductive indName = some ind)
    (hsprop : ind.sort = .sprop)
    (hnonempty : ind.ctors.isEmpty = false) :
    ∃ msg, Check.synth (fuel + 1) genv ctx
      (.indRec indName levels (.type v) params motive branches scrut) = .error msg := by
  unfold Check.synth
  simp only [hind]
  by_cases h1 : (ind.univParams.length != levels.length) = true
  · simp [h1]
  · by_cases h2 : (ind.params.length != params.length) = true
    · simp [h1, h2]
    · by_cases h3 : (ind.ctors.length != branches.length) = true
      · simp [h1, h2, h3]
      · simp [h1, h2, h3, hsprop, USort.subst, USort.isSProp, hnonempty]

end Aletheia.Proofs
