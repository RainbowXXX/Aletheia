import Aletheia

/-!
# Automated Verification Audit (`Aletheia.Proofs.Audit`)

Machine-checks that:
1. Every core theorem binds directly to the **actual executable functions** in
   `Aletheia.Level`, `Aletheia.USort`, `Aletheia.Term`, `Aletheia.NbE`, and `Aletheia.Check`.
2. Every theorem depends ONLY on Lean 4's standard axioms (`propext`, `Quot.sound`,
   `Classical.choice`) — ZERO `sorryAx`, ZERO custom axioms!
-/

namespace Aletheia.Proofs.Audit

open Aletheia
open Aletheia.Proofs

-- ==================== 1. Statement-Fidelity Signature Pins ====================

example : ∀ a b : Level, a.leq b = true ↔ ∀ σ, a.eval σ ≤ b.eval σ :=
  Aletheia.Proofs.Level.leq_iff_eval

example : ∀ a b : Level, a.eqv b = true ↔ ∀ σ, a.eval σ = b.eval σ :=
  Aletheia.Proofs.Level.eqv_iff_eval

example : ∀ {a b : Level}, Level.decideEq a b = .equal → ∀ σ, a.eval σ = b.eval σ :=
  @Aletheia.Proofs.Level.decideEq_equal_sound

example : ∀ {a b : Level}, Level.decideEq a b = .disjoint → ∀ σ, a.eval σ ≠ b.eval σ :=
  @Aletheia.Proofs.Level.decideEq_disjoint_sound

example : ∀ {a b : Level} (env : List (String × Level)),
    Level.decideEq a b = .disjoint → Level.decideEq (a.subst env) (b.subst env) = .disjoint :=
  fun env h => Aletheia.Proofs.Level.decideEq_disjoint_subst env h

example : ∀ a b : Level, a.canonicalDecompose = b.canonicalDecompose ↔ a.eqv b = true :=
  Aletheia.Proofs.Level.canonicalDecompose_eq_iff

example : ∀ (indName : String) (expectedLevels : List Level) (nParams nPrevFields : Nat) (term : Term)
    (doms : List (String × USort × Term)),
    Check.verifyStrictPositivityAndShape indName expectedLevels nParams nPrevFields term = .ok (.recField doms) →
    (∀ d ∈ doms, Check.mentionsConst indName d.2.2 = false) ∧
    ∃ (body : Term) (ls : List Level) (args : List Term),
      Check.peelPis indName term [] = .ok (doms, body) ∧
      (ls == expectedLevels) = true ∧
      args.length = nParams ∧
      body = Term.apps (.const indName ls) args ∧
      (∀ (j : Nat) (arg : Term), args[j]? = some arg →
        arg = Term.var (doms.length + nPrevFields + (nParams - 1 - j))) :=
  Aletheia.Proofs.verifyStrictPositivity_rec_sound

example : ∀ (fuel : Nat) (genv : Env) (lvl : Level) {u v : String}, u ≠ v →
    NbE.evalObsEqType (fuel + 1) genv lvl (.sort (.type (.param u))) (.sort (.type (.param v))) =
    .ok (NbE.neutralTypeEq lvl (.sort (.type (.param u))) (.sort (.type (.param v)))) :=
  @Aletheia.Proofs.p0_sort_poly_neutral

example : ∀ (fuel : Nat) (genv : Env) (lvl : Level) (name : String) {u v : String}, u ≠ v →
    ∀ (ps : List Val),
    NbE.evalObsEqType (fuel + 1) genv lvl (.ind name [.param u] ps) (.ind name [.param v] ps) =
    .ok (NbE.neutralTypeEq lvl (.ind name [.param u] ps) (.ind name [.param v] ps)) :=
  @Aletheia.Proofs.p0_ind_poly_neutral

example : ∀ (fuel : Nat) (genv : Env) (lvl : Lvl) (vt : List Val) (ty v1 v2 : Val),
    NbE.isSPropType fuel genv vt ty = .ok true →
    NbE.convTyped (fuel + 1) genv lvl vt ty v1 v2 = .ok true :=
  Aletheia.Proofs.convTyped_sprop_irrel

example : ∀ {fuel : Nat} {genv env' : Env} {name : String} {ups : List String} {ty body : Term} {nc : Bool},
    Check.checkDef fuel genv name ups ty body true nc = .ok env' →
    Check.checkType fuel genv Check.LocalCtx.empty ty = .ok .sprop :=
  @Aletheia.Proofs.checkDef_theorem_must_be_sprop

example : ∀ (fuel : Nat) (genv : Env) (ctx : Check.LocalCtx)
    (indName : String) (levels : List Level) (v : Level)
    (params : List Term) (motive : Term) (branches : List Term) (scrut : Term)
    {ind : InductiveDecl},
    genv.getInductive indName = some ind →
    ind.sort = .sprop →
    ind.ctors.isEmpty = false →
    ∃ msg, Check.synth (fuel + 1) genv ctx
      (.indRec indName levels (.type v) params motive branches scrut) = .error msg :=
  @Aletheia.Proofs.synth_indRec_sprop_elim_forbidden

example : ∀ (env : List (String × Level)) {Γ : List Term} {t A : Term},
    DeclHasType Γ t A →
    DeclHasType (Γ.map (Term.substLevels env)) (t.substLevels env) (A.substLevels env) :=
  @Aletheia.Proofs.declHasType_substLevels

example : ¬ Nonempty (OTTModel.SynPf [] .emptyS) :=
  OTTModel.ott_core_logical_consistency

-- ==================== 2. Axiom Footprint Printouts ====================

#print axioms Aletheia.Proofs.Level.leq_iff_eval
#print axioms Aletheia.Proofs.Level.eqv_iff_eval
#print axioms Aletheia.Proofs.Level.decideEq_equal_sound
#print axioms Aletheia.Proofs.Level.decideEq_disjoint_sound
#print axioms Aletheia.Proofs.Level.decideEq_disjoint_subst
#print axioms Aletheia.Proofs.Level.canonicalDecompose_eq_iff
#print axioms Aletheia.Proofs.verifyStrictPositivity_nonRec_sound
#print axioms Aletheia.Proofs.verifyStrictPositivity_rec_sound
#print axioms Aletheia.Proofs.p0_sort_poly_neutral
#print axioms Aletheia.Proofs.p0_ind_poly_neutral
#print axioms Aletheia.Proofs.convTyped_sprop_irrel
#print axioms Aletheia.Proofs.checkDef_theorem_must_be_sprop
#print axioms Aletheia.Proofs.checkDef_computable_no_noncomp_taint
#print axioms Aletheia.Proofs.synth_indRec_sprop_elim_forbidden
#print axioms Aletheia.Proofs.declHasType_substLevels
#print axioms Aletheia.Proofs.OTTModel.obsEq0_carrier_eq
#print axioms Aletheia.Proofs.OTTModel.ott_quot_effective
#print axioms Aletheia.Proofs.OTTModel.ott_core_logical_consistency

end Aletheia.Proofs.Audit
