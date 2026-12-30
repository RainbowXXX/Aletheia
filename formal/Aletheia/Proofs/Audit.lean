import Aletheia

/-!
# Formal Audit & Axiom Footprint Pinning (`Audit.lean`)

Explicitly pins the exact theorem signatures across all 7 proof modules and prints their
Lean 4 kernel axiom footprints via `#print axioms`:
1. `LevelSoundness`: soundness & completeness of level algebra (`leq`, `eqv`, three-valued `decideEq`).
2. `Confluence`: De Bruijn renaming/substitution algebra and Church–Rosser confluence of `ParRedStar`.
3. `CheckerSoundness`: unconditional, zero-assumption soundness of `whnf`, `isDefEq`, `isDefEqNeu`,
   `checkType`, `check`, `infer`, `checkDecl`, `checkDecls`, plus fuel monotonicity, WHNF determinism,
   no-redefinition, theorem-in-`SProp`, and polymorphic `ObsEq (Type _) (Type _) (Type u) (Type v)` neutrality.
4. `MetaTheory`: context renaming & weakening, universe-level substitution stability of `ParRed`/`ParRedStar`,
   sort injectivity, and syntactic non-confusion.
5. `OTTConsistency`: direct Tarski-OTT denotational semantics on real `Aletheia.Term`, `ParRed` / `ParRedStar`
   denotation preservation, mutual soundness of the `{SProp, Type 0}` + `Type 0 : Type 1` fragment
   (`HasTypeSmall` / `DefEqSmall` / `DefEqNeuSmall`), embedding into `Spec`, and real-term consistency
   and disjointness corollaries (`EmptyS`, `Empty`, `true ≠ false`, `Bool ≠ Unit`, `SProp ≠ Bool`, `Π ≠ Σ`, `W`-`Nat`).
6. `ExecutableConsistency`: direct bridge from the executable `Check.check` / `Check.infer` /
   `Check.checkType` / `Check.isDefEq` / `Check.isDefEqNeu` on `Env.empty` AND multi-declaration
   `Check.checkDecl` / `Check.checkDecls` over the independent, computable, purely syntactic
   predicates `isSmallTermIn` / `isSmallTyIn` / `isSmallDecl` / `isSmallDecls` directly to
   `HasTypeSmall`, `WfSmallEnv`, semantic interpretation `SemHasType`, and semantic consistency
   (`Check.check fuel Env.empty [] t .emptyS ≠ .ok ()`, `executable_checkDecls_no_false_decl`,
   `executable_checkDecls_no_emptyS_decl`), together with concrete non-vacuousness witnesses
   including the full `valid_08` (`id_bool → id_true`) multi-declaration pipeline.
7. `VerifiedSmallCLI`: pure verified entry points `checkVerifiedSmallDecls` and
   `checkVerifiedSmallSource` backing `aletheia-check --verified-small`, directly exporting
   soundness, semantic interpretation, and no-false-decl consistency without requiring external
   fragment premises from callers, plus concrete witnesses for `valid_08`, a 3-layer reference
   chain (`id_bool → not_bool → not_not_true`), out-of-fragment rejection, in-fragment type
   mismatch rejection, and parse error rejection.

Every printed axiom must belong exclusively to Lean 4's standard axioms
(`propext`, `Quot.sound`, `Classical.choice`). Zero custom axioms, zero `sorry`, zero `partial`.
-/

namespace Aletheia.Audit

open Aletheia
open Aletheia.Proofs
open Aletheia.Proofs.OTTModel
open Aletheia.Proofs.ExecutableConsistency
open Aletheia.Proofs.VerifiedSmallCLI

-- ==================== 1. LevelSoundness Signature Pins ====================

example : ∀ a b : Level, a.leq b = true ↔ ∀ σ, a.eval σ ≤ b.eval σ :=
  Level.leq_iff_eval

example : ∀ a b : Level, a.eqv b = true ↔ ∀ σ, a.eval σ = b.eval σ :=
  Level.eqv_iff_eval

example : ∀ {a b : Level}, Level.decideEq a b = .equal → ∀ σ, a.eval σ = b.eval σ :=
  Level.decideEq_equal_sound

example : ∀ {a b : Level}, Level.decideEq a b = .disjoint → ∀ σ, a.eval σ ≠ b.eval σ :=
  Level.decideEq_disjoint_sound

-- ==================== 2. Confluence Signature Pins ====================

example : ∀ {env : Env}, ClosedEnv env → ∀ {a b c : Term},
    ParRedStar env a b → ParRedStar env a c →
    ∃ d, ParRedStar env b d ∧ ParRedStar env c d :=
  parRedStar_confluence

-- ==================== 3. CheckerSoundness Signature Pins ====================

example : ∀ (fuel : Nat) (env : Env) (t t' : Term),
    Check.whnf fuel env t = .ok t' → ParRedStar env t t' :=
  whnf_sound

example : ∀ {fuel : Nat} {env : Env} {Γ : Ctx} {t1 t2 A : Term},
    Check.isDefEq fuel env Γ t1 t2 A = .ok true → DefEq env Γ t1 t2 A :=
  isDefEq_sound

example : ∀ {fuel : Nat} {env : Env} {Γ : Ctx} {n1 n2 T : Term},
    Check.isDefEqNeu fuel env Γ n1 n2 = .ok T → DefEqNeu env Γ n1 n2 T :=
  isDefEqNeu_sound

example : ∀ {fuel : Nat} {env : Env} {Γ : Ctx} {A : Term} {s : USort},
    Check.checkType fuel env Γ A = .ok s → HasType env Γ A (.sort s) :=
  checkType_sound

example : ∀ {fuel : Nat} {env : Env} {Γ : Ctx} {t A : Term},
    Check.check fuel env Γ t A = .ok () → HasType env Γ t A :=
  check_sound

example : ∀ {fuel : Nat} {env : Env} {Γ : Ctx} {t A : Term},
    Check.infer fuel env Γ t = .ok A → HasType env Γ t A :=
  infer_sound

example : ∀ {fuel : Nat} {env env' : Env} {d : RawDecl},
    WfEnv env → Check.checkDecl fuel env d = .ok env' → WfEnv env' :=
  checkDecl_sound

example : ∀ {fuel : Nat} {ds : List RawDecl} {env : Env},
    Check.checkDecls fuel ds = .ok env → WfEnv env :=
  checkDecls_sound

example : ∀ {fuel1 fuel2 : Nat} {env : Env} {t t1 t2 : Term},
    Check.whnf fuel1 env t = .ok t1 → Check.whnf fuel2 env t = .ok t2 → t1 = t2 :=
  whnf_deterministic

-- ==================== 4. MetaTheory Signature Pins ====================

example : ∀ {env : Env}, ClosedTyEnv env → ∀ {Γ : Ctx} {t A B : Term},
    HasType env Γ t A → HasType env (B :: Γ) (t.shift 1 0) (A.shift 1 0) :=
  hasType_weaken

example : ∀ (m : List (String × Level)) {t t' : Term},
    ParRedStar Env.empty t t' → ParRedStar Env.empty (t.substLevels m) (t'.substLevels m) :=
  parRedStar_substLevels

example : ∀ {env : Env}, ClosedEnv env →
    ¬ ∃ w, ParRedStar env (.obsEq .type0 .bool .btrue .bfalse) w ∧ ParRedStar env .unitS w :=
  obsEq_bool_disj_not_unitS

example : ∀ {env : Env}, ClosedEnv env →
    ¬ ∃ w, ParRedStar env (.obsEq (.type (.succ .zero)) (.sort .type0) .bool .unit) w ∧
           ParRedStar env .unitS w :=
  obsEq_ty_disj_not_unitS

-- ==================== 5. OTTConsistency (Real-Term) Signature Pins ====================

example : ∀ {Γ t A}, HasTypeSmall Γ t A → HasType Env.empty Γ t A :=
  hasTypeSmall_to_hasType

example : ∀ {Γ t A}, HasTypeSmall Γ t A → ∀ ρ, SemCtx ρ Γ → SemHasType ρ t A :=
  hasTypeSmall_sound

example : ∀ {Γ t1 t2 A}, DefEqSmall Γ t1 t2 A → ∀ ρ, SemCtx ρ Γ → SemDefEq ρ t1 t2 A :=
  defEqSmall_sound

example : ∀ {Γ n1 n2 T}, DefEqNeuSmall Γ n1 n2 T → ∀ ρ, SemCtx ρ Γ → SemDefEqNeu ρ n1 n2 T :=
  defEqNeuSmall_sound

example : ∀ t : Term, ¬ HasTypeSmall [] t .emptyS :=
  ott_real_term_consistency

example : ∀ t : Term, ¬ HasTypeSmall [] t .empty :=
  ott_real_term_empty_uninhabited

example : ∀ t : Term, ¬ HasTypeSmall [] t (.obsEq .type0 .bool .btrue .bfalse) :=
  ott_real_term_bool_disj

example : ∀ t : Term, ¬ HasTypeSmall [] t (.obsEq (.type (.succ .zero)) (.sort .type0) .bool .unit) :=
  ott_real_term_ty_disj

example : ∀ t : Term, ¬ HasTypeSmall [] t (.obsEq (.type (.succ .zero)) (.sort .type0) (.sort .sprop) .bool) :=
  ott_real_term_sprop_bool_disj

example : ∀ t : Term, ¬ HasTypeSmall [] t
    (.obsEq (.type (.succ .zero)) (.sort .type0)
      (.pi "_" .type0 .type0 .bool .bool) (.sigma "_" .type0 .type0 .bool .bool)) :=
  ott_real_term_pi_sigma_disj

example : Check.check 64 Env.empty [] natTy (.sort .type0) = .ok () :=
  natTy_check_ok

example : HasTypeSmall [] natTy (.sort .type0) :=
  natTy_hasTypeSmall

example : HasTypeSmall [] natZero natTy :=
  natZero_hasTypeSmall

example : ∀ t : Term, ¬ HasTypeSmall [] t (.obsEq .type0 natTy natZero (natSucc natZero)) :=
  ott_real_term_nat_zero_neq_one

-- ==================== 6. ExecutableConsistency (Check.check → Semantic Consistency) Pins ====================

example : ∀ {fuel : Nat} {t A : Term},
    isSmallTerm t = true → isSmallTy A = true →
    Check.check fuel Env.empty [] t A = .ok () → HasTypeSmall [] t A :=
  executable_check_small_sound

example : ∀ (fuel : Nat) (t : Term),
    isSmallTerm t = true → Check.check fuel Env.empty [] t .emptyS ≠ .ok () :=
  executable_ott_consistency

example : ∀ (fuel : Nat) (t : Term),
    isSmallTerm t = true → Check.check fuel Env.empty [] t .empty ≠ .ok () :=
  executable_ott_empty_uninhabited

example : ∀ (fuel : Nat) (t : Term),
    isSmallTerm t = true → Check.check fuel Env.empty [] t (.obsEq .type0 .bool .btrue .bfalse) ≠ .ok () :=
  executable_ott_bool_disj

example : ∀ (fuel : Nat) (t : Term),
    isSmallTerm t = true →
    Check.check fuel Env.empty [] t (.obsEq (.type (.succ .zero)) (.sort .type0) .bool .unit) ≠ .ok () :=
  executable_ott_ty_disj

example : ∀ (fuel : Nat) (t : Term),
    isSmallTerm t = true →
    Check.check fuel Env.empty [] t (.obsEq (.type (.succ .zero)) (.sort .type0) (.sort .sprop) .bool) ≠ .ok () :=
  executable_ott_sprop_bool_disj

example : ∀ (fuel : Nat) (t : Term),
    isSmallTerm t = true →
    Check.check fuel Env.empty [] t
      (.obsEq (.type (.succ .zero)) (.sort .type0)
        (.pi "_" .type0 .type0 .bool .bool) (.sigma "_" .type0 .type0 .bool .bool)) ≠ .ok () :=
  executable_ott_pi_sigma_disj

example : isSmallTerm exPolyId = true ∧ isSmallTy exPolyIdTy = true :=
  exPolyId_in_fragment

example : Check.check 64 Env.empty [] exPolyId exPolyIdTy = .ok () :=
  exPolyId_check_ok

example : isSmallTerm exBoolNeqUnitProof = true ∧ isSmallTy exBoolNeqUnitTy = true :=
  exBoolNeqUnit_in_fragment

example : Check.check 64 Env.empty [] exBoolNeqUnitProof exBoolNeqUnitTy = .ok () :=
  exBoolNeqUnit_check_ok

example : isSmallTerm exCastReflTerm = true ∧ isSmallTy exCastReflTy = true :=
  exCastRefl_in_fragment

example : Check.check 64 Env.empty [] exCastReflTerm exCastReflTy = .ok () :=
  exCastRefl_check_ok

example : isSmallTerm .ttS = true ∧
    isSmallTerm (.exfalso .emptyS .ttS) = true ∧
    isSmallTerm (.app (.lam "x" .unitS .emptyS) .ttS) = true :=
  exEmptyS_candidates_in_fragment

-- ==================== 6b. Multi-Declaration `Check.checkDecls` & `valid_08` Pins ====================

example : ∀ {fuel : Nat} {env env' : Env} {d : RawDecl},
    WfSmallEnv env → isSmallDecl (envNames env) d = true →
    Check.checkDecl fuel env d = .ok env' →
    WfSmallEnv env' ∧
    (∃ name ty body isThm isNc,
      d = .defDecl name [] ty body isThm isNc ∧
      env' = (name, .defDecl [] ty body isThm isNc) :: env) :=
  checkDecl_wfSmallEnv

example : ∀ {fuel : Nat} {ds : List RawDecl} {env : Env},
    isSmallDecls ds = true → Check.checkDecls fuel ds = .ok env → WfSmallEnv env :=
  checkDecls_wfSmallEnv

example : ∀ {fuel : Nat} {ds : List RawDecl} {env : Env},
    isSmallDecls ds = true → Check.checkDecls fuel ds = .ok env →
    ∀ {name : String} {d : Decl}, env.lookup name = some d →
    ∃ ty body isThm isNc,
      d = .defDecl [] ty body isThm isNc ∧
      isSmallTy (expandEnv env ty) = true ∧
      isSmallTerm (expandEnv env body) = true ∧
      HasTypeSmall [] (expandEnv env body) (expandEnv env ty) ∧
      (∀ ρ, SemHasType ρ (expandEnv env body) (expandEnv env ty)) :=
  executable_checkDecls_sound

example : ∀ (fuel : Nat) (ds : List RawDecl) (env : Env),
    isSmallDecls ds = true → Check.checkDecls fuel ds = .ok env →
    ∀ (name : String) (d : Decl), env.lookup name = some d →
    ¬ ParRedStar env (Env.declType d) .emptyS :=
  executable_checkDecls_no_false_decl

example : ∀ (fuel : Nat) (ds : List RawDecl),
    isSmallDecls ds = true →
    ds.any (fun d => match d with | .defDecl _ _ .emptyS _ _ _ => true | _ => false) = true →
    ∀ env, Check.checkDecls fuel ds ≠ .ok env :=
  executable_checkDecls_no_emptyS_decl

example : ∀ (fuel : Nat) (ds : List RawDecl),
    isSmallDecls ds = true →
    ds.any (fun d => match d with | .defDecl _ _ .empty _ _ _ => true | _ => false) = true →
    ∀ env, Check.checkDecls fuel ds ≠ .ok env :=
  executable_checkDecls_no_empty_decl

example : ∀ (fuel : Nat) (ds : List RawDecl) (env : Env),
    isSmallDecls ds = true → Check.checkDecls fuel ds = .ok env →
    ∀ (name : String) (d : Decl), env.lookup name = some d →
    ¬ ParRedStar env (Env.declType d) (.obsEq .type0 .bool .btrue .bfalse) :=
  executable_checkDecls_no_bool_disj_decl

example : isSmallTy valid08IdTrueTy = false :=
  valid08_idTrue_outside_empty_fragment

example : isSmallDecls valid08Decls = true :=
  valid08_in_fragment

example : Check.checkDecls 64 valid08Decls = .ok valid08Env :=
  valid08_checkDecls_ok

example : WfSmallEnv valid08Env :=
  valid08_wfSmallEnv

example : isSmallDecls valid08FalseCandidateEmptyS = true ∧
    isSmallDecls valid08FalseCandidateIdBool = true :=
  valid08_false_candidates_in_fragment

example : ∀ (fuel : Nat) (env : Env),
    Check.checkDecls fuel valid08FalseCandidateIdBool ≠ .ok env :=
  valid08_false_candidate_id_bool_rejected

-- ==================== 6c. Verified-Small CLI Pure Entrypoint Pins ====================

example : ∀ {fuel : Nat} {ds : List RawDecl} {env : Env},
    checkVerifiedSmallDecls fuel ds = .ok env → WfSmallEnv env :=
  checkVerifiedSmallDecls_wfSmallEnv

example : ∀ {fuel : Nat} {ds : List RawDecl} {env : Env},
    checkVerifiedSmallDecls fuel ds = .ok env →
    ∀ {name : String} {d : Decl}, env.lookup name = some d →
    ∃ ty body isThm isNc,
      d = .defDecl [] ty body isThm isNc ∧
      isSmallTy (expandEnv env ty) = true ∧
      isSmallTerm (expandEnv env body) = true ∧
      HasTypeSmall [] (expandEnv env body) (expandEnv env ty) ∧
      (∀ ρ, SemHasType ρ (expandEnv env body) (expandEnv env ty)) :=
  checkVerifiedSmallDecls_sound

example : ∀ (fuel : Nat) (ds : List RawDecl) (env : Env),
    checkVerifiedSmallDecls fuel ds = .ok env →
    ∀ (name : String) (d : Decl), env.lookup name = some d →
    ¬ ParRedStar env (Env.declType d) .emptyS :=
  checkVerifiedSmallDecls_no_false_decl

example : ∀ (fuel : Nat) (ds : List RawDecl),
    ds.any (fun d => match d with | .defDecl _ _ .emptyS _ _ _ => true | _ => false) = true →
    ∀ env, checkVerifiedSmallDecls fuel ds ≠ .ok env :=
  checkVerifiedSmallDecls_no_emptyS_decl

example : ∀ {fuel : Nat} {src : String} {ds : List RawDecl} {env : Env},
    checkVerifiedSmallSource fuel src = .ok (ds, env) →
    SExpr.parseDecls src = .ok ds ∧
    WfSmallEnv env ∧
    (∀ {name : String} {d : Decl}, env.lookup name = some d →
      ∃ ty body isThm isNc,
        d = .defDecl [] ty body isThm isNc ∧
        isSmallTy (expandEnv env ty) = true ∧
        isSmallTerm (expandEnv env body) = true ∧
        HasTypeSmall [] (expandEnv env body) (expandEnv env ty) ∧
        (∀ ρ, SemHasType ρ (expandEnv env body) (expandEnv env ty))) :=
  checkVerifiedSmallSource_sound

example : ∀ (fuel : Nat) (src : String) (ds : List RawDecl) (env : Env),
    checkVerifiedSmallSource fuel src = .ok (ds, env) →
    ∀ (name : String) (d : Decl), env.lookup name = some d →
    ¬ ParRedStar env (Env.declType d) .emptyS :=
  checkVerifiedSmallSource_no_false_decl

example : checkVerifiedSmallDecls 64 valid08Decls = .ok valid08Env :=
  valid08_verifiedSmall_ok

example : checkVerifiedSmallDecls 64 chain3Decls = .ok chain3Env :=
  chain3_verifiedSmall_ok

example : (Check.checkDecls 64 [polyIdDecl]).isOk = true :=
  polyId_normal_ok

example : checkVerifiedSmallDecls 64 [polyIdDecl] = .error .outsideSmallFragment :=
  polyId_verifiedSmall_outside

example : ∃ e, checkVerifiedSmallDecls 64 valid08FalseCandidateIdBool = .error (.kernelError e) :=
  badSmallMismatch_verifiedSmall_kernelError

example : ∃ msg, checkVerifiedSmallSource 64 "(" = .error (.parseError msg) :=
  brokenSrc_verifiedSmall_parseError

-- ==================== 7. Axiom Footprint Audit ====================

#print axioms Level.leq_iff_eval
#print axioms Level.eqv_iff_eval
#print axioms Level.decideEq_equal_sound
#print axioms Level.decideEq_disjoint_sound
#print axioms parRedStar_confluence
#print axioms whnf_sound
#print axioms isDefEq_sound
#print axioms isDefEqNeu_sound
#print axioms checkType_sound
#print axioms check_sound
#print axioms infer_sound
#print axioms checkDecl_sound
#print axioms checkDecls_sound
#print axioms whnf_fuel_mono
#print axioms whnf_deterministic
#print axioms checkDecl_no_redef
#print axioms checkDecl_theorem_must_be_sprop
#print axioms whnf_obsEq_sort_poly_neutral
#print axioms hasType_weaken
#print axioms parRedStar_substLevels
#print axioms obsEq_bool_disj_not_unitS
#print axioms obsEq_ty_disj_not_unitS
#print axioms parRedStar_denotes
#print axioms hasTypeSmall_to_hasType
#print axioms hasTypeSmall_sound
#print axioms ott_real_term_consistency
#print axioms ott_real_term_empty_uninhabited
#print axioms ott_real_term_bool_disj
#print axioms ott_real_term_ty_disj
#print axioms ott_real_term_sprop_bool_disj
#print axioms ott_real_term_pi_sigma_disj
#print axioms natTy_check_ok
#print axioms natTy_hasTypeSmall
#print axioms natZero_hasTypeSmall
#print axioms ott_real_term_nat_zero_neq_one
#print axioms executable_check_small_sound
#print axioms executable_ott_consistency
#print axioms executable_ott_empty_uninhabited
#print axioms executable_ott_bool_disj
#print axioms executable_ott_ty_disj
#print axioms executable_ott_sprop_bool_disj
#print axioms executable_ott_pi_sigma_disj
#print axioms exPolyId_in_fragment
#print axioms exPolyId_check_ok
#print axioms exBoolNeqUnit_in_fragment
#print axioms exBoolNeqUnit_check_ok
#print axioms exCastRefl_in_fragment
#print axioms exCastRefl_check_ok
#print axioms exEmptyS_candidates_in_fragment
#print axioms checkDecl_wfSmallEnv
#print axioms checkDecls_wfSmallEnv
#print axioms executable_checkDecls_sound
#print axioms executable_checkDecls_no_false_decl
#print axioms executable_checkDecls_no_emptyS_decl
#print axioms executable_checkDecls_no_empty_decl
#print axioms executable_checkDecls_no_bool_disj_decl
#print axioms valid08_idTrue_outside_empty_fragment
#print axioms valid08_in_fragment
#print axioms valid08_checkDecls_ok
#print axioms valid08_wfSmallEnv
#print axioms valid08_false_candidates_in_fragment
#print axioms valid08_false_candidate_id_bool_rejected
#print axioms checkVerifiedSmallDecls_wfSmallEnv
#print axioms checkVerifiedSmallDecls_sound
#print axioms checkVerifiedSmallDecls_no_false_decl
#print axioms checkVerifiedSmallDecls_no_emptyS_decl
#print axioms checkVerifiedSmallSource_sound
#print axioms checkVerifiedSmallSource_no_false_decl
#print axioms valid08_verifiedSmall_ok
#print axioms chain3_verifiedSmall_ok
#print axioms polyId_normal_ok
#print axioms polyId_verifiedSmall_outside
#print axioms badSmallMismatch_verifiedSmall_kernelError
#print axioms brokenSrc_verifiedSmall_parseError

end Aletheia.Audit
