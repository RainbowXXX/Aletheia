import Aletheia.SExpr
import Aletheia.Proofs.ExecutableConsistency

namespace Aletheia.Proofs.VerifiedSmallCLI

open Aletheia
open Aletheia.Proofs
open Aletheia.Proofs.OTTModel
open Aletheia.Proofs.ExecutableConsistency

/-!
# Verified-Small CLI Pure Entrypoint (`VerifiedSmallCLI.lean`)

Provides the pure, total, Lean-verified entry points (`checkVerifiedSmallDecls` and
`checkVerifiedSmallSource`) called directly by `aletheia-check --verified-small <file.alecore>`
in `formal/Main.lean`.

## Guarantee Scope (Explicit Boundary)
- Every success `checkVerifiedSmallSource fuel src = .ok (ds, env)` guarantees that:
  1. `SExpr.parseDecls src = .ok ds` (the source was parsed once into `ds`);
  2. `isSmallDecls ds = true` (the parsed declaration list `ds` satisfies the independent,
     purely syntactic, axiom-free, monomorphic, forward-scoped small-fragment predicate);
  3. `Check.checkDecls fuel ds = .ok env` (the real executable kernel accepted that exact `ds`);
  4. Every declaration in `env` expands via `expandEnv env` into `HasTypeSmall []`, has a
     direct semantic interpretation `SemHasType` in the Tarski-OTT model, and cannot have a
     type reducing via `ParRedStar env` to `EmptyS`.
- These theorems govern the **parsed declaration list `ds`** and Lean-checked `env`. They do
  **not** extrapolate to human-intended semantics of raw surface text, compiled native binaries
  / Lean runtime execution, or mechanical equivalence with the Rust CLI (`aletheia-reset`).
-/

/-- Distinct error categories returned by the restricted verified-small entry point,
    separating parse errors, small-fragment rejection (`isSmallDecls = false`), and
    kernel type-checking rejection (`Check.checkDecls` returning `.error`). -/
inductive VerifiedSmallError where
  | parseError (msg : String)
  | outsideSmallFragment
  | kernelError (err : KernelError)
  deriving Repr

/-- Pure declaration-list core of the `--verified-small` CLI entry point:
    checks the purely syntactic decidable predicate `isSmallDecls ds` and the real executable
    `Check.checkDecls fuel ds` on the exact same `ds`. -/
def checkVerifiedSmallDecls (fuel : Nat) (ds : List RawDecl) : Except VerifiedSmallError Env :=
  if isSmallDecls ds then
    match Check.checkDecls fuel ds with
    | .ok env => .ok env
    | .error e => .error (.kernelError e)
  else
    .error .outsideSmallFragment

/-- Pure source-text core of the `--verified-small` CLI entry point:
    parses `src` **once** via `SExpr.parseDecls` and runs `checkVerifiedSmallDecls fuel ds`
    on the exact resulting declaration list `ds`. -/
def checkVerifiedSmallSource (fuel : Nat) (src : String) :
    Except VerifiedSmallError (List RawDecl × Env) :=
  match SExpr.parseDecls src with
  | .error e => .error (.parseError e)
  | .ok ds =>
    match checkVerifiedSmallDecls fuel ds with
    | .ok env => .ok (ds, env)
    | .error e => .error e

-- ==================== 1. Direct Soundness & Consistency Theorems (No Caller Fragment Premise) ====================

theorem checkVerifiedSmallDecls_split {fuel : Nat} {ds : List RawDecl} {env : Env}
    (h : checkVerifiedSmallDecls fuel ds = .ok env) :
    isSmallDecls ds = true ∧ Check.checkDecls fuel ds = .ok env := by
  unfold checkVerifiedSmallDecls at h
  cases hsm : isSmallDecls ds
  · simp [hsm] at h
  · simp only [hsm, ↓reduceIte] at h
    cases hchk : Check.checkDecls fuel ds with
    | error e => simp [hchk] at h
    | ok env' =>
      simp only [hchk] at h
      injection h with h; subst h
      exact ⟨rfl, rfl⟩

/-- Acceptance by `checkVerifiedSmallDecls` directly yields `WfSmallEnv env`, with no external
    `isSmallDecls` premise required from the caller. -/
theorem checkVerifiedSmallDecls_wfSmallEnv {fuel : Nat} {ds : List RawDecl} {env : Env}
    (h : checkVerifiedSmallDecls fuel ds = .ok env) :
    WfSmallEnv env := by
  have ⟨hsm, hchk⟩ := checkVerifiedSmallDecls_split h
  exact checkDecls_wfSmallEnv hsm hchk

/-- Direct per-declaration soundness & semantic interpretation from `checkVerifiedSmallDecls`:
    no separate `isSmallDecls` proof is needed from the caller. -/
theorem checkVerifiedSmallDecls_sound {fuel : Nat} {ds : List RawDecl} {env : Env}
    (h : checkVerifiedSmallDecls fuel ds = .ok env)
    {name : String} {d : Decl} (hlk : env.lookup name = some d) :
    ∃ ty body isThm isNc,
      d = .defDecl [] ty body isThm isNc ∧
      isSmallTy (expandEnv env ty) = true ∧
      isSmallTerm (expandEnv env body) = true ∧
      HasTypeSmall [] (expandEnv env body) (expandEnv env ty) ∧
      (∀ ρ, SemHasType ρ (expandEnv env body) (expandEnv env ty)) := by
  have ⟨hsm, hchk⟩ := checkVerifiedSmallDecls_split h
  exact executable_checkDecls_sound hsm hchk hlk

/-- Direct multi-declaration consistency from `checkVerifiedSmallDecls`:
    no accepted declaration's type can reduce via `ParRedStar env` to `EmptyS`. -/
theorem checkVerifiedSmallDecls_no_false_decl (fuel : Nat) (ds : List RawDecl) (env : Env)
    (h : checkVerifiedSmallDecls fuel ds = .ok env)
    (name : String) (d : Decl) (hlk : env.lookup name = some d) :
    ¬ ParRedStar env (Env.declType d) .emptyS := by
  have ⟨hsm, hchk⟩ := checkVerifiedSmallDecls_split h
  exact executable_checkDecls_no_false_decl fuel ds env hsm hchk name d hlk

/-- Any declaration list containing a `.defDecl` of type `.emptyS` is NEVER accepted by
    `checkVerifiedSmallDecls` for any `fuel` (whether rejected as outside the fragment or by the kernel). -/
theorem checkVerifiedSmallDecls_no_emptyS_decl (fuel : Nat) (ds : List RawDecl)
    (hHas : ds.any (fun d => match d with
      | .defDecl _ _ .emptyS _ _ _ => true
      | _ => false) = true) :
    ∀ env, checkVerifiedSmallDecls fuel ds ≠ .ok env := fun env h => by
  have ⟨hsm, hchk⟩ := checkVerifiedSmallDecls_split h
  exact executable_checkDecls_no_emptyS_decl fuel ds hsm hHas env hchk

theorem checkVerifiedSmallSource_split {fuel : Nat} {src : String} {ds : List RawDecl} {env : Env}
    (h : checkVerifiedSmallSource fuel src = .ok (ds, env)) :
    SExpr.parseDecls src = .ok ds ∧
    isSmallDecls ds = true ∧
    Check.checkDecls fuel ds = .ok env := by
  unfold checkVerifiedSmallSource at h
  cases hp : SExpr.parseDecls src with
  | error e => simp [hp] at h
  | ok ds' =>
    simp only [hp] at h
    cases hc : checkVerifiedSmallDecls fuel ds' with
    | error e => simp [hc] at h
    | ok env' =>
      simp only [hc] at h
      injection h with h
      cases h
      have ⟨hsm, hchk⟩ := checkVerifiedSmallDecls_split hc
      exact ⟨rfl, hsm, hchk⟩

/-- Direct soundness & semantic interpretation from `checkVerifiedSmallSource`:
    applies to the exact declaration list `ds` returned by `SExpr.parseDecls src`,
    requiring no external fragment premise from the caller. -/
theorem checkVerifiedSmallSource_sound {fuel : Nat} {src : String} {ds : List RawDecl} {env : Env}
    (h : checkVerifiedSmallSource fuel src = .ok (ds, env)) :
    SExpr.parseDecls src = .ok ds ∧
    WfSmallEnv env ∧
    (∀ {name : String} {d : Decl}, env.lookup name = some d →
      ∃ ty body isThm isNc,
        d = .defDecl [] ty body isThm isNc ∧
        isSmallTy (expandEnv env ty) = true ∧
        isSmallTerm (expandEnv env body) = true ∧
        HasTypeSmall [] (expandEnv env body) (expandEnv env ty) ∧
        (∀ ρ, SemHasType ρ (expandEnv env body) (expandEnv env ty))) := by
  have ⟨hp, hsm, hchk⟩ := checkVerifiedSmallSource_split h
  exact ⟨hp, checkDecls_wfSmallEnv hsm hchk, fun hlk => executable_checkDecls_sound hsm hchk hlk⟩

/-- Direct multi-declaration consistency from `checkVerifiedSmallSource`:
    no declaration in the parsed & accepted environment can have a type reducing to `EmptyS`. -/
theorem checkVerifiedSmallSource_no_false_decl (fuel : Nat) (src : String)
    (ds : List RawDecl) (env : Env)
    (h : checkVerifiedSmallSource fuel src = .ok (ds, env))
    (name : String) (d : Decl) (hlk : env.lookup name = some d) :
    ¬ ParRedStar env (Env.declType d) .emptyS := by
  have ⟨_, hsm, hchk⟩ := checkVerifiedSmallSource_split h
  exact executable_checkDecls_no_false_decl fuel ds env hsm hchk name d hlk

-- ==================== 2. Concrete Machine-Checked Positive & Negative Witnesses ====================

/-- Positive witness 1: `valid_08` (`id_bool → id_true`) succeeds through `checkVerifiedSmallDecls`. -/
theorem valid08_verifiedSmall_ok :
    checkVerifiedSmallDecls 64 valid08Decls = .ok valid08Env := rfl

/-- Positive witness 2 (3-layer reference chain `id_bool → not_bool → not_not_true`):
    `not_bool` references `id_bool`, and `not_not_true` references `not_bool`. -/
def chain3NotBool : RawDecl :=
  .defDecl "not_bool" []
    (.pi "b" .type0 .type0 .bool .bool)
    (.lam "b" .bool
      (.boolRec .type0 (.lam "_" .bool .bool) .bfalse .btrue (.app (.const "id_bool" []) (.var 0))))
    false false

def chain3NotNotTrueTy : Term :=
  .obsEq .type0 .bool (.app (.const "not_bool" []) (.app (.const "not_bool" []) .btrue)) .btrue

def chain3NotNotTrue : RawDecl :=
  .defDecl "not_not_true" [] chain3NotNotTrueTy .ttS true false

def chain3Decls : List RawDecl :=
  [valid08IdBool, chain3NotBool, chain3NotNotTrue]

def chain3Env : Env :=
  [ ("not_not_true", .defDecl [] chain3NotNotTrueTy .ttS true false)
  , ("not_bool", .defDecl [] (.pi "b" .type0 .type0 .bool .bool)
      (.lam "b" .bool
        (.boolRec .type0 (.lam "_" .bool .bool) .bfalse .btrue (.app (.const "id_bool" []) (.var 0))))
      false false)
  , ("id_bool", .defDecl [] (.pi "x" .type0 .type0 .bool .bool) (.lam "x" .bool (.var 0)) false false) ]

theorem chain3_verifiedSmall_ok :
    checkVerifiedSmallDecls 64 chain3Decls = .ok chain3Env := rfl

/-- Negative witness 1: universe-polymorphic `poly_id.{u}` is accepted by normal `Check.checkDecls`
    but explicitly rejected with `.outsideSmallFragment` by `checkVerifiedSmallDecls`. -/
def polyIdDecl : RawDecl :=
  .defDecl "poly_id" ["u"]
    (.pi "A" (.type (.succ (.param "u"))) (.type (.param "u"))
      (.sort (.type (.param "u")))
      (.pi "x" (.type (.param "u")) (.type (.param "u")) (.var 0) (.var 1)))
    (.lam "A" (.sort (.type (.param "u"))) (.lam "x" (.var 0) (.var 0)))
    false false

theorem polyId_normal_ok :
    (Check.checkDecls 64 [polyIdDecl]).isOk = true := rfl

theorem polyId_verifiedSmall_outside :
    checkVerifiedSmallDecls 64 [polyIdDecl] = .error .outsideSmallFragment := rfl

/-- Negative witness 2: an in-fragment declaration list with a type mismatch is admitted by
    `isSmallDecls` and explicitly rejected with `.kernelError` by `checkVerifiedSmallDecls`. -/
theorem badSmallMismatch_verifiedSmall_kernelError :
    ∃ e, checkVerifiedSmallDecls 64 valid08FalseCandidateIdBool = .error (.kernelError e) :=
  ⟨_, rfl⟩

/-- Negative witness 3: malformed source text is explicitly rejected with `.parseError` by
    `checkVerifiedSmallSource`. -/
theorem brokenSrc_verifiedSmall_parseError :
    ∃ msg, checkVerifiedSmallSource 64 "(" = .error (.parseError msg) :=
  ⟨_, rfl⟩

end Aletheia.Proofs.VerifiedSmallCLI
