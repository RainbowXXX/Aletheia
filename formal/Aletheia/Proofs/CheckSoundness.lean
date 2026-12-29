import Aletheia.Check
import Aletheia.Proofs.FuelMono
import Aletheia.Proofs.MetaTheory

namespace Aletheia.Proofs

open Aletheia

/-!
# Formal Proof of Algorithmic Soundness of Executable `Check.synth` / `Check.check` / `Check.checkType`

Directly over the **actual executable** bidirectional kernel functions in `Aletheia.Check`:
- `Check.checkType`
- `Check.check`
- `Check.checkQuotParts`
- `Check.checkIndRecParams`
- `Check.checkIndRecBranches`
- `Check.synth` (ALL 23 `Term` constructors!)

Given an explicit, auditable semantic NbE contract `NbESemModel genv Sub`, we prove by
direct induction on `fuel` that every `.ok` verdict of the executable checker constructs
a valid declarative `SpecHasType genv Sub Γ t T` derivation matching `docs/KERNEL_SPEC.md` §4!

This cleanly isolates the remaining MetaCoq/Lean4Lean-scale boundary (proving `NbESemModel`
for full impredicative `SProp` + cumulative universes + higher-order `W`-types + `Quot` +
OTT `Cast`) from the bidirectional typechecker logic itself, which is 100% mechanically verified.
-/

-- ==================== 1. Complete 23-Constructor Declarative Typing Specification ====================

/-- Helper: extract `(univParams, type)` of a global environment entry (matches `Check.synth`). -/
def entryUnivsAndType : DeclEntry → List String × Term
  | .defn ups ty _ _ _ _ => (ups, ty)
  | .axiomDecl ups ty _ _ => (ups, ty)
  | .ctorDecl _ _ ups ty _ => (ups, ty)
  | .inductiveDecl ind => (ind.univParams, (Env.indType ind).1)

/-- Declarative specification of all 23 `Term` typing rules in `docs/KERNEL_SPEC.md` §4,
    parameterized by global environment `genv` and semantic subtyping/conversion relation `Sub`. -/
inductive SpecHasType (genv : Env) (Sub : Term → Term → Prop) : List Term → Term → Term → Prop where
  | var {Γ : List Term} {ix : Nat} {A : Term} :
      Γ[ix]? = some A →
      SpecHasType genv Sub Γ (.var ix) (A.shift (Int.ofNat (ix + 1)) 0)
  | const {Γ : List Term} {name : String} {levels : List Level} {entry : DeclEntry} :
      genv.get name = some entry →
      (entryUnivsAndType entry).1.length = levels.length →
      SpecHasType genv Sub Γ (.const name levels)
        (((entryUnivsAndType entry).2.substLevels ((entryUnivsAndType entry).1.zip levels)).shift (Int.ofNat Γ.length) 0)
  | sort (Γ : List Term) (s : USort) :
      SpecHasType genv Sub Γ (.sort s) (.sort s.sortOf)
  | pi {Γ : List Term} {n : String} {ds ds' cs cs' : USort} {A B : Term} :
      SpecHasType genv Sub Γ A (.sort ds') → ds'.leq ds = true →
      SpecHasType genv Sub (A :: Γ) B (.sort cs') → cs'.leq cs = true →
      SpecHasType genv Sub Γ (.pi n ds cs A B) (.sort (USort.piSort ds cs))
  | lam {Γ : List Term} {n : String} {ds cs : USort} {A B t : Term} :
      SpecHasType genv Sub Γ A (.sort ds) →
      SpecHasType genv Sub (A :: Γ) B (.sort cs) →
      SpecHasType genv Sub (A :: Γ) t B →
      SpecHasType genv Sub Γ (.lam n A t) (.pi n ds cs A B)
  | app {Γ : List Term} {n : String} {ds cs : USort} {A B f a : Term} :
      SpecHasType genv Sub Γ f (.pi n ds cs A B) →
      SpecHasType genv Sub Γ a A →
      SpecHasType genv Sub Γ (.app f a) (B.subst 0 a)
  | sigma {Γ : List Term} {n : String} {fs fs' ss ss' : USort} {A B : Term} :
      SpecHasType genv Sub Γ A (.sort fs') → fs'.leq fs = true →
      SpecHasType genv Sub (A :: Γ) B (.sort ss') → ss'.leq ss = true →
      SpecHasType genv Sub Γ (.sigma n fs ss A B) (.sort (USort.sigmaSort fs ss))
  | pair {Γ : List Term} {n : String} {fs ss sS : USort} {sigTy A B a b : Term} :
      SpecHasType genv Sub Γ sigTy (.sort sS) →
      Sub sigTy (.sigma n fs ss A B) → Sub (.sigma n fs ss A B) sigTy →
      SpecHasType genv Sub Γ a A →
      SpecHasType genv Sub Γ b (B.subst 0 a) →
      SpecHasType genv Sub Γ (.pair a b sigTy) sigTy
  | fst {Γ : List Term} {n : String} {fs ss : USort} {A B p : Term} :
      SpecHasType genv Sub Γ p (.sigma n fs ss A B) →
      SpecHasType genv Sub Γ (.fst p) A
  | snd {Γ : List Term} {n : String} {fs ss : USort} {A B p : Term} :
      SpecHasType genv Sub Γ p (.sigma n fs ss A B) →
      SpecHasType genv Sub Γ (.snd p) (B.subst 0 (.fst p))
  | unitS (Γ : List Term) : SpecHasType genv Sub Γ .unitS (.sort .sprop)
  | ttS (Γ : List Term) : SpecHasType genv Sub Γ .ttS .unitS
  | emptyS (Γ : List Term) : SpecHasType genv Sub Γ .emptyS (.sort .sprop)
  | exfalso {Γ : List Term} {s : USort} {A p : Term} :
      SpecHasType genv Sub Γ A (.sort s) →
      SpecHasType genv Sub Γ p .emptyS →
      SpecHasType genv Sub Γ (.exfalso A p) A
  | obsEq {Γ : List Term} {s s' : USort} {A a b : Term} :
      SpecHasType genv Sub Γ A (.sort s') → s'.leq s = true →
      SpecHasType genv Sub Γ a A → SpecHasType genv Sub Γ b A →
      SpecHasType genv Sub Γ (.obsEq s A a b) (.sort .sprop)
  | refl {Γ : List Term} {s s' : USort} {A a : Term} :
      SpecHasType genv Sub Γ A (.sort s') → s'.leq s = true →
      SpecHasType genv Sub Γ a A →
      SpecHasType genv Sub Γ (.refl s A a) (.obsEq s A a a)
  | substS {Γ : List Term} {s s' : USort} {A P a b e prf : Term} :
      SpecHasType genv Sub Γ A (.sort s') → s'.leq s = true →
      SpecHasType genv Sub Γ P (.pi "_" s USort.type0 A (.sort .sprop)) →
      SpecHasType genv Sub Γ a A → SpecHasType genv Sub Γ b A →
      SpecHasType genv Sub Γ e (.obsEq s A a b) →
      SpecHasType genv Sub Γ prf (.app P a) →
      SpecHasType genv Sub Γ (.substS s A P a b e prf) (.app P b)
  | cast {Γ : List Term} {u : Level} {sA sB : USort} {A B e a : Term} :
      SpecHasType genv Sub Γ A (.sort sA) → sA.leq (.type u) = true →
      SpecHasType genv Sub Γ B (.sort sB) → sB.leq (.type u) = true →
      SpecHasType genv Sub Γ e (.obsEq (.type (.succ u)) (.sort (.type u)) A B) →
      SpecHasType genv Sub Γ a A →
      SpecHasType genv Sub Γ (.cast u A B e a) B
  | castRefl {Γ : List Term} {u : Level} {sA : USort} {A e a : Term} :
      SpecHasType genv Sub Γ A (.sort sA) → sA.leq (.type u) = true →
      SpecHasType genv Sub Γ e (.obsEq (.type (.succ u)) (.sort (.type u)) A A) →
      SpecHasType genv Sub Γ a A →
      SpecHasType genv Sub Γ (.castRefl u A e a) (.obsEq (.type u) A (.cast u A A e a) a)
  | quot {Γ : List Term} {u : Level} {sA : USort} {A R E : Term} :
      SpecHasType genv Sub Γ A (.sort sA) → sA.leq (.type u) = true →
      SpecHasType genv Sub Γ R
        (.pi "_" (.type u) USort.type0 A (.pi "_" (.type u) USort.type0 (A.shift 1 0) (.sort .sprop))) →
      SpecHasType genv Sub Γ E (Check.buildIsEquivRelType u A R) →
      SpecHasType genv Sub Γ (.quot u A R E) (.sort (.type u))
  | quotMk {Γ : List Term} {u : Level} {sA : USort} {A R E a : Term} :
      SpecHasType genv Sub Γ A (.sort sA) → sA.leq (.type u) = true →
      SpecHasType genv Sub Γ R
        (.pi "_" (.type u) USort.type0 A (.pi "_" (.type u) USort.type0 (A.shift 1 0) (.sort .sprop))) →
      SpecHasType genv Sub Γ E (Check.buildIsEquivRelType u A R) →
      SpecHasType genv Sub Γ a A →
      SpecHasType genv Sub Γ (.quotMk u A R E a) (.quot u A R E)
  | quotRec {Γ : List Term} {u : Level} {sA : USort} {A R E : Term} {ms : USort}
      {m onMk resp sc : Term} :
      SpecHasType genv Sub Γ A (.sort sA) → sA.leq (.type u) = true →
      SpecHasType genv Sub Γ R
        (.pi "_" (.type u) USort.type0 A (.pi "_" (.type u) USort.type0 (A.shift 1 0) (.sort .sprop))) →
      SpecHasType genv Sub Γ E (Check.buildIsEquivRelType u A R) →
      SpecHasType genv Sub Γ m (.pi "_" (.type u) ms.sortOf (.quot u A R E) (.sort ms)) →
      SpecHasType genv Sub Γ onMk
        (.pi "a" (.type u) ms A (.app (m.shift 1 0) (.quotMk u (A.shift 1 0) (R.shift 1 0) (E.shift 1 0) (.var 0)))) →
      SpecHasType genv Sub Γ resp (Check.buildQuotRespType u A R E ms m onMk) →
      SpecHasType genv Sub Γ sc (.quot u A R E) →
      SpecHasType genv Sub Γ (.quotRec u A R E ms m onMk resp sc) (.app m sc)
  | indRec {Γ : List Term} {indName : String} {ind : InductiveDecl} {levels : List Level}
      {ms : USort} {params : List Term} {m : Term} {branches : List Term} {sc : Term} :
      genv.getInductive indName = some ind →
      ind.univParams.length = levels.length →
      ind.params.length = params.length →
      ind.ctors.length = branches.length →
      ((ind.sort.subst (ind.levelMap levels)).isSProp = true → ms.isSProp = false → ind.ctors = []) →
      SpecHasType genv Sub Γ m
        (.pi "_" (ind.sort.subst (ind.levelMap levels)) ms.sortOf (Term.apps (.const indName levels) params) (.sort ms)) →
      (∀ ci b, branches[ci]? = some b → (Env.indBranchType ind levels params ms m ci).isSome = true) →
      (∀ ci b bTy, branches[ci]? = some b → Env.indBranchType ind levels params ms m ci = some bTy →
        SpecHasType genv Sub Γ b bTy) →
      SpecHasType genv Sub Γ sc (Term.apps (.const indName levels) params) →
      SpecHasType genv Sub Γ (.indRec indName levels ms params m branches sc) (.app m sc)
  | conv {Γ : List Term} {t A B : Term} :
      SpecHasType genv Sub Γ t A → Sub A B → SpecHasType genv Sub Γ t B

-- ==================== 2. Explicit Auditable Semantic NbE Contract ====================

/-- Semantic soundness contract for the NbE evaluator & conversion checker relative to `Sub`.
    Every obligation is stated directly over the actual `NbE.*` functions. -/
structure NbESemModel (genv : Env) (Sub : Term → Term → Prop) where
  /-- Realization relation: at binder depth `lvl`, semantic `Val` `v` denotes syntactic `Term` `T`. -/
  reify : Nat → Val → Term → Prop
  sub_refl : ∀ A, Sub A A
  sub_trans : ∀ {A B C}, Sub A B → Sub B C → Sub A C
  /-- `NbE.convSubtype` soundness: returning `true` implies `Sub` between realized terms. -/
  conv_sound : ∀ {f : Nat} {ctx : Check.LocalCtx} {v1 v2 : Val} {T1 T2 : Term},
    NbE.convSubtype f genv ctx.lvl ctx.types v1 v2 = .ok true →
    reify ctx.lvl v1 T1 → reify ctx.lvl v2 T2 → Sub T1 T2
  /-- Shifting preserves `reify` when extending a context by one binder (`ctx.push`). -/
  reify_shift1 : ∀ {lvl : Nat} {v : Val} {T : Term}, reify lvl v T → reify (lvl + 1) v (T.shift 1 0)
  /-- `NbE.eval` in `ctx.vals` realizes the term itself. -/
  eval_self : ∀ {f : Nat} {ctx : Check.LocalCtx} {t : Term} {v : Val},
    NbE.eval f genv ctx.vals t = .ok v → reify ctx.lvl v t
  /-- `NbE.eval` of a closed term realizes its shifted form at depth `lvl`. -/
  eval_closed : ∀ {f lvl : Nat} {t : Term} {v : Val},
    NbE.eval f genv [] t = .ok v → reify lvl v (t.shift (Int.ofNat lvl) 0)
  /-- `NbE.quote` produces a term convertible with any realization of `v`. -/
  quote_sub : ∀ {f lvl : Nat} {v : Val} {T1 T2 : Term},
    reify lvl v T1 → NbE.quote f genv lvl v = .ok T2 → Sub T1 T2
  /-- Canonical value realizations (`Sort`, `UnitS`, `EmptyS`, `Pi`, `Sigma`, `Quot`, `Ind`). -/
  reify_sort : ∀ {lvl : Nat} {s : USort}, reify lvl (.sort s) (.sort s)
  reify_sort_inv : ∀ {lvl : Nat} {s : USort} {T : Term}, reify lvl (.sort s) T → Sub T (.sort s)
  reify_unitS : ∀ {lvl : Nat}, reify lvl .unitS .unitS
  reify_emptyS : ∀ {lvl : Nat}, reify lvl .emptyS .emptyS
  reify_pi_const : ∀ {lvl : Nat} {n : String} {ds cs : USort} {domV : Val} {A : Term} {codV : Val} {B : Term},
    reify lvl domV A → reify (lvl + 1) codV B →
    reify lvl (.pi n ds cs domV (.const codV)) (.pi n ds cs A B)
  reify_pi_term : ∀ {lvl : Nat} {n : String} {ds cs : USort} {domV : Val} {A : Term} {vals : List Val} {B : Term},
    reify lvl domV A →
    reify lvl (.pi n ds cs domV (.term vals B)) (.pi n ds cs A B)
  reify_pi_elim : ∀ {f : Nat} {ctx : Check.LocalCtx} {n : String} {ds cs : USort} {dom : Val} {cod : Closure} {T : Term},
    reify ctx.lvl (.pi n ds cs dom cod) T →
    ∃ A B, reify ctx.lvl dom A ∧ Sub T (.pi n ds cs A B) ∧
      (∀ {a : Term} {aV rV : Val}, NbE.eval f genv ctx.vals a = .ok aV →
        NbE.applyClosure f genv cod aV = .ok rV → reify ctx.lvl rV (B.subst 0 a))
  reify_sigma_elim : ∀ {f : Nat} {ctx : Check.LocalCtx} {n : String} {fs ss : USort} {fst : Val} {snd : Closure} {T : Term},
    reify ctx.lvl (.sigma n fs ss fst snd) T →
    ∃ A B, reify ctx.lvl fst A ∧ Sub T (.sigma n fs ss A B) ∧ Sub (.sigma n fs ss A B) T ∧
      (∀ {a : Term} {aV rV : Val}, NbE.eval f genv ctx.vals a = .ok aV →
        NbE.applyClosure f genv snd aV = .ok rV → reify ctx.lvl rV (B.subst 0 a)) ∧
      (∀ {p : Term} {pV fv rV : Val}, NbE.eval f genv ctx.vals p = .ok pV →
        NbE.projFst pV = .ok fv →
        NbE.applyClosure f genv snd fv = .ok rV → reify ctx.lvl rV (B.subst 0 (.fst p)))
  reify_obsEq : ∀ {f : Nat} {ctx : Check.LocalCtx} {s : USort} {tyV : Val} {A l : Term} {lV : Val} {r : Term} {rV eqV : Val},
    reify ctx.lvl tyV A →
    NbE.eval f genv ctx.vals l = .ok lV →
    NbE.eval f genv ctx.vals r = .ok rV →
    NbE.evalObsEq f genv s tyV lV rV = .ok eqV →
    reify ctx.lvl eqV (.obsEq s A l r)
  reify_obsEq_sort : ∀ {f : Nat} {ctx : Check.LocalCtx} {u : Level} {l : Term} {lV : Val} {r : Term} {rV eqV : Val},
    NbE.eval f genv ctx.vals l = .ok lV →
    NbE.eval f genv ctx.vals r = .ok rV →
    NbE.evalObsEq f genv (.type (.succ u)) (.sort (.type u)) lV rV = .ok eqV →
    reify ctx.lvl eqV (.obsEq (.type (.succ u)) (.sort (.type u)) l r)
  reify_cast_obsEq : ∀ {f : Nat} {ctx : Check.LocalCtx} {u : Level} {tyV : Val} {A e : Term} {eV : Val} {a : Term} {aV casted eqV : Val},
    reify ctx.lvl tyV A →
    NbE.eval f genv ctx.vals e = .ok eV →
    NbE.eval f genv ctx.vals a = .ok aV →
    NbE.evalCast f genv u tyV tyV eV aV = .ok casted →
    NbE.evalObsEq f genv (.type u) tyV casted aV = .ok eqV →
    reify ctx.lvl eqV (.obsEq (.type u) A (.cast u A A e a) a)
  reify_apply : ∀ {f : Nat} {ctx : Check.LocalCtx} {fn : Term} {fnV : Val} {a : Term} {aV rV : Val},
    NbE.eval f genv ctx.vals fn = .ok fnV →
    NbE.eval f genv ctx.vals a = .ok aV →
    NbE.apply f genv fnV aV = .ok rV →
    reify ctx.lvl rV (.app fn a)
  reify_quot : ∀ {lvl : Nat} {u : Level} {tyV : Val} {A : Term} {relV : Val} {R : Term} {eqvV : Val} {E : Term},
    reify lvl tyV A → reify lvl relV R → reify lvl eqvV E →
    reify lvl (.quot u tyV relV eqvV) (.quot u A R E)
  reify_ind : ∀ {lvl : Nat} {name : String} {ls : List Level} {pVs : List Val} {params : List Term},
    pVs.length = params.length →
    reify lvl (.ind name ls pVs) (Term.apps (.const name ls) params)

/-- Context correspondence between executable `Check.LocalCtx` and syntactic `Γ : List Term`. -/
structure CtxMatches {genv : Env} {Sub : Term → Term → Prop}
    (M : NbESemModel genv Sub) (ctx : Check.LocalCtx) (Γ : List Term) : Prop where
  len_types : ctx.types.length = Γ.length
  len_vals : ctx.vals.length = Γ.length
  lookup : ∀ ix v, ix < ctx.types.length →
    ctx.types[ctx.types.length - 1 - ix]? = some v →
    ∃ A, Γ[ix]? = some A ∧ M.reify ctx.lvl v (A.shift (Int.ofNat (ix + 1)) 0)

theorem ctxMatches_push {genv : Env} {Sub : Term → Term → Prop}
    {M : NbESemModel genv Sub} {ctx : Check.LocalCtx} {Γ : List Term} {domV : Val} {A : Term}
    (hctx : CtxMatches M ctx Γ) (hdom : M.reify ctx.lvl domV A) :
    CtxMatches M (ctx.push domV) (A :: Γ) where
  len_types := by simp [Check.LocalCtx.push, hctx.len_types]
  len_vals := by simp [Check.LocalCtx.push, hctx.len_vals]
  lookup := by
    intro ix v hlt hget
    simp only [Check.LocalCtx.push, Check.LocalCtx.lvl, List.length_append, List.length_singleton] at hlt hget ⊢
    cases ix with
    | zero =>
      have hidx : ctx.types.length + 1 - 1 - 0 = ctx.types.length := by omega
      rw [hidx, List.getElem?_append_right (Nat.le_refl _)] at hget
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      refine ⟨A, rfl, ?_⟩
      exact M.reify_shift1 hdom
    | succ ix =>
      have hlt' : ix < ctx.types.length := by omega
      have hidx : ctx.types.length + 1 - 1 - (ix + 1) = ctx.types.length - 1 - ix := by omega
      have hltIdx : ctx.types.length - 1 - ix < ctx.types.length := by omega
      rw [hidx, List.getElem?_append_left hltIdx] at hget
      rcases hctx.lookup ix v hlt' hget with ⟨B, hB, hreify⟩
      refine ⟨B, by simpa using hB, ?_⟩
      have h1 : (1 : Int) = Int.ofNat 1 := rfl
      have hsh : B.shift (Int.ofNat (ix + 2)) 0 = (B.shift (Int.ofNat (ix + 1)) 0).shift 1 0 := by
        rw [h1, shift_add]
      rw [hsh]
      exact M.reify_shift1 hreify

-- ==================== 3. Helper Lemmas for `Except` Unpacking ====================

private theorem bind_ok_inv {ε α β : Type} {m : Except ε α} {k : α → Except ε β} {b : β}
    (h : (m >>= k) = .ok b) : ∃ a, m = .ok a ∧ k a = .ok b := by
  cases hm : m with
  | error e => simp [hm, bind, Except.bind] at h
  | ok a => simp [hm, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

private theorem checkIndRecParams_length : ∀ fuel genv ctx lmap pvs pairs out,
    Check.checkIndRecParams fuel genv ctx lmap pvs pairs = .ok out →
    out.length = pvs.length + pairs.length
  | 0, _, _, _, _, _, _, h => by simp [Check.checkIndRecParams] at h
  | _ + 1, _, _, _, pvs, [], out, h => by
    simp only [Check.checkIndRecParams, Except.ok.injEq] at h
    subst h; simp
  | fuel + 1, genv, ctx, lmap, pvs, (pDecl, pTerm) :: rest, out, h => by
    unfold Check.checkIndRecParams at h
    rcases bind_ok_inv h with ⟨_, _, h1⟩
    rcases bind_ok_inv h1 with ⟨_, _, h2⟩
    rcases bind_ok_inv h2 with ⟨pv, _, h3⟩
    have ih := checkIndRecParams_length fuel genv ctx lmap (pvs ++ [pv]) rest out h3
    simp only [List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

private theorem mem_zipIdx_of_getElem? {α : Type} :
    ∀ (xs : List α) (k ci : Nat) (x : α), xs[ci]? = some x → (x, k + ci) ∈ xs.zipIdx k
  | [], _, _, _, h => by cases h
  | y :: ys, k, 0, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [List.zipIdx]
  | y :: ys, k, ci + 1, x, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := mem_zipIdx_of_getElem? ys (k + 1) ci x h
    have heq : k + (ci + 1) = k + 1 + ci := by omega
    rw [heq]
    exact List.Mem.tail _ ih

-- ==================== 4. Main Algorithmic Soundness Theorem ====================

/-- Mutual soundness invariant at fuel `f` for `checkType`, `check`, `checkQuotParts`, `synth`,
    and `checkIndRecBranches`. -/
def CheckSoundAt (genv : Env) (Sub : Term → Term → Prop) (M : NbESemModel genv Sub) (f : Nat) : Prop :=
  (∀ ctx Γ t s, CtxMatches M ctx Γ → Check.checkType f genv ctx t = .ok s →
    SpecHasType genv Sub Γ t (.sort s)) ∧
  (∀ ctx Γ t expV E, CtxMatches M ctx Γ → M.reify ctx.lvl expV E →
    Check.check f genv ctx t expV = .ok () → SpecHasType genv Sub Γ t E) ∧
  (∀ ctx Γ u ty rel eqv tyV relV eqvV, CtxMatches M ctx Γ →
    Check.checkQuotParts f genv ctx u ty rel eqv = .ok (tyV, relV, eqvV) →
    ∃ sA, SpecHasType genv Sub Γ ty (.sort sA) ∧ sA.leq (.type u) = true ∧
      M.reify ctx.lvl tyV ty ∧ M.reify ctx.lvl relV rel ∧ M.reify ctx.lvl eqvV eqv ∧
      SpecHasType genv Sub Γ rel
        (.pi "_" (.type u) USort.type0 ty (.pi "_" (.type u) USort.type0 (ty.shift 1 0) (.sort .sprop))) ∧
      SpecHasType genv Sub Γ eqv (Check.buildIsEquivRelType u ty rel)) ∧
  (∀ ctx Γ ind levels params ms m bs, CtxMatches M ctx Γ →
    Check.checkIndRecBranches f genv ctx ind levels params ms m bs = .ok () →
    ∀ b ci, (b, ci) ∈ bs →
      ∃ bTy, Env.indBranchType ind levels params ms m ci = some bTy ∧ SpecHasType genv Sub Γ b bTy) ∧
  (∀ ctx Γ t tyV, CtxMatches M ctx Γ → Check.synth f genv ctx t = .ok tyV →
    ∃ T, M.reify ctx.lvl tyV T ∧ SpecHasType genv Sub Γ t T)

/-- **THEOREM (Algorithmic Soundness of the Executable Bidirectional Kernel)**:
    By direct induction on `fuel`, every `.ok` result of `Check.checkType`, `Check.check`,
    `Check.checkQuotParts`, `Check.checkIndRecBranches`, and `Check.synth` (all 23 `Term`
    constructors!) produces a valid declarative `SpecHasType` derivation! -/
theorem check_algorithmic_soundness (genv : Env) (Sub : Term → Term → Prop) (M : NbESemModel genv Sub) :
    ∀ f : Nat, CheckSoundAt genv Sub M f
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ h; simp [Check.checkType] at h
    · intro _ _ _ _ _ _ _ h; simp [Check.check] at h
    · intro _ _ _ _ _ _ _ _ _ _ h; simp [Check.checkQuotParts] at h
    · intro _ _ _ _ _ _ _ _ _ h; simp [Check.checkIndRecBranches] at h
    · intro _ _ _ _ _ h; simp [Check.synth] at h
  | fuel + 1 => by
    have ⟨ihCT, ihChk, ihQuot, ihBr, ihSyn⟩ := check_algorithmic_soundness genv Sub M fuel
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    -- 1. checkType
    · intro ctx Γ t s hctx h
      unfold Check.checkType at h
      rcases bind_ok_inv h with ⟨tyV, hsyn, hm⟩
      cases tyV with
      | sort s' =>
        simp only [Except.ok.injEq] at hm
        subst hm
        rcases ihSyn ctx Γ t (.sort s') hctx hsyn with ⟨T, hreify, hty⟩
        exact .conv hty (M.reify_sort_inv hreify)
      | _ => cases hm
    -- 2. check
    · intro ctx Γ t expV E hctx hExp h
      unfold Check.check at h
      rcases bind_ok_inv h with ⟨infV, hsyn, h1⟩
      rcases bind_ok_inv h1 with ⟨ok, hconv, h2⟩
      cases ok with
      | false => simp at h2
      | true =>
        rcases ihSyn ctx Γ t infV hctx hsyn with ⟨T, hT, hty⟩
        exact .conv hty (M.conv_sound hconv hT hExp)
    -- 3. checkQuotParts
    · intro ctx Γ u ty rel eqv tyV relV eqvV hctx h
      unfold Check.checkQuotParts at h
      rcases bind_ok_inv h with ⟨actualS, hct, h1⟩
      cases hle : actualS.leq (.type u) with
      | false => simp [hle] at h1
      | true =>
        simp only [hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
        rcases bind_ok_inv h1 with ⟨tyV', hevTy, h2⟩
        rcases bind_ok_inv h2 with ⟨_, hchkRel, h3⟩
        rcases bind_ok_inv h3 with ⟨relV', hevRel, h4⟩
        rcases bind_ok_inv h4 with ⟨eqTyV, hevEqTy, h5⟩
        rcases bind_ok_inv h5 with ⟨_, hchkEqv, h6⟩
        rcases bind_ok_inv h6 with ⟨eqvV', hevEqv, h7⟩
        cases h7
        have hA := ihCT ctx Γ ty actualS hctx hct
        have htyR := M.eval_self hevTy
        have hrelR := M.eval_self hevRel
        have heqvR := M.eval_self hevEqv
        have hrelTyR : M.reify ctx.lvl
            (.pi "_" (.type u) USort.type0 tyV (.const (.pi "_" (.type u) USort.type0 tyV (.const (.sort .sprop)))))
            (.pi "_" (.type u) USort.type0 ty (.pi "_" (.type u) USort.type0 (ty.shift 1 0) (.sort .sprop))) :=
          M.reify_pi_const htyR (M.reify_pi_const (M.reify_shift1 htyR) M.reify_sort)
        have hRel := ihChk ctx Γ rel _ _ hctx hrelTyR hchkRel
        have hEqv := ihChk ctx Γ eqv eqTyV _ hctx (M.eval_self hevEqTy) hchkEqv
        exact ⟨actualS, hA, hle, htyR, hrelR, heqvR, hRel, hEqv⟩
    -- 4. checkIndRecBranches
    · intro ctx Γ ind levels params ms m bs hctx h b ci hmem
      cases bs with
      | nil => cases hmem
      | cons hd rest =>
        rcases hd with ⟨b0, ci0⟩
        unfold Check.checkIndRecBranches at h
        cases hbt : Env.indBranchType ind levels params ms m ci0 with
        | none => simp [hbt] at h
        | some bTy0 =>
          simp only [hbt] at h
          rcases bind_ok_inv h with ⟨bTyV, hevB, h1⟩
          rcases bind_ok_inv h1 with ⟨_, hchkB, h2⟩
          cases hmem with
          | head _ =>
            exact ⟨bTy0, hbt, ihChk ctx Γ b bTyV bTy0 hctx (M.eval_self hevB) hchkB⟩
          | tail _ hmem' =>
            exact ihBr ctx Γ ind levels params ms m rest hctx h2 b ci hmem'
    -- 5. synth (ALL 23 Term constructors!)
    · intro ctx Γ t tyV hctx h
      unfold Check.synth at h
      cases t with
      | var ix =>
        by_cases hlt : ix < ctx.types.length
        · simp only [hlt, ↓reduceIte] at h
          cases hget : ctx.types[ctx.types.length - 1 - ix]? with
          | none => simp [hget] at h
          | some v =>
            simp only [hget, Except.ok.injEq] at h
            subst h
            rcases hctx.lookup ix v hlt hget with ⟨A, hA, hreify⟩
            exact ⟨A.shift (Int.ofNat (ix + 1)) 0, hreify, .var hA⟩
        · simp [hlt] at h
      | const name levels =>
        cases hgn : genv.get name with
        | none => simp [hgn] at h
        | some entry =>
          simp only [hgn] at h
          change (if ((entryUnivsAndType entry).1.length != levels.length) = true then _
                  else NbE.eval fuel genv [] ((entryUnivsAndType entry).2.substLevels ((entryUnivsAndType entry).1.zip levels))) = .ok tyV at h
          by_cases hlen : (entryUnivsAndType entry).1.length = levels.length
          · have hne : ((entryUnivsAndType entry).1.length != levels.length) = false := by simp [hlen]
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
            have hreify := M.eval_closed (lvl := ctx.lvl) h
            have hlv : ctx.lvl = Γ.length := hctx.len_vals
            have hreify' : M.reify ctx.lvl tyV
                (((entryUnivsAndType entry).2.substLevels ((entryUnivsAndType entry).1.zip levels)).shift (Int.ofNat Γ.length) 0) := by
              simpa [hlv] using hreify
            exact ⟨_, hreify', .const hgn hlen⟩
          · have hne : ((entryUnivsAndType entry).1.length != levels.length) = true := by simp [hlen]
            simp [hne] at h
      | sort s =>
        cases h
        exact ⟨.sort s.sortOf, M.reify_sort, .sort Γ s⟩
      | pi n ds cs dom cod =>
        rcases bind_ok_inv h with ⟨actualDs, hctD, h1⟩
        cases hleD : actualDs.leq ds with
        | false => simp [hleD] at h1
        | true =>
          simp only [hleD, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
          rcases bind_ok_inv h1 with ⟨domV, hevD, h2⟩
          rcases bind_ok_inv h2 with ⟨actualCs, hctC, h3⟩
          cases hleC : actualCs.leq cs with
          | false => simp [hleC] at h3
          | true =>
            simp only [hleC, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h3
            subst h3
            have hD := ihCT ctx Γ dom actualDs hctx hctD
            have hC := ihCT (ctx.push domV) (dom :: Γ) cod actualCs (ctxMatches_push hctx (M.eval_self hevD)) hctC
            exact ⟨.sort (USort.piSort ds cs), M.reify_sort, .pi hD hleD hC hleC⟩
      | lam n dom body =>
        rcases bind_ok_inv h with ⟨domS, hctD, h1⟩
        rcases bind_ok_inv h1 with ⟨domV, hevD, h2⟩
        rcases bind_ok_inv h2 with ⟨bodyTyV, hsynB, h3⟩
        rcases bind_ok_inv h3 with ⟨bodyTyT, hqB, h4⟩
        rcases bind_ok_inv h4 with ⟨codS, hctB, h5⟩
        cases h5
        have hdomR := M.eval_self hevD
        have hctx' := ctxMatches_push hctx hdomR
        have hD := ihCT ctx Γ dom domS hctx hctD
        have hBT := ihCT (ctx.push domV) (dom :: Γ) bodyTyT codS hctx' hctB
        rcases ihSyn (ctx.push domV) (dom :: Γ) body bodyTyV hctx' hsynB with ⟨T, hT, hB⟩
        have hB' : SpecHasType genv Sub (dom :: Γ) body bodyTyT := .conv hB (M.quote_sub hT hqB)
        exact ⟨.pi n domS codS dom bodyTyT, M.reify_pi_term hdomR, .lam hD hBT hB'⟩
      | app f a =>
        rcases bind_ok_inv h with ⟨fTyV, hsynF, h1⟩
        cases fTyV with
        | pi n ds cs dom cod =>
          rcases bind_ok_inv h1 with ⟨_, hchkA, h2⟩
          rcases bind_ok_inv h2 with ⟨aV, hevA, happ⟩
          rcases ihSyn ctx Γ f (.pi n ds cs dom cod) hctx hsynF with ⟨fT, hfR, hfTy⟩
          rcases M.reify_pi_elim hfR with ⟨A, B, hdomR, hsubPi, hcodR⟩
          have hA := ihChk ctx Γ a dom A hctx hdomR hchkA
          exact ⟨B.subst 0 a, hcodR hevA happ, .app (.conv hfTy hsubPi) hA⟩
        | _ => cases h1
      | sigma n fs ss fst snd =>
        rcases bind_ok_inv h with ⟨actualFs, hctF, h1⟩
        cases hleF : actualFs.leq fs with
        | false => simp [hleF] at h1
        | true =>
          simp only [hleF, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
          rcases bind_ok_inv h1 with ⟨fstV, hevF, h2⟩
          rcases bind_ok_inv h2 with ⟨actualSs, hctS, h3⟩
          cases hleS : actualSs.leq ss with
          | false => simp [hleS] at h3
          | true =>
            simp only [hleS, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h3
            subst h3
            have hF := ihCT ctx Γ fst actualFs hctx hctF
            have hS := ihCT (ctx.push fstV) (fst :: Γ) snd actualSs (ctxMatches_push hctx (M.eval_self hevF)) hctS
            exact ⟨.sort (USort.sigmaSort fs ss), M.reify_sort, .sigma hF hleF hS hleS⟩
      | pair fst snd sigTy =>
        rcases bind_ok_inv h with ⟨sS, hctS, h1⟩
        rcases bind_ok_inv h1 with ⟨sigV, hevS, h2⟩
        cases sigV with
        | sigma n fs ss aTy bCl =>
          rcases bind_ok_inv h2 with ⟨_, hchkF, h3⟩
          rcases bind_ok_inv h3 with ⟨fstV, hevF, h4⟩
          rcases bind_ok_inv h4 with ⟨bTy, happB, h5⟩
          rcases bind_ok_inv h5 with ⟨_, hchkS, h6⟩
          cases h6
          have hSig := ihCT ctx Γ sigTy sS hctx hctS
          have hsigR := M.eval_self hevS
          rcases M.reify_sigma_elim hsigR with ⟨A, B, haR, hsub1, hsub2, hbR, _⟩
          have hF := ihChk ctx Γ fst aTy A hctx haR hchkF
          have hS := ihChk ctx Γ snd bTy (B.subst 0 fst) hctx (hbR hevF happB) hchkS
          exact ⟨sigTy, hsigR, .pair hSig hsub1 hsub2 hF hS⟩
        | _ => cases h2
      | fst p =>
        rcases bind_ok_inv h with ⟨pTyV, hsynP, h1⟩
        cases pTyV with
        | sigma n fs ss aTy bCl =>
          cases h1
          rcases ihSyn ctx Γ p (.sigma n fs ss tyV bCl) hctx hsynP with ⟨pT, hpR, hpTy⟩
          rcases M.reify_sigma_elim (f := fuel) hpR with ⟨A, B, haR, hsub1, _, _, _⟩
          exact ⟨A, haR, .fst (.conv hpTy hsub1)⟩
        | _ => cases h1
      | snd p =>
        rcases bind_ok_inv h with ⟨pTyV, hsynP, h1⟩
        cases pTyV with
        | sigma n fs ss aTy bCl =>
          rcases bind_ok_inv h1 with ⟨pV, hevP, h2⟩
          rcases bind_ok_inv h2 with ⟨fv, hpf, happ⟩
          rcases ihSyn ctx Γ p (.sigma n fs ss aTy bCl) hctx hsynP with ⟨pT, hpR, hpTy⟩
          rcases M.reify_sigma_elim hpR with ⟨A, B, _, hsub1, _, _, hsndR⟩
          exact ⟨B.subst 0 (.fst p), hsndR hevP hpf happ, .snd (.conv hpTy hsub1)⟩
        | _ => cases h1
      | unitS => cases h; exact ⟨.sort .sprop, M.reify_sort, .unitS Γ⟩
      | ttS => cases h; exact ⟨.unitS, M.reify_unitS, .ttS Γ⟩
      | emptyS => cases h; exact ⟨.sort .sprop, M.reify_sort, .emptyS Γ⟩
      | exfalso targetTy proof =>
        rcases bind_ok_inv h with ⟨s, hctT, h1⟩
        rcases bind_ok_inv h1 with ⟨_, hchkP, hevT⟩
        have hT := ihCT ctx Γ targetTy s hctx hctT
        have hP := ihChk ctx Γ proof .emptyS .emptyS hctx M.reify_emptyS hchkP
        exact ⟨targetTy, M.eval_self hevT, .exfalso hT hP⟩
      | obsEq tyS ty lhs rhs =>
        rcases bind_ok_inv h with ⟨actualS, hctT, h1⟩
        cases hle : actualS.leq tyS with
        | false => simp [hle] at h1
        | true =>
          simp only [hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
          rcases bind_ok_inv h1 with ⟨tyV', hevT, h2⟩
          rcases bind_ok_inv h2 with ⟨_, hchkL, h3⟩
          rcases bind_ok_inv h3 with ⟨_, hchkR, h4⟩
          cases h4
          have hT := ihCT ctx Γ ty actualS hctx hctT
          have htyR := M.eval_self hevT
          have hL := ihChk ctx Γ lhs tyV' ty hctx htyR hchkL
          have hR := ihChk ctx Γ rhs tyV' ty hctx htyR hchkR
          exact ⟨.sort .sprop, M.reify_sort, .obsEq hT hle hL hR⟩
      | refl tyS ty val =>
        rcases bind_ok_inv h with ⟨actualS, hctT, h1⟩
        cases hle : actualS.leq tyS with
        | false => simp [hle] at h1
        | true =>
          simp only [hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
          rcases bind_ok_inv h1 with ⟨tyV', hevT, h2⟩
          rcases bind_ok_inv h2 with ⟨_, hchkV, h3⟩
          rcases bind_ok_inv h3 with ⟨valV, hevV, hobs⟩
          have hT := ihCT ctx Γ ty actualS hctx hctT
          have htyR := M.eval_self hevT
          have hV := ihChk ctx Γ val tyV' ty hctx htyR hchkV
          exact ⟨.obsEq tyS ty val val, M.reify_obsEq htyR hevV hevV hobs, .refl hT hle hV⟩
      | substS tyS ty motive lhs rhs eq proof =>
        rcases bind_ok_inv h with ⟨actualS, hctT, h1⟩
        cases hle : actualS.leq tyS with
        | false => simp [hle] at h1
        | true =>
          simp only [hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
          rcases bind_ok_inv h1 with ⟨tyV', hevT, h2⟩
          rcases bind_ok_inv h2 with ⟨_, hchkL, h3⟩
          rcases bind_ok_inv h3 with ⟨_, hchkR, h4⟩
          rcases bind_ok_inv h4 with ⟨_, hchkM, h5⟩
          rcases bind_ok_inv h5 with ⟨lhsV, hevL, h6⟩
          rcases bind_ok_inv h6 with ⟨rhsV, hevR, h7⟩
          rcases bind_ok_inv h7 with ⟨eqTyV, hobs, h8⟩
          rcases bind_ok_inv h8 with ⟨_, hchkE, h9⟩
          rcases bind_ok_inv h9 with ⟨mV, hevM, h10⟩
          rcases bind_ok_inv h10 with ⟨pLhsV, happL, h11⟩
          rcases bind_ok_inv h11 with ⟨_, hchkP, happR⟩
          have hT := ihCT ctx Γ ty actualS hctx hctT
          have htyR := M.eval_self hevT
          have hL := ihChk ctx Γ lhs tyV' ty hctx htyR hchkL
          have hR := ihChk ctx Γ rhs tyV' ty hctx htyR hchkR
          have hM := ihChk ctx Γ motive _ _ hctx (M.reify_pi_const htyR M.reify_sort) hchkM
          have hE := ihChk ctx Γ eq eqTyV _ hctx (M.reify_obsEq htyR hevL hevR hobs) hchkE
          have hP := ihChk ctx Γ proof pLhsV _ hctx (M.reify_apply hevM hevL happL) hchkP
          exact ⟨.app motive rhs, M.reify_apply hevM hevR happR, .substS hT hle hM hL hR hE hP⟩
      | cast u fromTy toTy eq val =>
        rcases bind_ok_inv h with ⟨fromS, hctF, h1⟩
        rcases bind_ok_inv h1 with ⟨toS, hctT, h2⟩
        cases hleF : fromS.leq (.type u) with
        | false => simp [hleF] at h2
        | true =>
          cases hleT : toS.leq (.type u) with
          | false => simp [hleF, hleT] at h2
          | true =>
            simp only [hleF, hleT, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h2
            rcases bind_ok_inv h2 with ⟨fromV, hevF, h3⟩
            rcases bind_ok_inv h3 with ⟨toV, hevT, h4⟩
            rcases bind_ok_inv h4 with ⟨eqTyV, hobs, h5⟩
            rcases bind_ok_inv h5 with ⟨_, hchkE, h6⟩
            rcases bind_ok_inv h6 with ⟨_, hchkV, h7⟩
            cases h7
            have hF := ihCT ctx Γ fromTy fromS hctx hctF
            have hT := ihCT ctx Γ toTy toS hctx hctT
            have hE := ihChk ctx Γ eq eqTyV _ hctx (M.reify_obsEq_sort hevF hevT hobs) hchkE
            have hV := ihChk ctx Γ val fromV fromTy hctx (M.eval_self hevF) hchkV
            exact ⟨toTy, M.eval_self hevT, .cast hF hleF hT hleT hE hV⟩
      | castRefl u ty eq val =>
        rcases bind_ok_inv h with ⟨sA, hctT, h1⟩
        cases hle : sA.leq (.type u) with
        | false => simp [hle] at h1
        | true =>
          simp only [hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
          rcases bind_ok_inv h1 with ⟨tyV', hevT, h2⟩
          rcases bind_ok_inv h2 with ⟨eqTyV, hobs1, h3⟩
          rcases bind_ok_inv h3 with ⟨_, hchkE, h4⟩
          rcases bind_ok_inv h4 with ⟨_, hchkV, h5⟩
          rcases bind_ok_inv h5 with ⟨eqV, hevE, h6⟩
          rcases bind_ok_inv h6 with ⟨valV, hevV, h7⟩
          rcases bind_ok_inv h7 with ⟨casted, hcast, hobs2⟩
          have hT := ihCT ctx Γ ty sA hctx hctT
          have htyR := M.eval_self hevT
          have hE := ihChk ctx Γ eq eqTyV _ hctx (M.reify_obsEq_sort hevT hevT hobs1) hchkE
          have hV := ihChk ctx Γ val tyV' ty hctx htyR hchkV
          exact ⟨.obsEq (.type u) ty (.cast u ty ty eq val) val,
            M.reify_cast_obsEq htyR hevE hevV hcast hobs2, .castRefl hT hle hE hV⟩
      | quot u ty rel equiv =>
        rcases bind_ok_inv h with ⟨⟨tyV', relV', eqvV'⟩, hqp, h1⟩
        cases h1
        rcases ihQuot ctx Γ u ty rel equiv tyV' relV' eqvV' hctx hqp with
          ⟨sA, hA, hle, _, _, _, hRel, hEqv⟩
        exact ⟨.sort (.type u), M.reify_sort, .quot hA hle hRel hEqv⟩
      | quotMk u ty rel equiv val =>
        rcases bind_ok_inv h with ⟨⟨tyV', relV', eqvV'⟩, hqp, h1⟩
        rcases bind_ok_inv h1 with ⟨_, hchkV, h2⟩
        cases h2
        rcases ihQuot ctx Γ u ty rel equiv tyV' relV' eqvV' hctx hqp with
          ⟨sA, hA, hle, htyR, hrelR, heqvR, hRel, hEqv⟩
        have hV := ihChk ctx Γ val tyV' ty hctx htyR hchkV
        exact ⟨.quot u ty rel equiv, M.reify_quot htyR hrelR heqvR, .quotMk hA hle hRel hEqv hV⟩
      | quotRec u ty rel equiv ms motive onMk resp scrut =>
        rcases bind_ok_inv h with ⟨⟨tyV', relV', eqvV'⟩, hqp, h1⟩
        rcases bind_ok_inv h1 with ⟨_, hchkM, h2⟩
        rcases bind_ok_inv h2 with ⟨mV, hevM, h3⟩
        rcases bind_ok_inv h3 with ⟨_, hchkO, h4⟩
        rcases bind_ok_inv h4 with ⟨respTyV, hevResp, h5⟩
        rcases bind_ok_inv h5 with ⟨_, hchkResp, h6⟩
        rcases bind_ok_inv h6 with ⟨_, hchkSc, h7⟩
        rcases bind_ok_inv h7 with ⟨scV, hevSc, happ⟩
        rcases ihQuot ctx Γ u ty rel equiv tyV' relV' eqvV' hctx hqp with
          ⟨sA, hA, hle, htyR, hrelR, heqvR, hRel, hEqv⟩
        have hqR := M.reify_quot (u := u) htyR hrelR heqvR
        have hM := ihChk ctx Γ motive _ _ hctx (M.reify_pi_const hqR M.reify_sort) hchkM
        have hO := ihChk ctx Γ onMk _ _ hctx (M.reify_pi_term htyR) hchkO
        have hResp := ihChk ctx Γ resp respTyV _ hctx (M.eval_self hevResp) hchkResp
        have hSc := ihChk ctx Γ scrut _ _ hctx hqR hchkSc
        exact ⟨.app motive scrut, M.reify_apply hevM hevSc happ, .quotRec hA hle hRel hEqv hM hO hResp hSc⟩
      | indRec indName levels ms params motive branches scrut =>
        cases hgi : genv.getInductive indName with
        | none => simp [hgi] at h
        | some ind =>
          simp only [hgi] at h
          by_cases hlu : ind.univParams.length = levels.length
          · by_cases hlp : ind.params.length = params.length
            · by_cases hlb : ind.ctors.length = branches.length
              · have h1 : (ind.univParams.length != levels.length) = false := by simp [hlu]
                have h2 : (ind.params.length != params.length) = false := by simp [hlp]
                have h3 : (ind.ctors.length != branches.length) = false := by simp [hlb]
                simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at h
                cases hguard : ((ind.sort.subst (ind.levelMap levels)).isSProp && !ms.isSProp && !ind.ctors.isEmpty) with
                | true => simp [hguard] at h
                | false =>
                  simp only [hguard, Bool.false_eq_true, ↓reduceIte] at h
                  rcases bind_ok_inv h with ⟨pVs, hpar, h4⟩
                  rcases bind_ok_inv h4 with ⟨_, hchkM, h5⟩
                  rcases bind_ok_inv h5 with ⟨mV, hevM, h6⟩
                  rcases bind_ok_inv h6 with ⟨_, hchkBr, h7⟩
                  rcases bind_ok_inv h7 with ⟨_, hchkSc, h8⟩
                  rcases bind_ok_inv h8 with ⟨scV, hevSc, happ⟩
                  have hpLen : pVs.length = params.length := by
                    have := checkIndRecParams_length fuel genv ctx (ind.levelMap levels) [] (ind.params.zip params) pVs hpar
                    simp [List.length_zip, hlp] at this
                    exact this
                  have hindR := M.reify_ind (lvl := ctx.lvl) (name := indName) (ls := levels) hpLen
                  have hM := ihChk ctx Γ motive _ _ hctx (M.reify_pi_const hindR M.reify_sort) hchkM
                  have hSc := ihChk ctx Γ scrut _ _ hctx hindR hchkSc
                  have hSPropGuard : (ind.sort.subst (ind.levelMap levels)).isSProp = true →
                      ms.isSProp = false → ind.ctors = [] := by
                    intro h1s h2s
                    simp only [h1s, h2s, Bool.not_false, Bool.and_self, Bool.true_and,
                      Bool.not_eq_false'] at hguard
                    cases hc : ind.ctors with
                    | nil => rfl
                    | cons _ _ => simp [hc] at hguard
                  have hBranches : ∀ ci b, branches[ci]? = some b →
                      ∃ bTy, Env.indBranchType ind levels params ms motive ci = some bTy ∧ SpecHasType genv Sub Γ b bTy := by
                    intro ci b hbget
                    have hmem : (b, ci) ∈ branches.zipIdx := by
                      simpa using mem_zipIdx_of_getElem? branches 0 ci b hbget
                    exact ihBr ctx Γ ind levels params ms motive branches.zipIdx hctx hchkBr b ci hmem
                  have hBranchesSome : ∀ ci b, branches[ci]? = some b →
                      (Env.indBranchType ind levels params ms motive ci).isSome = true := by
                    intro ci b hbget
                    rcases hBranches ci b hbget with ⟨bTy, hbt, _⟩
                    simp [hbt]
                  have hBranchesTy : ∀ ci b bTy, branches[ci]? = some b →
                      Env.indBranchType ind levels params ms motive ci = some bTy →
                      SpecHasType genv Sub Γ b bTy := by
                    intro ci b bTy hbget hbt
                    rcases hBranches ci b hbget with ⟨bTy', hbt', hty'⟩
                    rw [hbt] at hbt'
                    cases hbt'
                    exact hty'
                  exact ⟨.app motive scrut, M.reify_apply hevM hevSc happ,
                    .indRec hgi hlu hlp hlb hSPropGuard hM hBranchesSome hBranchesTy hSc⟩
              · have h3 : (ind.ctors.length != branches.length) = true := by simp [hlb]
                have h1 : (ind.univParams.length != levels.length) = false := by simp [hlu]
                have h2 : (ind.params.length != params.length) = false := by simp [hlp]
                simp [h1, h2, h3] at h
            · have h2 : (ind.params.length != params.length) = true := by simp [hlp]
              have h1 : (ind.univParams.length != levels.length) = false := by simp [hlu]
              simp [h1, h2] at h
          · have h1 : (ind.univParams.length != levels.length) = true := by simp [hlu]
            simp [h1] at h

/-- Corollary: Soundness of `Check.synth` directly over all 23 `Term` constructors. -/
theorem synth_algorithmic_sound {genv : Env} {Sub : Term → Term → Prop}
    (M : NbESemModel genv Sub) {f : Nat} {ctx : Check.LocalCtx} {Γ : List Term}
    {t : Term} {tyV : Val}
    (hctx : CtxMatches M ctx Γ) (h : Check.synth f genv ctx t = .ok tyV) :
    ∃ T, M.reify ctx.lvl tyV T ∧ SpecHasType genv Sub Γ t T :=
  (check_algorithmic_soundness genv Sub M f).2.2.2.2 ctx Γ t tyV hctx h

/-- Corollary: Soundness of `Check.check`. -/
theorem check_algorithmic_sound {genv : Env} {Sub : Term → Term → Prop}
    (M : NbESemModel genv Sub) {f : Nat} {ctx : Check.LocalCtx} {Γ : List Term}
    {t : Term} {expV : Val} {E : Term}
    (hctx : CtxMatches M ctx Γ) (hExp : M.reify ctx.lvl expV E)
    (h : Check.check f genv ctx t expV = .ok ()) :
    SpecHasType genv Sub Γ t E :=
  (check_algorithmic_soundness genv Sub M f).2.1 ctx Γ t expV E hctx hExp h

/-- Corollary: Soundness of `Check.checkType`. -/
theorem checkType_algorithmic_sound {genv : Env} {Sub : Term → Term → Prop}
    (M : NbESemModel genv Sub) {f : Nat} {ctx : Check.LocalCtx} {Γ : List Term}
    {t : Term} {s : USort}
    (hctx : CtxMatches M ctx Γ) (h : Check.checkType f genv ctx t = .ok s) :
    SpecHasType genv Sub Γ t (.sort s) :=
  (check_algorithmic_soundness genv Sub M f).1 ctx Γ t s hctx h

end Aletheia.Proofs
