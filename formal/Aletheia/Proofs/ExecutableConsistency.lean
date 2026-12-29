import Aletheia.Check
import Aletheia.Proofs.LevelSoundness
import Aletheia.Proofs.FuelMono
import Aletheia.Proofs.CheckSoundness

namespace Aletheia.Proofs.ExecModel

open Aletheia

/-!
# Unconditional, Zero-Assumption Logical Consistency of the Executable `Check` & `NbE` Kernel

Directly over the **actual executable** functions in `Aletheia.Check` (`Check.check`, `Check.synth`,
`Check.checkType`) and `Aletheia.NbE` (`eval`, `applyClosure`, `apply`, `projFst`, `projSnd`,
`quote`, `quoteNeutral`, `inferNeutralTy`, `isSPropType`, `convTyped`, `convVal`, `convNeutral`)
with:
- **ZERO** `NbESemModel` contract assumptions,
- **ZERO** `sorry`,
- **ZERO** custom axioms (only standard Lean 4 `[propext, Classical.choice, Quot.sound]`).

## Scope (`CoreExecTerm`)
Full dependent impredicative `SProp : Type 0` calculus (impredicative Calculus of Constructions
with strict proof-irrelevant `SProp`, dependent `Pi`, `Lam`, `App`, dependent `Sigma`, `Pair`,
`Fst`, `Snd`, `UnitS`, `TtS`, `EmptyS`, large elimination `Exfalso`, η-conversion on `Lam`, and
cumulativity `SProp ≤ Type 0 ≤ Type 1`).

## Main Unconditional Theorem (`executable_consistency_core`)
```lean
theorem executable_consistency_core :
    ∀ (fuel : Nat) (t : Term),
      CoreExecTerm t →
      Check.check fuel Env.empty Check.LocalCtx.empty t .emptyS ≠ .ok ()
```
Because this theorem proves partial correctness directly on `Check.check` by induction on `fuel`
into a genuine Lean 4 semantic model (without requiring strong normalization), any soundness bug
injected into `Check.synth` (e.g., typing `.ttS` as `.emptyS`) or `NbE.convVal` immediately
breaks compilation of this proof.
-/

-- ==================== 1. Core Executable Fragment (`CoreExecTerm`) ====================

/-- Sorts permitted as annotations inside `CoreExecTerm` (`SProp` and `Type 0`). -/
def IsSmallSort : USort → Prop
  | .sprop => True
  | .type .zero => True
  | _ => False

/-- Core dependent impredicative `SProp : Type 0` fragment of `Aletheia.Term`.
    Exercises every core bidirectional checking, NbE evaluation, quotation, η-conversion,
    `SProp` proof-irrelevance, and cumulativity path in `Check.lean` and `NbE.lean`. -/
inductive CoreExecTerm : Term → Prop where
  | var (ix : Nat) : CoreExecTerm (.var ix)
  | sortSProp : CoreExecTerm (.sort .sprop)
  | pi {n : String} {ds cs : USort} {dom cod : Term} :
      IsSmallSort ds → IsSmallSort cs → CoreExecTerm dom → CoreExecTerm cod →
      CoreExecTerm (.pi n ds cs dom cod)
  | lam {n : String} {dom body : Term} :
      CoreExecTerm dom → CoreExecTerm body → CoreExecTerm (.lam n dom body)
  | app {f a : Term} :
      CoreExecTerm f → CoreExecTerm a → CoreExecTerm (.app f a)
  | sigma {n : String} {fs ss : USort} {fst snd : Term} :
      IsSmallSort fs → IsSmallSort ss → CoreExecTerm fst → CoreExecTerm snd →
      CoreExecTerm (.sigma n fs ss fst snd)
  | pair {a b sigTy : Term} :
      CoreExecTerm a → CoreExecTerm b → CoreExecTerm sigTy →
      CoreExecTerm (.pair a b sigTy)
  | fst {p : Term} : CoreExecTerm p → CoreExecTerm (.fst p)
  | snd {p : Term} : CoreExecTerm p → CoreExecTerm (.snd p)
  | unitS : CoreExecTerm .unitS
  | ttS : CoreExecTerm .ttS
  | emptyS : CoreExecTerm .emptyS
  | exfalso {targetTy proof : Term} :
      CoreExecTerm targetTy → CoreExecTerm proof → CoreExecTerm (.exfalso targetTy proof)

-- ==================== 2. Strictly Positive Semantic Universe (`Code0` & `SemTy`) ====================

/-- Level-0 semantic type codes (`SProp` and `Type 0`), strictly positive in `Type 1`.
    All `SProp` types (`UnitS`, `EmptyS`, neutral `P : SProp`, `SProp`-valued `Pi` and `Sigma`)
    are unified under `Code0.prop P`; `Code0.pi` and `Code0.sigma` represent computational (`Type 0`)
    function and pair types. -/
inductive Code0 : Type 1 where
  | prop (P : Prop) : Code0
  | sortSProp : Code0
  | pi (ds : Bool) (A : Type 0) (cA : Code0) (B : A → Type 0) (cB : A → Code0) : Code0
  | sigma (fs ss : Bool) (A : Type 0) (cA : Code0) (B : A → Type 0) (cB : A → Code0) : Code0

def Code0.isProp : Code0 → Bool
  | .prop _ => true
  | .sortSProp => false
  | .pi _ _ _ _ _ => false
  | .sigma _ _ _ _ _ _ => false

theorem code0_isProp_iff {c : Code0} : c.isProp = true ↔ ∃ P : Prop, c = .prop P := by
  cases c with
  | prop P => exact ⟨fun _ => ⟨P, rfl⟩, fun _ => rfl⟩
  | sortSProp => simp [Code0.isProp]
  | pi _ _ _ _ _ => simp [Code0.isProp]
  | sigma _ _ _ _ _ _ => simp [Code0.isProp]

def El0 : Code0 → Type 0
  | .prop P => PLift P
  | .sortSProp => Prop
  | .pi _ A _ B _ => ∀ a : A, B a
  | .sigma _ _ A _ B _ => Σ a : A, B a

def WF0 : Code0 → Prop
  | .prop _ => True
  | .sortSProp => True
  | .pi ds A cA B cB =>
      A = El0 cA ∧ WF0 cA ∧ (ds = true → cA.isProp = true) ∧
      (∀ a : A, B a = El0 (cB a) ∧ WF0 (cB a) ∧ (cB a).isProp = false)
  | .sigma fs ss A cA B cB =>
      (fs && ss) = false ∧ A = El0 cA ∧ WF0 cA ∧ (fs = true → cA.isProp = true) ∧
      (∀ a : A, B a = El0 (cB a) ∧ WF0 (cB a) ∧ (ss = true → (cB a).isProp = true))

theorem el0_subsing : ∀ (c : Code0), WF0 c → c.isProp = true → ∀ (x y : El0 c), x = y
  | .prop _, _, _, ⟨_⟩, ⟨_⟩ => rfl
  | .sortSProp, _, h, _, _ => by cases h
  | .pi _ _ _ _ _, _, h, _, _ => by cases h
  | .sigma _ _ _ _ _ _, _, h, _, _ => by cases h

/-- Packaged well-formed computational level-0 semantic type (carrier of `Sort (Type 0)` in `Type 1`).
    In Aletheia, `SProp` is strictly isolated from `Type 0` (`sprop_type_isolated`), so every
    inhabitant of `Sort (Type 0)` has `c.isProp = false`. -/
abbrev Ty0 : Type 1 := { c : Code0 // WF0 c ∧ c.isProp = false }

/-- Unified semantic types for `SProp`, `Type 0`, and computational `Type 1` function families
    (e.g. `UnitS → Type 0`), strictly positive in `Type 2` with all carriers in `Type 1`. -/
inductive SemTy : Type 2 where
  | ty0 (c : Code0) : SemTy
  | sortType0 : SemTy
  | pi (ds : Bool) (A : Type 0) (cA : Code0) (B : A → Type 1) (cB : A → SemTy) : SemTy

def SemTy.isProp : SemTy → Bool
  | .ty0 c => c.isProp
  | .sortType0 => false
  | .pi _ _ _ _ _ => false

theorem semTy_isProp_iff {c : SemTy} : c.isProp = true ↔ ∃ P : Prop, c = .ty0 (.prop P) := by
  cases c with
  | ty0 c0 =>
    simp only [SemTy.isProp, code0_isProp_iff]
    exact ⟨fun ⟨P, h⟩ => ⟨P, congrArg SemTy.ty0 h⟩, fun ⟨P, h⟩ => ⟨P, SemTy.ty0.inj h⟩⟩
  | sortType0 => simp [SemTy.isProp]
  | pi _ _ _ _ _ => simp [SemTy.isProp]

def El : SemTy → Type 1
  | .ty0 c => ULift.{1, 0} (El0 c)
  | .sortType0 => Ty0
  | .pi _ A _ B _ => ∀ a : A, B a

def WF : SemTy → Prop
  | .ty0 c => WF0 c
  | .sortType0 => True
  | .pi ds A cA B cB =>
      A = El0 cA ∧ WF0 cA ∧ (ds = true → cA.isProp = true) ∧
      (∀ a : A, B a = El (cB a) ∧ WF (cB a) ∧ (cB a).isProp = false)

theorem el_subsing : ∀ (c : SemTy), WF c → c.isProp = true → ∀ (x y : El c), x = y
  | .ty0 c, hwf, hp, ⟨x⟩, ⟨y⟩ => congrArg ULift.up (el0_subsing c hwf hp x y)
  | .sortType0, _, h, _, _ => by cases h
  | .pi _ _ _ _ _, _, h, _, _ => by cases h

-- Canonical semantic types & constructors
def SemTy.unitS : SemTy := .ty0 (.prop True)
def SemTy.emptyS : SemTy := .ty0 (.prop False)
def SemTy.sortSProp : SemTy := .ty0 .sortSProp

theorem SemTy.unitS_wf : WF SemTy.unitS := trivial
theorem SemTy.emptyS_wf : WF SemTy.emptyS := trivial
theorem SemTy.sortSProp_wf : WF SemTy.sortSProp := trivial
theorem SemTy.sortType0_wf : WF SemTy.sortType0 := trivial

/-- `SemTy.emptyS` is genuinely uninhabited! -/
theorem emptyS_uninhabited (x : El SemTy.emptyS) : False := x.down.down

/-- Smart computational `Pi` constructor on `SemTy` (domain in `Code0`, codomain in `SemTy`). -/
def SemTy.mkPi (ds : Bool) (cA : Code0) (cB : El0 cA → SemTy) : SemTy :=
  .pi ds (El0 cA) cA (fun a => El (cB a)) cB

theorem SemTy.mkPi_wf {ds : Bool} {cA : Code0} {cB : El0 cA → SemTy}
    (hA : WF0 cA) (hds : ds = true → cA.isProp = true)
    (hB : ∀ a, WF (cB a)) (hcs : ∀ a, (cB a).isProp = false) :
    WF (SemTy.mkPi ds cA cB) :=
  ⟨rfl, hA, hds, fun a => ⟨rfl, hB a, hcs a⟩⟩

/-- Dynamic semantic value box `(c : SemTy) × El c` for semantic environments `SEnv`. -/
structure Dyn : Type 2 where
  ty : SemTy
  val : El ty

/-- Semantic valuation assigning a typed semantic value to every de Bruijn level `l : Nat`. -/
abbrev SEnv : Type 2 := Nat → Dyn

def SEnv.set (γ : SEnv) (l : Nat) (d : Dyn) : SEnv :=
  fun i => if i == l then d else γ i

theorem SEnv.set_eq (γ : SEnv) (l : Nat) (d : Dyn) : (γ.set l d) l = d := by
  simp [SEnv.set]

theorem SEnv.set_ne (γ : SEnv) {l i : Nat} (d : Dyn) (h : i ≠ l) : (γ.set l d) i = γ i := by
  have hne : (i == l) = false := beq_false_of_ne h
  simp [SEnv.set, hne]

/-- Kripke world extension: `γ'` agrees with `γ` on all de Bruijn levels `< lvl`. -/
def Extends (lvl : Nat) (γ γ' : SEnv) : Prop :=
  ∀ i : Nat, i < lvl → γ' i = γ i

theorem extends_refl (lvl : Nat) (γ : SEnv) : Extends lvl γ γ := fun _ _ => rfl

theorem extends_trans {l1 l2 : Nat} {γ1 γ2 γ3 : SEnv}
    (hle : l1 ≤ l2) (h12 : Extends l1 γ1 γ2) (h23 : Extends l2 γ2 γ3) :
    Extends l1 γ1 γ3 :=
  fun i hi => (h23 i (Nat.lt_of_lt_of_le hi hle)).trans (h12 i hi)

theorem extends_set_top (lvl : Nat) (γ : SEnv) (d : Dyn) :
    Extends lvl γ (γ.set lvl d) :=
  fun _ hi => SEnv.set_ne γ d (Nat.ne_of_lt hi)

/-- Step-index budget `reqK f` for fuel `f`: `reqK (f + 1) = 3 * reqK f + 8` ensures
    every recursive `eval`, `applyClosure`, `convVal`, `convTyped`, and `inferNeutralTy` call
    has ample step budget with zero off-by-1 friction. -/
def reqK : Nat → Nat
  | 0 => 4
  | f + 1 => 3 * reqK f + 8

theorem reqK_mono : ∀ {f1 f2 : Nat}, f1 ≤ f2 → reqK f1 ≤ reqK f2 := by
  intro f1 f2 h
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [reqK]; omega

-- ==================== 3. Kripke Step-Indexed Logical Relation (`ValRel`, `TyRel`, `NeuRel`) ====================

mutual

/-- Kripke step-indexed semantic value relation `ValRel k lvl γ v c x`:
    open `NbE.Val` `v` realizes semantic value `x : El c` at semantic type `c` up to step `k`
    in Kripke world `(lvl, γ)`. -/
def ValRel : Nat → Nat → SEnv → Val → (c : SemTy) → El c → Prop
  | 0, _, _, _, _, _ => True
  | _ + 1, _, _, _, .ty0 (.prop _), _ => True
  | k + 1, lvl, γ, v, .ty0 .sortSProp, x =>
      TyRel k lvl γ v (.ty0 (.prop x.down))
  | k + 1, lvl, γ, v, .sortType0, x =>
      TyRel k lvl γ v (.ty0 x.1)
  | k + 1, lvl, γ, v, .ty0 (.pi ds A cA B cB), fn =>
      match v with
      | .neu n => NeuRel k lvl γ n (.ty0 (.pi ds A cA B cB)) fn
      | .lam _ domV cl =>
          TyRel k lvl γ domV (.ty0 cA) ∧
          ∀ (f j : Nat), reqK f + j ≤ k → ∀ (lvl' : Nat) (γ' : SEnv), lvl ≤ lvl' → Extends lvl γ γ' →
            ∀ (aV rV : Val) (a : A) (hA : A = El0 cA) (hB : B a = El0 (cB a)),
              ValRel (reqK f + j) lvl' γ' aV (.ty0 cA) ⟨hA ▸ a⟩ →
              NbE.applyClosure f Env.empty cl aV = .ok rV →
              ValRel j lvl' γ' rV (.ty0 (cB a)) ⟨hB ▸ fn.down a⟩
      | _ => False
  | k + 1, lvl, γ, v, .pi _ A cA B cB, fn =>
      match v with
      | .lam _ domV cl =>
          TyRel k lvl γ domV (.ty0 cA) ∧
          ∀ (f j : Nat), reqK f + j ≤ k → ∀ (lvl' : Nat) (γ' : SEnv), lvl ≤ lvl' → Extends lvl γ γ' →
            ∀ (aV rV : Val) (a : A) (hA : A = El0 cA) (hB : B a = El (cB a)),
              ValRel (reqK f + j) lvl' γ' aV (.ty0 cA) ⟨hA ▸ a⟩ →
              NbE.applyClosure f Env.empty cl aV = .ok rV →
              ValRel j lvl' γ' rV (cB a) (hB ▸ fn a)
      | _ => False
  | k + 1, lvl, γ, v, .ty0 (.sigma fs ss A cA B cB), pr =>
      match v with
      | .neu n => NeuRel k lvl γ n (.ty0 (.sigma fs ss A cA B cB)) pr
      | .pair aV bV sigV =>
          (∀ (hA : A = El0 cA), ValRel k lvl γ aV (.ty0 cA) ⟨hA ▸ pr.down.1⟩) ∧
          (∀ (hB : B pr.down.1 = El0 (cB pr.down.1)), ValRel k lvl γ bV (.ty0 (cB pr.down.1)) ⟨hB ▸ pr.down.2⟩) ∧
          (match sigV with
           | .sigma _ _ _ fstV sndCl =>
               TyRel k lvl γ fstV (.ty0 cA) ∧
               ∀ (f j : Nat), reqK f + j ≤ k → ∀ (lvl' : Nat) (γ' : SEnv), lvl ≤ lvl' → Extends lvl γ γ' →
                 ∀ (xV bTyV : Val) (x : A) (hA : A = El0 cA),
                   ValRel (reqK f + j) lvl' γ' xV (.ty0 cA) ⟨hA ▸ x⟩ →
                   NbE.applyClosure f Env.empty sndCl xV = .ok bTyV →
                   TyRel j lvl' γ' bTyV (.ty0 (cB x))
           | _ => False)
      | _ => False

/-- Kripke step-indexed semantic type relation `TyRel k lvl γ v c`:
    open `NbE.Val` `v` denotes semantic type `c : SemTy` up to step `k` in `(lvl, γ)`. -/
def TyRel : Nat → Nat → SEnv → Val → SemTy → Prop
  | 0, _, _, _, _ => True
  | k + 1, lvl, γ, v, c =>
      match v with
      | .unitS => c = SemTy.unitS
      | .emptyS => c = SemTy.emptyS
      | .sort .sprop => c = SemTy.sortSProp
      | .sort (.type .zero) => c = .sortType0
      | .pi _ ds cs domV codCl =>
          match c with
          | .ty0 (.prop P) =>
              cs.isSProp = true ∧
              ∃ (cA : Code0) (cB : El0 cA → Prop),
                WF0 cA ∧ (ds.isSProp = true → cA.isProp = true) ∧
                TyRel k lvl γ domV (.ty0 cA) ∧
                (∀ (f j : Nat), reqK f + j ≤ k → ∀ (lvl' : Nat) (γ' : SEnv), lvl ≤ lvl' → Extends lvl γ γ' →
                  ∀ (aV rV : Val) (a : El0 cA),
                    ValRel (reqK f + j) lvl' γ' aV (.ty0 cA) ⟨a⟩ →
                    NbE.applyClosure f Env.empty codCl aV = .ok rV →
                    TyRel j lvl' γ' rV (.ty0 (.prop (cB a)))) ∧
                (P ↔ ∀ a : El0 cA, cB a)
          | .ty0 (.pi ds' A cA _ cB) =>
              ds' = ds.isSProp ∧ cs.isSProp = false ∧ cs.leq (.type .zero) = true ∧
              TyRel k lvl γ domV (.ty0 cA) ∧
              ∀ (f j : Nat), reqK f + j ≤ k → ∀ (lvl' : Nat) (γ' : SEnv), lvl ≤ lvl' → Extends lvl γ γ' →
                ∀ (aV rV : Val) (a : A) (hA : A = El0 cA),
                  ValRel (reqK f + j) lvl' γ' aV (.ty0 cA) ⟨hA ▸ a⟩ →
                  NbE.applyClosure f Env.empty codCl aV = .ok rV →
                  TyRel j lvl' γ' rV (.ty0 (cB a))
          | .pi ds' A cA _ cB =>
              ds' = ds.isSProp ∧ cs.isSProp = false ∧ cs.leq (.type .zero) = false ∧
              TyRel k lvl γ domV (.ty0 cA) ∧
              ∀ (f j : Nat), reqK f + j ≤ k → ∀ (lvl' : Nat) (γ' : SEnv), lvl ≤ lvl' → Extends lvl γ γ' →
                ∀ (aV rV : Val) (a : A) (hA : A = El0 cA),
                  ValRel (reqK f + j) lvl' γ' aV (.ty0 cA) ⟨hA ▸ a⟩ →
                  NbE.applyClosure f Env.empty codCl aV = .ok rV →
                  TyRel j lvl' γ' rV (cB a)
          | _ => False
      | .sigma _ fs ss fstV sndCl =>
          match c with
          | .ty0 (.prop P) =>
              fs.isSProp = true ∧ ss.isSProp = true ∧
              ∃ (PA : Prop) (PB : PLift PA → Prop),
                TyRel k lvl γ fstV (.ty0 (.prop PA)) ∧
                (∀ (f j : Nat), reqK f + j ≤ k → ∀ (lvl' : Nat) (γ' : SEnv), lvl ≤ lvl' → Extends lvl γ γ' →
                  ∀ (aV rV : Val) (a : PLift PA),
                    ValRel (reqK f + j) lvl' γ' aV (.ty0 (.prop PA)) ⟨a⟩ →
                    NbE.applyClosure f Env.empty sndCl aV = .ok rV →
                    TyRel j lvl' γ' rV (.ty0 (.prop (PB a)))) ∧
                (P ↔ ∃ a : PLift PA, PB a)
          | .ty0 (.sigma fs' ss' A cA _ cB) =>
              fs' = fs.isSProp ∧ ss' = ss.isSProp ∧ (fs.isSProp && ss.isSProp) = false ∧
              TyRel k lvl γ fstV (.ty0 cA) ∧
              ∀ (f j : Nat), reqK f + j ≤ k → ∀ (lvl' : Nat) (γ' : SEnv), lvl ≤ lvl' → Extends lvl γ γ' →
                ∀ (aV rV : Val) (a : A) (hA : A = El0 cA),
                  ValRel (reqK f + j) lvl' γ' aV (.ty0 cA) ⟨hA ▸ a⟩ →
                  NbE.applyClosure f Env.empty sndCl aV = .ok rV →
                  TyRel j lvl' γ' rV (.ty0 (cB a))
          | _ => False
      | .neu n =>
          ∃ P : Prop, c = .ty0 (.prop P) ∧ NeuRel k lvl γ n SemTy.sortSProp ⟨P⟩
      | _ => False

/-- Kripke step-indexed semantic neutral relation `NeuRel k lvl γ n c x`:
    neutral `n` deterministically evaluates under `(lvl, γ)` to `x : El c` (always in `Code0`). -/
def NeuRel : Nat → Nat → SEnv → Neutral → (c : SemTy) → El c → Prop
  | 0, _, _, _, _, _ => True
  | k + 1, lvl, γ, n, c, x =>
      match n with
      | .var l => l < lvl ∧ γ l = ⟨c, x⟩ ∧ ∃ c0 : Code0, c = .ty0 c0
      | .app f a =>
          ∃ (ds : Bool) (cA : Code0) (cB : El0 cA → Code0)
              (fn : ULift.{1, 0} (∀ d : El0 cA, El0 (cB d))) (d : El0 cA),
            WF0 (.pi ds (El0 cA) cA (fun y => El0 (cB y)) cB) ∧
            NeuRel k lvl γ f (.ty0 (.pi ds (El0 cA) cA (fun y => El0 (cB y)) cB)) fn ∧
            ValRel k lvl γ a (.ty0 cA) ⟨d⟩ ∧
            (⟨c, x⟩ : Dyn) = ⟨.ty0 (cB d), ⟨fn.down d⟩⟩
      | .fst p =>
          ∃ (fs ss : Bool) (cA : Code0) (cB : El0 cA → Code0)
              (pr : ULift.{1, 0} (Σ d : El0 cA, El0 (cB d))),
            WF0 (.sigma fs ss (El0 cA) cA (fun y => El0 (cB y)) cB) ∧
            NeuRel k lvl γ p (.ty0 (.sigma fs ss (El0 cA) cA (fun y => El0 (cB y)) cB)) pr ∧
            (⟨c, x⟩ : Dyn) = ⟨.ty0 cA, ⟨pr.down.1⟩⟩
      | .snd p =>
          ∃ (fs ss : Bool) (cA : Code0) (cB : El0 cA → Code0)
              (pr : ULift.{1, 0} (Σ d : El0 cA, El0 (cB d))),
            WF0 (.sigma fs ss (El0 cA) cA (fun y => El0 (cB y)) cB) ∧
            NeuRel k lvl γ p (.ty0 (.sigma fs ss (El0 cA) cA (fun y => El0 (cB y)) cB)) pr ∧
            (⟨c, x⟩ : Dyn) = ⟨.ty0 (cB pr.down.1), ⟨pr.down.2⟩⟩
      | _ => False

end

-- ==================== 4. Downward Closure, Kripke Monotonicity & Step-Free Wrappers ====================

/-- Simultaneous downward closure in step-index `k` and Kripke monotonicity in `(lvl, γ)`. -/
theorem rel_mono : ∀ (k2 : Nat),
    (∀ k1 lvl1 lvl2 γ1 γ2 v c x, k1 ≤ k2 → lvl1 ≤ lvl2 → Extends lvl1 γ1 γ2 →
      ValRel k2 lvl1 γ1 v c x → ValRel k1 lvl2 γ2 v c x) ∧
    (∀ k1 lvl1 lvl2 γ1 γ2 v c, k1 ≤ k2 → lvl1 ≤ lvl2 → Extends lvl1 γ1 γ2 →
      TyRel k2 lvl1 γ1 v c → TyRel k1 lvl2 γ2 v c) ∧
    (∀ k1 lvl1 lvl2 γ1 γ2 n c x, k1 ≤ k2 → lvl1 ≤ lvl2 → Extends lvl1 γ1 γ2 →
      NeuRel k2 lvl1 γ1 n c x → NeuRel k1 lvl2 γ2 n c x)
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · intro k1 _ _ _ _ _ _ _ hk _ _ _; cases Nat.le_zero.mp hk; simp [ValRel]
    · intro k1 _ _ _ _ _ _ hk _ _ _; cases Nat.le_zero.mp hk; simp [TyRel]
    · intro k1 _ _ _ _ _ _ _ hk _ _ _; cases Nat.le_zero.mp hk; simp [NeuRel]
  | k + 1 => by
    have ⟨ihV, ihT, ihN⟩ := rel_mono k
    refine ⟨?_, ?_, ?_⟩
    -- 1. ValRel
    · intro k1 lvl1 lvl2 γ1 γ2 v c x hk hlv hext hv
      cases k1 with
      | zero => simp [ValRel]
      | succ k1' =>
        have hk' : k1' ≤ k := Nat.le_of_succ_le_succ hk
        cases c with
        | ty0 c0 =>
          cases c0 with
          | prop _ => simp [ValRel]
          | sortSProp =>
            simp only [ValRel] at hv ⊢
            exact ihT k1' lvl1 lvl2 γ1 γ2 v (.ty0 (.prop x.down)) hk' hlv hext hv
          | pi ds A cA B cB =>
            unfold ValRel at hv ⊢
            cases v with
            | neu n => exact ihN k1' lvl1 lvl2 γ1 γ2 n _ x hk' hlv hext hv
            | lam _ domV cl =>
              refine ⟨ihT k1' lvl1 lvl2 γ1 γ2 domV (.ty0 cA) hk' hlv hext hv.1, ?_⟩
              intro f j hj lvl' γ' hlv' hext' aV rV a hA hB ha happ
              exact hv.2 f j (Nat.le_trans hj hk') lvl' γ' (Nat.le_trans hlv hlv')
                (extends_trans hlv hext hext') aV rV a hA hB ha happ
            | _ => exact hv
          | sigma fs ss A cA B cB =>
            unfold ValRel at hv ⊢
            cases v with
            | neu n => exact ihN k1' lvl1 lvl2 γ1 γ2 n _ x hk' hlv hext hv
            | pair aV bV sigV =>
              rcases hv with ⟨ha, hb, hsig⟩
              refine ⟨fun hA => ihV k1' lvl1 lvl2 γ1 γ2 aV _ _ hk' hlv hext (ha hA),
                      fun hB => ihV k1' lvl1 lvl2 γ1 γ2 bV _ _ hk' hlv hext (hb hB), ?_⟩
              cases sigV with
              | sigma _ _ _ fstV sndCl =>
                rcases hsig with ⟨hf, hs⟩
                refine ⟨ihT k1' lvl1 lvl2 γ1 γ2 fstV _ hk' hlv hext hf, ?_⟩
                intro f j hj lvl' γ' hlv' hext' xV bTyV y hA hx happ
                exact hs f j (Nat.le_trans hj hk') lvl' γ' (Nat.le_trans hlv hlv')
                  (extends_trans hlv hext hext') xV bTyV y hA hx happ
              | _ => exact hsig
            | _ => exact hv
        | sortType0 =>
          unfold ValRel at hv ⊢
          exact ihT k1' lvl1 lvl2 γ1 γ2 v (.ty0 x.1) hk' hlv hext hv
        | pi ds A cA B cB =>
          unfold ValRel at hv ⊢
          cases v with
          | lam _ domV cl =>
            refine ⟨ihT k1' lvl1 lvl2 γ1 γ2 domV (.ty0 cA) hk' hlv hext hv.1, ?_⟩
            intro f j hj lvl' γ' hlv' hext' aV rV a hA hB ha happ
            exact hv.2 f j (Nat.le_trans hj hk') lvl' γ' (Nat.le_trans hlv hlv')
              (extends_trans hlv hext hext') aV rV a hA hB ha happ
          | _ => exact hv
    -- 2. TyRel
    · intro k1 lvl1 lvl2 γ1 γ2 v c hk hlv hext ht
      cases k1 with
      | zero => simp [TyRel]
      | succ k1' =>
        have hk' : k1' ≤ k := Nat.le_of_succ_le_succ hk
        unfold TyRel at ht ⊢
        cases v with
        | unitS => exact ht
        | emptyS => exact ht
        | sort s =>
          cases s with
          | sprop => exact ht
          | type l => cases l <;> exact ht
        | pi _ ds cs domV codCl =>
          cases c with
          | pi ds' A cA _ cB =>
            rcases ht with ⟨h1, h2, h3, hd, hc⟩
            refine ⟨h1, h2, h3, ihT k1' lvl1 lvl2 γ1 γ2 domV (.ty0 cA) hk' hlv hext hd, ?_⟩
            intro f j hj lvl' γ' hlv' hext' aV rV a hA ha happ
            exact hc f j (Nat.le_trans hj hk') lvl' γ' (Nat.le_trans hlv hlv')
              (extends_trans hlv hext hext') aV rV a hA ha happ
          | ty0 c0 =>
            cases c0 with
            | prop P =>
              rcases ht with ⟨hcs, cA, cB, hwfA, hdsP, hd, hc, hiff⟩
              refine ⟨hcs, cA, cB, hwfA, hdsP, ihT k1' lvl1 lvl2 γ1 γ2 domV (.ty0 cA) hk' hlv hext hd, ?_, hiff⟩
              intro f j hj lvl' γ' hlv' hext' aV rV a ha happ
              exact hc f j (Nat.le_trans hj hk') lvl' γ' (Nat.le_trans hlv hlv')
                (extends_trans hlv hext hext') aV rV a ha happ
            | pi ds' A cA _ cB =>
              rcases ht with ⟨h1, h2, h3, hd, hc⟩
              refine ⟨h1, h2, h3, ihT k1' lvl1 lvl2 γ1 γ2 domV (.ty0 cA) hk' hlv hext hd, ?_⟩
              intro f j hj lvl' γ' hlv' hext' aV rV a hA ha happ
              exact hc f j (Nat.le_trans hj hk') lvl' γ' (Nat.le_trans hlv hlv')
                (extends_trans hlv hext hext') aV rV a hA ha happ
            | _ => exact ht
          | _ => exact ht
        | sigma _ fs ss fstV sndCl =>
          cases c with
          | ty0 c0 =>
            cases c0 with
            | prop P =>
              rcases ht with ⟨hfs, hss, PA, PB, hf, hs, hiff⟩
              refine ⟨hfs, hss, PA, PB, ihT k1' lvl1 lvl2 γ1 γ2 fstV (.ty0 (.prop PA)) hk' hlv hext hf, ?_, hiff⟩
              intro f j hj lvl' γ' hlv' hext' aV rV a ha happ
              exact hs f j (Nat.le_trans hj hk') lvl' γ' (Nat.le_trans hlv hlv')
                (extends_trans hlv hext hext') aV rV a ha happ
            | sigma fs' ss' A cA _ cB =>
              rcases ht with ⟨h1, h2, h3, hd, hc⟩
              refine ⟨h1, h2, h3, ihT k1' lvl1 lvl2 γ1 γ2 fstV (.ty0 cA) hk' hlv hext hd, ?_⟩
              intro f j hj lvl' γ' hlv' hext' aV rV a hA ha happ
              exact hc f j (Nat.le_trans hj hk') lvl' γ' (Nat.le_trans hlv hlv')
                (extends_trans hlv hext hext') aV rV a hA ha happ
            | _ => exact ht
          | _ => exact ht
        | neu n =>
          rcases ht with ⟨P, rfl, hn⟩
          exact ⟨P, rfl, ihN k1' lvl1 lvl2 γ1 γ2 n _ _ hk' hlv hext hn⟩
        | _ => exact ht
    -- 3. NeuRel
    · intro k1 lvl1 lvl2 γ1 γ2 n c x hk hlv hext hn
      cases k1 with
      | zero => simp [NeuRel]
      | succ k1' =>
        have hk' : k1' ≤ k := Nat.le_of_succ_le_succ hk
        unfold NeuRel at hn ⊢
        cases n with
        | var l =>
          rcases hn with ⟨hlt, hget, hc0⟩
          exact ⟨Nat.lt_of_lt_of_le hlt hlv, (hext l hlt).trans hget, hc0⟩
        | app f a =>
          rcases hn with ⟨ds, cA, cB, fn, d, hwfPi, hf, ha, heq⟩
          exact ⟨ds, cA, cB, fn, d, hwfPi,
            ihN k1' lvl1 lvl2 γ1 γ2 f (.ty0 (.pi ds (El0 cA) cA (fun y => El0 (cB y)) cB)) fn hk' hlv hext hf,
            ihV k1' lvl1 lvl2 γ1 γ2 a (.ty0 cA) ⟨d⟩ hk' hlv hext ha, heq⟩
        | fst p =>
          rcases hn with ⟨fs, ss, cA, cB, pr, hwfSig, hp, heq⟩
          exact ⟨fs, ss, cA, cB, pr, hwfSig,
            ihN k1' lvl1 lvl2 γ1 γ2 p (.ty0 (.sigma fs ss (El0 cA) cA (fun y => El0 (cB y)) cB)) pr hk' hlv hext hp, heq⟩
        | snd p =>
          rcases hn with ⟨fs, ss, cA, cB, pr, hwfSig, hp, heq⟩
          exact ⟨fs, ss, cA, cB, pr, hwfSig,
            ihN k1' lvl1 lvl2 γ1 γ2 p (.ty0 (.sigma fs ss (El0 cA) cA (fun y => El0 (cB y)) cB)) pr hk' hlv hext hp, heq⟩
        | _ => exact hn

/-- Step-free wrappers (`∀ k, ...`): once proved for all `k`, fuel arithmetic disappears completely
    via `FuelMono`! -/
def ValRelAll (lvl : Nat) (γ : SEnv) (v : Val) (c : SemTy) (x : El c) : Prop :=
  ∀ k : Nat, ValRel k lvl γ v c x

def TyRelAll (lvl : Nat) (γ : SEnv) (v : Val) (c : SemTy) : Prop :=
  ∀ k : Nat, TyRel k lvl γ v c

def NeuRelAll (lvl : Nat) (γ : SEnv) (n : Neutral) (c : SemTy) (x : El c) : Prop :=
  ∀ k : Nat, NeuRel k lvl γ n c x

theorem valRelAll_mono {l1 l2 : Nat} {γ1 γ2 : SEnv} {v : Val} {c : SemTy} {x : El c}
    (hlv : l1 ≤ l2) (hext : Extends l1 γ1 γ2) (h : ValRelAll l1 γ1 v c x) :
    ValRelAll l2 γ2 v c x :=
  fun k => (rel_mono k).1 k l1 l2 γ1 γ2 v c x (Nat.le_refl k) hlv hext (h k)

theorem tyRelAll_mono {l1 l2 : Nat} {γ1 γ2 : SEnv} {v : Val} {c : SemTy}
    (hlv : l1 ≤ l2) (hext : Extends l1 γ1 γ2) (h : TyRelAll l1 γ1 v c) :
    TyRelAll l2 γ2 v c :=
  fun k => (rel_mono k).2.1 k l1 l2 γ1 γ2 v c (Nat.le_refl k) hlv hext (h k)

theorem neuRelAll_mono {l1 l2 : Nat} {γ1 γ2 : SEnv} {n : Neutral} {c : SemTy} {x : El c}
    (hlv : l1 ≤ l2) (hext : Extends l1 γ1 γ2) (h : NeuRelAll l1 γ1 n c x) :
    NeuRelAll l2 γ2 n c x :=
  fun k => (rel_mono k).2.2 k l1 l2 γ1 γ2 n c x (Nat.le_refl k) hlv hext (h k)

/-- Every `NeuRelAll` always lives in `Code0`! -/
theorem neuRelAll_is_ty0 {lvl : Nat} {γ : SEnv} {n : Neutral} {c : SemTy} {x : El c}
    (h : NeuRelAll lvl γ n c x) : ∃ c0 : Code0, c = .ty0 c0 := by
  have h1 := h 1
  unfold NeuRel at h1
  cases n with
  | var _ => exact h1.2.2
  | app _ _ =>
    rcases h1 with ⟨_, _, cB, _, d, _, _, _, heq⟩
    exact ⟨cB d, congrArg Dyn.ty heq⟩
  | fst _ =>
    rcases h1 with ⟨_, _, cA, _, _, _, _, heq⟩
    exact ⟨cA, congrArg Dyn.ty heq⟩
  | snd _ =>
    rcases h1 with ⟨_, _, _, cB, pr, _, _, heq⟩
    exact ⟨cB pr.down.1, congrArg Dyn.ty heq⟩
  | _ => exact False.elim h1

/-- Every well-typed `NeuRelAll` gives a `ValRelAll` at `Val.neu n`! -/
theorem valRelAll_of_neu {lvl : Nat} {γ : SEnv} {n : Neutral} {c : SemTy} {x : El c}
    (h : NeuRelAll lvl γ n c x) : ValRelAll lvl γ (.neu n) c x := by
  rcases neuRelAll_is_ty0 h with ⟨c0, rfl⟩
  intro k
  cases k with
  | zero => simp [ValRel]
  | succ k' =>
    cases c0 with
    | prop _ => simp [ValRel]
    | sortSProp =>
      simp only [ValRel]
      cases k' with
      | zero => simp [TyRel]
      | succ k'' => simp only [TyRel]; exact ⟨x.down, rfl, h k''⟩
    | pi ds A cA B cB =>
      simp only [ValRel]; exact h k'
    | sigma fs ss A cA B cB =>
      simp only [ValRel]; exact h k'

/-- Fresh `Code0` variable `Val.var lvl` satisfies `NeuRelAll` & `ValRelAll` in `(lvl + 1, γ.set lvl ⟨.ty0 c0, x⟩)`. -/
theorem neuRelAll_var_top (lvl : Nat) (γ : SEnv) (c0 : Code0) (x : El (.ty0 c0)) :
    NeuRelAll (lvl + 1) (γ.set lvl ⟨.ty0 c0, x⟩) (.var lvl) (.ty0 c0) x := by
  intro k
  cases k with
  | zero => simp [NeuRel]
  | succ _ => simp only [NeuRel]; exact ⟨Nat.lt_succ_self lvl, SEnv.set_eq γ lvl ⟨.ty0 c0, x⟩, ⟨c0, rfl⟩⟩

theorem valRelAll_var_top (lvl : Nat) (γ : SEnv) (c0 : Code0) (x : El (.ty0 c0)) :
    ValRelAll (lvl + 1) (γ.set lvl ⟨.ty0 c0, x⟩) (Val.var lvl) (.ty0 c0) x :=
  valRelAll_of_neu (neuRelAll_var_top lvl γ c0 x)

/-- Fuel-free `applyClosure` elimination for `TyRelAll` on `.pi`. -/
theorem tyRelAll_pi_apply {lvl lvl' f : Nat} {γ γ' : SEnv} {n : String} {ds cs : USort}
    {domV aV rV : Val} {codCl : Closure} {ds' : Bool} {A : Type 0} {cA : Code0}
    {B : A → Type 1} {cB : A → SemTy} {a : A}
    (hlv : lvl ≤ lvl') (hext : Extends lvl γ γ') (hA : A = El0 cA)
    (ht : TyRelAll lvl γ (.pi n ds cs domV codCl) (.pi ds' A cA B cB))
    (ha : ValRelAll lvl' γ' aV (.ty0 cA) ⟨hA ▸ a⟩)
    (happ : NbE.applyClosure f Env.empty codCl aV = .ok rV) :
    TyRelAll lvl' γ' rV (cB a) := by
  intro k
  have ht1 := ht (reqK f + k + 1)
  simp only [TyRel] at ht1
  exact ht1.2.2.2.2 f k (Nat.le_refl _) lvl' γ' hlv hext aV rV a hA (ha (reqK f + k)) happ

theorem tyRelAll_pi0_apply {lvl lvl' f : Nat} {γ γ' : SEnv} {n : String} {ds cs : USort}
    {domV aV rV : Val} {codCl : Closure} {ds' : Bool} {A : Type 0} {cA : Code0}
    {B : A → Type 0} {cB : A → Code0} {a : A}
    (hlv : lvl ≤ lvl') (hext : Extends lvl γ γ') (hA : A = El0 cA)
    (ht : TyRelAll lvl γ (.pi n ds cs domV codCl) (.ty0 (.pi ds' A cA B cB)))
    (ha : ValRelAll lvl' γ' aV (.ty0 cA) ⟨hA ▸ a⟩)
    (happ : NbE.applyClosure f Env.empty codCl aV = .ok rV) :
    TyRelAll lvl' γ' rV (.ty0 (cB a)) := by
  intro k
  have ht1 := ht (reqK f + k + 1)
  simp only [TyRel] at ht1
  exact ht1.2.2.2.2 f k (Nat.le_refl _) lvl' γ' hlv hext aV rV a hA (ha (reqK f + k)) happ

theorem tyRelAll_sigma0_apply {lvl lvl' f : Nat} {γ γ' : SEnv} {n : String} {fs ss : USort}
    {fstV aV rV : Val} {sndCl : Closure} {fs' ss' : Bool} {A : Type 0} {cA : Code0}
    {B : A → Type 0} {cB : A → Code0} {a : A}
    (hlv : lvl ≤ lvl') (hext : Extends lvl γ γ') (hA : A = El0 cA)
    (ht : TyRelAll lvl γ (.sigma n fs ss fstV sndCl) (.ty0 (.sigma fs' ss' A cA B cB)))
    (ha : ValRelAll lvl' γ' aV (.ty0 cA) ⟨hA ▸ a⟩)
    (happ : NbE.applyClosure f Env.empty sndCl aV = .ok rV) :
    TyRelAll lvl' γ' rV (.ty0 (cB a)) := by
  intro k
  have ht1 := ht (reqK f + k + 1)
  simp only [TyRel] at ht1
  exact ht1.2.2.2.2 f k (Nat.le_refl _) lvl' γ' hlv hext aV rV a hA (ha (reqK f + k)) happ

-- ==================== 5. Soundness of Executable `NbE` Functions (Direct Induction on `fuel`) ====================

private theorem bind_ok_inv {ε α β : Type} {m : Except ε α} {k : α → Except ε β} {b : β}
    (h : (m >>= k) = .ok b) : ∃ a, m = .ok a ∧ k a = .ok b := by
  cases hm : m with
  | error e => simp [hm, bind, Except.bind] at h
  | ok a => simp [hm, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

/-- Any `Code0` type in `SProp` trivially satisfies `ValRel` for any `Val`. -/
theorem valRel_of_isProp0 : ∀ (k lvl : Nat) (γ : SEnv) (v : Val) (c0 : Code0) (x : El (.ty0 c0)),
    c0.isProp = true → ValRel k lvl γ v (.ty0 c0) x
  | 0, _, _, _, _, _, _ => by simp [ValRel]
  | _ + 1, _, _, _, .prop _, _, _ => by simp [ValRel]
  | _ + 1, _, _, _, .sortSProp, _, h => by cases h
  | _ + 1, _, _, _, .pi _ _ _ _ _, _, h => by cases h
  | _ + 1, _, _, _, .sigma _ _ _ _ _ _, _, h => by cases h

/-- Step-bounded `NeuRel` yields `ValRel` at `Val.neu n` (losing 1 step on `sortSProp`). -/
theorem valRel_of_neu_at : ∀ (k lvl : Nat) (γ : SEnv) (n : Neutral) (c0 : Code0) (x : El (.ty0 c0)),
    NeuRel (k + 1) lvl γ n (.ty0 c0) x → ValRel k lvl γ (.neu n) (.ty0 c0) x
  | 0, _, _, _, _, _, _ => by simp [ValRel]
  | _ + 1, _, _, _, .prop _, _, _ => by simp [ValRel]
  | k' + 1, lvl, γ, n, .sortSProp, x, h => by
    unfold ValRel
    cases k' with
    | zero => simp [TyRel]
    | succ k'' =>
      unfold TyRel
      exact ⟨x.down, rfl, (rel_mono (k'' + 3)).2.2 k'' lvl lvl γ γ n SemTy.sortSProp x (by omega) (Nat.le_refl _) (extends_refl _ _) h⟩
  | k' + 1, lvl, γ, n, .pi _ _ _ _ _, x, h => by
    unfold ValRel
    exact (rel_mono (k' + 2)).2.2 k' lvl lvl γ γ n _ x (by omega) (Nat.le_refl _) (extends_refl _ _) h
  | k' + 1, lvl, γ, n, .sigma _ _ _ _ _ _, x, h => by
    unfold ValRel
    exact (rel_mono (k' + 2)).2.2 k' lvl lvl γ γ n _ x (by omega) (Nat.le_refl _) (extends_refl _ _) h

theorem valRel_pi0_def (k lvl : Nat) (γ : SEnv) (v : Val)
    (ds : Bool) (A : Type 0) (cA : Code0) (B : A → Type 0) (cB : A → Code0)
    (fn : El (.ty0 (.pi ds A cA B cB))) :
    ValRel (k + 1) lvl γ v (.ty0 (.pi ds A cA B cB)) fn =
      (match v with
       | .neu n => NeuRel k lvl γ n (.ty0 (.pi ds A cA B cB)) fn
       | .lam _ domV cl =>
           TyRel k lvl γ domV (.ty0 cA) ∧
           ∀ (f j : Nat), reqK f + j ≤ k → ∀ (lvl' : Nat) (γ' : SEnv), lvl ≤ lvl' → Extends lvl γ γ' →
             ∀ (aV rV : Val) (a : A) (hA : A = El0 cA) (hB : B a = El0 (cB a)),
               ValRel (reqK f + j) lvl' γ' aV (.ty0 cA) ⟨hA ▸ a⟩ →
               NbE.applyClosure f Env.empty cl aV = .ok rV →
               ValRel j lvl' γ' rV (.ty0 (cB a)) ⟨hB ▸ fn.down a⟩
       | _ => False) := by
  unfold ValRel; rfl

theorem valRel_sigma0_def (k lvl : Nat) (γ : SEnv) (v : Val)
    (fs ss : Bool) (A : Type 0) (cA : Code0) (B : A → Type 0) (cB : A → Code0)
    (pr : El (.ty0 (.sigma fs ss A cA B cB))) :
    ValRel (k + 1) lvl γ v (.ty0 (.sigma fs ss A cA B cB)) pr =
      (match v with
       | .neu n => NeuRel k lvl γ n (.ty0 (.sigma fs ss A cA B cB)) pr
       | .pair aV bV sigV =>
           (∀ (hA : A = El0 cA), ValRel k lvl γ aV (.ty0 cA) ⟨hA ▸ pr.down.1⟩) ∧
           (∀ (hB : B pr.down.1 = El0 (cB pr.down.1)), ValRel k lvl γ bV (.ty0 (cB pr.down.1)) ⟨hB ▸ pr.down.2⟩) ∧
           (match sigV with
            | .sigma _ _ _ fstV sndCl =>
                TyRel k lvl γ fstV (.ty0 cA) ∧
                ∀ (f j : Nat), reqK f + j ≤ k → ∀ (lvl' : Nat) (γ' : SEnv), lvl ≤ lvl' → Extends lvl γ γ' →
                  ∀ (xV bTyV : Val) (x : A) (hA : A = El0 cA),
                    ValRel (reqK f + j) lvl' γ' xV (.ty0 cA) ⟨hA ▸ x⟩ →
                    NbE.applyClosure f Env.empty sndCl xV = .ok bTyV →
                    TyRel j lvl' γ' bTyV (.ty0 (cB x))
            | _ => False)
       | _ => False) := by
  unfold ValRel; rfl

private theorem eq_of_cast_eq {α β : Type u} (h : α = β) {x y : α} (heq : (h ▸ x) = (h ▸ y)) : x = y := by
  subst h; exact heq

private theorem cast_cast_symm {α β : Type u} (h1 h2 : α = β) (x : β) : h1 ▸ (h2.symm ▸ x) = x := by
  subst h1; rfl

private theorem valRel_zero (lvl : Nat) (γ : SEnv) (v : Val) (c : SemTy) (x : El c) :
    ValRel 0 lvl γ v c x := by
  simp [ValRel]

private theorem dyn_val_eq {c : SemTy} {x1 x2 : El c} (h : (⟨c, x1⟩ : Dyn) = ⟨c, x2⟩) : x1 = x2 := by
  cases h; rfl

private theorem code0_pi_inj_dom {ds1 ds2 : Bool}
    {A1 A2 : Type 0} {cA1 cA2 : Code0} {B1 : A1 → Type 0} {cB1 : A1 → Code0}
    {B2 : A2 → Type 0} {cB2 : A2 → Code0}
    (h : Code0.pi ds1 A1 cA1 B1 cB1 = Code0.pi ds2 A2 cA2 B2 cB2) :
    ds1 = ds2 ∧ cA1 = cA2 := by
  injection h with h1 _ h3 _ _
  exact ⟨h1, h3⟩

private theorem code0_pi_inj_cod {ds : Bool} {cA : Code0}
    {cB1 cB2 : El0 cA → Code0}
    (h : Code0.pi ds (El0 cA) cA (fun y => El0 (cB1 y)) cB1 =
         Code0.pi ds (El0 cA) cA (fun y => El0 (cB2 y)) cB2) :
    cB1 = cB2 := by
  injection h with _ _ _ _ h5

private theorem code0_sigma_inj_dom {fs1 ss1 fs2 ss2 : Bool}
    {A1 A2 : Type 0} {cA1 cA2 : Code0} {B1 : A1 → Type 0} {cB1 : A1 → Code0}
    {B2 : A2 → Type 0} {cB2 : A2 → Code0}
    (h : Code0.sigma fs1 ss1 A1 cA1 B1 cB1 = Code0.sigma fs2 ss2 A2 cA2 B2 cB2) :
    fs1 = fs2 ∧ ss1 = ss2 ∧ cA1 = cA2 := by
  injection h with h1 h2 _ h4 _ _
  exact ⟨h1, h2, h4⟩

private theorem code0_sigma_inj_cod {fs ss : Bool} {cA : Code0}
    {cB1 cB2 : El0 cA → Code0}
    (h : Code0.sigma fs ss (El0 cA) cA (fun y => El0 (cB1 y)) cB1 =
         Code0.sigma fs ss (El0 cA) cA (fun y => El0 (cB2 y)) cB2) :
    cB1 = cB2 := by
  injection h with _ _ _ _ _ h6

private theorem neuRel_app_mk (k lvl : Nat) (γ : SEnv) (f : Neutral) (a : Val) (c : SemTy) (x : El c)
    (h : ∃ (ds : Bool) (cA : Code0) (cB : El0 cA → Code0)
        (fn : ULift.{1, 0} (∀ d : El0 cA, El0 (cB d))) (d : El0 cA),
      WF0 (.pi ds (El0 cA) cA (fun y => El0 (cB y)) cB) ∧
      NeuRel k lvl γ f (.ty0 (.pi ds (El0 cA) cA (fun y => El0 (cB y)) cB)) fn ∧
      ValRel k lvl γ a (.ty0 cA) ⟨d⟩ ∧
      (⟨c, x⟩ : Dyn) = ⟨.ty0 (cB d), ⟨fn.down d⟩⟩) :
    NeuRel (k + 1) lvl γ (.app f a) c x := by
  simp only [NeuRel]; exact h

private theorem neuRel_fst_mk (k lvl : Nat) (γ : SEnv) (p : Neutral) (c : SemTy) (x : El c)
    (h : ∃ (fs ss : Bool) (cA : Code0) (cB : El0 cA → Code0)
        (pr : ULift.{1, 0} (Σ d : El0 cA, El0 (cB d))),
      WF0 (.sigma fs ss (El0 cA) cA (fun y => El0 (cB y)) cB) ∧
      NeuRel k lvl γ p (.ty0 (.sigma fs ss (El0 cA) cA (fun y => El0 (cB y)) cB)) pr ∧
      (⟨c, x⟩ : Dyn) = ⟨.ty0 cA, ⟨pr.down.1⟩⟩) :
    NeuRel (k + 1) lvl γ (.fst p) c x := by
  simp only [NeuRel]; exact h

private theorem neuRel_snd_mk (k lvl : Nat) (γ : SEnv) (p : Neutral) (c : SemTy) (x : El c)
    (h : ∃ (fs ss : Bool) (cA : Code0) (cB : El0 cA → Code0)
        (pr : ULift.{1, 0} (Σ d : El0 cA, El0 (cB d))),
      WF0 (.sigma fs ss (El0 cA) cA (fun y => El0 (cB y)) cB) ∧
      NeuRel k lvl γ p (.ty0 (.sigma fs ss (El0 cA) cA (fun y => El0 (cB y)) cB)) pr ∧
      (⟨c, x⟩ : Dyn) = ⟨.ty0 (cB pr.down.1), ⟨pr.down.2⟩⟩) :
    NeuRel (k + 1) lvl γ (.snd p) c x := by
  simp only [NeuRel]; exact h

/-- `NbE.apply` soundness at fuel `f` and output step `j` on `Code0` function types. -/
theorem valRel_apply0 {f j lvl : Nat} {γ : SEnv} {fnV aV rV : Val}
    {ds : Bool} {A : Type 0} {cA : Code0} {B : A → Type 0} {cB : A → Code0}
    {fn : El (.ty0 (.pi ds A cA B cB))} {a : A}
    (hwf : WF0 (.pi ds A cA B cB))
    (hA : A = El0 cA) (hB : B a = El0 (cB a))
    (hfn : ValRel (reqK f + j + 1) lvl γ fnV (.ty0 (.pi ds A cA B cB)) fn)
    (ha : ValRel (reqK f + j) lvl γ aV (.ty0 cA) ⟨hA ▸ a⟩)
    (happ : NbE.apply f Env.empty fnV aV = .ok rV) :
    ValRel j lvl γ rV (.ty0 (cB a)) ⟨hB ▸ fn.down a⟩ := by
  rcases hwf with ⟨_, hwfA, hdsP, hwfB⟩
  rw [valRel_pi0_def] at hfn
  cases f with
  | zero => simp [NbE.apply] at happ
  | succ f' =>
    cases fnV with
    | lam _ _ cl =>
      simp only [NbE.apply] at happ
      have hle : reqK f' + j ≤ reqK (f' + 1) + j := by simp only [reqK]; omega
      have ha' := (rel_mono (reqK (f' + 1) + j)).1 (reqK f' + j) lvl lvl γ γ aV (.ty0 cA) ⟨hA ▸ a⟩
        hle (Nat.le_refl _) (extends_refl _ _) ha
      exact hfn.2 f' j hle lvl γ (Nat.le_refl lvl) (extends_refl lvl γ) aV rV a hA hB ha' happ
    | neu n =>
      simp only [NbE.apply, Except.ok.injEq] at happ
      subst happ
      apply valRel_of_neu_at j lvl γ (.app n aV) (cB a) ⟨hB ▸ fn.down a⟩
      subst hA
      have hBeq : B = fun y => El0 (cB y) := funext fun y => (hwfB y).1
      subst hBeq
      have hge : j ≤ reqK (f' + 1) + j := by omega
      exact neuRel_app_mk j lvl γ n aV (.ty0 (cB a)) ⟨fn.down a⟩
        ⟨ds, cA, cB, fn, a, ⟨rfl, hwfA, hdsP, fun y => ⟨rfl, (hwfB y).2.1, (hwfB y).2.2⟩⟩,
          (rel_mono (reqK (f' + 1) + j)).2.2 j lvl lvl γ γ n (.ty0 (.pi ds (El0 cA) cA (fun y => El0 (cB y)) cB)) fn hge (Nat.le_refl _) (extends_refl _ _) hfn,
          (rel_mono (reqK (f' + 1) + j)).1 j lvl lvl γ γ aV (.ty0 cA) ⟨a⟩ hge (Nat.le_refl _) (extends_refl _ _) ha,
          rfl⟩
    | _ => exact False.elim hfn

/-- `NbE.projFst` soundness at step `k` on `Code0` Sigma types. -/
theorem valRel_projFst0 {k lvl : Nat} {γ : SEnv} {pV fv : Val}
    {fs ss : Bool} {A : Type 0} {cA : Code0} {B : A → Type 0} {cB : A → Code0}
    {pr : El (.ty0 (.sigma fs ss A cA B cB))}
    (hwf : WF0 (.sigma fs ss A cA B cB))
    (hA : A = El0 cA)
    (hp : ValRel (k + 2) lvl γ pV (.ty0 (.sigma fs ss A cA B cB)) pr)
    (hpf : NbE.projFst pV = .ok fv) :
    ValRel k lvl γ fv (.ty0 cA) ⟨hA ▸ pr.down.1⟩ := by
  rcases hwf with ⟨hfsF, _, hwfA, hfsP, hwfB⟩
  rw [show k + 2 = (k + 1) + 1 from rfl, valRel_sigma0_def] at hp
  cases pV with
  | pair aV bV sigV =>
    simp only [NbE.projFst, Except.ok.injEq] at hpf
    subst hpf
    exact (rel_mono (k + 1)).1 k lvl lvl γ γ aV _ _ (Nat.le_succ k) (Nat.le_refl _) (extends_refl _ _) (hp.1 hA)
  | neu n =>
    simp only [NbE.projFst, Except.ok.injEq] at hpf
    subst hpf
    apply valRel_of_neu_at k lvl γ (.fst n) cA ⟨hA ▸ pr.down.1⟩
    subst hA
    have hBeq : B = fun y => El0 (cB y) := funext fun y => (hwfB y).1
    subst hBeq
    exact neuRel_fst_mk k lvl γ n (.ty0 cA) ⟨pr.down.1⟩
      ⟨fs, ss, cA, cB, pr, ⟨hfsF, rfl, hwfA, hfsP, fun y => ⟨rfl, (hwfB y).2.1, (hwfB y).2.2⟩⟩,
        (rel_mono (k + 1)).2.2 k lvl lvl γ γ n _ pr (Nat.le_succ k) (Nat.le_refl _) (extends_refl _ _) hp,
        rfl⟩
  | _ => exact False.elim hp

/-- `NbE.projSnd` soundness at step `k` on `Code0` Sigma types. -/
theorem valRel_projSnd0 {k lvl : Nat} {γ : SEnv} {pV sv : Val}
    {fs ss : Bool} {A : Type 0} {cA : Code0} {B : A → Type 0} {cB : A → Code0}
    {pr : El (.ty0 (.sigma fs ss A cA B cB))}
    (hwf : WF0 (.sigma fs ss A cA B cB))
    (hB : B pr.down.1 = El0 (cB pr.down.1))
    (hp : ValRel (k + 2) lvl γ pV (.ty0 (.sigma fs ss A cA B cB)) pr)
    (hps : NbE.projSnd pV = .ok sv) :
    ValRel k lvl γ sv (.ty0 (cB pr.down.1)) ⟨hB ▸ pr.down.2⟩ := by
  rcases hwf with ⟨hfsF, hA, hwfA, hfsP, hwfB⟩
  rw [show k + 2 = (k + 1) + 1 from rfl, valRel_sigma0_def] at hp
  cases pV with
  | pair aV bV sigV =>
    simp only [NbE.projSnd, Except.ok.injEq] at hps
    subst hps
    exact (rel_mono (k + 1)).1 k lvl lvl γ γ bV _ _ (Nat.le_succ k) (Nat.le_refl _) (extends_refl _ _) (hp.2.1 hB)
  | neu n =>
    simp only [NbE.projSnd, Except.ok.injEq] at hps
    subst hps
    apply valRel_of_neu_at k lvl γ (.snd n) (cB pr.down.1) ⟨hB ▸ pr.down.2⟩
    subst hA
    have hBeq : B = fun y => El0 (cB y) := funext fun y => (hwfB y).1
    subst hBeq
    exact neuRel_snd_mk k lvl γ n (.ty0 (cB pr.down.1)) ⟨pr.down.2⟩
      ⟨fs, ss, cA, cB, pr, ⟨hfsF, rfl, hwfA, hfsP, fun y => ⟨rfl, (hwfB y).2.1, (hwfB y).2.2⟩⟩,
        (rel_mono (k + 1)).2.2 k lvl lvl γ γ n _ pr (Nat.le_succ k) (Nat.le_refl _) (extends_refl _ _) hp,
        rfl⟩
  | _ => exact False.elim hp

/-- Semantic correspondence between `varTypes : List Val` and Kripke world `(lvl, γ)` at step `k`. -/
def VarTypesMatchAt (k lvl : Nat) (γ : SEnv) (vt : List Val) : Prop :=
  vt.length = lvl ∧
  ∀ l : Nat, l < lvl →
    ∃ tyV c0, vt[l]? = some tyV ∧ (γ l).ty = .ty0 c0 ∧ WF0 c0 ∧ TyRel k lvl γ tyV (.ty0 c0)

theorem varTypesMatchAt_mono {k1 k2 lvl1 lvl2 : Nat} {γ1 γ2 : SEnv} {vt : List Val}
    (hk : k1 ≤ k2) (hlv : lvl1 = lvl2) (hext : Extends lvl1 γ1 γ2)
    (h : VarTypesMatchAt k2 lvl1 γ1 vt) : VarTypesMatchAt k1 lvl2 γ2 vt := by
  subst hlv
  refine ⟨h.1, fun l hl => ?_⟩
  rcases h.2 l hl with ⟨tyV, c0, hget, hty, hwf, ht⟩
  refine ⟨tyV, c0, hget, by rw [hext l hl]; exact hty, hwf,
    (rel_mono k2).2.1 k1 lvl1 lvl1 γ1 γ2 tyV (.ty0 c0) hk (Nat.le_refl _) hext ht⟩

theorem varTypesMatchAt_push {k lvl : Nat} {γ : SEnv} {vt : List Val}
    {domV : Val} {c0 : Code0} (x : El (.ty0 c0))
    (hvt : VarTypesMatchAt k lvl γ vt) (hwf : WF0 c0) (hdom : TyRel k lvl γ domV (.ty0 c0)) :
    VarTypesMatchAt k (lvl + 1) (γ.set lvl ⟨.ty0 c0, x⟩) (vt ++ [domV]) := by
  have hlen : vt.length = lvl := hvt.1
  refine ⟨by simp [hlen], fun l hl => ?_⟩
  by_cases hlt : l < lvl
  · rcases hvt.2 l hlt with ⟨tyV, c0', hget, hty, hwf', ht⟩
    refine ⟨tyV, c0', ?_, by rw [SEnv.set_ne γ _ (Nat.ne_of_lt hlt)]; exact hty, hwf',
      (rel_mono k).2.1 k lvl (lvl + 1) γ (γ.set lvl ⟨.ty0 c0, x⟩) tyV (.ty0 c0')
        (Nat.le_refl k) (Nat.le_succ lvl) (extends_set_top lvl γ _) ht⟩
    rw [List.getElem?_append_left (by omega)]
    exact hget
  · have heq : l = lvl := by omega
    refine ⟨domV, c0, ?_, by rw [heq, SEnv.set_eq], hwf,
      (rel_mono k).2.1 k lvl (lvl + 1) γ (γ.set lvl ⟨.ty0 c0, x⟩) domV (.ty0 c0)
        (Nat.le_refl k) (Nat.le_succ lvl) (extends_set_top lvl γ _) hdom⟩
    rw [heq, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    rfl

/-- Semantic subtyping `SemSub A B`: coercion `El A → El B` preserving `ValRel k` at every step `k`. -/
def SemSub (A B : SemTy) : Prop :=
  ∃ coe : El A → El B,
    ∀ (k lvl : Nat) (γ : SEnv) (v : Val) (x : El A),
      ValRel k lvl γ v A x → ValRel k lvl γ v B (coe x)

theorem semSub_refl (A : SemTy) : SemSub A A :=
  ⟨id, fun _ _ _ _ _ h => h⟩

theorem semSub_trans {A B C : SemTy} (h1 : SemSub A B) (h2 : SemSub B C) : SemSub A C := by
  rcases h1 with ⟨f1, hf1⟩
  rcases h2 with ⟨f2, hf2⟩
  exact ⟨f2 ∘ f1, fun k lvl γ v x hx => hf2 k lvl γ v (f1 x) (hf1 k lvl γ v x hx)⟩

theorem semSub_valRelAll {A B : SemTy} (h : SemSub A B) :
    ∃ coe : El A → El B,
      ∀ (lvl : Nat) (γ : SEnv) (v : Val) (x : El A),
        ValRelAll lvl γ v A x → ValRelAll lvl γ v B (coe x) := by
  rcases h with ⟨coe, hcoe⟩
  exact ⟨coe, fun lvl γ v x hx k => hcoe k lvl γ v x (hx k)⟩

/-- Helper: `Code0.pi` structural equality from equal domain & pointwise-equal codomain. -/
private theorem code0_pi_eq {ds1 ds2 : Bool}
    {A1 A2 : Type 0} {cA1 cA2 : Code0} {B1 : A1 → Type 0} {cB1 : A1 → Code0}
    {B2 : A2 → Type 0} {cB2 : A2 → Code0}
    (hds : ds1 = ds2) (hcA : cA1 = cA2)
    (hA1 : A1 = El0 cA1) (hA2 : A2 = El0 cA2)
    (hB1 : ∀ a : A1, B1 a = El0 (cB1 a)) (hB2 : ∀ a : A2, B2 a = El0 (cB2 a))
    (hcB : ∀ (a : El0 cA1), cB1 (hA1.symm ▸ a) = cB2 ((hA2.trans (congrArg El0 hcA.symm)).symm ▸ a)) :
    Code0.pi ds1 A1 cA1 B1 cB1 = Code0.pi ds2 A2 cA2 B2 cB2 := by
  subst hds; subst hcA; subst hA1; subst hA2
  have hcBeq : cB1 = cB2 := funext hcB
  subst hcBeq
  have hBeq : B1 = B2 := funext fun a => (hB1 a).trans (hB2 a).symm
  subst hBeq
  rfl

private theorem code0_sigma_eq {fs1 fs2 ss1 ss2 : Bool}
    {A1 A2 : Type 0} {cA1 cA2 : Code0} {B1 : A1 → Type 0} {cB1 : A1 → Code0}
    {B2 : A2 → Type 0} {cB2 : A2 → Code0}
    (hfs : fs1 = fs2) (hss : ss1 = ss2) (hcA : cA1 = cA2)
    (hA1 : A1 = El0 cA1) (hA2 : A2 = El0 cA2)
    (hB1 : ∀ a : A1, B1 a = El0 (cB1 a)) (hB2 : ∀ a : A2, B2 a = El0 (cB2 a))
    (hcB : ∀ (a : El0 cA1), cB1 (hA1.symm ▸ a) = cB2 ((hA2.trans (congrArg El0 hcA.symm)).symm ▸ a)) :
    Code0.sigma fs1 ss1 A1 cA1 B1 cB1 = Code0.sigma fs2 ss2 A2 cA2 B2 cB2 := by
  subst hfs; subst hss; subst hcA; subst hA1; subst hA2
  have hcBeq : cB1 = cB2 := funext hcB
  subst hcBeq
  have hBeq : B1 = B2 := funext fun a => (hB1 a).trans (hB2 a).symm
  subst hBeq
  rfl

/-- Mutual soundness invariant at NbE fuel `f` for `inferNeutralTy`, `isSPropType`,
    `convNeutral`, `convVal` (on `Code0` types, `SemTy ≤ Code0` types, and `Code0` values),
    and `convTyped`. -/
def NbESoundAt (f : Nat) : Prop :=
  -- 1. inferNeutralTy
  (∀ k lvl γ vt n c x tyV,
    reqK f ≤ k → VarTypesMatchAt k lvl γ vt →
    WF c → NeuRel k lvl γ n c x →
    NbE.inferNeutralTy f Env.empty vt n = .ok (some tyV) →
    TyRel (k - reqK f) lvl γ tyV c) ∧
  -- 2. isSPropType
  (∀ k lvl γ vt tyV c,
    reqK f ≤ k → VarTypesMatchAt k lvl γ vt →
    WF c → TyRel k lvl γ tyV c →
    NbE.isSPropType f Env.empty vt tyV = .ok true →
    c.isProp = true) ∧
  -- 3. convNeutral
  (∀ k lvl γ vt n1 n2 c1 x1 c2 x2,
    reqK f ≤ k → VarTypesMatchAt k lvl γ vt →
    WF c1 → WF c2 →
    NeuRel k lvl γ n1 c1 x1 → NeuRel k lvl γ n2 c2 x2 →
    NbE.convNeutral f Env.empty lvl vt n1 n2 = .ok true →
    (⟨c1, x1⟩ : Dyn) = ⟨c2, x2⟩) ∧
  -- 4. convVal on `Code0` types (`c1 = c2`)
  (∀ k lvl γ vt v1 v2 c1 c2 allowCumul,
    reqK f ≤ k → VarTypesMatchAt k lvl γ vt →
    WF0 c1 → WF0 c2 →
    TyRel k lvl γ v1 (.ty0 c1) → TyRel k lvl γ v2 (.ty0 c2) →
    NbE.convVal f Env.empty lvl vt v1 v2 allowCumul = .ok true →
    c1 = c2) ∧
  -- 5. convVal on `SemTy ≤ Code0` types (`SemSub c1 (.ty0 c2)`)
  (∀ k lvl γ vt v1 v2 c1 c2 allowCumul,
    reqK f ≤ k → VarTypesMatchAt k lvl γ vt →
    WF c1 → WF0 c2 →
    TyRel k lvl γ v1 c1 → TyRel k lvl γ v2 (.ty0 c2) →
    NbE.convVal f Env.empty lvl vt v1 v2 allowCumul = .ok true →
    SemSub c1 (.ty0 c2)) ∧
  -- 6. convVal on `Code0` values (`allowCumul = false`, `x1 = x2`)
  (∀ k lvl γ vt c0 v1 v2 x1 x2,
    reqK f + 1 ≤ k → VarTypesMatchAt k lvl γ vt →
    WF0 c0 →
    ValRel k lvl γ v1 (.ty0 c0) x1 → ValRel k lvl γ v2 (.ty0 c0) x2 →
    NbE.convVal f Env.empty lvl vt v1 v2 false = .ok true →
    x1 = x2) ∧
  -- 7. convTyped on `Code0` values (`x1 = x2`)
  (∀ k lvl γ vt tyV c0 v1 v2 x1 x2,
    reqK f + 2 ≤ k → VarTypesMatchAt k lvl γ vt →
    WF0 c0 → TyRel k lvl γ tyV (.ty0 c0) →
    ValRel k lvl γ v1 (.ty0 c0) x1 → ValRel k lvl γ v2 (.ty0 c0) x2 →
    NbE.convTyped f Env.empty lvl vt tyV v1 v2 = .ok true →
    x1 = x2)

/-- Helper: unpack `TyRel (k + 1)` on `.pi` into `.ty0 (.pi ...)` cleanly. -/
private theorem tyRel_pi_ty0_def (k lvl : Nat) (γ : SEnv) (n : String) (ds cs : USort)
    (domV : Val) (codCl : Closure) (ds' : Bool) (A : Type 0) (cA : Code0)
    (B : A → Type 0) (cB : A → Code0) :
    TyRel (k + 1) lvl γ (.pi n ds cs domV codCl) (.ty0 (.pi ds' A cA B cB)) =
      (ds' = ds.isSProp ∧ cs.isSProp = false ∧ cs.leq (.type .zero) = true ∧ TyRel k lvl γ domV (.ty0 cA) ∧
       ∀ (f j : Nat), reqK f + j ≤ k → ∀ (lvl' : Nat) (γ' : SEnv), lvl ≤ lvl' → Extends lvl γ γ' →
         ∀ (aV rV : Val) (a : A) (hA : A = El0 cA),
           ValRel (reqK f + j) lvl' γ' aV (.ty0 cA) ⟨hA ▸ a⟩ →
           NbE.applyClosure f Env.empty codCl aV = .ok rV →
           TyRel j lvl' γ' rV (.ty0 (cB a))) := by
  simp only [TyRel]

private theorem tyRel_pi_sem_def (k lvl : Nat) (γ : SEnv) (n : String) (ds cs : USort)
    (domV : Val) (codCl : Closure) (ds' : Bool) (A : Type 0) (cA : Code0)
    (B : A → Type 1) (cB : A → SemTy) :
    TyRel (k + 1) lvl γ (.pi n ds cs domV codCl) (.pi ds' A cA B cB) =
      (ds' = ds.isSProp ∧ cs.isSProp = false ∧ cs.leq (.type .zero) = false ∧ TyRel k lvl γ domV (.ty0 cA) ∧
       ∀ (f j : Nat), reqK f + j ≤ k → ∀ (lvl' : Nat) (γ' : SEnv), lvl ≤ lvl' → Extends lvl γ γ' →
         ∀ (aV rV : Val) (a : A) (hA : A = El0 cA),
           ValRel (reqK f + j) lvl' γ' aV (.ty0 cA) ⟨hA ▸ a⟩ →
           NbE.applyClosure f Env.empty codCl aV = .ok rV →
           TyRel j lvl' γ' rV (cB a)) := by
  simp only [TyRel]

private theorem tyRel_sigma_ty0_def (k lvl : Nat) (γ : SEnv) (n : String) (fs ss : USort)
    (fstV : Val) (sndCl : Closure) (fs' ss' : Bool) (A : Type 0) (cA : Code0)
    (B : A → Type 0) (cB : A → Code0) :
    TyRel (k + 1) lvl γ (.sigma n fs ss fstV sndCl) (.ty0 (.sigma fs' ss' A cA B cB)) =
      (fs' = fs.isSProp ∧ ss' = ss.isSProp ∧ (fs.isSProp && ss.isSProp) = false ∧ TyRel k lvl γ fstV (.ty0 cA) ∧
       ∀ (f j : Nat), reqK f + j ≤ k → ∀ (lvl' : Nat) (γ' : SEnv), lvl ≤ lvl' → Extends lvl γ γ' →
         ∀ (aV rV : Val) (a : A) (hA : A = El0 cA),
           ValRel (reqK f + j) lvl' γ' aV (.ty0 cA) ⟨hA ▸ a⟩ →
           NbE.applyClosure f Env.empty sndCl aV = .ok rV →
           TyRel j lvl' γ' rV (.ty0 (cB a))) := by
  simp only [TyRel]

/-- Helper: `USort.leq` or `==` into `.sprop` forces `.sprop`. -/
private theorem usort_to_sprop_eq {s : USort} {b : Bool}
    (h : (if b then s.leq .sprop else s == .sprop) = true) : s = .sprop := by
  cases s with
  | sprop => rfl
  | type _ => cases b <;> simp [USort.leq, BEq.beq, USort.eqv] at h

/-- **THEOREM (Unconditional Soundness of Executable `NbE` Conversion & Neutral Inference)**:
    Directly over `Aletheia.NbE.{inferNeutralTy, isSPropType, convNeutral, convVal, convTyped}`
    by induction on `fuel`! -/
theorem nbe_sound : ∀ f : Nat, NbESoundAt f
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ _ h; simp [NbE.inferNeutralTy] at h
    · intro _ _ _ _ _ _ _ _ _ _ h; simp [NbE.isSPropType] at h
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp [NbE.convNeutral] at h
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp [NbE.convVal] at h
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp [NbE.convVal] at h
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp [NbE.convVal] at h
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp [NbE.convTyped] at h
  | f + 1 => by
    have ⟨ihInf, ihSP, ihNeu, ihTy0, ihSub, ihVal, ihCT⟩ := nbe_sound f
    -- Clause 1: inferNeutralTy at f + 1
    have hInf : ∀ k lvl γ vt n c x tyV,
        reqK (f + 1) ≤ k → VarTypesMatchAt k lvl γ vt →
        WF c → NeuRel k lvl γ n c x →
        NbE.inferNeutralTy (f + 1) Env.empty vt n = .ok (some tyV) →
        TyRel (k - reqK (f + 1)) lvl γ tyV c := by
      intro k lvl γ vt n c x tyV hk hvt hwf hneu h
      cases hk0 : k with
      | zero => simp [reqK] at hk; omega
      | succ k' =>
        subst hk0
        have hk' : reqK f ≤ k' := by simp [reqK] at hk; omega
        unfold NbE.inferNeutralTy at h
        unfold NeuRel at hneu
        cases n with
        | var l =>
          rcases hneu with ⟨hlt, hget, _⟩
          simp only [Except.ok.injEq] at h
          rcases hvt.2 l hlt with ⟨tyV', c0, hgetV, hty, _, htr⟩
          rw [hgetV] at h; cases h
          have hceq : c = .ty0 c0 := (congrArg Dyn.ty hget).symm.trans hty
          subst hceq
          exact (rel_mono (k' + 1)).2.1 (k' + 1 - reqK (f + 1)) lvl lvl γ γ tyV (.ty0 c0)
            (by omega) (Nat.le_refl _) (extends_refl _ _) htr
        | app fn a =>
          rcases hneu with ⟨ds, cA, cB, fnVal, d, hwfPi, hfn, ha, heq⟩
          rcases bind_ok_inv h with ⟨optTy, hinfF, h1⟩
          cases optTy with
          | none => cases h1
          | some fnTyV =>
            cases fnTyV with
            | pi name ds' cs' domV codCl =>
              rcases bind_ok_inv h1 with ⟨rV, happ, h2⟩
              cases h2
              have hvt' := varTypesMatchAt_mono (Nat.le_succ k') rfl (extends_refl lvl γ) hvt
              have htyF := ihInf k' lvl γ vt fn (.ty0 (.pi ds (El0 cA) cA (fun y => El0 (cB y)) cB)) fnVal (.pi name ds' cs' domV codCl) hk' hvt' hwfPi hfn hinfF
              have hceq : c = .ty0 (cB d) := congrArg Dyn.ty heq
              subst hceq
              let jOut := k' + 1 - reqK (f + 1)
              have hjle : reqK f + jOut + 1 ≤ k' - reqK f := by simp [jOut, reqK] at hk ⊢; omega
              have htyF' := (rel_mono (k' - reqK f)).2.1 (reqK f + jOut + 1) lvl lvl γ γ _ _
                hjle (Nat.le_refl _) (extends_refl _ _) htyF
              rw [tyRel_pi_ty0_def] at htyF'
              have ha' := (rel_mono k').1 (reqK f + jOut) lvl lvl γ γ a (.ty0 cA) ⟨d⟩
                (by simp [jOut, reqK] at hk ⊢; omega) (Nat.le_refl _) (extends_refl _ _) ha
              exact htyF'.2.2.2.2 f jOut (Nat.le_refl _) lvl γ (Nat.le_refl _)
                (extends_refl _ _) a tyV d rfl ha' happ
            | _ => cases h1
        | fst p =>
          rcases hneu with ⟨fs, ss, cA, cB, pr, hwfSig, hp, heq⟩
          rcases bind_ok_inv h with ⟨optTy, hinfP, h1⟩
          cases optTy with
          | none => cases h1
          | some pTyV =>
            cases pTyV with
            | sigma name fs' ss' fstV sndCl =>
              simp only [Except.ok.injEq, Option.some.injEq] at h1
              subst h1
              have hvt' := varTypesMatchAt_mono (Nat.le_succ k') rfl (extends_refl lvl γ) hvt
              have htyP := ihInf k' lvl γ vt p (.ty0 (.sigma fs ss (El0 cA) cA (fun y => El0 (cB y)) cB)) pr (.sigma name fs' ss' fstV sndCl) hk' hvt' hwfSig hp hinfP
              have hceq : c = .ty0 cA := congrArg Dyn.ty heq
              subst hceq
              have hjle : k' + 1 - reqK (f + 1) + 1 ≤ k' - reqK f := by simp [reqK] at hk ⊢; omega
              have htyP' := (rel_mono (k' - reqK f)).2.1 (k' + 1 - reqK (f + 1) + 1) lvl lvl γ γ _ _
                hjle (Nat.le_refl _) (extends_refl _ _) htyP
              rw [tyRel_sigma_ty0_def] at htyP'
              exact htyP'.2.2.2.1
            | _ => cases h1
        | snd p =>
          rcases hneu with ⟨fs, ss, cA, cB, pr, hwfSig, hp, heq⟩
          rcases bind_ok_inv h with ⟨optTy, hinfP, h1⟩
          cases optTy with
          | none => cases h1
          | some pTyV =>
            cases pTyV with
            | sigma name fs' ss' fstV sndCl =>
              rcases bind_ok_inv h1 with ⟨rV, happ, h2⟩
              cases h2
              have hvt' := varTypesMatchAt_mono (Nat.le_succ k') rfl (extends_refl lvl γ) hvt
              have htyP := ihInf k' lvl γ vt p (.ty0 (.sigma fs ss (El0 cA) cA (fun y => El0 (cB y)) cB)) pr (.sigma name fs' ss' fstV sndCl) hk' hvt' hwfSig hp hinfP
              have hceq : c = .ty0 (cB pr.down.1) := congrArg Dyn.ty heq
              subst hceq
              let jOut := k' + 1 - reqK (f + 1)
              have hjle : reqK f + jOut + 1 ≤ k' - reqK f := by simp [jOut, reqK] at hk ⊢; omega
              have htyP' := (rel_mono (k' - reqK f)).2.1 (reqK f + jOut + 1) lvl lvl γ γ _ _
                hjle (Nat.le_refl _) (extends_refl _ _) htyP
              rw [tyRel_sigma_ty0_def] at htyP'
              have hfstNeu : NeuRel (reqK f + jOut + 1) lvl γ (.fst p) (.ty0 cA) ⟨pr.down.1⟩ :=
                neuRel_fst_mk (reqK f + jOut) lvl γ p (.ty0 cA) ⟨pr.down.1⟩
                  ⟨fs, ss, cA, cB, pr, hwfSig,
                    (rel_mono k').2.2 (reqK f + jOut) lvl lvl γ γ p
                      (.ty0 (.sigma fs ss (El0 cA) cA (fun y => El0 (cB y)) cB)) pr
                      (by simp [jOut, reqK] at hk ⊢; omega) (Nat.le_refl _) (extends_refl _ _) hp, rfl⟩
              have hfstVal := valRel_of_neu_at (reqK f + jOut) lvl γ (.fst p) cA ⟨pr.down.1⟩ hfstNeu
              exact htyP'.2.2.2.2 f jOut (Nat.le_refl _) lvl γ (Nat.le_refl _)
                (extends_refl _ _) (.neu (.fst p)) tyV pr.down.1 rfl hfstVal happ
            | _ => cases h1
        | _ => exact False.elim hneu
    -- Clause 2: isSPropType at f + 1
    have hSP : ∀ k lvl γ vt tyV c,
        reqK (f + 1) ≤ k → VarTypesMatchAt k lvl γ vt →
        WF c → TyRel k lvl γ tyV c →
        NbE.isSPropType (f + 1) Env.empty vt tyV = .ok true →
        c.isProp = true := by
      intro k lvl γ vt tyV c hk hvt _ ht h
      cases hk0 : k with
      | zero => simp [reqK] at hk; omega
      | succ k' =>
        subst hk0
        unfold NbE.isSPropType at h
        unfold TyRel at ht
        cases tyV with
        | unitS => subst ht; rfl
        | emptyS => subst ht; rfl
        | pi _ _ codUSort _ _ =>
          simp only [Except.ok.injEq] at h
          cases c with
          | pi _ _ _ _ _ => exact Bool.noConfusion (h.symm.trans ht.2.1)
          | ty0 c0 =>
            cases c0 with
            | prop _ => rfl
            | pi _ _ _ _ _ => exact Bool.noConfusion (h.symm.trans ht.2.1)
            | _ => exact False.elim ht
          | _ => exact False.elim ht
        | sigma _ fs ss _ _ =>
          simp only [Except.ok.injEq] at h
          cases c with
          | ty0 c0 =>
            cases c0 with
            | prop _ => rfl
            | sigma _ _ _ _ _ _ => exact Bool.noConfusion (h.symm.trans ht.2.2.1)
            | _ => exact False.elim ht
          | _ => exact False.elim ht
        | neu n =>
          rcases ht with ⟨P, rfl, _⟩
          rfl
        | ind name _ _ => exact False.elim ht
        | _ => simp at h
    -- Clause 3: convNeutral at f + 1
    have hNeu : ∀ k lvl γ vt n1 n2 c1 x1 c2 x2,
        reqK (f + 1) ≤ k → VarTypesMatchAt k lvl γ vt →
        WF c1 → WF c2 →
        NeuRel k lvl γ n1 c1 x1 → NeuRel k lvl γ n2 c2 x2 →
        NbE.convNeutral (f + 1) Env.empty lvl vt n1 n2 = .ok true →
        (⟨c1, x1⟩ : Dyn) = ⟨c2, x2⟩ := by
      intro k lvl γ vt n1 n2 c1 x1 c2 x2 hk hvt _ _ hn1 hn2 h
      cases hk0 : k with
      | zero => simp [reqK] at hk; omega
      | succ k' =>
        subst hk0
        have hk' : reqK f ≤ k' := by simp [reqK] at hk; omega
        have hvt' := varTypesMatchAt_mono (Nat.le_succ k') rfl (extends_refl lvl γ) hvt
        unfold NbE.convNeutral at h
        unfold NeuRel at hn1 hn2
        cases n1 with
        | var l1 =>
          cases n2 with
          | var l2 =>
            simp only [Except.ok.injEq, beq_iff_eq] at h
            subst h
            exact hn1.2.1.symm.trans hn2.2.1
          | _ => simp at h
        | app f1 a1 =>
          cases n2 with
          | app f2 a2 =>
            rcases hn1 with ⟨ds1, cA1, cB1, fn1, d1, hwf1, hf1, ha1, heq1⟩
            rcases hn2 with ⟨ds2, cA2, cB2, fn2, d2, hwf2, hf2, ha2, heq2⟩
            rcases bind_ok_inv h with ⟨okF, hcf, h1⟩
            cases okF with
            | false => simp [pure, Except.pure] at h1
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
              have hfeq := ihNeu k' lvl γ vt f1 f2
                (.ty0 (.pi ds1 (El0 cA1) cA1 (fun y => El0 (cB1 y)) cB1)) fn1
                (.ty0 (.pi ds2 (El0 cA2) cA2 (fun y => El0 (cB2 y)) cB2)) fn2
                hk' hvt' hwf1 hwf2 hf1 hf2 hcf
              have htyEq : Code0.pi ds1 (El0 cA1) cA1 (fun y => El0 (cB1 y)) cB1 =
                           Code0.pi ds2 (El0 cA2) cA2 (fun y => El0 (cB2 y)) cB2 :=
                SemTy.ty0.inj (congrArg Dyn.ty hfeq)
              have ⟨hds, hcA⟩ := code0_pi_inj_dom htyEq
              subst hds; subst hcA
              have hcB := code0_pi_inj_cod htyEq
              subst hcB
              have hfnEq : fn1 = fn2 := dyn_val_eq hfeq
              subst hfnEq
              have hdEq : (⟨d1⟩ : El (.ty0 cA1)) = ⟨d2⟩ := by
                rcases bind_ok_inv h1 with ⟨optTy, hinfF, h2⟩
                cases optTy with
                | some fnTyV =>
                  cases fnTyV with
                  | pi nm ds' cs' dom cod' =>
                    have htyF := ihInf k' lvl γ vt f1 (.ty0 (.pi ds1 (El0 cA1) cA1 (fun y => El0 (cB1 y)) cB1)) fn1 (.pi nm ds' cs' dom cod') hk' hvt' hwf1 hf1 hinfF
                    have hdomK : reqK f + 2 ≤ k' - reqK f - 1 := by simp [reqK] at hk; omega
                    have htyF' := (rel_mono (k' - reqK f)).2.1 (k' - reqK f - 1 + 1) lvl lvl γ γ _ _
                      (by simp [reqK] at hk; omega) (Nat.le_refl _) (extends_refl _ _) htyF
                    rw [tyRel_pi_ty0_def] at htyF'
                    have hvt2 : VarTypesMatchAt (k' - reqK f - 1) lvl γ vt :=
                      varTypesMatchAt_mono (by omega) rfl (extends_refl lvl γ) hvt'
                    have ha1' := (rel_mono k').1 (k' - reqK f - 1) lvl lvl γ γ a1 (.ty0 cA1) ⟨d1⟩
                      (by omega) (Nat.le_refl _) (extends_refl _ _) ha1
                    have ha2' := (rel_mono k').1 (k' - reqK f - 1) lvl lvl γ γ a2 (.ty0 cA1) ⟨d2⟩
                      (by omega) (Nat.le_refl _) (extends_refl _ _) ha2
                    exact ihCT (k' - reqK f - 1) lvl γ vt dom cA1 a1 a2 ⟨d1⟩ ⟨d2⟩
                      hdomK hvt2 hwf1.2.1 htyF'.2.2.2.1 ha1' ha2' h2
                  | _ =>
                    exact ihVal k' lvl γ vt cA1 a1 a2 ⟨d1⟩ ⟨d2⟩ (by simp [reqK] at hk; omega)
                      hvt' hwf1.2.1 ha1 ha2 h2
                | none =>
                  exact ihVal k' lvl γ vt cA1 a1 a2 ⟨d1⟩ ⟨d2⟩ (by simp [reqK] at hk; omega)
                    hvt' hwf1.2.1 ha1 ha2 h2
              have hd : d1 = d2 := ULift.up.inj hdEq
              subst hd
              exact heq1.trans heq2.symm
          | _ => simp at h
        | fst p1 =>
          cases n2 with
          | fst p2 =>
            rcases hn1 with ⟨fs1, ss1, cA1, cB1, pr1, hwf1, hp1, heq1⟩
            rcases hn2 with ⟨fs2, ss2, cA2, cB2, pr2, hwf2, hp2, heq2⟩
            have hpeq := ihNeu k' lvl γ vt p1 p2
              (.ty0 (.sigma fs1 ss1 (El0 cA1) cA1 (fun y => El0 (cB1 y)) cB1)) pr1
              (.ty0 (.sigma fs2 ss2 (El0 cA2) cA2 (fun y => El0 (cB2 y)) cB2)) pr2
              hk' hvt' hwf1 hwf2 hp1 hp2 h
            have htyEq : Code0.sigma fs1 ss1 (El0 cA1) cA1 (fun y => El0 (cB1 y)) cB1 =
                         Code0.sigma fs2 ss2 (El0 cA2) cA2 (fun y => El0 (cB2 y)) cB2 :=
              SemTy.ty0.inj (congrArg Dyn.ty hpeq)
            have ⟨hfs, hss, hcA⟩ := code0_sigma_inj_dom htyEq
            subst hfs; subst hss; subst hcA
            have hcB := code0_sigma_inj_cod htyEq
            subst hcB
            have hprEq : pr1 = pr2 := dyn_val_eq hpeq
            subst hprEq
            exact heq1.trans heq2.symm
          | _ => simp at h
        | snd p1 =>
          cases n2 with
          | snd p2 =>
            rcases hn1 with ⟨fs1, ss1, cA1, cB1, pr1, hwf1, hp1, heq1⟩
            rcases hn2 with ⟨fs2, ss2, cA2, cB2, pr2, hwf2, hp2, heq2⟩
            have hpeq := ihNeu k' lvl γ vt p1 p2
              (.ty0 (.sigma fs1 ss1 (El0 cA1) cA1 (fun y => El0 (cB1 y)) cB1)) pr1
              (.ty0 (.sigma fs2 ss2 (El0 cA2) cA2 (fun y => El0 (cB2 y)) cB2)) pr2
              hk' hvt' hwf1 hwf2 hp1 hp2 h
            have htyEq : Code0.sigma fs1 ss1 (El0 cA1) cA1 (fun y => El0 (cB1 y)) cB1 =
                         Code0.sigma fs2 ss2 (El0 cA2) cA2 (fun y => El0 (cB2 y)) cB2 :=
              SemTy.ty0.inj (congrArg Dyn.ty hpeq)
            have ⟨hfs, hss, hcA⟩ := code0_sigma_inj_dom htyEq
            subst hfs; subst hss; subst hcA
            have hcB := code0_sigma_inj_cod htyEq
            subst hcB
            have hprEq : pr1 = pr2 := dyn_val_eq hpeq
            subst hprEq
            exact heq1.trans heq2.symm
          | _ => simp at h
        | _ => exact False.elim hn1
    -- Clause 4: convVal on `Code0` types (`c1 = c2`) at f + 1
    have hTy0 : ∀ k lvl γ vt v1 v2 c1 c2 allowCumul,
        reqK (f + 1) ≤ k → VarTypesMatchAt k lvl γ vt →
        WF0 c1 → WF0 c2 →
        TyRel k lvl γ v1 (.ty0 c1) → TyRel k lvl γ v2 (.ty0 c2) →
        NbE.convVal (f + 1) Env.empty lvl vt v1 v2 allowCumul = .ok true →
        c1 = c2 := by
      intro k lvl γ vt v1 v2 c1 c2 allowCumul hk hvt hw1 hw2 ht1 ht2 h
      cases hk0 : k with
      | zero => simp [reqK] at hk; omega
      | succ k' =>
        subst hk0
        have hk' : reqK f ≤ k' := by simp [reqK] at hk; omega
        have hvt' := varTypesMatchAt_mono (Nat.le_succ k') rfl (extends_refl lvl γ) hvt
        unfold NbE.convVal at h
        unfold TyRel at ht1 ht2
        cases v1 with
        | unitS =>
          cases v2 <;> simp [NbE.isCallable] at h
          exact SemTy.ty0.inj (ht1.trans ht2.symm)
        | emptyS =>
          cases v2 <;> simp [NbE.isCallable] at h
          exact SemTy.ty0.inj (ht1.trans ht2.symm)
        | sort s1 =>
          cases v2 with
          | sort s2 =>
            cases s1 with
            | sprop =>
              cases s2 with
              | sprop => exact SemTy.ty0.inj (ht1.trans ht2.symm)
              | type l2 => cases l2 <;> simp at ht2
            | type l1 => cases l1 <;> simp at ht1
          | _ => simp [NbE.isCallable] at h
        | pi _ ds1 cs1 d1 cl1 =>
          cases v2 with
          | pi _ ds2 cs2 d2 cl2 =>
            by_cases hfl : (ds1.isSProp != ds2.isSProp || cs1.isSProp != cs2.isSProp) = true
            · simp [hfl, pure, Except.pure] at h
            · simp only [hfl] at h
              have hdsEq : ds1.isSProp = ds2.isSProp := by
                cases h1 : ds1.isSProp <;> cases h2 : ds2.isSProp <;> simp [h1, h2] at hfl ⊢
              have hcsEq : cs1.isSProp = cs2.isSProp := by
                cases h1 : cs1.isSProp <;> cases h2 : cs2.isSProp <;> simp [h1, h2] at hfl ⊢
              rcases bind_ok_inv h with ⟨okD, hcd, h1⟩
              cases okD with
              | false => simp [pure, Except.pure] at h1
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
                rcases bind_ok_inv h1 with ⟨b1, hb1, h2⟩
                rcases bind_ok_inv h2 with ⟨b2, hb2, hcb⟩
                cases c1 with
                | prop P1 =>
                  cases c2 with
                  | prop P2 =>
                    rcases ht1 with ⟨_, cA1, cB1, hwfA1, _, hd1, hcl1, hiff1⟩
                    rcases ht2 with ⟨_, cA2, cB2, hwfA2, _, hd2, hcl2, hiff2⟩
                    have hcAeq : cA1 = cA2 := ihTy0 k' lvl γ vt d1 d2 cA1 cA2 false hk' hvt' hwfA1 hwfA2 hd1 hd2 hcd
                    subst hcAeq
                    have hcBeq : ∀ a : El0 cA1, cB1 a = cB2 a := by
                      intro a
                      let jSub := k' - reqK f
                      let γ' := γ.set lvl ⟨.ty0 cA1, ⟨a⟩⟩
                      have hvtP : VarTypesMatchAt jSub (lvl + 1) γ' (vt ++ [d1]) :=
                        varTypesMatchAt_push ⟨a⟩ (varTypesMatchAt_mono (by omega) rfl (extends_refl lvl γ) hvt') hwfA1
                          ((rel_mono k').2.1 jSub lvl lvl γ γ d1 _ (by omega) (Nat.le_refl _) (extends_refl _ _) hd1)
                      have hvar1 := valRelAll_var_top lvl γ cA1 ⟨a⟩ (reqK f + jSub)
                      have hle : reqK f + jSub ≤ k' := by simp [jSub, reqK] at hk ⊢; omega
                      have htb1 := hcl1 f jSub hle (lvl + 1) γ' (Nat.le_succ lvl) (extends_set_top lvl γ _)
                        (Val.var lvl) b1 a hvar1 hb1
                      have htb2 := hcl2 f jSub hle (lvl + 1) γ' (Nat.le_succ lvl) (extends_set_top lvl γ _)
                        (Val.var lvl) b2 a hvar1 hb2
                      exact Code0.prop.inj (ihTy0 jSub (lvl + 1) γ' (vt ++ [d1]) b1 b2 (.prop (cB1 a)) (.prop (cB2 a))
                        allowCumul (by simp [jSub, reqK] at hk ⊢; omega) hvtP trivial trivial htb1 htb2 hcb)
                    apply congrArg Code0.prop
                    apply propext
                    exact hiff1.trans ((forall_congr' fun a => by rw [hcBeq a]).trans hiff2.symm)
                  | pi _ _ _ _ _ => rw [ht1.1] at hcsEq; rw [ht2.2.1] at hcsEq; cases hcsEq
                  | _ => exact False.elim ht2
                | pi ds1' A1 cA1 B1 cB1 =>
                  cases c2 with
                  | prop _ => rw [ht1.2.1] at hcsEq; rw [ht2.1] at hcsEq; cases hcsEq
                  | pi ds2' A2 cA2 B2 cB2 =>
                    rcases hw1 with ⟨hA1, hwfA1, _, hwfB1⟩
                    rcases hw2 with ⟨hA2, hwfA2, _, hwfB2⟩
                    rcases ht1 with ⟨hds1, _, _, hd1, hcl1⟩
                    rcases ht2 with ⟨hds2, _, _, hd2, hcl2⟩
                    have hcAeq : cA1 = cA2 := ihTy0 k' lvl γ vt d1 d2 cA1 cA2 false hk' hvt' hwfA1 hwfA2 hd1 hd2 hcd
                    refine code0_pi_eq (hds1.trans (hdsEq.trans hds2.symm))
                      hcAeq hA1 hA2 (fun a => (hwfB1 a).1) (fun a => (hwfB2 a).1) ?_
                    intro a
                    let jSub := k' - reqK f
                    let γ' := γ.set lvl ⟨.ty0 cA1, ⟨a⟩⟩
                    have hvtP : VarTypesMatchAt jSub (lvl + 1) γ' (vt ++ [d1]) :=
                      varTypesMatchAt_push ⟨a⟩ (varTypesMatchAt_mono (by omega) rfl (extends_refl lvl γ) hvt') hwfA1
                        ((rel_mono k').2.1 jSub lvl lvl γ γ d1 _ (by omega) (Nat.le_refl _) (extends_refl _ _) hd1)
                    have hvar1 : ValRel (reqK f + jSub) (lvl + 1) γ' (Val.var lvl) (.ty0 cA1) ⟨a⟩ :=
                      valRelAll_var_top lvl γ cA1 ⟨a⟩ (reqK f + jSub)
                    have hle : reqK f + jSub ≤ k' := by simp [jSub, reqK] at hk ⊢; omega
                    have htb1 : TyRel jSub (lvl + 1) γ' b1 (.ty0 (cB1 (hA1.symm ▸ a))) :=
                      hcl1 f jSub hle (lvl + 1) γ' (Nat.le_succ lvl) (extends_set_top lvl γ _)
                        (Val.var lvl) b1 (hA1.symm ▸ a) hA1 (by cases hA1; exact hvar1) hb1
                    have htb2 : TyRel jSub (lvl + 1) γ' b2 (.ty0 (cB2 ((hA2.trans (congrArg El0 hcAeq.symm)).symm ▸ a))) := by
                      cases hcAeq
                      exact hcl2 f jSub hle (lvl + 1) γ' (Nat.le_succ lvl) (extends_set_top lvl γ _)
                        (Val.var lvl) b2 (hA2.symm ▸ a) hA2 (by cases hA2; exact hvar1) hb2
                    exact ihTy0 jSub (lvl + 1) γ' (vt ++ [d1]) b1 b2 _ _ allowCumul
                      (by simp [jSub, reqK] at hk ⊢; omega) hvtP (hwfB1 _).2.1 (hwfB2 _).2.1 htb1 htb2 hcb
                  | _ => exact False.elim ht2
                | _ => exact False.elim ht1
          | _ => simp [NbE.isCallable] at h
        | sigma _ fs1 ss1 f1 s1 =>
          cases v2 with
          | sigma _ fs2 ss2 f2 s2 =>
            by_cases hfl : (fs1.isSProp != fs2.isSProp || ss1.isSProp != ss2.isSProp) = true
            · simp [hfl, pure, Except.pure] at h
            · simp only [hfl] at h
              have hfsEq : fs1.isSProp = fs2.isSProp := by
                cases h1 : fs1.isSProp <;> cases h2 : fs2.isSProp <;> simp [h1, h2] at hfl ⊢
              have hssEq : ss1.isSProp = ss2.isSProp := by
                cases h1 : ss1.isSProp <;> cases h2 : ss2.isSProp <;> simp [h1, h2] at hfl ⊢
              rcases bind_ok_inv h with ⟨okF, hcf, h1⟩
              cases okF with
              | false => simp [pure, Except.pure] at h1
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
                rcases bind_ok_inv h1 with ⟨b1, hb1, h2⟩
                rcases bind_ok_inv h2 with ⟨b2, hb2, hcb⟩
                cases c1 with
                | prop P1 =>
                  cases c2 with
                  | prop P2 =>
                    rcases ht1 with ⟨_, _, PA1, PB1, hf1, hs1, hiff1⟩
                    rcases ht2 with ⟨_, _, PA2, PB2, hf2, hs2, hiff2⟩
                    have hPAeq : PA1 = PA2 :=
                      Code0.prop.inj (ihTy0 k' lvl γ vt f1 f2 (.prop PA1) (.prop PA2) allowCumul hk' hvt' trivial trivial hf1 hf2 hcf)
                    subst hPAeq
                    have hPBeq : ∀ a : PLift PA1, PB1 a = PB2 a := by
                      intro a
                      let jSub := k' - reqK f
                      let γ' := γ.set lvl ⟨.ty0 (.prop PA1), ⟨a⟩⟩
                      have hvtP : VarTypesMatchAt jSub (lvl + 1) γ' (vt ++ [f1]) :=
                        varTypesMatchAt_push (c0 := .prop PA1) ⟨a⟩
                          (varTypesMatchAt_mono (by omega) rfl (extends_refl lvl γ) hvt') trivial
                          ((rel_mono k').2.1 jSub lvl lvl γ γ f1 _ (by omega) (Nat.le_refl _) (extends_refl _ _) hf1)
                      have hvar1 := valRelAll_var_top lvl γ (.prop PA1) ⟨a⟩ (reqK f + jSub)
                      have hle : reqK f + jSub ≤ k' := by simp [jSub, reqK] at hk ⊢; omega
                      have htb1 := hs1 f jSub hle (lvl + 1) γ' (Nat.le_succ lvl) (extends_set_top lvl γ _)
                        (Val.var lvl) b1 a hvar1 hb1
                      have htb2 := hs2 f jSub hle (lvl + 1) γ' (Nat.le_succ lvl) (extends_set_top lvl γ _)
                        (Val.var lvl) b2 a hvar1 hb2
                      exact Code0.prop.inj (ihTy0 jSub (lvl + 1) γ' (vt ++ [f1]) b1 b2 (.prop (PB1 a)) (.prop (PB2 a))
                        allowCumul (by simp [jSub, reqK] at hk ⊢; omega) hvtP trivial trivial htb1 htb2 hcb)
                    apply congrArg Code0.prop
                    apply propext
                    exact hiff1.trans ((exists_congr fun a => by rw [hPBeq a]).trans hiff2.symm)
                  | sigma _ _ _ _ _ _ =>
                    have hbad := ht2.2.2.1
                    rw [← hfsEq, ← hssEq, ht1.1, ht1.2.1] at hbad; cases hbad
                  | _ => exact False.elim ht2
                | sigma fs1' ss1' A1 cA1 B1 cB1 =>
                  cases c2 with
                  | prop _ =>
                    have hbad := ht1.2.2.1
                    rw [hfsEq, hssEq, ht2.1, ht2.2.1] at hbad; cases hbad
                  | sigma fs2' ss2' A2 cA2 B2 cB2 =>
                    rcases hw1 with ⟨_, hA1, hwfA1, _, hwfB1⟩
                    rcases hw2 with ⟨_, hA2, hwfA2, _, hwfB2⟩
                    rcases ht1 with ⟨hfs1, hss1, _, hf1, hs1⟩
                    rcases ht2 with ⟨hfs2, hss2, _, hf2, hs2⟩
                    have hcAeq : cA1 = cA2 := ihTy0 k' lvl γ vt f1 f2 cA1 cA2 allowCumul hk' hvt' hwfA1 hwfA2 hf1 hf2 hcf
                    refine code0_sigma_eq (hfs1.trans (hfsEq.trans hfs2.symm)) (hss1.trans (hssEq.trans hss2.symm))
                      hcAeq hA1 hA2 (fun a => (hwfB1 a).1) (fun a => (hwfB2 a).1) ?_
                    intro a
                    let jSub := k' - reqK f
                    let γ' := γ.set lvl ⟨.ty0 cA1, ⟨a⟩⟩
                    have hvtP : VarTypesMatchAt jSub (lvl + 1) γ' (vt ++ [f1]) :=
                      varTypesMatchAt_push ⟨a⟩ (varTypesMatchAt_mono (by omega) rfl (extends_refl lvl γ) hvt') hwfA1
                        ((rel_mono k').2.1 jSub lvl lvl γ γ f1 _ (by omega) (Nat.le_refl _) (extends_refl _ _) hf1)
                    have hvar1 : ValRel (reqK f + jSub) (lvl + 1) γ' (Val.var lvl) (.ty0 cA1) ⟨a⟩ :=
                      valRelAll_var_top lvl γ cA1 ⟨a⟩ (reqK f + jSub)
                    have hle : reqK f + jSub ≤ k' := by simp [jSub, reqK] at hk ⊢; omega
                    have htb1 : TyRel jSub (lvl + 1) γ' b1 (.ty0 (cB1 (hA1.symm ▸ a))) :=
                      hs1 f jSub hle (lvl + 1) γ' (Nat.le_succ lvl) (extends_set_top lvl γ _)
                        (Val.var lvl) b1 (hA1.symm ▸ a) hA1 (by cases hA1; exact hvar1) hb1
                    have htb2 : TyRel jSub (lvl + 1) γ' b2 (.ty0 (cB2 ((hA2.trans (congrArg El0 hcAeq.symm)).symm ▸ a))) := by
                      cases hcAeq
                      exact hs2 f jSub hle (lvl + 1) γ' (Nat.le_succ lvl) (extends_set_top lvl γ _)
                        (Val.var lvl) b2 (hA2.symm ▸ a) hA2 (by cases hA2; exact hvar1) hb2
                    exact ihTy0 jSub (lvl + 1) γ' (vt ++ [f1]) b1 b2 _ _ allowCumul
                      (by simp [jSub, reqK] at hk ⊢; omega) hvtP (hwfB1 _).2.1 (hwfB2 _).2.1 htb1 htb2 hcb
                  | _ => exact False.elim ht2
                | _ => exact False.elim ht1
          | _ => simp [NbE.isCallable] at h
        | neu n1 =>
          cases v2 with
          | neu n2 =>
            rcases ht1 with ⟨P1, h1, hn1⟩
            rcases ht2 with ⟨P2, h2, hn2⟩
            have hneq := ihNeu k' lvl γ vt n1 n2 SemTy.sortSProp (⟨P1⟩ : El SemTy.sortSProp) SemTy.sortSProp (⟨P2⟩ : El SemTy.sortSProp)
              hk' hvt' SemTy.sortSProp_wf SemTy.sortSProp_wf hn1 hn2 h
            have hPeq : P1 = P2 := ULift.up.inj (dyn_val_eq hneq)
            subst hPeq
            exact SemTy.ty0.inj (h1.trans h2.symm)
          | lam _ _ _ => exact False.elim ht2
          | _ => simp at h
        | _ => exact False.elim ht1
    -- Clause 5: convVal on `SemTy ≤ Code0` types (`SemSub c1 (.ty0 c2)`) at f + 1
    have hSub : ∀ k lvl γ vt v1 v2 c1 c2 allowCumul,
        reqK (f + 1) ≤ k → VarTypesMatchAt k lvl γ vt →
        WF c1 → WF0 c2 →
        TyRel k lvl γ v1 c1 → TyRel k lvl γ v2 (.ty0 c2) →
        NbE.convVal (f + 1) Env.empty lvl vt v1 v2 allowCumul = .ok true →
        SemSub c1 (.ty0 c2) := by
      intro k lvl γ vt v1 v2 c1 c2 allowCumul hk hvt hw1 hw2 ht1 ht2 h
      cases c1 with
      | ty0 c1' =>
        have heq := hTy0 k lvl γ vt v1 v2 c1' c2 allowCumul hk hvt hw1 hw2 ht1 ht2 h
        subst heq
        exact semSub_refl (.ty0 c1')
      | sortType0 =>
        cases hk0 : k with
        | zero => simp [reqK] at hk; omega
        | succ k' =>
          subst hk0
          unfold TyRel at ht1 ht2
          unfold NbE.convVal at h
          cases v1 with
          | sort s1 =>
            cases s1 with
            | sprop => cases ht1
            | type l1 =>
              cases l1 with
              | zero =>
                cases v2 with
                | sort s2 =>
                  cases s2 with
                  | sprop => cases allowCumul <;> simp [USort.leq, BEq.beq, USort.eqv] at h
                  | type l2 => cases l2 <;> cases ht2
                | _ => simp [NbE.isCallable] at h
              | _ => exact False.elim ht1
          | unitS => cases ht1
          | emptyS => cases ht1
          | neu _ => rcases ht1 with ⟨_, hbad, _⟩; cases hbad
          | _ => exact False.elim ht1
      | pi ds1' A1 cA1 B1 cB1 =>
        cases hk0 : k with
        | zero => simp [reqK] at hk; omega
        | succ k' =>
          subst hk0
          have hk' : reqK f ≤ k' := by simp [reqK] at hk; omega
          have hvt' := varTypesMatchAt_mono (Nat.le_succ k') rfl (extends_refl lvl γ) hvt
          unfold TyRel at ht1 ht2
          unfold NbE.convVal at h
          cases v1 with
          | pi _ ds1 cs1 d1 cl1 =>
            cases v2 with
            | pi _ ds2 cs2 d2 cl2 =>
              by_cases hfl : (ds1.isSProp != ds2.isSProp || cs1.isSProp != cs2.isSProp) = true
              · simp [hfl, pure, Except.pure] at h
              · simp only [hfl] at h
                have hcsEq : cs1.isSProp = cs2.isSProp := by
                  cases h1 : cs1.isSProp <;> cases h2 : cs2.isSProp <;> simp [h1, h2] at hfl ⊢
                cases c2 with
                | prop _ => rw [ht1.2.1] at hcsEq; rw [ht2.1] at hcsEq; cases hcsEq
                | pi ds2' A2 cA2 B2 cB2 =>
                  rcases bind_ok_inv h with ⟨okD, hcd, h1⟩
                  cases okD with
                  | false => simp [pure, Except.pure] at h1
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
                    rcases bind_ok_inv h1 with ⟨b1, hb1, h2⟩
                    rcases bind_ok_inv h2 with ⟨b2, hb2, hcb⟩
                    rcases hw1 with ⟨hA1, hwfA1, _, hwfB1⟩
                    rcases hw2 with ⟨hA2, hwfA2, _, hwfB2⟩
                    rcases ht1 with ⟨_, _, _, hd1, hcl1⟩
                    rcases ht2 with ⟨_, _, _, hd2, hcl2⟩
                    have hcAeq : cA1 = cA2 := ihTy0 k' lvl γ vt d1 d2 cA1 cA2 false hk' hvt' hwfA1 hwfA2 hd1 hd2 hcd
                    subst hcAeq; subst hA1; subst hA2
                    have hsubB : ∀ a : El0 cA1, SemSub (cB1 a) (.ty0 (cB2 a)) := by
                      intro a
                      let jSub := k' - reqK f
                      let γ' := γ.set lvl ⟨.ty0 cA1, ⟨a⟩⟩
                      have hvtP : VarTypesMatchAt jSub (lvl + 1) γ' (vt ++ [d1]) :=
                        varTypesMatchAt_push ⟨a⟩ (varTypesMatchAt_mono (by omega) rfl (extends_refl lvl γ) hvt') hwfA1
                          ((rel_mono k').2.1 jSub lvl lvl γ γ d1 _ (by omega) (Nat.le_refl _) (extends_refl _ _) hd1)
                      have hvar1 := valRelAll_var_top lvl γ cA1 ⟨a⟩ (reqK f + jSub)
                      have hle : reqK f + jSub ≤ k' := by simp [jSub, reqK] at hk ⊢; omega
                      have htb1 := hcl1 f jSub hle (lvl + 1) γ' (Nat.le_succ lvl)
                        (extends_set_top lvl γ _) (Val.var lvl) b1 a rfl hvar1 hb1
                      have htb2 := hcl2 f jSub hle (lvl + 1) γ' (Nat.le_succ lvl)
                        (extends_set_top lvl γ _) (Val.var lvl) b2 a rfl hvar1 hb2
                      exact ihSub jSub (lvl + 1) γ' (vt ++ [d1]) b1 b2 (cB1 a) (cB2 a) allowCumul
                        (by simp [jSub, reqK] at hk ⊢; omega) hvtP (hwfB1 a).2.1 (hwfB2 a).2.1 htb1 htb2 hcb
                    let coeB : ∀ a : El0 cA1, El (cB1 a) → El (.ty0 (cB2 a)) :=
                      fun a => Classical.choose (hsubB a)
                    have hcoeB : ∀ a : El0 cA1, ∀ k lvl γ v x,
                        ValRel k lvl γ v (cB1 a) x → ValRel k lvl γ v (.ty0 (cB2 a)) (coeB a x) :=
                      fun a => Classical.choose_spec (hsubB a)
                    refine ⟨fun fn => ⟨fun a => (hwfB2 a).1.symm ▸ (coeB a ((hwfB1 a).1 ▸ fn a)).down⟩, ?_⟩
                    intro j lvl' γ' v fn hv
                    cases j with
                    | zero => exact valRel_zero _ _ _ _ _
                    | succ j' =>
                      unfold ValRel at hv
                      apply (valRel_pi0_def j' lvl' γ' v ds2' (El0 cA1) cA1 B2 cB2
                        ⟨fun a => (hwfB2 a).1.symm ▸ (coeB a ((hwfB1 a).1 ▸ fn a)).down⟩).mpr
                      cases v with
                      | lam _ domV cl =>
                        refine ⟨hv.1, ?_⟩
                        intro fCl i hi lvl'' γ'' hlv'' hext'' aV rV a hA hB ha happ
                        have h1 := hv.2 fCl i hi lvl'' γ'' hlv'' hext'' aV rV a rfl (hwfB1 a).1 ha happ
                        have h2 := hcoeB a i lvl'' γ'' rV ((hwfB1 a).1 ▸ fn a) h1
                        have heq2 : (⟨hB ▸ ((hwfB2 a).1.symm ▸ (coeB a ((hwfB1 a).1 ▸ fn a)).down)⟩ : El (.ty0 (cB2 a))) =
                            coeB a ((hwfB1 a).1 ▸ fn a) := by
                          cases coeB a ((hwfB1 a).1 ▸ fn a) with
                          | up val =>
                            exact congrArg ULift.up (cast_cast_symm hB (hwfB2 a).1 val)
                        rw [heq2]; exact h2
                      | _ => exact False.elim hv
                | _ => exact False.elim ht2
            | _ => simp [NbE.isCallable] at h
          | unitS => cases ht1
          | emptyS => cases ht1
          | sort s => cases s with | sprop => cases ht1 | type l => cases l <;> cases ht1
          | neu _ => rcases ht1 with ⟨_, hbad, _⟩; cases hbad
          | _ => exact False.elim ht1
    -- Clause 6: convVal on `Code0` values (`allowCumul = false`, `x1 = x2`) at f + 1
    have hVal : ∀ k lvl γ vt c0 v1 v2 x1 x2,
        reqK (f + 1) + 1 ≤ k → VarTypesMatchAt k lvl γ vt →
        WF0 c0 →
        ValRel k lvl γ v1 (.ty0 c0) x1 → ValRel k lvl γ v2 (.ty0 c0) x2 →
        NbE.convVal (f + 1) Env.empty lvl vt v1 v2 false = .ok true →
        x1 = x2 := by
      intro k lvl γ vt c0 v1 v2 x1 x2 hk hvt hw hv1 hv2 h
      cases hk0 : k with
      | zero => simp [reqK] at hk; omega
      | succ k' =>
        subst hk0
        have hk' : reqK (f + 1) ≤ k' := by omega
        have hkf : reqK f + 1 ≤ k' := by simp [reqK] at hk; omega
        have hvt' := varTypesMatchAt_mono (Nat.le_succ k') rfl (extends_refl lvl γ) hvt
        cases c0 with
        | prop P => exact el_subsing (.ty0 (.prop P)) trivial rfl x1 x2
        | sortSProp =>
          unfold ValRel at hv1 hv2
          cases x1 with | up p1 =>
          cases x2 with | up p2 =>
          exact congrArg ULift.up (Code0.prop.inj (hTy0 k' lvl γ vt v1 v2 (.prop p1) (.prop p2) false hk' hvt' trivial trivial hv1 hv2 h))
        | pi ds A cA B cB =>
          rw [valRel_pi0_def] at hv1 hv2
          rcases hw with ⟨hA, hwfA, hdsP, hwfB⟩
          cases x1 with | up f1 =>
          cases x2 with | up f2 =>
          apply congrArg ULift.up
          funext a
          cases v1 with
          | lam _ dom1 cl1 =>
            cases v2 with
            | lam _ dom2 cl2 =>
              unfold NbE.convVal at h
              rcases bind_ok_inv h with ⟨r1, hr1, h1⟩
              rcases bind_ok_inv h1 with ⟨r2, hr2, hcr⟩
              let jSub := k' - reqK f
              let γ' := γ.set lvl ⟨.ty0 cA, ⟨hA ▸ a⟩⟩
              have hvtP : VarTypesMatchAt jSub (lvl + 1) γ' (vt ++ [dom1]) :=
                varTypesMatchAt_push ⟨hA ▸ a⟩ (varTypesMatchAt_mono (by omega) rfl (extends_refl lvl γ) hvt') hwfA
                  ((rel_mono k').2.1 jSub lvl lvl γ γ dom1 _ (by omega) (Nat.le_refl _) (extends_refl _ _) hv1.1)
              have hvar := valRelAll_var_top lvl γ cA ⟨hA ▸ a⟩ (reqK f + jSub)
              have hle : reqK f + jSub ≤ k' := by simp [jSub, reqK] at hk ⊢; omega
              have hv1r := hv1.2 f jSub hle (lvl + 1) γ' (Nat.le_succ lvl)
                (extends_set_top lvl γ _) (Val.var lvl) r1 a hA (hwfB a).1 hvar hr1
              have hv2r := hv2.2 f jSub hle (lvl + 1) γ' (Nat.le_succ lvl)
                (extends_set_top lvl γ _) (Val.var lvl) r2 a hA (hwfB a).1 hvar hr2
              have heqA := ihVal jSub (lvl + 1) γ' (vt ++ [dom1]) (cB a) r1 r2 _ _
                (by simp [jSub, reqK] at hk ⊢; omega) hvtP (hwfB a).2.1 hv1r hv2r hcr
              exact eq_of_cast_eq (hwfB a).1 (ULift.up.inj heqA)
            | neu n2 =>
              unfold NbE.convVal at h
              simp only [NbE.isCallable, ↓reduceIte] at h
              rcases bind_ok_inv h with ⟨r1, hr1, h1⟩
              rcases bind_ok_inv h1 with ⟨r2, hr2, hcr⟩
              let jSub := k' - reqK f - 1
              let γ' := γ.set lvl ⟨.ty0 cA, ⟨hA ▸ a⟩⟩
              have hvtP : VarTypesMatchAt jSub (lvl + 1) γ' (vt ++ [dom1]) :=
                varTypesMatchAt_push ⟨hA ▸ a⟩
                  (varTypesMatchAt_mono (by omega) rfl (extends_refl lvl γ) hvt') hwfA
                  ((rel_mono k').2.1 jSub lvl lvl γ γ dom1 _ (by omega) (Nat.le_refl _) (extends_refl _ _) hv1.1)
              have hvar := valRelAll_var_top lvl γ cA ⟨hA ▸ a⟩ (reqK f + jSub)
              have hle : reqK f + jSub ≤ k' := by simp [jSub, reqK] at hk ⊢; omega
              have hv1r := hv1.2 f jSub hle (lvl + 1) γ' (Nat.le_succ lvl)
                (extends_set_top lvl γ _) (Val.var lvl) r1 a hA (hwfB a).1 hvar hr1
              have hneu2' : ValRel (reqK f + jSub + 1) (lvl + 1) γ' (.neu n2) (.ty0 (.pi ds A cA B cB)) ⟨f2⟩ :=
                (valRel_pi0_def (reqK f + jSub) (lvl + 1) γ' (.neu n2) ds A cA B cB ⟨f2⟩).mpr
                  ((rel_mono k').2.2 (reqK f + jSub) lvl (lvl + 1) γ γ' n2 (.ty0 (.pi ds A cA B cB)) ⟨f2⟩
                    hle (Nat.le_succ lvl) (extends_set_top lvl γ _) hv2)
              have hv2r := valRel_apply0 ⟨hA, hwfA, hdsP, hwfB⟩ hA (hwfB a).1 hneu2' hvar hr2
              have heqA := ihVal jSub (lvl + 1) γ' (vt ++ [dom1]) (cB a) r1 r2 _ _
                (by simp [jSub, reqK] at hk ⊢; omega) hvtP (hwfB a).2.1 hv1r hv2r hcr
              exact eq_of_cast_eq (hwfB a).1 (ULift.up.inj heqA)
            | _ => exact False.elim hv2
          | neu n1 =>
            cases v2 with
            | lam _ dom2 cl2 =>
              unfold NbE.convVal at h
              simp only [NbE.isCallable, ↓reduceIte] at h
              rcases bind_ok_inv h with ⟨r1, hr1, h1⟩
              rcases bind_ok_inv h1 with ⟨r2, hr2, hcr⟩
              let jSub := k' - reqK f - 1
              let γ' := γ.set lvl ⟨.ty0 cA, ⟨hA ▸ a⟩⟩
              have hvtP : VarTypesMatchAt jSub (lvl + 1) γ' (vt ++ [dom2]) :=
                varTypesMatchAt_push ⟨hA ▸ a⟩
                  (varTypesMatchAt_mono (by omega) rfl (extends_refl lvl γ) hvt') hwfA
                  ((rel_mono k').2.1 jSub lvl lvl γ γ dom2 _ (by omega) (Nat.le_refl _) (extends_refl _ _) hv2.1)
              have hvar := valRelAll_var_top lvl γ cA ⟨hA ▸ a⟩ (reqK f + jSub)
              have hle : reqK f + jSub ≤ k' := by simp [jSub, reqK] at hk ⊢; omega
              have hv2r := hv2.2 f jSub hle (lvl + 1) γ' (Nat.le_succ lvl)
                (extends_set_top lvl γ _) (Val.var lvl) r2 a hA (hwfB a).1 hvar hr2
              have hneu1' : ValRel (reqK f + jSub + 1) (lvl + 1) γ' (.neu n1) (.ty0 (.pi ds A cA B cB)) ⟨f1⟩ :=
                (valRel_pi0_def (reqK f + jSub) (lvl + 1) γ' (.neu n1) ds A cA B cB ⟨f1⟩).mpr
                  ((rel_mono k').2.2 (reqK f + jSub) lvl (lvl + 1) γ γ' n1 (.ty0 (.pi ds A cA B cB)) ⟨f1⟩
                    hle (Nat.le_succ lvl) (extends_set_top lvl γ _) hv1)
              have hv1r := valRel_apply0 ⟨hA, hwfA, hdsP, hwfB⟩ hA (hwfB a).1 hneu1' hvar hr1
              have heqA := ihVal jSub (lvl + 1) γ' (vt ++ [dom2]) (cB a) r1 r2 _ _
                (by simp [jSub, reqK] at hk ⊢; omega) hvtP (hwfB a).2.1 hv1r hv2r hcr
              exact eq_of_cast_eq (hwfB a).1 (ULift.up.inj heqA)
            | neu n2 =>
              unfold NbE.convVal at h
              have hneq := ihNeu k' lvl γ vt n1 n2
                (.ty0 (.pi ds A cA B cB)) ⟨f1⟩ (.ty0 (.pi ds A cA B cB)) ⟨f2⟩
                (by simp [reqK] at hk; omega) hvt'
                ⟨hA, hwfA, hdsP, hwfB⟩ ⟨hA, hwfA, hdsP, hwfB⟩ hv1 hv2 h
              have hfEq : (⟨f1⟩ : El (.ty0 (.pi ds A cA B cB))) = ⟨f2⟩ := dyn_val_eq hneq
              exact congrFun (ULift.up.inj hfEq) a
            | _ => exact False.elim hv2
          | _ => exact False.elim hv1
        | sigma fs ss A cA B cB =>
          rw [valRel_sigma0_def] at hv1 hv2
          rcases hw with ⟨hfsF, hA, hwfA, hfsP, hwfB⟩
          cases v1 with
          | pair a1 b1 sig1 =>
            cases v2 with
            | pair a2 b2 sig2 =>
              unfold NbE.convVal at h
              cases sig1 with
              | sigma _ _ _ fstV sndCl =>
                rcases bind_ok_inv h with ⟨okA, hca, h1⟩
                cases okA with
                | false => simp [pure, Except.pure] at h1
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
                  rcases bind_ok_inv h1 with ⟨bTyV, hbTy, hcb⟩
                  have haEq : (⟨hA ▸ x1.down.1⟩ : El (.ty0 cA)) = ⟨hA ▸ x2.down.1⟩ :=
                    ihCT k' lvl γ vt fstV cA a1 a2 _ _ (by simp [reqK] at hk; omega) hvt' hwfA
                      hv1.2.2.1 (hv1.1 hA) (hv2.1 hA) hca
                  have h1eq : x1.down.1 = x2.down.1 := eq_of_cast_eq hA (ULift.up.inj haEq)
                  cases x1 with | up p1 =>
                  cases x2 with | up p2 =>
                  cases p1 with | mk p1a p1b =>
                  cases p2 with | mk p2a p2b =>
                  simp only at h1eq
                  subst h1eq
                  let jSub := k' - reqK f
                  have hle : reqK f + jSub ≤ k' := by simp [jSub, reqK] at hk ⊢; omega
                  have htb : TyRel jSub lvl γ bTyV (.ty0 (cB p1a)) :=
                    hv1.2.2.2 f jSub hle lvl γ (Nat.le_refl _) (extends_refl _ _)
                      a1 bTyV p1a hA
                      ((rel_mono k').1 (reqK f + jSub) lvl lvl γ γ a1 _ _ hle (Nat.le_refl _) (extends_refl _ _) (hv1.1 hA))
                      hbTy
                  have hvt2 : VarTypesMatchAt jSub lvl γ vt :=
                    varTypesMatchAt_mono (by omega) rfl (extends_refl lvl γ) hvt'
                  have hbEq := ihCT jSub lvl γ vt bTyV (cB p1a) b1 b2 _ _
                    (by simp [jSub, reqK] at hk ⊢; omega) hvt2 (hwfB p1a).2.1 htb
                    ((rel_mono k').1 jSub lvl lvl γ γ b1 _ _ (by omega) (Nat.le_refl _) (extends_refl _ _) (hv1.2.1 (hwfB p1a).1))
                    ((rel_mono k').1 jSub lvl lvl γ γ b2 _ _ (by omega) (Nat.le_refl _) (extends_refl _ _) (hv2.2.1 (hwfB p1a).1))
                    hcb
                  have h2eq : p1b = p2b := eq_of_cast_eq (hwfB p1a).1 (ULift.up.inj hbEq)
                  subst h2eq; rfl
              | _ => exact False.elim hv1.2.2
            | _ => simp [NbE.convVal, NbE.isCallable] at h
          | neu n1 =>
            cases v2 with
            | neu n2 =>
              unfold NbE.convVal at h
              have hneq := ihNeu k' lvl γ vt n1 n2
                (.ty0 (.sigma fs ss A cA B cB)) x1 (.ty0 (.sigma fs ss A cA B cB)) x2
                (by simp [reqK] at hk; omega) hvt'
                ⟨hfsF, hA, hwfA, hfsP, hwfB⟩ ⟨hfsF, hA, hwfA, hfsP, hwfB⟩ hv1 hv2 h
              exact dyn_val_eq hneq
            | lam _ _ _ => exact False.elim hv2
            | _ => simp [NbE.convVal] at h
          | _ => exact False.elim hv1
    -- Clause 7: convTyped at f + 1
    have hCT : ∀ k lvl γ vt tyV c0 v1 v2 x1 x2,
        reqK (f + 1) + 2 ≤ k → VarTypesMatchAt k lvl γ vt →
        WF0 c0 → TyRel k lvl γ tyV (.ty0 c0) →
        ValRel k lvl γ v1 (.ty0 c0) x1 → ValRel k lvl γ v2 (.ty0 c0) x2 →
        NbE.convTyped (f + 1) Env.empty lvl vt tyV v1 v2 = .ok true →
        x1 = x2 := by
      intro k lvl γ vt tyV c0 v1 v2 x1 x2 hk hvt hw hty hv1 hv2 h
      cases hk0 : k with
      | zero => simp [reqK] at hk; omega
      | succ k' =>
        subst hk0
        have hvt' := varTypesMatchAt_mono (Nat.le_succ k') rfl (extends_refl lvl γ) hvt
        unfold NbE.convTyped at h
        rcases bind_ok_inv h with ⟨isSP, hisp, h1⟩
        cases isSP with
        | true =>
          have hp := ihSP k' lvl γ vt tyV (.ty0 c0) (by simp [reqK] at hk; omega) hvt' hw
            ((rel_mono (k' + 1)).2.1 k' lvl lvl γ γ tyV _ (Nat.le_succ k') (Nat.le_refl _) (extends_refl _ _) hty) hisp
          exact el_subsing (.ty0 c0) hw hp x1 x2
        | false =>
          cases c0 with
          | prop P => exact el_subsing (.ty0 (.prop P)) trivial rfl x1 x2
          | pi ds' A cA B cB =>
            cases tyV with
            | pi _ ds cs dom cod =>
              rcases hw with ⟨hA, hwfA, hdsP, hwfB⟩
              rw [tyRel_pi_ty0_def] at hty
              rcases bind_ok_inv h1 with ⟨codX, hcodX, h2⟩
              rcases bind_ok_inv h2 with ⟨app1, happ1, h3⟩
              rcases bind_ok_inv h3 with ⟨app2, happ2, hct⟩
              cases x1 with | up f1 =>
              cases x2 with | up f2 =>
              apply congrArg ULift.up; funext a
              let jSub := k' - reqK f - 1
              let γ' := γ.set lvl ⟨.ty0 cA, ⟨hA ▸ a⟩⟩
              have hle : reqK f + jSub ≤ k' := by simp [jSub, reqK] at hk ⊢; omega
              have hvtP : VarTypesMatchAt jSub (lvl + 1) γ' (vt ++ [dom]) :=
                varTypesMatchAt_push ⟨hA ▸ a⟩
                  (varTypesMatchAt_mono (by omega) rfl (extends_refl lvl γ) hvt') hwfA
                  ((rel_mono k').2.1 jSub lvl lvl γ γ dom _ (by omega) (Nat.le_refl _) (extends_refl _ _) hty.2.2.2.1)
              have hvar := valRelAll_var_top lvl γ cA ⟨hA ▸ a⟩ (reqK f + jSub)
              have htyCod : TyRel jSub (lvl + 1) γ' codX (.ty0 (cB a)) :=
                hty.2.2.2.2 f jSub hle (lvl + 1) γ' (Nat.le_succ lvl) (extends_set_top lvl γ _)
                  (Val.var lvl) codX a hA hvar hcodX
              have hv1' := (rel_mono (k' + 1)).1 (reqK f + jSub + 1) lvl (lvl + 1) γ γ' v1 (.ty0 (.pi ds' A cA B cB)) ⟨f1⟩
                (by omega) (Nat.le_succ lvl) (extends_set_top lvl γ _) hv1
              have hv2' := (rel_mono (k' + 1)).1 (reqK f + jSub + 1) lvl (lvl + 1) γ γ' v2 (.ty0 (.pi ds' A cA B cB)) ⟨f2⟩
                (by omega) (Nat.le_succ lvl) (extends_set_top lvl γ _) hv2
              have happ1V := valRel_apply0 ⟨hA, hwfA, hdsP, hwfB⟩ hA (hwfB a).1 hv1' hvar happ1
              have happ2V := valRel_apply0 ⟨hA, hwfA, hdsP, hwfB⟩ hA (hwfB a).1 hv2' hvar happ2
              have heqA := ihCT jSub (lvl + 1) γ' (vt ++ [dom]) codX (cB a) app1 app2 _ _
                (by simp [jSub, reqK] at hk ⊢; omega) hvtP (hwfB a).2.1 htyCod happ1V happ2V hct
              exact eq_of_cast_eq (hwfB a).1 (ULift.up.inj heqA)
            | unitS => unfold TyRel at hty; cases hty
            | emptyS => unfold TyRel at hty; cases hty
            | sort s => unfold TyRel at hty; cases s with | sprop => cases hty | type l => cases l <;> cases hty
            | neu _ => unfold TyRel at hty; rcases hty with ⟨_, hbad, _⟩; cases hbad
            | _ => unfold TyRel at hty; exact False.elim hty
          | sigma fs' ss' A cA B cB =>
            cases tyV with
            | sigma _ fs ss fst snd =>
              rcases hw with ⟨hfsF, hA, hwfA, hfsP, hwfB⟩
              rw [tyRel_sigma_ty0_def] at hty
              rcases bind_ok_inv h1 with ⟨a1, ha1, h2⟩
              rcases bind_ok_inv h2 with ⟨a2, ha2, h3⟩
              rcases bind_ok_inv h3 with ⟨okA, hca, h4⟩
              cases okA with
              | false => simp [pure, Except.pure] at h4
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
                rcases bind_ok_inv h4 with ⟨bTy, hbTy, h5⟩
                rcases bind_ok_inv h5 with ⟨b1, hb1, h6⟩
                rcases bind_ok_inv h6 with ⟨b2, hb2, hcb⟩
                let jSub := k' - reqK f - 1
                have hle : reqK f + jSub ≤ k' := by simp [jSub, reqK] at hk ⊢; omega
                have hvt2 : VarTypesMatchAt (k' - 1) lvl γ vt :=
                  varTypesMatchAt_mono (by omega) rfl (extends_refl lvl γ) hvt'
                have hv1' := (rel_mono (k' + 1)).1 (k' - 1 + 2) lvl lvl γ γ v1 _ x1 (by omega) (Nat.le_refl _) (extends_refl _ _) hv1
                have hv2' := (rel_mono (k' + 1)).1 (k' - 1 + 2) lvl lvl γ γ v2 _ x2 (by omega) (Nat.le_refl _) (extends_refl _ _) hv2
                have ha1V := valRel_projFst0 ⟨hfsF, hA, hwfA, hfsP, hwfB⟩ hA hv1' ha1
                have ha2V := valRel_projFst0 ⟨hfsF, hA, hwfA, hfsP, hwfB⟩ hA hv2' ha2
                have htyF := (rel_mono k').2.1 (k' - 1) lvl lvl γ γ fst _ (by omega) (Nat.le_refl _) (extends_refl _ _) hty.2.2.2.1
                have haEq := ihCT (k' - 1) lvl γ vt fst cA a1 a2 _ _ (by simp [reqK] at hk; omega) hvt2 hwfA htyF ha1V ha2V hca
                have h1eq : x1.down.1 = x2.down.1 := eq_of_cast_eq hA (ULift.up.inj haEq)
                cases x1 with | up p1 =>
                cases x2 with | up p2 =>
                cases p1 with | mk p1a p1b =>
                cases p2 with | mk p2a p2b =>
                simp only at h1eq; subst h1eq
                have htyB : TyRel jSub lvl γ bTy (.ty0 (cB p1a)) :=
                  hty.2.2.2.2 f jSub hle lvl γ (Nat.le_refl _) (extends_refl _ _) a1 bTy p1a hA
                    ((rel_mono (k' - 1)).1 (reqK f + jSub) lvl lvl γ γ a1 _ _ (by simp [jSub, reqK] at hk ⊢; omega) (Nat.le_refl _) (extends_refl _ _) ha1V)
                    hbTy
                have hb1V := valRel_projSnd0 ⟨hfsF, hA, hwfA, hfsP, hwfB⟩ (hwfB p1a).1 hv1' hb1
                have hb2V := valRel_projSnd0 ⟨hfsF, hA, hwfA, hfsP, hwfB⟩ (hwfB p1a).1 hv2' hb2
                have hvt3 : VarTypesMatchAt jSub lvl γ vt :=
                  varTypesMatchAt_mono (by omega) rfl (extends_refl lvl γ) hvt'
                have hbEq := ihCT jSub lvl γ vt bTy (cB p1a) b1 b2 _ _ (by simp [jSub, reqK] at hk ⊢; omega)
                  hvt3 (hwfB p1a).2.1 htyB
                  ((rel_mono (k' - 1)).1 jSub lvl lvl γ γ b1 _ _ (by omega) (Nat.le_refl _) (extends_refl _ _) hb1V)
                  ((rel_mono (k' - 1)).1 jSub lvl lvl γ γ b2 _ _ (by omega) (Nat.le_refl _) (extends_refl _ _) hb2V)
                  hcb
                have h2eq : p1b = p2b := eq_of_cast_eq (hwfB p1a).1 (ULift.up.inj hbEq)
                subst h2eq; rfl
            | unitS => unfold TyRel at hty; cases hty
            | emptyS => unfold TyRel at hty; cases hty
            | sort s => unfold TyRel at hty; cases s with | sprop => cases hty | type l => cases l <;> cases hty
            | neu _ => unfold TyRel at hty; rcases hty with ⟨_, hbad, _⟩; cases hbad
            | _ => unfold TyRel at hty; exact False.elim hty
          | sortSProp =>
            cases tyV with
            | sort s =>
              cases s with
              | sprop =>
                exact ihVal k' lvl γ vt .sortSProp v1 v2 x1 x2 (by simp [reqK] at hk; omega) hvt' trivial
                  ((rel_mono (k' + 1)).1 k' lvl lvl γ γ v1 _ x1 (Nat.le_succ k') (Nat.le_refl _) (extends_refl _ _) hv1)
                  ((rel_mono (k' + 1)).1 k' lvl lvl γ γ v2 _ x2 (Nat.le_succ k') (Nat.le_refl _) (extends_refl _ _) hv2) h1
              | type l => unfold TyRel at hty; cases l <;> cases hty
            | unitS => unfold TyRel at hty; cases hty
            | emptyS => unfold TyRel at hty; cases hty
            | neu _ => unfold TyRel at hty; rcases hty with ⟨_, hbad, _⟩; cases hbad
            | _ => unfold TyRel at hty; exact False.elim hty
    exact ⟨hInf, hSP, hNeu, hTy0, hSub, hVal, hCT⟩

-- ==================== 6. Quotation, Bidirectional Checker Soundness & Unconditional Consistency ====================

private theorem tyRel_zero (lvl : Nat) (γ : SEnv) (v : Val) (c : SemTy) : TyRel 0 lvl γ v c := by
  simp [TyRel]

private theorem tyRelAll_sortSProp (lvl : Nat) (γ : SEnv) :
    TyRelAll lvl γ (.sort .sprop) SemTy.sortSProp :=
  fun k => by cases k <;> simp [TyRel, SemTy.sortSProp]

private theorem tyRelAll_sortType0 (lvl : Nat) (γ : SEnv) :
    TyRelAll lvl γ (.sort (.type .zero)) .sortType0 :=
  fun k => by cases k <;> simp [TyRel]

private theorem tyRelAll_unitS (lvl : Nat) (γ : SEnv) :
    TyRelAll lvl γ .unitS SemTy.unitS :=
  fun k => by cases k <;> simp [TyRel, SemTy.unitS]

private theorem tyRelAll_emptyS (lvl : Nat) (γ : SEnv) :
    TyRelAll lvl γ .emptyS SemTy.emptyS :=
  fun k => by cases k <;> simp [TyRel, SemTy.emptyS]

private theorem valRel_sortSProp_iff (k lvl : Nat) (γ : SEnv) (v : Val) (x : El (.ty0 .sortSProp)) :
    ValRel (k + 1) lvl γ v (.ty0 .sortSProp) x ↔ TyRel k lvl γ v (.ty0 (.prop x.down)) := by
  simp only [ValRel]

private theorem valRel_sortType0_iff (k lvl : Nat) (γ : SEnv) (v : Val) (x : El .sortType0) :
    ValRel (k + 1) lvl γ v .sortType0 x ↔ TyRel k lvl γ v (.ty0 x.1) := by
  simp only [ValRel]

private theorem valRel_sortSProp_mp {k lvl : Nat} {γ : SEnv} {v : Val} {P : Prop}
    (h : ValRel (k + 1) lvl γ v SemTy.sortSProp ⟨P⟩) : TyRel k lvl γ v (.ty0 (.prop P)) :=
  (valRel_sortSProp_iff k lvl γ v ⟨P⟩).mp h

private theorem valRel_sortSProp_mpr {k lvl : Nat} {γ : SEnv} {v : Val} {P : Prop}
    (h : TyRel k lvl γ v (.ty0 (.prop P))) : ValRel (k + 1) lvl γ v SemTy.sortSProp ⟨P⟩ :=
  (valRel_sortSProp_iff k lvl γ v ⟨P⟩).mpr h

private theorem valRel_sortType0_mp {k lvl : Nat} {γ : SEnv} {v : Val} {x : Ty0}
    (h : ValRel (k + 1) lvl γ v .sortType0 x) : TyRel k lvl γ v (.ty0 x.1) :=
  (valRel_sortType0_iff k lvl γ v x).mp h

private theorem valRel_sortType0_mpr {k lvl : Nat} {γ : SEnv} {v : Val} {x : Ty0}
    (h : TyRel k lvl γ v (.ty0 x.1)) : ValRel (k + 1) lvl γ v .sortType0 x :=
  (valRel_sortType0_iff k lvl γ v x).mpr h

private theorem valRel_dyn_eq {k lvl : Nat} {γ : SEnv} {v : Val} {c1 c2 : SemTy} {x1 : El c1} {x2 : El c2}
    (h : (⟨c1, x1⟩ : Dyn) = ⟨c2, x2⟩) (hv : ValRel k lvl γ v c1 x1) : ValRel k lvl γ v c2 x2 := by
  cases h; exact hv

private theorem valRel_eq_ty {k lvl : Nat} {γ : SEnv} {v : Val} {c1 c2 : SemTy}
    (h : c1 = c2) (x : El c1) (hv : ValRel k lvl γ v c1 x) : ValRel k lvl γ v c2 (h ▸ x) := by
  subst h; exact hv

private theorem valRel_pi_sem_def (k lvl : Nat) (γ : SEnv) (nm : String) (domV : Val) (cl : Closure)
    (ds : Bool) (A : Type 0) (cA : Code0) (B : A → Type 1) (cB : A → SemTy)
    (fn : El (.pi ds A cA B cB)) :
    ValRel (k + 1) lvl γ (.lam nm domV cl) (.pi ds A cA B cB) fn ↔
      TyRel k lvl γ domV (.ty0 cA) ∧
      ∀ (f j : Nat), reqK f + j ≤ k → ∀ (lvl' : Nat) (γ' : SEnv), lvl ≤ lvl' → Extends lvl γ γ' →
        ∀ (aV rV : Val) (a : A) (hA : A = El0 cA) (hB : B a = El (cB a)),
          ValRel (reqK f + j) lvl' γ' aV (.ty0 cA) ⟨hA ▸ a⟩ →
          NbE.applyClosure f Env.empty cl aV = .ok rV →
          ValRel j lvl' γ' rV (cB a) (hB ▸ fn a) := by
  simp only [ValRel]

/-- `γ` is a valid semantic valuation matching executable `ctx : Check.LocalCtx`
    (every local variable in `ctx` lives in `Code0`). -/
def CtxSat (ctx : Check.LocalCtx) (γ : SEnv) : Prop :=
  ctx.types.length = ctx.lvl ∧
  ctx.vals = Aletheia.Proofs.idVals ctx.lvl ∧
  ∀ l : Nat, l < ctx.lvl →
    ∃ tyV c0, ctx.types[l]? = some tyV ∧ (γ l).ty = .ty0 c0 ∧ WF0 c0 ∧ TyRelAll ctx.lvl γ tyV (.ty0 c0)

/-- Runtime NbE value environment `ρ` realizes `γ` at depth `n` inside Kripke world `(lvl, γ')` up to step `k`. -/
def EnvMatchesAt (k lvl : Nat) (γ' : SEnv) (ρ : List Val) (n : Nat) (γ : SEnv) : Prop :=
  ρ.length = n ∧
  ∀ l : Nat, l < n → ∃ v, ρ[l]? = some v ∧ ValRel k lvl γ' v (γ l).ty (γ l).val

/-- `t` evaluates under every matching NbE environment `ρ` (with step budget `reqK f + j + 1`)
    to a value satisfying `TyRel j _ _ _ c`. -/
def TermTySem (n : Nat) (γ : SEnv) (t : Term) (c : SemTy) : Prop :=
  ∀ (f j lvl' : Nat) (γ' : SEnv) (ρ : List Val) (v : Val),
    EnvMatchesAt (reqK f + j + 1) lvl' γ' ρ n γ →
    NbE.eval f Env.empty ρ t = .ok v →
    TyRel j lvl' γ' v c

/-- `t` evaluates under every matching NbE environment `ρ` (with step budget `reqK f + j`)
    to a value satisfying `ValRel j _ _ _ c x`. -/
def TermValSem (n : Nat) (γ : SEnv) (t : Term) (c : SemTy) (x : El c) : Prop :=
  ∀ (f j lvl' : Nat) (γ' : SEnv) (ρ : List Val) (v : Val),
    EnvMatchesAt (reqK f + j) lvl' γ' ρ n γ →
    NbE.eval f Env.empty ρ t = .ok v →
    ValRel j lvl' γ' v c x

private theorem idVals_succ (n : Nat) :
    Aletheia.Proofs.idVals (n + 1) = Aletheia.Proofs.idVals n ++ [Val.var n] := by
  simp [Aletheia.Proofs.idVals, List.range_succ]

private theorem idVals_getElem? {n l : Nat} (hl : l < n) :
    (Aletheia.Proofs.idVals n)[l]? = some (Val.var l) := by
  simp [Aletheia.Proofs.idVals, hl]

theorem ctxSat_empty (γ : SEnv) : CtxSat Check.LocalCtx.empty γ := by
  refine ⟨rfl, rfl, fun l hl => ?_⟩
  simp [Check.LocalCtx.empty, Check.LocalCtx.lvl] at hl

theorem ctxSat_varTypesMatchAt {ctx : Check.LocalCtx} {γ : SEnv} (h : CtxSat ctx γ) (k : Nat) :
    VarTypesMatchAt k ctx.lvl γ ctx.types := by
  refine ⟨h.1, fun l hl => ?_⟩
  rcases h.2.2 l hl with ⟨tyV, c0, hget, hty, hwf, ht⟩
  exact ⟨tyV, c0, hget, hty, hwf, ht k⟩

theorem ctxSat_push {ctx : Check.LocalCtx} {γ : SEnv} {domV : Val} {c0 : Code0}
    (x : El (.ty0 c0)) (h : CtxSat ctx γ) (hwf : WF0 c0) (hdom : TyRelAll ctx.lvl γ domV (.ty0 c0)) :
    CtxSat (ctx.push domV) (γ.set ctx.lvl ⟨.ty0 c0, x⟩) := by
  have hlvl : (ctx.push domV).lvl = ctx.lvl + 1 := by
    simp [Check.LocalCtx.push, Check.LocalCtx.lvl]
  refine ⟨?_, ?_, fun l hl => ?_⟩
  · simp [Check.LocalCtx.push, Check.LocalCtx.lvl, h.1]
  · rw [hlvl, idVals_succ, ← h.2.1]; rfl
  · rw [hlvl] at hl
    by_cases hlt : l < ctx.lvl
    · rcases h.2.2 l hlt with ⟨tyV, c0', hget, hty, hwf', ht⟩
      refine ⟨tyV, c0', ?_, by rw [SEnv.set_ne γ _ (Nat.ne_of_lt hlt)]; exact hty, hwf', ?_⟩
      · simp only [Check.LocalCtx.push]
        rw [List.getElem?_append_left (by rw [h.1]; exact hlt)]
        exact hget
      · rw [hlvl]
        exact tyRelAll_mono (Nat.le_succ ctx.lvl) (extends_set_top ctx.lvl γ _) ht
    · have heq : l = ctx.lvl := by omega
      refine ⟨domV, c0, ?_, by rw [heq, SEnv.set_eq], hwf, ?_⟩
      · simp only [Check.LocalCtx.push]
        rw [heq, List.getElem?_append_right (by rw [h.1]; exact Nat.le_refl _), h.1, Nat.sub_self]
        rfl
      · rw [hlvl]
        exact tyRelAll_mono (Nat.le_succ ctx.lvl) (extends_set_top ctx.lvl γ _) hdom

theorem envMatchesAt_mono {k1 k2 lvl1 lvl2 n : Nat} {γ1 γ2 γ : SEnv} {ρ : List Val}
    (hk : k1 ≤ k2) (hlv : lvl1 ≤ lvl2) (hext : Extends lvl1 γ1 γ2)
    (h : EnvMatchesAt k2 lvl1 γ1 ρ n γ) : EnvMatchesAt k1 lvl2 γ2 ρ n γ := by
  refine ⟨h.1, fun l hl => ?_⟩
  rcases h.2 l hl with ⟨v, hget, hv⟩
  exact ⟨v, hget, (rel_mono k2).1 k1 lvl1 lvl2 γ1 γ2 v (γ l).ty (γ l).val hk hlv hext hv⟩

theorem envMatchesAt_push {k lvl n : Nat} {γ' γ : SEnv} {ρ : List Val} {aV : Val} {c0 : Code0}
    (x : El (.ty0 c0)) (h : EnvMatchesAt k lvl γ' ρ n γ) (ha : ValRel k lvl γ' aV (.ty0 c0) x) :
    EnvMatchesAt k lvl γ' (ρ ++ [aV]) (n + 1) (γ.set n ⟨.ty0 c0, x⟩) := by
  refine ⟨by simp [h.1], fun l hl => ?_⟩
  by_cases hlt : l < n
  · rcases h.2 l hlt with ⟨v, hget, hv⟩
    refine ⟨v, ?_, ?_⟩
    · rw [List.getElem?_append_left (by rw [h.1]; exact hlt)]; exact hget
    · rw [SEnv.set_ne γ _ (Nat.ne_of_lt hlt)]; exact hv
  · have heq : l = n := by omega
    subst heq
    refine ⟨aV, ?_, ?_⟩
    · rw [List.getElem?_append_right (by rw [h.1]; exact Nat.le_refl _), h.1, Nat.sub_self]; rfl
    · rw [SEnv.set_eq]; exact ha

theorem envMatchesAt_id {ctx : Check.LocalCtx} {γ : SEnv} (h : CtxSat ctx γ) (k : Nat) :
    EnvMatchesAt k ctx.lvl γ ctx.vals ctx.lvl γ := by
  refine ⟨by rfl, fun l hl => ?_⟩
  rcases h.2.2 l hl with ⟨_, c0, _, hty, _, _⟩
  refine ⟨Val.var l, by rw [h.2.1]; exact idVals_getElem? hl, ?_⟩
  have hneu : NeuRelAll ctx.lvl γ (.var l) (γ l).ty (γ l).val := by
    intro m
    cases m with
    | zero => simp [NeuRel]
    | succ _ => simp only [NeuRel]; exact ⟨hl, trivial, c0, hty⟩
  exact valRelAll_of_neu hneu k

theorem termTySem_eval_self {ctx : Check.LocalCtx} {γ : SEnv} {t : Term} {c : SemTy} {f : Nat} {v : Val}
    (hctx : CtxSat ctx γ) (ht : TermTySem ctx.lvl γ t c) (heval : NbE.eval f Env.empty ctx.vals t = .ok v) :
    TyRelAll ctx.lvl γ v c :=
  fun j => ht f j ctx.lvl γ ctx.vals v (envMatchesAt_id hctx (reqK f + j + 1)) heval

theorem termValSem_eval_self {ctx : Check.LocalCtx} {γ : SEnv} {t : Term} {c : SemTy} {x : El c} {f : Nat} {v : Val}
    (hctx : CtxSat ctx γ) (ht : TermValSem ctx.lvl γ t c x) (heval : NbE.eval f Env.empty ctx.vals t = .ok v) :
    ValRelAll ctx.lvl γ v c x :=
  fun j => ht f j ctx.lvl γ ctx.vals v (envMatchesAt_id hctx (reqK f + j)) heval

private theorem termValSem_prop (n : Nat) (γ : SEnv) (t : Term) (P : Prop) (x : El (.ty0 (.prop P))) :
    TermValSem n γ t (.ty0 (.prop P)) x :=
  fun _ j _ _ _ _ _ _ => valRel_of_isProp0 j _ _ _ (.prop P) x rfl

private theorem valRel_apply_sem {f j lvl : Nat} {γ : SEnv} {fnV aV rV : Val}
    {ds : Bool} {A : Type 0} {cA : Code0} {B : A → Type 1} {cB : A → SemTy}
    {fn : El (.pi ds A cA B cB)} {a : A}
    (hA : A = El0 cA) (hB : B a = El (cB a))
    (hfn : ValRel (reqK f + j + 1) lvl γ fnV (.pi ds A cA B cB) fn)
    (ha : ValRel (reqK f + j) lvl γ aV (.ty0 cA) ⟨hA ▸ a⟩)
    (happ : NbE.apply f Env.empty fnV aV = .ok rV) :
    ValRel j lvl γ rV (cB a) (hB ▸ fn a) := by
  unfold ValRel at hfn
  cases f with
  | zero => simp [NbE.apply] at happ
  | succ f' =>
    cases fnV with
    | lam _ _ cl =>
      simp only [NbE.apply] at happ
      have hle : reqK f' + j ≤ reqK (f' + 1) + j := by simp only [reqK]; omega
      have ha' := (rel_mono (reqK (f' + 1) + j)).1 (reqK f' + j) lvl lvl γ γ aV (.ty0 cA) ⟨hA ▸ a⟩
        hle (Nat.le_refl _) (extends_refl _ _) ha
      exact hfn.2 f' j hle lvl γ (Nat.le_refl lvl) (extends_refl lvl γ) aV rV a hA hB ha' happ
    | _ => exact False.elim hfn

/-- Mutual soundness invariant for `NbE.quote` and `NbE.quoteNeutral` at fuel `f`. -/
def QuoteSoundAt (f : Nat) : Prop :=
  -- 1. quote on types
  (∀ k lvl γ v c t,
    WF c → TyRel (k + reqK f) lvl γ v c → NbE.quote f Env.empty lvl v = .ok t →
    ∀ fE j lvl' γ' ρ v', reqK fE + j + 1 ≤ k →
      EnvMatchesAt (reqK fE + j + 1) lvl' γ' ρ lvl γ →
      NbE.eval fE Env.empty ρ t = .ok v' →
      TyRel j lvl' γ' v' c) ∧
  -- 2. quote on `Code0` values
  (∀ k lvl γ v c0 x t,
    WF0 c0 → ValRel (k + reqK f + 1) lvl γ v (.ty0 c0) x → NbE.quote f Env.empty lvl v = .ok t →
    ∀ fE j lvl' γ' ρ v', reqK fE + j ≤ k →
      EnvMatchesAt (reqK fE + j) lvl' γ' ρ lvl γ →
      NbE.eval fE Env.empty ρ t = .ok v' →
      ValRel j lvl' γ' v' (.ty0 c0) x) ∧
  -- 3. quoteNeutral on neutrals
  (∀ k lvl γ n c x t,
    WF c → NeuRel (k + reqK f + 1) lvl γ n c x → NbE.quoteNeutral f Env.empty lvl n = .ok t →
    ∀ fE j lvl' γ' ρ v', reqK fE + j ≤ k →
      EnvMatchesAt (reqK fE + j) lvl' γ' ρ lvl γ →
      NbE.eval fE Env.empty ρ t = .ok v' →
      ValRel j lvl' γ' v' c x)

/-- **THEOREM (Unconditional Soundness of Executable `NbE.quote` & `NbE.quoteNeutral`)**. -/
theorem quote_sound : ∀ f : Nat, QuoteSoundAt f
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ h; simp [NbE.quote] at h
    · intro _ _ _ _ _ _ _ _ _ h; simp [NbE.quote] at h
    · intro _ _ _ _ _ _ _ _ _ h; simp [NbE.quoteNeutral] at h
  | f + 1 => by
    have ⟨ihTy, ihVal, ihNeu⟩ := quote_sound f
    -- Clause 1: quote on types at f + 1
    have hTy : ∀ k lvl γ v c t,
        WF c → TyRel (k + reqK (f + 1)) lvl γ v c → NbE.quote (f + 1) Env.empty lvl v = .ok t →
        ∀ fE j lvl' γ' ρ v', reqK fE + j + 1 ≤ k →
          EnvMatchesAt (reqK fE + j + 1) lvl' γ' ρ lvl γ →
          NbE.eval fE Env.empty ρ t = .ok v' →
          TyRel j lvl' γ' v' c := by
      intro k lvl γ v c t hwf ht hq fE j lvl' γ' ρ v' hkj hρ hev
      have hsucc : k + reqK (f + 1) = (k + 3 * reqK f + 7) + 1 := by simp only [reqK]; omega
      rw [hsucc] at ht
      unfold TyRel at ht
      unfold NbE.quote at hq
      cases v with
      | unitS =>
        cases hq; subst ht
        cases fE with
        | zero => simp [NbE.eval] at hev
        | succ _ =>
          simp only [NbE.eval, Except.ok.injEq] at hev; subst hev
          cases j with | zero => simp [TyRel] | succ _ => simp [TyRel]
      | emptyS =>
        cases hq; subst ht
        cases fE with
        | zero => simp [NbE.eval] at hev
        | succ _ =>
          simp only [NbE.eval, Except.ok.injEq] at hev; subst hev
          cases j with | zero => simp [TyRel] | succ _ => simp [TyRel]
      | sort s =>
        cases hq
        cases s with
        | sprop =>
          subst ht
          cases fE with
          | zero => simp [NbE.eval] at hev
          | succ _ =>
            simp only [NbE.eval, Except.ok.injEq] at hev; subst hev
            cases j with | zero => simp [TyRel] | succ _ => simp [TyRel]
        | type l =>
          cases l with
          | zero =>
            subst ht
            cases fE with
            | zero => simp [NbE.eval] at hev
            | succ _ =>
              simp only [NbE.eval, Except.ok.injEq] at hev; subst hev
              cases j with | zero => simp [TyRel] | succ _ => simp [TyRel]
          | _ => exact False.elim ht
      | neu n =>
        rcases ht with ⟨P, rfl, hn⟩
        have hv' := ihNeu (k + 2 * reqK f + 6) lvl γ n SemTy.sortSProp ⟨P⟩ t SemTy.sortSProp_wf
          ((rel_mono (k + 3 * reqK f + 7)).2.2 (k + 2 * reqK f + 6 + reqK f + 1) lvl lvl γ γ n SemTy.sortSProp ⟨P⟩
            (by omega) (Nat.le_refl _) (extends_refl _ _) hn) hq fE (j + 1) lvl' γ' ρ v'
          (by omega) hρ hev
        exact valRel_sortSProp_mp hv'
      | pi name ds cs domV codCl =>
        rcases bind_ok_inv hq with ⟨domT, hqD, h1⟩
        rcases bind_ok_inv h1 with ⟨codV, hcodV, h2⟩
        rcases bind_ok_inv h2 with ⟨codT, hqC, h3⟩
        cases h3
        cases fE with
        | zero => simp [NbE.eval] at hev
        | succ fE' =>
          unfold NbE.eval at hev
          rcases bind_ok_inv hev with ⟨domV', hevD, h4⟩
          cases h4
          cases j with
          | zero => simp [TyRel]
          | succ j' =>
            cases c with
            | ty0 c0 =>
              cases c0 with
              | prop P =>
                rcases ht with ⟨hcs, cA, cB, hwfA, hdsP, hd, hcl, hiff⟩
                unfold TyRel
                refine ⟨hcs, cA, cB, hwfA, hdsP, ?_, ?_, hiff⟩
                · exact ihTy (k + 2 * reqK f + 7) lvl γ domV (.ty0 cA) domT hwfA
                    ((rel_mono (k + 3 * reqK f + 7)).2.1 (k + 2 * reqK f + 7 + reqK f) lvl lvl γ γ domV _
                      (by omega) (Nat.le_refl _) (extends_refl _ _) hd) hqD fE' j' lvl' γ' ρ domV'
                    (by simp only [reqK] at hkj; omega)
                    (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevD
                · intro fCl jCl hjCl lvl'' γ'' hlv'' hext'' aV rV a ha happ
                  cases fCl with
                  | zero => simp [NbE.applyClosure] at happ
                  | succ fB =>
                    simp only [NbE.applyClosure] at happ
                    let γ_a := γ.set lvl ⟨.ty0 cA, ⟨a⟩⟩
                    have hvar := valRelAll_var_top lvl γ cA ⟨a⟩ (reqK f + (k + 2 * reqK f + 7))
                    have hcodTy := hcl f (k + 2 * reqK f + 7) (by omega) (lvl + 1) γ_a
                      (Nat.le_succ lvl) (extends_set_top lvl γ _) (Val.var lvl) codV a hvar hcodV
                    have hρ' := envMatchesAt_push ⟨a⟩
                      (envMatchesAt_mono (by simp only [reqK] at hjCl hkj ⊢; omega) hlv'' hext'' hρ)
                      ((rel_mono (reqK (fB + 1) + jCl)).1 (reqK fB + jCl + 1) lvl'' lvl'' γ'' γ'' aV _ _
                        (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) ha)
                    exact ihTy (k + reqK f + 7) (lvl + 1) γ_a codV (.ty0 (.prop (cB a))) codT trivial
                      ((rel_mono (k + 2 * reqK f + 7)).2.1 (k + reqK f + 7 + reqK f) (lvl + 1) (lvl + 1) γ_a γ_a codV _
                        (by omega) (Nat.le_refl _) (extends_refl _ _) hcodTy) hqC fB jCl lvl'' γ'' (ρ ++ [aV]) rV
                      (by simp only [reqK] at hjCl hkj ⊢; omega) hρ' happ
              | pi ds' A cA B cB =>
                rcases hwf with ⟨hA, hwfA, _, hwfB⟩
                rcases ht with ⟨hds, hcsF, hcsL, hd, hcl⟩
                rw [tyRel_pi_ty0_def]
                refine ⟨hds, hcsF, hcsL, ?_, ?_⟩
                · exact ihTy (k + 2 * reqK f + 7) lvl γ domV (.ty0 cA) domT hwfA
                    ((rel_mono (k + 3 * reqK f + 7)).2.1 (k + 2 * reqK f + 7 + reqK f) lvl lvl γ γ domV _
                      (by omega) (Nat.le_refl _) (extends_refl _ _) hd) hqD fE' j' lvl' γ' ρ domV'
                    (by simp only [reqK] at hkj; omega)
                    (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevD
                · intro fCl jCl hjCl lvl'' γ'' hlv'' hext'' aV rV a hA' ha happ
                  cases fCl with
                  | zero => simp [NbE.applyClosure] at happ
                  | succ fB =>
                    simp only [NbE.applyClosure] at happ
                    let γ_a := γ.set lvl ⟨.ty0 cA, ⟨hA' ▸ a⟩⟩
                    have hvar := valRelAll_var_top lvl γ cA ⟨hA' ▸ a⟩ (reqK f + (k + 2 * reqK f + 7))
                    have hcodTy := hcl f (k + 2 * reqK f + 7) (by omega) (lvl + 1) γ_a
                      (Nat.le_succ lvl) (extends_set_top lvl γ _) (Val.var lvl) codV a hA' hvar hcodV
                    have hρ' := envMatchesAt_push ⟨hA' ▸ a⟩
                      (envMatchesAt_mono (by simp only [reqK] at hjCl hkj ⊢; omega) hlv'' hext'' hρ)
                      ((rel_mono (reqK (fB + 1) + jCl)).1 (reqK fB + jCl + 1) lvl'' lvl'' γ'' γ'' aV _ _
                        (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) ha)
                    exact ihTy (k + reqK f + 7) (lvl + 1) γ_a codV (.ty0 (cB a)) codT (hwfB a).2.1
                      ((rel_mono (k + 2 * reqK f + 7)).2.1 (k + reqK f + 7 + reqK f) (lvl + 1) (lvl + 1) γ_a γ_a codV _
                        (by omega) (Nat.le_refl _) (extends_refl _ _) hcodTy) hqC fB jCl lvl'' γ'' (ρ ++ [aV]) rV
                      (by simp only [reqK] at hjCl hkj ⊢; omega) hρ' happ
              | _ => exact False.elim ht
            | pi ds' A cA B cB =>
              rcases hwf with ⟨hA, hwfA, _, hwfB⟩
              rcases ht with ⟨hds, hcsF, hcsL, hd, hcl⟩
              rw [tyRel_pi_sem_def]
              refine ⟨hds, hcsF, hcsL, ?_, ?_⟩
              · exact ihTy (k + 2 * reqK f + 7) lvl γ domV (.ty0 cA) domT hwfA
                  ((rel_mono (k + 3 * reqK f + 7)).2.1 (k + 2 * reqK f + 7 + reqK f) lvl lvl γ γ domV _
                    (by omega) (Nat.le_refl _) (extends_refl _ _) hd) hqD fE' j' lvl' γ' ρ domV'
                  (by simp only [reqK] at hkj; omega)
                  (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevD
              · intro fCl jCl hjCl lvl'' γ'' hlv'' hext'' aV rV a hA' ha happ
                cases fCl with
                | zero => simp [NbE.applyClosure] at happ
                | succ fB =>
                  simp only [NbE.applyClosure] at happ
                  let γ_a := γ.set lvl ⟨.ty0 cA, ⟨hA' ▸ a⟩⟩
                  have hvar := valRelAll_var_top lvl γ cA ⟨hA' ▸ a⟩ (reqK f + (k + 2 * reqK f + 7))
                  have hcodTy := hcl f (k + 2 * reqK f + 7) (by omega) (lvl + 1) γ_a
                    (Nat.le_succ lvl) (extends_set_top lvl γ _) (Val.var lvl) codV a hA' hvar hcodV
                  have hρ' := envMatchesAt_push ⟨hA' ▸ a⟩
                    (envMatchesAt_mono (by simp only [reqK] at hjCl hkj ⊢; omega) hlv'' hext'' hρ)
                    ((rel_mono (reqK (fB + 1) + jCl)).1 (reqK fB + jCl + 1) lvl'' lvl'' γ'' γ'' aV _ _
                      (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) ha)
                  exact ihTy (k + reqK f + 7) (lvl + 1) γ_a codV (cB a) codT (hwfB a).2.1
                    ((rel_mono (k + 2 * reqK f + 7)).2.1 (k + reqK f + 7 + reqK f) (lvl + 1) (lvl + 1) γ_a γ_a codV _
                      (by omega) (Nat.le_refl _) (extends_refl _ _) hcodTy) hqC fB jCl lvl'' γ'' (ρ ++ [aV]) rV
                    (by simp only [reqK] at hjCl hkj ⊢; omega) hρ' happ
            | sortType0 => exact False.elim ht
      | sigma name fs ss fstV sndCl =>
        rcases bind_ok_inv hq with ⟨fstT, hqF, h1⟩
        rcases bind_ok_inv h1 with ⟨sndV, hsndV, h2⟩
        rcases bind_ok_inv h2 with ⟨sndT, hqS, h3⟩
        cases h3
        cases fE with
        | zero => simp [NbE.eval] at hev
        | succ fE' =>
          unfold NbE.eval at hev
          rcases bind_ok_inv hev with ⟨fstV', hevF, h4⟩
          cases h4
          cases j with
          | zero => simp [TyRel]
          | succ j' =>
            cases c with
            | ty0 c0 =>
              cases c0 with
              | prop P =>
                rcases ht with ⟨hfs, hss, PA, PB, hf, hs, hiff⟩
                unfold TyRel
                refine ⟨hfs, hss, PA, PB, ?_, ?_, hiff⟩
                · exact ihTy (k + 2 * reqK f + 7) lvl γ fstV (.ty0 (.prop PA)) fstT trivial
                    ((rel_mono (k + 3 * reqK f + 7)).2.1 (k + 2 * reqK f + 7 + reqK f) lvl lvl γ γ fstV _
                      (by omega) (Nat.le_refl _) (extends_refl _ _) hf) hqF fE' j' lvl' γ' ρ fstV'
                    (by simp only [reqK] at hkj; omega)
                    (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevF
                · intro fCl jCl hjCl lvl'' γ'' hlv'' hext'' aV rV a ha happ
                  cases fCl with
                  | zero => simp [NbE.applyClosure] at happ
                  | succ fB =>
                    simp only [NbE.applyClosure] at happ
                    let γ_a := γ.set lvl ⟨.ty0 (.prop PA), ⟨a⟩⟩
                    have hvar := valRelAll_var_top lvl γ (.prop PA) ⟨a⟩ (reqK f + (k + 2 * reqK f + 7))
                    have hsndTy := hs f (k + 2 * reqK f + 7) (by omega) (lvl + 1) γ_a
                      (Nat.le_succ lvl) (extends_set_top lvl γ _) (Val.var lvl) sndV a hvar hsndV
                    have hρ' := envMatchesAt_push (c0 := .prop PA) ⟨a⟩
                      (envMatchesAt_mono (by simp only [reqK] at hjCl hkj ⊢; omega) hlv'' hext'' hρ)
                      ((rel_mono (reqK (fB + 1) + jCl)).1 (reqK fB + jCl + 1) lvl'' lvl'' γ'' γ'' aV _ _
                        (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) ha)
                    exact ihTy (k + reqK f + 7) (lvl + 1) γ_a sndV (.ty0 (.prop (PB a))) sndT trivial
                      ((rel_mono (k + 2 * reqK f + 7)).2.1 (k + reqK f + 7 + reqK f) (lvl + 1) (lvl + 1) γ_a γ_a sndV _
                        (by omega) (Nat.le_refl _) (extends_refl _ _) hsndTy) hqS fB jCl lvl'' γ'' (ρ ++ [aV]) rV
                      (by simp only [reqK] at hjCl hkj ⊢; omega) hρ' happ
              | sigma fs' ss' A cA B cB =>
                rcases hwf with ⟨_, hA, hwfA, _, hwfB⟩
                rcases ht with ⟨hfs, hss, hfsF, hf, hs⟩
                rw [tyRel_sigma_ty0_def]
                refine ⟨hfs, hss, hfsF, ?_, ?_⟩
                · exact ihTy (k + 2 * reqK f + 7) lvl γ fstV (.ty0 cA) fstT hwfA
                    ((rel_mono (k + 3 * reqK f + 7)).2.1 (k + 2 * reqK f + 7 + reqK f) lvl lvl γ γ fstV _
                      (by omega) (Nat.le_refl _) (extends_refl _ _) hf) hqF fE' j' lvl' γ' ρ fstV'
                    (by simp only [reqK] at hkj; omega)
                    (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevF
                · intro fCl jCl hjCl lvl'' γ'' hlv'' hext'' aV rV a hA' ha happ
                  cases fCl with
                  | zero => simp [NbE.applyClosure] at happ
                  | succ fB =>
                    simp only [NbE.applyClosure] at happ
                    let γ_a := γ.set lvl ⟨.ty0 cA, ⟨hA' ▸ a⟩⟩
                    have hvar := valRelAll_var_top lvl γ cA ⟨hA' ▸ a⟩ (reqK f + (k + 2 * reqK f + 7))
                    have hsndTy := hs f (k + 2 * reqK f + 7) (by omega) (lvl + 1) γ_a
                      (Nat.le_succ lvl) (extends_set_top lvl γ _) (Val.var lvl) sndV a hA' hvar hsndV
                    have hρ' := envMatchesAt_push ⟨hA' ▸ a⟩
                      (envMatchesAt_mono (by simp only [reqK] at hjCl hkj ⊢; omega) hlv'' hext'' hρ)
                      ((rel_mono (reqK (fB + 1) + jCl)).1 (reqK fB + jCl + 1) lvl'' lvl'' γ'' γ'' aV _ _
                        (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) ha)
                    exact ihTy (k + reqK f + 7) (lvl + 1) γ_a sndV (.ty0 (cB a)) sndT (hwfB a).2.1
                      ((rel_mono (k + 2 * reqK f + 7)).2.1 (k + reqK f + 7 + reqK f) (lvl + 1) (lvl + 1) γ_a γ_a sndV _
                        (by omega) (Nat.le_refl _) (extends_refl _ _) hsndTy) hqS fB jCl lvl'' γ'' (ρ ++ [aV]) rV
                      (by simp only [reqK] at hjCl hkj ⊢; omega) hρ' happ
              | _ => exact False.elim ht
            | _ => exact False.elim ht
      | _ => exact False.elim ht
    -- Clause 2: quote on `Code0` values at f + 1
    have hVal : ∀ k lvl γ v c0 x t,
        WF0 c0 → ValRel (k + reqK (f + 1) + 1) lvl γ v (.ty0 c0) x → NbE.quote (f + 1) Env.empty lvl v = .ok t →
        ∀ fE j lvl' γ' ρ v', reqK fE + j ≤ k →
          EnvMatchesAt (reqK fE + j) lvl' γ' ρ lvl γ →
          NbE.eval fE Env.empty ρ t = .ok v' →
          ValRel j lvl' γ' v' (.ty0 c0) x := by
      intro k lvl γ v c0 x t hwf hv hq fE j lvl' γ' ρ v' hkj hρ hev
      have hsucc : k + reqK (f + 1) + 1 = (k + 3 * reqK f + 8) + 1 := by simp only [reqK]; omega
      cases c0 with
      | prop P => exact valRel_of_isProp0 j lvl' γ' v' (.prop P) x rfl
      | sortSProp =>
        cases j with
        | zero => exact valRel_zero _ _ _ _ _
        | succ j' =>
          exact valRel_sortSProp_mpr
            (hTy k lvl γ v (.ty0 (.prop x.down)) t trivial (valRel_sortSProp_mp hv)
              hq fE j' lvl' γ' ρ v' hkj hρ hev)
      | pi ds A cA B cB =>
        rw [hsucc, valRel_pi0_def] at hv
        rcases hwf with ⟨hA, hwfA, hdsP, hwfB⟩
        cases v with
        | neu n =>
          unfold NbE.quote at hq
          exact ihNeu (k + 2 * reqK f + 7) lvl γ n (.ty0 (.pi ds A cA B cB)) x t
            ⟨hA, hwfA, hdsP, hwfB⟩
            ((rel_mono (k + 3 * reqK f + 8)).2.2 (k + 2 * reqK f + 7 + reqK f + 1) lvl lvl γ γ n _ x
              (by omega) (Nat.le_refl _) (extends_refl _ _) hv) hq fE j lvl' γ' ρ v'
            (by omega) hρ hev
        | lam name domV cl =>
          unfold NbE.quote at hq
          rcases bind_ok_inv hq with ⟨domT, hqD, h1⟩
          rcases bind_ok_inv h1 with ⟨bodyV, hbodyV, h2⟩
          rcases bind_ok_inv h2 with ⟨bodyT, hqB, h3⟩
          cases h3
          cases fE with
          | zero => simp [NbE.eval] at hev
          | succ fE' =>
            unfold NbE.eval at hev
            rcases bind_ok_inv hev with ⟨domV', hevD, h4⟩
            cases h4
            cases j with
            | zero => exact valRel_zero _ _ _ _ _
            | succ j' =>
              rw [valRel_pi0_def]
              refine ⟨?_, ?_⟩
              · exact ihTy (k + 2 * reqK f + 8) lvl γ domV (.ty0 cA) domT hwfA
                  ((rel_mono (k + 3 * reqK f + 8)).2.1 (k + 2 * reqK f + 8 + reqK f) lvl lvl γ γ domV _
                    (by omega) (Nat.le_refl _) (extends_refl _ _) hv.1) hqD fE' j' lvl' γ' ρ domV'
                  (by simp only [reqK] at hkj; omega)
                  (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevD
              · intro fCl jCl hjCl lvl'' γ'' hlv'' hext'' aV rV a hA' hB' ha happ
                cases fCl with
                | zero => simp [NbE.applyClosure] at happ
                | succ fB =>
                  simp only [NbE.applyClosure] at happ
                  let γ_a := γ.set lvl ⟨.ty0 cA, ⟨hA' ▸ a⟩⟩
                  have hvar := valRelAll_var_top lvl γ cA ⟨hA' ▸ a⟩ (reqK f + (k + 2 * reqK f + 8))
                  have hbodyRel := hv.2 f (k + 2 * reqK f + 8) (by omega) (lvl + 1) γ_a
                    (Nat.le_succ lvl) (extends_set_top lvl γ _) (Val.var lvl) bodyV a hA' hB' hvar hbodyV
                  have hρ' := envMatchesAt_push ⟨hA' ▸ a⟩
                    (envMatchesAt_mono (by simp only [reqK] at hjCl hkj ⊢; omega) hlv'' hext'' hρ)
                    ((rel_mono (reqK (fB + 1) + jCl)).1 (reqK fB + jCl) lvl'' lvl'' γ'' γ'' aV _ _
                      (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) ha)
                  exact ihVal (k + reqK f + 7) (lvl + 1) γ_a bodyV (cB a) ⟨hB' ▸ x.down a⟩ bodyT (hwfB a).2.1
                    ((rel_mono (k + 2 * reqK f + 8)).1 (k + reqK f + 7 + reqK f + 1) (lvl + 1) (lvl + 1) γ_a γ_a bodyV _ _
                      (by omega) (Nat.le_refl _) (extends_refl _ _) hbodyRel) hqB fB jCl lvl'' γ'' (ρ ++ [aV]) rV
                    (by simp only [reqK] at hjCl hkj ⊢; omega) hρ' happ
        | _ => exact False.elim hv
      | sigma fs ss A cA B cB =>
        rw [hsucc, valRel_sigma0_def] at hv
        rcases hwf with ⟨hfsF, hA, hwfA, hfsP, hwfB⟩
        cases v with
        | neu n =>
          unfold NbE.quote at hq
          exact ihNeu (k + 2 * reqK f + 7) lvl γ n (.ty0 (.sigma fs ss A cA B cB)) x t
            ⟨hfsF, hA, hwfA, hfsP, hwfB⟩
            ((rel_mono (k + 3 * reqK f + 8)).2.2 (k + 2 * reqK f + 7 + reqK f + 1) lvl lvl γ γ n _ x
              (by omega) (Nat.le_refl _) (extends_refl _ _) hv) hq fE j lvl' γ' ρ v'
            (by omega) hρ hev
        | pair aV bV sigV =>
          unfold NbE.quote at hq
          rcases bind_ok_inv hq with ⟨aT, hqA, h1⟩
          rcases bind_ok_inv h1 with ⟨bT, hqB, h2⟩
          rcases bind_ok_inv h2 with ⟨sigT, hqS, h3⟩
          cases h3
          cases fE with
          | zero => simp [NbE.eval] at hev
          | succ fE' =>
            unfold NbE.eval at hev
            rcases bind_ok_inv hev with ⟨aV', hevA, h4⟩
            rcases bind_ok_inv h4 with ⟨bV', hevB, h5⟩
            rcases bind_ok_inv h5 with ⟨sigV', hevS, h6⟩
            cases h6
            cases j with
            | zero => exact valRel_zero _ _ _ _ _
            | succ j' =>
              rw [valRel_sigma0_def]
              rcases hv with ⟨ha, hb, hsig⟩
              refine ⟨fun hA' => ?_, fun hB' => ?_, ?_⟩
              · exact ihVal (k + 2 * reqK f + 7) lvl γ aV cA ⟨hA' ▸ x.down.1⟩ aT hwfA
                  ((rel_mono (k + 3 * reqK f + 8)).1 (k + 2 * reqK f + 7 + reqK f + 1) lvl lvl γ γ aV _ _
                    (by omega) (Nat.le_refl _) (extends_refl _ _) (ha hA')) hqA fE' j' lvl' γ' ρ aV'
                  (by simp only [reqK] at hkj; omega)
                  (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevA
              · exact ihVal (k + 2 * reqK f + 7) lvl γ bV (cB x.down.1) ⟨hB' ▸ x.down.2⟩ bT (hwfB x.down.1).2.1
                  ((rel_mono (k + 3 * reqK f + 8)).1 (k + 2 * reqK f + 7 + reqK f + 1) lvl lvl γ γ bV _ _
                    (by omega) (Nat.le_refl _) (extends_refl _ _) (hb hB')) hqB fE' j' lvl' γ' ρ bV'
                  (by simp only [reqK] at hkj; omega)
                  (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevB
              · cases sigV with
                | sigma nm fs' ss' fstV sndCl =>
                  rcases hsig with ⟨hf, hs⟩
                  cases hqS0 : f with
                  | zero => rw [hqS0] at hqS; simp [NbE.quote] at hqS
                  | succ f' =>
                    subst hqS0
                    unfold NbE.quote at hqS
                    rcases bind_ok_inv hqS with ⟨fstT, hqF, hs1⟩
                    rcases bind_ok_inv hs1 with ⟨sndV, hsndV, hs2⟩
                    rcases bind_ok_inv hs2 with ⟨sndT, hqSn, hs3⟩
                    cases hs3
                    cases fE' with
                    | zero => simp [NbE.eval] at hevS
                    | succ fE'' =>
                      unfold NbE.eval at hevS
                      rcases bind_ok_inv hevS with ⟨fstV', hevF, hs4⟩
                      cases hs4
                      have hqTy' := (quote_sound f').1
                      have hle1 : k + 2 * reqK (f' + 1) + 8 + reqK f' ≤ k + 3 * reqK (f' + 1) + 8 := by simp only [reqK]; omega
                      have hle2 : reqK fE'' + j' + 1 ≤ k + 2 * reqK (f' + 1) + 8 := by simp only [reqK] at hkj; omega
                      have hle3 : reqK fE'' + j' + 1 ≤ reqK (fE'' + 1 + 1) + (j' + 1) := by simp only [reqK]; omega
                      refine ⟨?_, ?_⟩
                      · exact hqTy' (k + 2 * reqK (f' + 1) + 8) lvl γ fstV (.ty0 cA) fstT hwfA
                          ((rel_mono (k + 3 * reqK (f' + 1) + 8)).2.1 (k + 2 * reqK (f' + 1) + 8 + reqK f') lvl lvl γ γ fstV _
                            hle1 (Nat.le_refl _) (extends_refl _ _) hf) hqF fE'' j' lvl' γ' ρ fstV'
                          hle2 (envMatchesAt_mono hle3 (Nat.le_refl _) (extends_refl _ _) hρ) hevF
                      · intro fCl jCl hjCl lvl'' γ'' hlv'' hext'' xV bTyV y hA' hx happ
                        cases fCl with
                        | zero => simp [NbE.applyClosure] at happ
                        | succ fB =>
                          simp only [NbE.applyClosure] at happ
                          let γ_y := γ.set lvl ⟨.ty0 cA, ⟨hA' ▸ y⟩⟩
                          have hvar := valRelAll_var_top lvl γ cA ⟨hA' ▸ y⟩ (reqK f' + (k + 2 * reqK (f' + 1) + 8))
                          have hleS1 : reqK f' + (k + 2 * reqK (f' + 1) + 8) ≤ k + 3 * reqK (f' + 1) + 8 := by simp only [reqK]; omega
                          have hsndTy := hs f' (k + 2 * reqK (f' + 1) + 8) hleS1
                            (lvl + 1) γ_y (Nat.le_succ lvl) (extends_set_top lvl γ _) (Val.var lvl) sndV y hA' hvar hsndV
                          have hleS2 : reqK fB + jCl + 1 ≤ reqK (fE'' + 1 + 1) + (j' + 1) := by simp only [reqK] at hjCl hkj ⊢; omega
                          have hleS3 : reqK fB + jCl + 1 ≤ reqK (fB + 1) + jCl := by simp only [reqK]; omega
                          have hρ' := envMatchesAt_push ⟨hA' ▸ y⟩
                            (envMatchesAt_mono hleS2 hlv'' hext'' hρ)
                            ((rel_mono (reqK (fB + 1) + jCl)).1 (reqK fB + jCl + 1) lvl'' lvl'' γ'' γ'' xV (.ty0 cA) ⟨hA' ▸ y⟩
                              hleS3 (Nat.le_refl _) (extends_refl _ _) hx)
                          have hleS4 : k + reqK (f' + 1) + 8 + reqK f' ≤ k + 2 * reqK (f' + 1) + 8 := by simp only [reqK]; omega
                          have hleS5 : reqK fB + jCl + 1 ≤ k + reqK (f' + 1) + 8 := by simp only [reqK] at hjCl hkj ⊢; omega
                          exact hqTy' (k + reqK (f' + 1) + 8) (lvl + 1) γ_y sndV (.ty0 (cB y)) sndT (hwfB y).2.1
                            ((rel_mono (k + 2 * reqK (f' + 1) + 8)).2.1 (k + reqK (f' + 1) + 8 + reqK f') (lvl + 1) (lvl + 1) γ_y γ_y sndV _
                              hleS4 (Nat.le_refl _) (extends_refl _ _) hsndTy) hqSn fB jCl lvl'' γ'' (ρ ++ [xV]) bTyV
                            hleS5 hρ' happ
                | _ => exact False.elim hsig
        | _ => exact False.elim hv
    -- Clause 3: quoteNeutral on neutrals at f + 1
    have hNeu : ∀ k lvl γ n c x t,
        WF c → NeuRel (k + reqK (f + 1) + 1) lvl γ n c x → NbE.quoteNeutral (f + 1) Env.empty lvl n = .ok t →
        ∀ fE j lvl' γ' ρ v', reqK fE + j ≤ k →
          EnvMatchesAt (reqK fE + j) lvl' γ' ρ lvl γ →
          NbE.eval fE Env.empty ρ t = .ok v' →
          ValRel j lvl' γ' v' c x := by
      intro k lvl γ n c x t hwf hn hq fE j lvl' γ' ρ v' hkj hρ hev
      have hsucc : k + reqK (f + 1) + 1 = (k + 3 * reqK f + 8) + 1 := by simp only [reqK]; omega
      rw [hsucc] at hn
      unfold NeuRel at hn
      unfold NbE.quoteNeutral at hq
      cases n with
      | var l =>
        rcases hn with ⟨hlt, hget, _⟩
        have hnot : ¬ (lvl ≤ l) := Nat.not_le.mpr hlt
        simp only [hnot, ↓reduceIte, Except.ok.injEq] at hq
        subst hq
        cases fE with
        | zero => simp [NbE.eval] at hev
        | succ fE' =>
          unfold NbE.eval at hev
          have hlen : ρ.length = lvl := hρ.1
          have hltNat : (l : Nat) < lvl := hlt
          have hlt2 : ¬ (lvl - l - 1 ≥ ρ.length) := by omega
          simp only [hlt2, ↓reduceIte] at hev
          have hidx : ρ.length - 1 - (lvl - l - 1) = l := by omega
          rw [hidx] at hev
          rcases hρ.2 l hlt with ⟨v, hgetV, hv⟩
          rw [hgetV] at hev; cases hev
          have hv' : ValRel (reqK (fE' + 1) + j) lvl' γ' v' c x := valRel_dyn_eq hget hv
          exact (rel_mono (reqK (fE' + 1) + j)).1 j lvl' lvl' γ' γ' v' c x
            (by omega) (Nat.le_refl _) (extends_refl _ _) hv'
      | app fn a =>
        rcases hn with ⟨ds, cA, cB, fnVal, d, hwfPi, hfn, ha, heq⟩
        rcases bind_ok_inv hq with ⟨fnT, hqFn, h1⟩
        rcases bind_ok_inv h1 with ⟨aT, hqA, h2⟩
        cases h2
        cases fE with
        | zero => simp [NbE.eval] at hev
        | succ fE' =>
          unfold NbE.eval at hev
          rcases bind_ok_inv hev with ⟨fnV', hevFn, h3⟩
          rcases bind_ok_inv h3 with ⟨aV', hevA, happ⟩
          let cPi : SemTy := .ty0 (.pi ds (El0 cA) cA (fun y => El0 (cB y)) cB)
          have hfnRel := ihNeu (k + 2 * reqK f + 7) lvl γ fn cPi fnVal fnT hwfPi
            ((rel_mono (k + 3 * reqK f + 8)).2.2 (k + 2 * reqK f + 7 + reqK f + 1) lvl lvl γ γ fn cPi fnVal
              (by omega) (Nat.le_refl _) (extends_refl _ _) hfn) hqFn fE' (reqK fE' + j + 1) lvl' γ' ρ fnV'
            (by simp only [reqK] at hkj; omega)
            (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevFn
          have haRel := ihVal (k + 2 * reqK f + 7) lvl γ a cA ⟨d⟩ aT hwfPi.2.1
            ((rel_mono (k + 3 * reqK f + 8)).1 (k + 2 * reqK f + 7 + reqK f + 1) lvl lvl γ γ a _ _
              (by omega) (Nat.le_refl _) (extends_refl _ _) ha) hqA fE' (reqK fE' + j) lvl' γ' ρ aV'
            (by simp only [reqK] at hkj; omega)
            (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevA
          have hres := valRel_apply0 hwfPi rfl rfl hfnRel haRel happ
          cases heq; exact hres
      | fst p =>
        rcases hn with ⟨fs, ss, cA, cB, pr, hwfSig, hp, heq⟩
        rcases bind_ok_inv hq with ⟨pT, hqP, h1⟩
        cases h1
        cases fE with
        | zero => simp [NbE.eval] at hev
        | succ fE' =>
          unfold NbE.eval at hev
          rcases bind_ok_inv hev with ⟨pV', hevP, hpf⟩
          let cSig : SemTy := .ty0 (.sigma fs ss (El0 cA) cA (fun y => El0 (cB y)) cB)
          have hpRel := ihNeu (k + 2 * reqK f + 7) lvl γ p cSig pr pT hwfSig
            ((rel_mono (k + 3 * reqK f + 8)).2.2 (k + 2 * reqK f + 7 + reqK f + 1) lvl lvl γ γ p cSig pr
              (by omega) (Nat.le_refl _) (extends_refl _ _) hp) hqP fE' (j + 2) lvl' γ' ρ pV'
            (by simp only [reqK] at hkj; omega)
            (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevP
          have hres := valRel_projFst0 hwfSig rfl hpRel hpf
          cases heq; exact hres
      | snd p =>
        rcases hn with ⟨fs, ss, cA, cB, pr, hwfSig, hp, heq⟩
        rcases bind_ok_inv hq with ⟨pT, hqP, h1⟩
        cases h1
        cases fE with
        | zero => simp [NbE.eval] at hev
        | succ fE' =>
          unfold NbE.eval at hev
          rcases bind_ok_inv hev with ⟨pV', hevP, hps⟩
          let cSig : SemTy := .ty0 (.sigma fs ss (El0 cA) cA (fun y => El0 (cB y)) cB)
          have hpRel := ihNeu (k + 2 * reqK f + 7) lvl γ p cSig pr pT hwfSig
            ((rel_mono (k + 3 * reqK f + 8)).2.2 (k + 2 * reqK f + 7 + reqK f + 1) lvl lvl γ γ p cSig pr
              (by omega) (Nat.le_refl _) (extends_refl _ _) hp) hqP fE' (j + 2) lvl' γ' ρ pV'
            (by simp only [reqK] at hkj; omega)
            (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevP
          have hres := valRel_projSnd0 hwfSig rfl hpRel hps
          cases heq; exact hres
      | _ => exact False.elim hn
    exact ⟨hTy, hVal, hNeu⟩

theorem quote_ty_termTySem {f lvl : Nat} {γ : SEnv} {v : Val} {c : SemTy} {t : Term}
    (hwf : WF c) (ht : TyRelAll lvl γ v c) (hq : NbE.quote f Env.empty lvl v = .ok t) :
    TermTySem lvl γ t c :=
  fun fE j lvl' γ' ρ v' hρ hev =>
    (quote_sound f).1 (reqK fE + j + 1) lvl γ v c t hwf (ht (reqK fE + j + 1 + reqK f)) hq fE j lvl' γ' ρ v'
      (Nat.le_refl _) hρ hev

/-- Step-indexed soundness of `Check.synth` on a quoted neutral `n`: returns a type realizing `c`. -/
theorem quoteNeutral_synth_sound :
    ∀ (f k : Nat) (ctx : Check.LocalCtx) (γ : SEnv) (n : Neutral) (c : SemTy) (x : El c)
      (t : Term) (fS : Nat) (tyV : Val),
      CtxSat ctx γ → WF c → NeuRel (k + reqK f + reqK fS + 4) ctx.lvl γ n c x →
      NbE.quoteNeutral f Env.empty ctx.lvl n = .ok t →
      Check.synth fS Env.empty ctx t = .ok tyV →
      TyRel k ctx.lvl γ tyV c
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, hq, _ => by simp [NbE.quoteNeutral] at hq
  | f + 1, k, ctx, γ, n, c, x, t, fS, tyV, hctx, hwf, hn, hq, hs => by
    cases fS with
    | zero => simp [Check.synth] at hs
    | succ fS' =>
      have hsucc : k + reqK (f + 1) + reqK (fS' + 1) + 4 = (k + reqK (f + 1) + reqK (fS' + 1) + 3) + 1 := by omega
      rw [hsucc] at hn
      unfold NeuRel at hn
      unfold NbE.quoteNeutral at hq
      cases n with
      | var l =>
        rcases hn with ⟨hlt, hget, _⟩
        have hltNat : (l : Nat) < ctx.lvl := hlt
        have hnot : ¬ (ctx.lvl ≤ l) := Nat.not_le.mpr hltNat
        simp only [hnot, ↓reduceIte, Except.ok.injEq] at hq
        subst hq
        unfold Check.synth at hs
        have hlt2 : ctx.lvl - l - 1 < ctx.types.length := by
          rw [hctx.1]
          exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.sub_pos_of_lt hltNat) Nat.zero_lt_one) (Nat.sub_le _ _)
        simp only [hlt2, ↓reduceIte] at hs
        have hidx : ctx.types.length - 1 - (ctx.lvl - l - 1) = l := by
          rw [hctx.1]
          have hsub : ctx.lvl - l - 1 + (l + 1) = ctx.lvl := by
            rw [Nat.sub_sub]; exact Nat.sub_add_cancel (Nat.succ_le_of_lt hltNat)
          have h1 : ctx.lvl - 1 = ctx.lvl - l - 1 + l := by
            conv => lhs; rw [← hsub, ← Nat.add_assoc, Nat.add_sub_cancel]
          rw [h1, Nat.add_sub_cancel_left]
        rw [hidx] at hs
        rcases hctx.2.2 l hlt with ⟨tyV', c0, hgetV, hty, _, htr⟩
        rw [hgetV] at hs; cases hs
        have hceq : c = .ty0 c0 := (congrArg Dyn.ty hget).symm.trans hty
        subst hceq
        exact htr k
      | app fn a =>
        rcases hn with ⟨ds, cA, cB, fnVal, d, hwfPi, hfn, ha, heq⟩
        rcases bind_ok_inv hq with ⟨fnT, hqFn, h1⟩
        rcases bind_ok_inv h1 with ⟨aT, hqA, h2⟩
        cases h2
        unfold Check.synth at hs
        rcases bind_ok_inv hs with ⟨fnTyV, hsFn, h3⟩
        cases fnTyV with
        | pi nm ds' cs' dom cod =>
          rcases bind_ok_inv h3 with ⟨_, _, h4⟩
          rcases bind_ok_inv h4 with ⟨aV, hevA, happ⟩
          let cPi : SemTy := .ty0 (.pi ds (El0 cA) cA (fun y => El0 (cB y)) cB)
          have hfnTy := quoteNeutral_synth_sound f (reqK fS' + k + 1) ctx γ fn
            cPi fnVal fnT fS' (.pi nm ds' cs' dom cod)
            hctx hwfPi
            ((rel_mono (k + reqK (f + 1) + reqK (fS' + 1) + 3)).2.2
              (reqK fS' + k + 1 + reqK f + reqK fS' + 4) ctx.lvl ctx.lvl γ γ fn cPi fnVal
              (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hfn)
            hqFn hsFn
          rw [tyRel_pi_ty0_def] at hfnTy
          have haRel := (quote_sound f).2.1 (reqK fS' + (reqK fS' + k)) ctx.lvl γ a cA ⟨d⟩ aT hwfPi.2.1
            ((rel_mono (k + reqK (f + 1) + reqK (fS' + 1) + 3)).1
              (reqK fS' + (reqK fS' + k) + reqK f + 1) ctx.lvl ctx.lvl γ γ a _ _
              (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) ha)
            hqA fS' (reqK fS' + k) ctx.lvl γ ctx.vals aV (Nat.le_refl _) (envMatchesAt_id hctx _) hevA
          have hceq : c = .ty0 (cB d) := congrArg Dyn.ty heq
          subst hceq
          exact hfnTy.2.2.2.2 fS' k (Nat.le_refl _) ctx.lvl γ (Nat.le_refl _) (extends_refl _ _) aV tyV d rfl haRel happ
        | _ => cases h3
      | fst p =>
        rcases hn with ⟨fs, ss, cA, cB, pr, hwfSig, hp, heq⟩
        rcases bind_ok_inv hq with ⟨pT, hqP, h1⟩
        cases h1
        unfold Check.synth at hs
        rcases bind_ok_inv hs with ⟨pTyV, hsP, h2⟩
        cases pTyV with
        | sigma nm fs' ss' fstV sndCl =>
          cases h2
          let cSig : SemTy := .ty0 (.sigma fs ss (El0 cA) cA (fun y => El0 (cB y)) cB)
          have hpTy := quoteNeutral_synth_sound f (k + 1) ctx γ p
            cSig pr pT fS' (.sigma nm fs' ss' tyV sndCl)
            hctx hwfSig
            ((rel_mono (k + reqK (f + 1) + reqK (fS' + 1) + 3)).2.2
              (k + 1 + reqK f + reqK fS' + 4) ctx.lvl ctx.lvl γ γ p cSig pr
              (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hp)
            hqP hsP
          rw [tyRel_sigma_ty0_def] at hpTy
          have hceq : c = .ty0 cA := congrArg Dyn.ty heq
          subst hceq
          exact hpTy.2.2.2.1
        | _ => cases h2
      | snd p =>
        rcases hn with ⟨fs, ss, cA, cB, pr, hwfSig, hp, heq⟩
        rcases bind_ok_inv hq with ⟨pT, hqP, h1⟩
        cases h1
        unfold Check.synth at hs
        rcases bind_ok_inv hs with ⟨pTyV, hsP, h2⟩
        cases pTyV with
        | sigma nm fs' ss' fstV sndCl =>
          rcases bind_ok_inv h2 with ⟨pV, hevP, h3⟩
          rcases bind_ok_inv h3 with ⟨aV, hpf, happ⟩
          let cSig : SemTy := .ty0 (.sigma fs ss (El0 cA) cA (fun y => El0 (cB y)) cB)
          have hpTy := quoteNeutral_synth_sound f (reqK fS' + k + 1) ctx γ p
            cSig pr pT fS' (.sigma nm fs' ss' fstV sndCl)
            hctx hwfSig
            ((rel_mono (k + reqK (f + 1) + reqK (fS' + 1) + 3)).2.2
              (reqK fS' + k + 1 + reqK f + reqK fS' + 4) ctx.lvl ctx.lvl γ γ p cSig pr
              (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hp)
            hqP hsP
          rw [tyRel_sigma_ty0_def] at hpTy
          have hpVal := (quote_sound f).2.2 (reqK fS' + (reqK fS' + k + 2)) ctx.lvl γ p
            cSig pr pT hwfSig
            ((rel_mono (k + reqK (f + 1) + reqK (fS' + 1) + 3)).2.2
              (reqK fS' + (reqK fS' + k + 2) + reqK f + 1) ctx.lvl ctx.lvl γ γ p cSig pr
              (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hp)
            hqP fS' (reqK fS' + k + 2) ctx.lvl γ ctx.vals pV (Nat.le_refl _) (envMatchesAt_id hctx _) hevP
          have haVal := valRel_projFst0 hwfSig rfl hpVal hpf
          have hceq : c = .ty0 (cB pr.down.1) := congrArg Dyn.ty heq
          subst hceq
          exact hpTy.2.2.2.2 fS' k (Nat.le_refl _) ctx.lvl γ (Nat.le_refl _) (extends_refl _ _) aV tyV pr.down.1 rfl haVal happ
        | _ => cases h2
      | _ => exact False.elim hn

private theorem usort_piSort_not_leq_type0 {ds cs : USort}
    (hcs1 : cs.isSProp = false) (hcs2 : cs.leq (.type .zero) = false) :
    (USort.piSort ds cs).isSProp = false ∧ (USort.piSort ds cs).leq (.type .zero) = false := by
  cases cs with
  | sprop => simp [USort.isSProp] at hcs1
  | type l =>
    have hnotle : ¬ (l.leq .zero = true) := by simp [USort.leq] at hcs2; simp [hcs2]
    have hgt : ∃ σ : String → Nat, 1 ≤ l.eval σ := by
      rw [Level.leq_iff_eval] at hnotle
      have hne := Classical.not_forall.mp hnotle
      rcases hne with ⟨σ, hσ⟩
      simp only [Level.eval] at hσ
      exact ⟨σ, by omega⟩
    rcases hgt with ⟨σ, hσ⟩
    cases ds with
    | sprop =>
      refine ⟨rfl, ?_⟩
      simp only [USort.piSort, USort.leq]
      exact hcs2
    | type d =>
      refine ⟨rfl, ?_⟩
      simp only [USort.piSort, USort.leq]
      cases hmk : (Level.mkMax d l).leq .zero with
      | false => rfl
      | true =>
        have h1 := (Level.leq_iff_eval (Level.mkMax d l) .zero).mp hmk σ
        rw [Level.eval_mkMax] at h1
        simp only [Level.eval] at h1
        omega

/-- Soundness of `Check.checkType` on a quoted type `t ← NbE.quote f Env.empty ctx.lvl v`:
    `s.isSProp` matches `c.isProp`, and if `s` is computational `≤ Type 0`, then `c` is a `Code0` type! -/
theorem quote_checkType_sound {f fCT : Nat} {ctx : Check.LocalCtx} {γ : SEnv} {v : Val} {c : SemTy}
    {t : Term} {s : USort}
    (hctx : CtxSat ctx γ) (ht : TyRelAll ctx.lvl γ v c)
    (hq : NbE.quote f Env.empty ctx.lvl v = .ok t)
    (hct : Check.checkType fCT Env.empty ctx t = .ok s) :
    (s.isSProp = c.isProp) ∧
    (s.isSProp = false → s.leq (.type .zero) = true → ∃ c0, c = .ty0 c0 ∧ c0.isProp = false) := by
  cases f with
  | zero => simp [NbE.quote] at hq
  | succ f' =>
    cases fCT with
    | zero => simp [Check.checkType] at hct
    | succ fCT' =>
      unfold Check.checkType at hct
      rcases bind_ok_inv hct with ⟨tyV, hs, h2⟩
      cases tyV with
      | sort s' =>
        cases h2
        have ht1 := ht 1
        unfold TyRel at ht1
        unfold NbE.quote at hq
        cases v with
        | unitS =>
          cases hq; subst ht1
          cases fCT' with
          | zero => simp [Check.synth] at hs
          | succ _ => simp [Check.synth] at hs; subst hs; exact ⟨rfl, fun h _ => by cases h⟩
        | emptyS =>
          cases hq; subst ht1
          cases fCT' with
          | zero => simp [Check.synth] at hs
          | succ _ => simp [Check.synth] at hs; subst hs; exact ⟨rfl, fun h _ => by cases h⟩
        | sort u =>
          cases hq
          cases u with
          | sprop =>
            subst ht1
            cases fCT' with
            | zero => simp [Check.synth] at hs
            | succ _ =>
              simp [Check.synth, USort.sortOf] at hs; subst hs
              exact ⟨rfl, fun _ _ => ⟨.sortSProp, rfl, rfl⟩⟩
          | type l =>
            cases l with
            | zero =>
              subst ht1
              cases fCT' with
              | zero => simp [Check.synth] at hs
              | succ _ =>
                simp [Check.synth, USort.sortOf] at hs; subst hs
                refine ⟨rfl, fun _ hle => ?_⟩
                simp [USort.leq, Level.leq, Level.decompose, Level.collect] at hle
            | _ => exact False.elim ht1
        | pi _ ds cs domV codCl =>
          rcases bind_ok_inv hq with ⟨domT, _, hq1⟩
          rcases bind_ok_inv hq1 with ⟨codV, _, hq2⟩
          rcases bind_ok_inv hq2 with ⟨codT, _, hq3⟩
          cases hq3
          cases fCT' with
          | zero => simp [Check.synth] at hs
          | succ fS =>
            unfold Check.synth at hs
            rcases bind_ok_inv hs with ⟨ads, _, h3⟩
            by_cases h1 : (!ads.leq ds) = true
            · simp [h1] at h3
            · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h3
              rcases bind_ok_inv h3 with ⟨domV', _, h4⟩
              rcases bind_ok_inv h4 with ⟨acs, _, h5⟩
              by_cases h2 : (!acs.leq cs) = true
              · simp [h2] at h5
              · simp only [h2, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Val.sort.injEq] at h5
                subst h5
                cases c with
                | ty0 c0 =>
                  cases c0 with
                  | prop P =>
                    have hcs : cs = .sprop := by cases cs with | sprop => rfl | type _ => cases ht1.1
                    subst hcs
                    simp [USort.piSort, USort.isSProp, SemTy.isProp, Code0.isProp]
                  | pi ds' A cA B cB =>
                    have hcsF : cs.isSProp = false := ht1.2.1
                    have hspF : (USort.piSort ds cs).isSProp = false := by
                      cases cs with
                      | sprop => cases hcsF
                      | type _ => cases ds <;> rfl
                    exact ⟨hspF, fun _ _ => ⟨.pi ds' A cA B cB, rfl, rfl⟩⟩
                  | _ => exact False.elim ht1
                | pi ds' A cA B cB =>
                  have ⟨hspF, hleF⟩ := usort_piSort_not_leq_type0 (ds := ds) (cs := cs) ht1.2.1 ht1.2.2.1
                  exact ⟨hspF, fun _ hle => by rw [hleF] at hle; cases hle⟩
                | sortType0 => exact False.elim ht1
        | sigma _ fs ss fstV sndCl =>
          rcases bind_ok_inv hq with ⟨fstT, _, hq1⟩
          rcases bind_ok_inv hq1 with ⟨sndV, _, hq2⟩
          rcases bind_ok_inv hq2 with ⟨sndT, _, hq3⟩
          cases hq3
          cases fCT' with
          | zero => simp [Check.synth] at hs
          | succ fS =>
            unfold Check.synth at hs
            rcases bind_ok_inv hs with ⟨afs, _, h3⟩
            by_cases h1 : (!afs.leq fs) = true
            · simp [h1] at h3
            · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h3
              rcases bind_ok_inv h3 with ⟨fstV', _, h4⟩
              rcases bind_ok_inv h4 with ⟨ass, _, h5⟩
              by_cases h2 : (!ass.leq ss) = true
              · simp [h2] at h5
              · simp only [h2, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Val.sort.injEq] at h5
                subst h5
                cases c with
                | ty0 c0 =>
                  cases c0 with
                  | prop P =>
                    have hfs : fs = .sprop := by cases fs with | sprop => rfl | type _ => cases ht1.1
                    have hss : ss = .sprop := by cases ss with | sprop => rfl | type _ => cases ht1.2.1
                    subst hfs; subst hss
                    simp [USort.sigmaSort, USort.isSProp, SemTy.isProp, Code0.isProp]
                  | sigma fs' ss' A cA B cB =>
                    have hspF : (USort.sigmaSort fs ss).isSProp = false := by
                      cases fs <;> cases ss <;> simp [USort.sigmaSort, USort.isSProp] at ht1 ⊢
                    exact ⟨hspF, fun _ _ => ⟨.sigma fs' ss' A cA B cB, rfl, rfl⟩⟩
                  | _ => exact False.elim ht1
                | _ => exact False.elim ht1
        | neu n =>
          have htBig := ht (1 + reqK f' + reqK fCT' + 4 + 1)
          unfold TyRel at htBig
          rcases htBig with ⟨P, rfl, hnBig⟩
          have htySort := quoteNeutral_synth_sound f' 1 ctx γ n SemTy.sortSProp ⟨P⟩ t fCT' (.sort s)
            hctx SemTy.sortSProp_wf hnBig hq hs
          unfold TyRel at htySort
          cases s with
          | sprop => exact ⟨rfl, fun h _ => by cases h⟩
          | type l => cases l <;> cases htySort
        | _ => exact False.elim ht1
      | _ => cases h2

/-- Helper: `ValRelAll` at `SemTy.sortSProp` gives `TermTySem` at `.ty0 (.prop P)`. -/
private theorem termValSem_sortSProp_to_ty {n : Nat} {γ : SEnv} {t : Term} {P : Prop}
    (h : TermValSem n γ t SemTy.sortSProp ⟨P⟩) : TermTySem n γ t (.ty0 (.prop P)) :=
  fun f j lvl' γ' ρ v hρ hev => valRel_sortSProp_mp (h f (j + 1) lvl' γ' ρ v hρ hev)

/-- Helper: `ValRelAll` at `SemTy.sortType0` gives `TermTySem` at `.ty0 x.1`. -/
private theorem termValSem_sortType0_to_ty {n : Nat} {γ : SEnv} {t : Term} {x : Ty0}
    (h : TermValSem n γ t .sortType0 x) : TermTySem n γ t (.ty0 x.1) :=
  fun f j lvl' γ' ρ v hρ hev => valRel_sortType0_mp (h f (j + 1) lvl' γ' ρ v hρ hev)

/-- Helper: unpack `Check.checkType` from `synth_sound` at `fuel`. -/
private theorem checkType_from_synth {fuel : Nat}
    (ih : ∀ ctx γ t tyV, CtxSat ctx γ → CoreExecTerm t →
      Check.synth fuel Env.empty ctx t = .ok tyV →
      ∃ (c : SemTy) (x : El c), WF c ∧ TyRelAll ctx.lvl γ tyV c ∧ TermValSem ctx.lvl γ t c x)
    {ctx : Check.LocalCtx} {γ : SEnv} {t : Term} {s : USort}
    (hctx : CtxSat ctx γ) (hcore : CoreExecTerm t)
    (hct : Check.checkType (fuel + 1) Env.empty ctx t = .ok s) :
    ∃ c0 : Code0, WF0 c0 ∧ TermTySem ctx.lvl γ t (.ty0 c0) ∧
      ((s = .sprop ∧ c0.isProp = true) ∨ (s = .type .zero ∧ c0.isProp = false)) := by
  unfold Check.checkType at hct
  rcases bind_ok_inv hct with ⟨tyV, hs, h2⟩
  cases tyV with
  | sort s' =>
    cases h2
    rcases ih ctx γ t (.sort s) hctx hcore hs with ⟨c, x, _, hty, hval⟩
    have hty1 := hty 1
    unfold TyRel at hty1
    cases s with
    | sprop =>
      subst hty1
      exact ⟨.prop x.down, trivial, termValSem_sortSProp_to_ty hval, Or.inl ⟨rfl, rfl⟩⟩
    | type l =>
      cases l with
      | zero =>
        subst hty1
        exact ⟨x.1, x.2.1, termValSem_sortType0_to_ty hval, Or.inr ⟨rfl, x.2.2⟩⟩
      | _ => exact False.elim hty1
  | _ => cases h2

/-- Helper: unpack `Check.check` from `synth_sound` at `fuel`. -/
private theorem check_from_synth {fuel : Nat}
    (ih : ∀ ctx γ t tyV, CtxSat ctx γ → CoreExecTerm t →
      Check.synth fuel Env.empty ctx t = .ok tyV →
      ∃ (c : SemTy) (x : El c), WF c ∧ TyRelAll ctx.lvl γ tyV c ∧ TermValSem ctx.lvl γ t c x)
    {ctx : Check.LocalCtx} {γ : SEnv} {t : Term} {expV : Val} {c0 : Code0}
    (hctx : CtxSat ctx γ) (hcore : CoreExecTerm t)
    (hwf0 : WF0 c0) (hexp : TyRelAll ctx.lvl γ expV (.ty0 c0))
    (hchk : Check.check (fuel + 1) Env.empty ctx t expV = .ok ()) :
    ∃ x : El (.ty0 c0), TermValSem ctx.lvl γ t (.ty0 c0) x := by
  unfold Check.check at hchk
  rcases bind_ok_inv hchk with ⟨infV, hs, h1⟩
  rcases bind_ok_inv h1 with ⟨okConv, hconv, h2⟩
  cases okConv with
  | false => simp at h2
  | true =>
    rcases ih ctx γ t infV hctx hcore hs with ⟨c, x, hwfC, htyInf, hval⟩
    have hsub : SemSub c (.ty0 c0) :=
      (nbe_sound fuel).2.2.2.2.1 (reqK fuel) ctx.lvl γ ctx.types infV expV c c0 true
        (Nat.le_refl _) (ctxSat_varTypesMatchAt hctx (reqK fuel)) hwfC hwf0
        (htyInf (reqK fuel)) (hexp (reqK fuel)) hconv
    rcases hsub with ⟨coe, hcoe⟩
    exact ⟨coe x, fun f j lvl' γ' ρ v hρ hev => hcoe j lvl' γ' v x (hval f j lvl' γ' ρ v hρ hev)⟩

/-- Helper: `IsSmallSort s` forces `s = .sprop` or `s = .type .zero`. -/
private theorem isSmallSort_cases {s : USort} (h : IsSmallSort s) : s = .sprop ∨ s = .type .zero := by
  cases s with
  | sprop => exact Or.inl rfl
  | type l => cases l with | zero => exact Or.inr rfl | _ => exact False.elim h

/-- **MAIN SOUNDNESS THEOREM (Unconditional Soundness of Executable `Check.synth`)**:
    Directly over `Aletheia.Check.synth` with ZERO `NbESemModel` assumptions, ZERO `sorry`,
    and ZERO custom axioms! -/
theorem synth_sound :
    ∀ (fuel : Nat) (ctx : Check.LocalCtx) (γ : SEnv) (t : Term) (tyV : Val),
      CtxSat ctx γ → CoreExecTerm t →
      Check.synth fuel Env.empty ctx t = .ok tyV →
      ∃ (c : SemTy) (x : El c), WF c ∧ TyRelAll ctx.lvl γ tyV c ∧ TermValSem ctx.lvl γ t c x
  | 0, _, _, _, _, _, _, h => by simp [Check.synth] at h
  | fuel + 1, ctx, γ, t, tyV, hctx, hcore, hs => by
    have ih := synth_sound fuel
    unfold Check.synth at hs
    cases hcore with
    | var ix =>
      by_cases hlt : ix < ctx.types.length
      · simp only [hlt, ↓reduceIte] at hs
        let l := ctx.types.length - 1 - ix
        have hltL : l < ctx.lvl := by rw [← hctx.1]; omega
        rcases hctx.2.2 l hltL with ⟨tyV', c0, hget, hty, hwf0, htr⟩
        rw [hget] at hs; cases hs
        refine ⟨(γ l).ty, (γ l).val, by rw [hty]; exact hwf0, by rw [hty]; exact htr, ?_⟩
        intro f j lvl' γ' ρ v hρ hev
        cases f with
        | zero => simp [NbE.eval] at hev
        | succ f' =>
          unfold NbE.eval at hev
          have hltR : ¬ (ix ≥ ρ.length) := by rw [hρ.1, ← hctx.1]; omega
          simp only [hltR, ↓reduceIte] at hev
          have hidx : ρ.length - 1 - ix = l := by rw [hρ.1, ← hctx.1]
          rw [hidx] at hev
          rcases hρ.2 l hltL with ⟨v0, hgetV, hv0⟩
          rw [hgetV] at hev; cases hev
          exact (rel_mono (reqK (f' + 1) + j)).1 j lvl' lvl' γ' γ' v _ _
            (by omega) (Nat.le_refl _) (extends_refl _ _) hv0
      · simp only [hlt, ↓reduceIte] at hs; cases hs
    | sortSProp =>
      cases hs
      refine ⟨.sortType0, ⟨.sortSProp, trivial, rfl⟩, trivial, tyRelAll_sortType0 _ _, ?_⟩
      intro f j lvl' γ' ρ v _ hev
      cases f with
      | zero => simp [NbE.eval] at hev
      | succ _ =>
        simp only [NbE.eval, Except.ok.injEq] at hev; subst hev
        cases j with
        | zero => exact valRel_zero _ _ _ _ _
        | succ j' => exact valRel_sortType0_mpr (tyRelAll_sortSProp lvl' γ' j')
    | unitS =>
      cases hs
      refine ⟨SemTy.sortSProp, ⟨True⟩, trivial, tyRelAll_sortSProp _ _, ?_⟩
      intro f j lvl' γ' ρ v _ hev
      cases f with
      | zero => simp [NbE.eval] at hev
      | succ _ =>
        simp only [NbE.eval, Except.ok.injEq] at hev; subst hev
        cases j with
        | zero => exact valRel_zero _ _ _ _ _
        | succ j' => exact valRel_sortSProp_mpr (tyRelAll_unitS lvl' γ' j')
    | emptyS =>
      cases hs
      refine ⟨SemTy.sortSProp, ⟨False⟩, trivial, tyRelAll_sortSProp _ _, ?_⟩
      intro f j lvl' γ' ρ v _ hev
      cases f with
      | zero => simp [NbE.eval] at hev
      | succ _ =>
        simp only [NbE.eval, Except.ok.injEq] at hev; subst hev
        cases j with
        | zero => exact valRel_zero _ _ _ _ _
        | succ j' => exact valRel_sortSProp_mpr (tyRelAll_emptyS lvl' γ' j')
    | ttS =>
      cases hs
      exact ⟨SemTy.unitS, ⟨⟨trivial⟩⟩, trivial, tyRelAll_unitS _ _, termValSem_prop _ _ _ _ _⟩
    | exfalso hT hP =>
      rcases bind_ok_inv hs with ⟨_, _, h1⟩
      rcases bind_ok_inv h1 with ⟨_, hchkP, _⟩
      cases fuel with
      | zero => simp [Check.check] at hchkP
      | succ fuel' =>
        rcases check_from_synth (c0 := .prop False) (synth_sound fuel') hctx hP trivial (tyRelAll_emptyS _ _) hchkP with ⟨xEmpty, _⟩
        exact False.elim (emptyS_uninhabited xEmpty)
    | @pi nm ds cs dom cod hdsS hcsS hDom hCod =>
      rcases bind_ok_inv hs with ⟨ads, hctD, h1⟩
      by_cases hbadD : (!ads.leq ds) = true
      · simp [hbadD] at h1
      · simp only [hbadD, Bool.false_eq_true, ↓reduceIte] at h1
        have hleD : ads.leq ds = true := by cases h : ads.leq ds <;> simp [h] at hbadD ⊢
        rcases bind_ok_inv h1 with ⟨domV, hevD, h2⟩
        rcases bind_ok_inv h2 with ⟨acs, hctC, h3⟩
        by_cases hbadC : (!acs.leq cs) = true
        · simp [hbadC] at h3
        · simp only [hbadC, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h3
          subst h3
          have hleC : acs.leq cs = true := by cases h : acs.leq cs <;> simp [h] at hbadC ⊢
          cases fuel with
          | zero => simp [Check.checkType] at hctD
          | succ fuel' =>
            rcases checkType_from_synth (synth_sound fuel') hctx hDom hctD with ⟨cA, hwfA, hSemD, hAds⟩
            have hdsProp : ds.isSProp = true → cA.isProp = true := by
              intro hdsT
              have hdsEq : ds = .sprop := by cases ds with | sprop => rfl | type _ => cases hdsT
              subst hdsEq
              rcases hAds with ⟨_, hcp⟩ | ⟨rfl, _⟩
              · exact hcp
              · simp [USort.leq] at hleD
            have hdomV : TyRelAll ctx.lvl γ domV (.ty0 cA) := termTySem_eval_self hctx hSemD hevD
            have hCodAll : ∀ a : El0 cA, ∃ cB : Code0, WF0 cB ∧
                TermTySem (ctx.lvl + 1) (γ.set ctx.lvl ⟨.ty0 cA, ⟨a⟩⟩) cod (.ty0 cB) ∧
                ((acs = .sprop ∧ cB.isProp = true) ∨ (acs = .type .zero ∧ cB.isProp = false)) := by
              intro a
              have hctx' := ctxSat_push (c0 := cA) ⟨a⟩ hctx hwfA hdomV
              have hlvl' : (ctx.push domV).lvl = ctx.lvl + 1 := by simp [Check.LocalCtx.push, Check.LocalCtx.lvl]
              have hr := checkType_from_synth (synth_sound fuel') hctx' hCod hctC
              rw [hlvl'] at hr
              exact hr
            let cB : El0 cA → Code0 := fun a => Classical.choose (hCodAll a)
            have hcBSpec : ∀ a : El0 cA, WF0 (cB a) ∧
                TermTySem (ctx.lvl + 1) (γ.set ctx.lvl ⟨.ty0 cA, ⟨a⟩⟩) cod (.ty0 (cB a)) ∧
                ((acs = .sprop ∧ (cB a).isProp = true) ∨ (acs = .type .zero ∧ (cB a).isProp = false)) :=
              fun a => Classical.choose_spec (hCodAll a)
            rcases isSmallSort_cases hcsS with rfl | rfl
            · -- cs = .sprop (impredicative SProp Pi!)
              have hacs : acs = .sprop := by
                cases acs with | sprop => rfl | type _ => simp [USort.leq] at hleC
              have hP : ∀ a : El0 cA, ∃ P : Prop, cB a = .prop P := fun a =>
                code0_isProp_iff.mp (by rcases (hcBSpec a).2.2 with ⟨_, hp⟩ | ⟨hbad, _⟩; exact hp; rw [hacs] at hbad; cases hbad)
              let PB : El0 cA → Prop := fun a => Classical.choose (hP a)
              have hPB : ∀ a : El0 cA, cB a = .prop (PB a) := fun a => Classical.choose_spec (hP a)
              refine ⟨SemTy.sortSProp, ⟨∀ a : El0 cA, PB a⟩, trivial, ?_, ?_⟩
              · rw [USort.piSort_sprop]
                intro k; cases k with | zero => simp [TyRel] | succ _ => simp [TyRel]
              · intro f j lvl' γ' ρ v hρ hev
                cases f with
                | zero => simp [NbE.eval] at hev
                | succ f' =>
                  unfold NbE.eval at hev
                  rcases bind_ok_inv hev with ⟨domV', hevD', h4⟩
                  cases h4
                  cases j with
                  | zero => exact valRel_zero _ _ _ _ _
                  | succ j' =>
                    apply valRel_sortSProp_mpr
                    cases j' with
                    | zero => exact tyRel_zero _ _ _ _
                    | succ j'' =>
                      unfold TyRel
                      refine ⟨rfl, cA, PB, hwfA, hdsProp, ?_, ?_, Iff.rfl⟩
                      · exact hSemD f' j'' lvl' γ' ρ domV'
                          (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevD'
                      · intro fCl jCl hjCl lvl'' γ'' hlv'' hext'' aV rV a ha happ
                        cases fCl with
                        | zero => simp [NbE.applyClosure] at happ
                        | succ fB =>
                          simp only [NbE.applyClosure] at happ
                          have hρ' := envMatchesAt_push ⟨a⟩
                            (envMatchesAt_mono (by simp only [reqK] at hjCl ⊢; omega) hlv'' hext'' hρ)
                            ((rel_mono (reqK (fB + 1) + jCl)).1 (reqK fB + jCl + 1) lvl'' lvl'' γ'' γ'' aV _ _
                              (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) ha)
                          have hres := (hcBSpec a).2.1 fB jCl lvl'' γ'' (ρ ++ [aV]) rV hρ' happ
                          rw [hPB a] at hres
                          exact hres
            · -- cs = .type .zero (computational Type 0 Pi!)
              have hpiSort : USort.piSort ds (.type .zero) = .type .zero := by
                rcases isSmallSort_cases hdsS with rfl | rfl
                · rfl
                · simp [USort.piSort, Level.mkMax, Level.leq, Level.decompose, Level.collect]
              have hwfPi : WF0 (.pi ds.isSProp (El0 cA) cA (fun a => El0 (cB a)) cB) := by
                refine ⟨rfl, hwfA, hdsProp, fun a => ⟨rfl, (hcBSpec a).1, ?_⟩⟩
                rcases (hcBSpec a).2.2 with ⟨hbad, _⟩ | ⟨_, hnf⟩
                · simp [hbad, USort.leq] at hleC
                · exact hnf
              refine ⟨.sortType0, ⟨.pi ds.isSProp (El0 cA) cA (fun a => El0 (cB a)) cB, hwfPi, rfl⟩, trivial, ?_, ?_⟩
              · rw [hpiSort]; exact tyRelAll_sortType0 _ _
              · intro f j lvl' γ' ρ v hρ hev
                cases f with
                | zero => simp [NbE.eval] at hev
                | succ f' =>
                  unfold NbE.eval at hev
                  rcases bind_ok_inv hev with ⟨domV', hevD', h4⟩
                  cases h4
                  cases j with
                  | zero => exact valRel_zero _ _ _ _ _
                  | succ j' =>
                    apply valRel_sortType0_mpr
                    cases j' with
                    | zero => exact tyRel_zero _ _ _ _
                    | succ j'' =>
                      rw [tyRel_pi_ty0_def]
                      refine ⟨rfl, rfl, by simp [USort.leq, Level.leq, Level.decompose, Level.collect], ?_, ?_⟩
                      · exact hSemD f' j'' lvl' γ' ρ domV'
                          (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevD'
                      · intro fCl jCl hjCl lvl'' γ'' hlv'' hext'' aV rV a hA' ha happ
                        cases fCl with
                        | zero => simp [NbE.applyClosure] at happ
                        | succ fB =>
                          simp only [NbE.applyClosure] at happ
                          have hρ' := envMatchesAt_push ⟨a⟩
                            (envMatchesAt_mono (by simp only [reqK] at hjCl ⊢; omega) hlv'' hext'' hρ)
                            ((rel_mono (reqK (fB + 1) + jCl)).1 (reqK fB + jCl + 1) lvl'' lvl'' γ'' γ'' aV _ _
                              (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) ha)
                          exact (hcBSpec a).2.1 fB jCl lvl'' γ'' (ρ ++ [aV]) rV hρ' happ
    | @lam nm dom body hDom hBody =>
      rcases bind_ok_inv hs with ⟨domUSort, hctD, h1⟩
      rcases bind_ok_inv h1 with ⟨domV, hevD, h2⟩
      rcases bind_ok_inv h2 with ⟨bodyTy, hsB, h3⟩
      rcases bind_ok_inv h3 with ⟨bodyTyTerm, hqBT, h4⟩
      rcases bind_ok_inv h4 with ⟨codUSort, hctBT, h5⟩
      cases h5
      cases fuel with
      | zero => simp [Check.checkType] at hctD
      | succ fuel' =>
        rcases checkType_from_synth (synth_sound fuel') hctx hDom hctD with ⟨cA, hwfA, hSemD, hDomS⟩
        have hdsProp : domUSort.isSProp = true → cA.isProp = true := by
          intro hT
          rcases hDomS with ⟨_, hcp⟩ | ⟨rfl, _⟩
          · exact hcp
          · cases hT
        have hdomV : TyRelAll ctx.lvl γ domV (.ty0 cA) := termTySem_eval_self hctx hSemD hevD
        have hBodyAll : ∀ a : El0 cA, ∃ (cB : SemTy) (y : El cB),
            WF cB ∧
            TyRelAll (ctx.lvl + 1) (γ.set ctx.lvl ⟨.ty0 cA, ⟨a⟩⟩) bodyTy cB ∧
            TermValSem (ctx.lvl + 1) (γ.set ctx.lvl ⟨.ty0 cA, ⟨a⟩⟩) body cB y ∧
            TermTySem (ctx.lvl + 1) (γ.set ctx.lvl ⟨.ty0 cA, ⟨a⟩⟩) bodyTyTerm cB ∧
            (codUSort.isSProp = cB.isProp) ∧
            (codUSort.isSProp = false → codUSort.leq (.type .zero) = true → ∃ c0, cB = .ty0 c0 ∧ c0.isProp = false) := by
          intro a
          have hctx' := ctxSat_push (c0 := cA) ⟨a⟩ hctx hwfA hdomV
          have hlvl' : (ctx.push domV).lvl = ctx.lvl + 1 := by simp [Check.LocalCtx.push, Check.LocalCtx.lvl]
          rcases ih (ctx.push domV) (γ.set ctx.lvl ⟨.ty0 cA, ⟨a⟩⟩) body bodyTy hctx' hBody hsB with ⟨cB, y, hwfB, htyB, hvalB⟩
          have hqBT' : NbE.quote (fuel' + 1) Env.empty (ctx.lvl + 1) bodyTy = .ok bodyTyTerm := by
            rw [← hlvl']; exact hqBT
          rw [hlvl'] at htyB hvalB
          have hsemBT := quote_ty_termTySem hwfB htyB hqBT'
          have hqCT := quote_checkType_sound hctx' (by rw [hlvl']; exact htyB) hqBT hctBT
          exact ⟨cB, y, hwfB, htyB, hvalB, hsemBT, hqCT.1, hqCT.2⟩
        let cB : El0 cA → SemTy := fun a => Classical.choose (hBodyAll a)
        have hcBSpec : ∀ a : El0 cA, ∃ y : El (cB a),
            WF (cB a) ∧
            TyRelAll (ctx.lvl + 1) (γ.set ctx.lvl ⟨.ty0 cA, ⟨a⟩⟩) bodyTy (cB a) ∧
            TermValSem (ctx.lvl + 1) (γ.set ctx.lvl ⟨.ty0 cA, ⟨a⟩⟩) body (cB a) y ∧
            TermTySem (ctx.lvl + 1) (γ.set ctx.lvl ⟨.ty0 cA, ⟨a⟩⟩) bodyTyTerm (cB a) ∧
            (codUSort.isSProp = (cB a).isProp) ∧
            (codUSort.isSProp = false → codUSort.leq (.type .zero) = true → ∃ c0, cB a = .ty0 c0 ∧ c0.isProp = false) :=
          fun a => Classical.choose_spec (hBodyAll a)
        let yFn : ∀ a : El0 cA, El (cB a) := fun a => Classical.choose (hcBSpec a)
        have hySpec : ∀ a : El0 cA,
            WF (cB a) ∧
            TyRelAll (ctx.lvl + 1) (γ.set ctx.lvl ⟨.ty0 cA, ⟨a⟩⟩) bodyTy (cB a) ∧
            TermValSem (ctx.lvl + 1) (γ.set ctx.lvl ⟨.ty0 cA, ⟨a⟩⟩) body (cB a) (yFn a) ∧
            TermTySem (ctx.lvl + 1) (γ.set ctx.lvl ⟨.ty0 cA, ⟨a⟩⟩) bodyTyTerm (cB a) ∧
            (codUSort.isSProp = (cB a).isProp) ∧
            (codUSort.isSProp = false → codUSort.leq (.type .zero) = true → ∃ c0, cB a = .ty0 c0 ∧ c0.isProp = false) :=
          fun a => Classical.choose_spec (hcBSpec a)
        by_cases hcsP : codUSort.isSProp = true
        · -- SProp codomain: returns `.ty0 (.prop (∀ a, PB a))`!
          have hP : ∀ a : El0 cA, ∃ P : Prop, cB a = .ty0 (.prop P) := fun a =>
            semTy_isProp_iff.mp ((hySpec a).2.2.2.2.1.symm.trans hcsP)
          let PB : El0 cA → Prop := fun a => Classical.choose (hP a)
          have hPB : ∀ a : El0 cA, cB a = .ty0 (.prop (PB a)) := fun a => Classical.choose_spec (hP a)
          have hAllPB : ∀ a : El0 cA, PB a := by
            intro a
            have hy : El (.ty0 (.prop (PB a))) := hPB a ▸ yFn a
            exact hy.down.down
          refine ⟨.ty0 (.prop (∀ a : El0 cA, PB a)), ⟨⟨hAllPB⟩⟩, trivial, ?_, termValSem_prop _ _ _ _ _⟩
          intro k
          cases k with
          | zero => simp [TyRel]
          | succ k' =>
            unfold TyRel
            refine ⟨hcsP, cA, PB, hwfA, hdsProp, hdomV k', ?_, Iff.rfl⟩
            intro fCl jCl hjCl lvl' γ' hlv' hext' aV rV a ha happ
            cases fCl with
            | zero => simp [NbE.applyClosure] at happ
            | succ fB =>
              simp only [NbE.applyClosure] at happ
              have hρ' := envMatchesAt_push ⟨a⟩
                (envMatchesAt_mono (by simp only [reqK]; omega) hlv' hext' (envMatchesAt_id hctx (reqK (fB + 1) + jCl)))
                ((rel_mono (reqK (fB + 1) + jCl)).1 (reqK fB + jCl + 1) lvl' lvl' γ' γ' aV _ _
                  (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) ha)
              have hres := (hySpec a).2.2.2.1 fB jCl lvl' γ' (ctx.vals ++ [aV]) rV hρ' happ
              rw [hPB a] at hres
              exact hres
        · have hcsF : codUSort.isSProp = false := by cases h : codUSort.isSProp <;> simp [h] at hcsP ⊢
          by_cases hcsL : codUSort.leq (.type .zero) = true
          · -- Computational Type 0 codomain: returns `.ty0 (.pi ...)`!
            have hC0 : ∀ a : El0 cA, ∃ c0 : Code0, cB a = .ty0 c0 ∧ c0.isProp = false :=
              fun a => (hySpec a).2.2.2.2.2 hcsF hcsL
            let cB0 : El0 cA → Code0 := fun a => Classical.choose (hC0 a)
            have hcB0 : ∀ a : El0 cA, cB a = .ty0 (cB0 a) ∧ (cB0 a).isProp = false :=
              fun a => Classical.choose_spec (hC0 a)
            have hwfPi : WF0 (.pi domUSort.isSProp (El0 cA) cA (fun a => El0 (cB0 a)) cB0) :=
              ⟨rfl, hwfA, hdsProp, fun a => ⟨rfl, by have h := (hySpec a).1; rw [(hcB0 a).1] at h; exact h, (hcB0 a).2⟩⟩
            let fnVal : El (.ty0 (.pi domUSort.isSProp (El0 cA) cA (fun a => El0 (cB0 a)) cB0)) :=
              ⟨fun a => ((hcB0 a).1 ▸ yFn a).down⟩
            refine ⟨.ty0 (.pi domUSort.isSProp (El0 cA) cA (fun a => El0 (cB0 a)) cB0), fnVal, hwfPi, ?_, ?_⟩
            · intro k
              cases k with
              | zero => simp [TyRel]
              | succ k' =>
                rw [tyRel_pi_ty0_def]
                refine ⟨rfl, hcsF, hcsL, hdomV k', ?_⟩
                intro fCl jCl hjCl lvl' γ' hlv' hext' aV rV a hA' ha happ
                cases fCl with
                | zero => simp [NbE.applyClosure] at happ
                | succ fB =>
                  simp only [NbE.applyClosure] at happ
                  have hρ' := envMatchesAt_push ⟨a⟩
                    (envMatchesAt_mono (by simp only [reqK]; omega) hlv' hext' (envMatchesAt_id hctx (reqK (fB + 1) + jCl)))
                    ((rel_mono (reqK (fB + 1) + jCl)).1 (reqK fB + jCl + 1) lvl' lvl' γ' γ' aV _ _
                      (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) ha)
                  have hres := (hySpec a).2.2.2.1 fB jCl lvl' γ' (ctx.vals ++ [aV]) rV hρ' happ
                  rw [(hcB0 a).1] at hres
                  exact hres
            · intro f j lvl' γ' ρ v hρ hev
              cases f with
              | zero => simp [NbE.eval] at hev
              | succ f' =>
                unfold NbE.eval at hev
                rcases bind_ok_inv hev with ⟨domV', hevD', h6⟩
                cases h6
                cases j with
                | zero => exact valRel_zero _ _ _ _ _
                | succ j' =>
                  rw [valRel_pi0_def]
                  refine ⟨?_, ?_⟩
                  · exact hSemD f' j' lvl' γ' ρ domV'
                      (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevD'
                  · intro fCl jCl hjCl lvl'' γ'' hlv'' hext'' aV rV a hA' hB' ha happ
                    cases fCl with
                    | zero => simp [NbE.applyClosure] at happ
                    | succ fB =>
                      simp only [NbE.applyClosure] at happ
                      have hρ' := envMatchesAt_push ⟨a⟩
                        (envMatchesAt_mono (by simp only [reqK] at hjCl ⊢; omega) hlv'' hext'' hρ)
                        ((rel_mono (reqK (fB + 1) + jCl)).1 (reqK fB + jCl) lvl'' lvl'' γ'' γ'' aV _ _
                          (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) ha)
                      have hres := (hySpec a).2.2.1 fB jCl lvl'' γ'' (ρ ++ [aV]) rV hρ' happ
                      exact valRel_eq_ty (hcB0 a).1 (yFn a) hres
          · -- Computational Type 1 codomain: returns `SemTy.pi ...`!
            have hcsLF : codUSort.leq (.type .zero) = false := by cases h : codUSort.leq (.type .zero) <;> simp [h] at hcsL ⊢
            have hwfPi : WF (SemTy.mkPi domUSort.isSProp cA cB) :=
              SemTy.mkPi_wf hwfA hdsProp (fun a => (hySpec a).1) (fun a => (hySpec a).2.2.2.2.1.symm.trans hcsF)
            refine ⟨SemTy.mkPi domUSort.isSProp cA cB, yFn, hwfPi, ?_, ?_⟩
            · intro k
              cases k with
              | zero => simp [TyRel]
              | succ k' =>
                rw [SemTy.mkPi, tyRel_pi_sem_def]
                refine ⟨rfl, hcsF, hcsLF, hdomV k', ?_⟩
                intro fCl jCl hjCl lvl' γ' hlv' hext' aV rV a hA' ha happ
                cases fCl with
                | zero => simp [NbE.applyClosure] at happ
                | succ fB =>
                  simp only [NbE.applyClosure] at happ
                  have hρ' := envMatchesAt_push ⟨a⟩
                    (envMatchesAt_mono (by simp only [reqK]; omega) hlv' hext' (envMatchesAt_id hctx (reqK (fB + 1) + jCl)))
                    ((rel_mono (reqK (fB + 1) + jCl)).1 (reqK fB + jCl + 1) lvl' lvl' γ' γ' aV _ _
                      (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) ha)
                  exact (hySpec a).2.2.2.1 fB jCl lvl' γ' (ctx.vals ++ [aV]) rV hρ' happ
            · intro f j lvl' γ' ρ v hρ hev
              cases f with
              | zero => simp [NbE.eval] at hev
              | succ f' =>
                unfold NbE.eval at hev
                rcases bind_ok_inv hev with ⟨domV', hevD', h6⟩
                cases h6
                cases j with
                | zero => exact valRel_zero _ _ _ _ _
                | succ j' =>
                  apply (valRel_pi_sem_def j' lvl' γ' nm domV' (Closure.term ρ body)
                    domUSort.isSProp (El0 cA) cA (fun a => El (cB a)) cB yFn).mpr
                  refine ⟨?_, ?_⟩
                  · exact hSemD f' j' lvl' γ' ρ domV'
                      (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevD'
                  · intro fCl jCl hjCl lvl'' γ'' hlv'' hext'' aV rV a hA' hB' ha happ
                    cases fCl with
                    | zero => simp [NbE.applyClosure] at happ
                    | succ fB =>
                      simp only [NbE.applyClosure] at happ
                      have hρ' := envMatchesAt_push ⟨a⟩
                        (envMatchesAt_mono (by simp only [reqK] at hjCl ⊢; omega) hlv'' hext'' hρ)
                        ((rel_mono (reqK (fB + 1) + jCl)).1 (reqK fB + jCl) lvl'' lvl'' γ'' γ'' aV _ _
                          (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) ha)
                      exact (hySpec a).2.2.1 fB jCl lvl'' γ'' (ρ ++ [aV]) rV hρ' happ
    | @app fTerm aTerm hF hA =>
      rcases bind_ok_inv hs with ⟨fnTyV, hsF, h1⟩
      cases fnTyV with
      | pi nm ds cs domV codCl =>
        rcases bind_ok_inv h1 with ⟨_, hchkA, h2⟩
        rcases bind_ok_inv h2 with ⟨aV, hevA, happ⟩
        rcases ih ctx γ fTerm (.pi nm ds cs domV codCl) hctx hF hsF with ⟨cF, fnVal, hwfF, htyF, hvalF⟩
        cases fuel with
        | zero => simp [Check.check] at hchkA
        | succ fuel' =>
          have htyF1 := htyF 1
          unfold TyRel at htyF1
          cases cF with
          | ty0 cF0 =>
            cases cF0 with
            | prop P =>
              -- SProp function! `P` holds via `fnVal`, so the result type is `.ty0 (.prop True)`!
              have hPtrue : P := fnVal.down.down
              unfold Check.check at hchkA
              rcases bind_ok_inv hchkA with ⟨infAV, hsA, h3⟩
              rcases bind_ok_inv h3 with ⟨okConv, hconv, h4⟩
              cases okConv with
              | false => simp at h4
              | true =>
                rcases synth_sound fuel' ctx γ aTerm infAV hctx hA hsA with ⟨cInfA, xInfA, hwfInfA, htyInfA, hvalInfA⟩
                have htyOut : TyRelAll ctx.lvl γ tyV (.ty0 (.prop True)) := by
                  intro k
                  let kBig := reqK (fuel' + 1) + k + 1
                  have htk := htyF (kBig + 1)
                  unfold TyRel at htk
                  rcases htk with ⟨_, cA, cB, hwfA, _, hdomK, hclK, hiff⟩
                  have hsub : SemSub cInfA (.ty0 cA) :=
                    (nbe_sound fuel').2.2.2.2.1 kBig ctx.lvl γ ctx.types infAV domV cInfA cA true
                      (by simp only [kBig, reqK]; omega) (ctxSat_varTypesMatchAt hctx kBig)
                      hwfInfA hwfA (htyInfA kBig) hdomK hconv
                  rcases hsub with ⟨coe, hcoe⟩
                  have haVal : ValRel (reqK (fuel' + 1) + k) ctx.lvl γ aV (.ty0 cA) (coe xInfA) :=
                    hcoe (reqK (fuel' + 1) + k) ctx.lvl γ aV xInfA (termValSem_eval_self hctx hvalInfA hevA (reqK (fuel' + 1) + k))
                  have htr := hclK (fuel' + 1) k (by simp only [kBig]; omega) ctx.lvl γ (Nat.le_refl _) (extends_refl _ _)
                    aV tyV (coe xInfA).down haVal happ
                  have hcBtrue : cB (coe xInfA).down = True := propext ⟨fun _ => trivial, fun _ => (hiff.mp hPtrue) (coe xInfA).down⟩
                  rw [hcBtrue] at htr
                  exact htr
                exact ⟨.ty0 (.prop True), ⟨⟨trivial⟩⟩, trivial, htyOut, termValSem_prop _ _ _ _ _⟩
            | pi ds' A cA B cB =>
              rcases hwfF with ⟨hAeq, hwfA, hdsP, hwfB⟩
              have hdomAll : TyRelAll ctx.lvl γ domV (.ty0 cA) := fun k => by
                have ht := htyF (k + 1); rw [tyRel_pi_ty0_def] at ht; exact ht.2.2.2.1
              rcases check_from_synth (synth_sound fuel') hctx hA hwfA hdomAll hchkA with ⟨aVal, hvalA⟩
              have haVAll := termValSem_eval_self hctx hvalA hevA
              let a0 : A := hAeq.symm ▸ aVal.down
              have htyOut : TyRelAll ctx.lvl γ tyV (.ty0 (cB a0)) :=
                tyRelAll_pi0_apply (Nat.le_refl _) (extends_refl _ _) hAeq htyF (by cases hAeq; exact haVAll) happ
              refine ⟨.ty0 (cB a0), ⟨(hwfB a0).1 ▸ fnVal.down a0⟩, (hwfB a0).2.1, htyOut, ?_⟩
              intro f j lvl' γ' ρ v hρ hev
              cases f with
              | zero => simp [NbE.eval] at hev
              | succ f' =>
                unfold NbE.eval at hev
                rcases bind_ok_inv hev with ⟨fV', hevF', h3⟩
                rcases bind_ok_inv h3 with ⟨aV', hevA', happ'⟩
                have hfRel := hvalF f' (reqK f' + j + 1) lvl' γ' ρ fV'
                  (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevF'
                have haRel := hvalA f' (reqK f' + j) lvl' γ' ρ aV'
                  (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevA'
                exact valRel_apply0 ⟨hAeq, hwfA, hdsP, hwfB⟩ hAeq (hwfB a0).1 hfRel (by cases hAeq; exact haRel) happ'
            | _ => exact False.elim htyF1
          | pi ds' A cA B cB =>
            rcases hwfF with ⟨hAeq, hwfA, _, hwfB⟩
            have hdomAll : TyRelAll ctx.lvl γ domV (.ty0 cA) := fun k => by
              have ht := htyF (k + 1); rw [tyRel_pi_sem_def] at ht; exact ht.2.2.2.1
            rcases check_from_synth (synth_sound fuel') hctx hA hwfA hdomAll hchkA with ⟨aVal, hvalA⟩
            have haVAll := termValSem_eval_self hctx hvalA hevA
            let a0 : A := hAeq.symm ▸ aVal.down
            have htyOut : TyRelAll ctx.lvl γ tyV (cB a0) :=
              tyRelAll_pi_apply (Nat.le_refl _) (extends_refl _ _) hAeq htyF (by cases hAeq; exact haVAll) happ
            refine ⟨cB a0, (hwfB a0).1 ▸ fnVal a0, (hwfB a0).2.1, htyOut, ?_⟩
            intro f j lvl' γ' ρ v hρ hev
            cases f with
            | zero => simp [NbE.eval] at hev
            | succ f' =>
              unfold NbE.eval at hev
              rcases bind_ok_inv hev with ⟨fV', hevF', h3⟩
              rcases bind_ok_inv h3 with ⟨aV', hevA', happ'⟩
              have hfRel := hvalF f' (reqK f' + j + 1) lvl' γ' ρ fV'
                (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevF'
              have haRel := hvalA f' (reqK f' + j) lvl' γ' ρ aV'
                (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevA'
              exact valRel_apply_sem hAeq (hwfB a0).1 hfRel (by cases hAeq; exact haRel) happ'
          | sortType0 => exact False.elim htyF1
      | _ => cases h1
    | @sigma nm fs ss fst snd hfsS hssS hFst hSnd =>
      rcases bind_ok_inv hs with ⟨afs, hctF, h1⟩
      by_cases hbadF : (!afs.leq fs) = true
      · simp [hbadF] at h1
      · simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at h1
        have hleF : afs.leq fs = true := by cases h : afs.leq fs <;> simp [h] at hbadF ⊢
        rcases bind_ok_inv h1 with ⟨fstV, hevF, h2⟩
        rcases bind_ok_inv h2 with ⟨ass, hctS, h3⟩
        by_cases hbadS : (!ass.leq ss) = true
        · simp [hbadS] at h3
        · simp only [hbadS, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h3
          subst h3
          have hleS : ass.leq ss = true := by cases h : ass.leq ss <;> simp [h] at hbadS ⊢
          cases fuel with
          | zero => simp [Check.checkType] at hctF
          | succ fuel' =>
            rcases checkType_from_synth (synth_sound fuel') hctx hFst hctF with ⟨cA, hwfA, hSemF, hAfs⟩
            have hfsProp : fs.isSProp = true → cA.isProp = true := by
              intro hT
              have hfsEq : fs = .sprop := by cases fs with | sprop => rfl | type _ => cases hT
              subst hfsEq
              rcases hAfs with ⟨_, hcp⟩ | ⟨rfl, _⟩
              · exact hcp
              · simp [USort.leq] at hleF
            have hfstV : TyRelAll ctx.lvl γ fstV (.ty0 cA) := termTySem_eval_self hctx hSemF hevF
            have hSndAll : ∀ a : El0 cA, ∃ cB : Code0, WF0 cB ∧
                TermTySem (ctx.lvl + 1) (γ.set ctx.lvl ⟨.ty0 cA, ⟨a⟩⟩) snd (.ty0 cB) ∧
                ((ass = .sprop ∧ cB.isProp = true) ∨ (ass = .type .zero ∧ cB.isProp = false)) := by
              intro a
              have hctx' := ctxSat_push (c0 := cA) ⟨a⟩ hctx hwfA hfstV
              have hlvl' : (ctx.push fstV).lvl = ctx.lvl + 1 := by simp [Check.LocalCtx.push, Check.LocalCtx.lvl]
              have hr := checkType_from_synth (synth_sound fuel') hctx' hSnd hctS
              rw [hlvl'] at hr
              exact hr
            let cB : El0 cA → Code0 := fun a => Classical.choose (hSndAll a)
            have hcBSpec : ∀ a : El0 cA, WF0 (cB a) ∧
                TermTySem (ctx.lvl + 1) (γ.set ctx.lvl ⟨.ty0 cA, ⟨a⟩⟩) snd (.ty0 (cB a)) ∧
                ((ass = .sprop ∧ (cB a).isProp = true) ∨ (ass = .type .zero ∧ (cB a).isProp = false)) :=
              fun a => Classical.choose_spec (hSndAll a)
            have hssProp : ss.isSProp = true → ∀ a : El0 cA, (cB a).isProp = true := by
              intro hT a
              have hssEq : ss = .sprop := by cases ss with | sprop => rfl | type _ => cases hT
              subst hssEq
              rcases (hcBSpec a).2.2 with ⟨_, hcp⟩ | ⟨rfl, _⟩
              · exact hcp
              · simp [USort.leq] at hleS
            by_cases hboth : (fs.isSProp && ss.isSProp) = true
            · -- Both SProp: SProp Sigma!
              simp only [Bool.and_eq_true] at hboth
              have hfsEq : fs = .sprop := by cases fs with | sprop => rfl | type _ => cases hboth.1
              have hssEq : ss = .sprop := by cases ss with | sprop => rfl | type _ => cases hboth.2
              subst hfsEq; subst hssEq
              rcases code0_isProp_iff.mp (hfsProp rfl) with ⟨PA, rfl⟩
              have hPBex : ∀ a : PLift PA, ∃ P : Prop, cB a = .prop P := fun a =>
                code0_isProp_iff.mp (hssProp rfl a)
              let PB : PLift PA → Prop := fun a => Classical.choose (hPBex a)
              have hPB : ∀ a : PLift PA, cB a = .prop (PB a) := fun a => Classical.choose_spec (hPBex a)
              refine ⟨SemTy.sortSProp, ⟨∃ a : PLift PA, PB a⟩, trivial, tyRelAll_sortSProp _ _, ?_⟩
              intro f j lvl' γ' ρ v hρ hev
              cases f with
              | zero => simp [NbE.eval] at hev
              | succ f' =>
                unfold NbE.eval at hev
                rcases bind_ok_inv hev with ⟨fstV', hevF', h4⟩
                cases h4
                cases j with
                | zero => exact valRel_zero _ _ _ _ _
                | succ j' =>
                  apply valRel_sortSProp_mpr
                  cases j' with
                  | zero => exact tyRel_zero _ _ _ _
                  | succ j'' =>
                    unfold TyRel
                    refine ⟨rfl, rfl, PA, PB, ?_, ?_, Iff.rfl⟩
                    · exact hSemF f' j'' lvl' γ' ρ fstV'
                        (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevF'
                    · intro fCl jCl hjCl lvl'' γ'' hlv'' hext'' aV rV a ha happ
                      cases fCl with
                      | zero => simp [NbE.applyClosure] at happ
                      | succ fB =>
                        simp only [NbE.applyClosure] at happ
                        have hρ' := envMatchesAt_push (c0 := .prop PA) ⟨a⟩
                          (envMatchesAt_mono (by simp only [reqK] at hjCl ⊢; omega) hlv'' hext'' hρ)
                          ((rel_mono (reqK (fB + 1) + jCl)).1 (reqK fB + jCl + 1) lvl'' lvl'' γ'' γ'' aV _ _
                            (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) ha)
                        have hres := (hcBSpec a).2.1 fB jCl lvl'' γ'' (ρ ++ [aV]) rV hρ' happ
                        rw [hPB a] at hres
                        exact hres
            · -- Computational Type 0 Sigma!
              have hbothF : (fs.isSProp && ss.isSProp) = false := by cases h : (fs.isSProp && ss.isSProp) <;> simp [h] at hboth ⊢
              have hsigSort : USort.sigmaSort fs ss = .type .zero := by
                rcases isSmallSort_cases hfsS with rfl | rfl <;> rcases isSmallSort_cases hssS with rfl | rfl
                · simp [USort.isSProp] at hbothF
                · rfl
                · rfl
                · simp [USort.sigmaSort, Level.mkMax, Level.leq, Level.decompose, Level.collect]
              have hwfSig : WF0 (.sigma fs.isSProp ss.isSProp (El0 cA) cA (fun a => El0 (cB a)) cB) :=
                ⟨hbothF, rfl, hwfA, hfsProp, fun a => ⟨rfl, (hcBSpec a).1, fun h => hssProp h a⟩⟩
              refine ⟨.sortType0, ⟨.sigma fs.isSProp ss.isSProp (El0 cA) cA (fun a => El0 (cB a)) cB, hwfSig, rfl⟩, trivial, ?_, ?_⟩
              · rw [hsigSort]; exact tyRelAll_sortType0 _ _
              · intro f j lvl' γ' ρ v hρ hev
                cases f with
                | zero => simp [NbE.eval] at hev
                | succ f' =>
                  unfold NbE.eval at hev
                  rcases bind_ok_inv hev with ⟨fstV', hevF', h4⟩
                  cases h4
                  cases j with
                  | zero => exact valRel_zero _ _ _ _ _
                  | succ j' =>
                    apply valRel_sortType0_mpr
                    cases j' with
                    | zero => exact tyRel_zero _ _ _ _
                    | succ j'' =>
                      rw [tyRel_sigma_ty0_def]
                      refine ⟨rfl, rfl, hbothF, ?_, ?_⟩
                      · exact hSemF f' j'' lvl' γ' ρ fstV'
                          (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevF'
                      · intro fCl jCl hjCl lvl'' γ'' hlv'' hext'' aV rV a hA' ha happ
                        cases fCl with
                        | zero => simp [NbE.applyClosure] at happ
                        | succ fB =>
                          simp only [NbE.applyClosure] at happ
                          have hρ' := envMatchesAt_push ⟨a⟩
                            (envMatchesAt_mono (by simp only [reqK] at hjCl ⊢; omega) hlv'' hext'' hρ)
                            ((rel_mono (reqK (fB + 1) + jCl)).1 (reqK fB + jCl + 1) lvl'' lvl'' γ'' γ'' aV _ _
                              (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) ha)
                          exact (hcBSpec a).2.1 fB jCl lvl'' γ'' (ρ ++ [aV]) rV hρ' happ
    | @pair aTerm bTerm sigTerm hA hB hSig =>
      rcases bind_ok_inv hs with ⟨sigSort, hctSig, h1⟩
      rcases bind_ok_inv h1 with ⟨sigV, hevSig, h2⟩
      cases sigV with
      | sigma nm fs ss aTy bCl =>
        rcases bind_ok_inv h2 with ⟨_, hchkA, h3⟩
        rcases bind_ok_inv h3 with ⟨fstV, hevA, h4⟩
        rcases bind_ok_inv h4 with ⟨bTy, hbTy, h5⟩
        rcases bind_ok_inv h5 with ⟨_, hchkB, h6⟩
        cases h6
        cases fuel with
        | zero => simp [Check.checkType] at hctSig
        | succ fuel' =>
          rcases checkType_from_synth (synth_sound fuel') hctx hSig hctSig with ⟨cSig, hwfSig, hSemSig, _⟩
          have hsigAll : TyRelAll ctx.lvl γ (.sigma nm fs ss aTy bCl) (.ty0 cSig) :=
            termTySem_eval_self hctx hSemSig hevSig
          have hsig1 := hsigAll 1
          unfold TyRel at hsig1
          cases cSig with
          | prop P =>
            -- SProp Sigma pair! Extract PA, PB at `kBig` and prove `P`!
            unfold Check.check at hchkA hchkB
            rcases bind_ok_inv hchkA with ⟨infAV, hsA, h7⟩
            rcases bind_ok_inv h7 with ⟨okA, hconvA, h8⟩
            cases okA with
            | false => simp at h8
            | true =>
              rcases bind_ok_inv hchkB with ⟨infBV, hsB, h9⟩
              rcases bind_ok_inv h9 with ⟨okB, hconvB, h10⟩
              cases okB with
              | false => simp at h10
              | true =>
                rcases synth_sound fuel' ctx γ aTerm infAV hctx hA hsA with ⟨cInfA, xInfA, hwfInfA, htyInfA, _⟩
                rcases synth_sound fuel' ctx γ bTerm infBV hctx hB hsB with ⟨cInfB, xInfB, hwfInfB, htyInfB, _⟩
                let kBig := reqK (fuel' + 1) + reqK fuel' + 4
                have htk := hsigAll (kBig + 1)
                unfold TyRel at htk
                rcases htk with ⟨_, _, PA, PB, hfK, hsK, hiff⟩
                have hsubA : SemSub cInfA (.ty0 (.prop PA)) :=
                  (nbe_sound fuel').2.2.2.2.1 kBig ctx.lvl γ ctx.types infAV aTy cInfA (.prop PA) true
                    (by simp only [kBig, reqK]; omega) (ctxSat_varTypesMatchAt hctx kBig)
                    hwfInfA trivial (htyInfA kBig) hfK hconvA
                rcases hsubA with ⟨coeA, _⟩
                let pa : PLift PA := (coeA xInfA).down
                have htbK : TyRel (reqK fuel') ctx.lvl γ bTy (.ty0 (.prop (PB pa))) :=
                  hsK (fuel' + 1) (reqK fuel') (by simp only [kBig]; omega) ctx.lvl γ (Nat.le_refl _) (extends_refl _ _)
                    fstV bTy pa (valRel_of_isProp0 _ _ _ _ (.prop PA) ⟨pa⟩ rfl) hbTy
                have hsubB : SemSub cInfB (.ty0 (.prop (PB pa))) :=
                  (nbe_sound fuel').2.2.2.2.1 (reqK fuel') ctx.lvl γ ctx.types infBV bTy cInfB (.prop (PB pa)) true
                    (Nat.le_refl _) (ctxSat_varTypesMatchAt hctx (reqK fuel'))
                    hwfInfB trivial (htyInfB (reqK fuel')) htbK hconvB
                rcases hsubB with ⟨coeB, _⟩
                have hP : P := hiff.mpr ⟨pa, (coeB xInfB).down.down⟩
                exact ⟨.ty0 (.prop P), ⟨⟨hP⟩⟩, trivial, hsigAll, termValSem_prop _ _ _ _ _⟩
          | sigma fs' ss' A cA B cB =>
            rcases hwfSig with ⟨hfsF, hAeq, hwfA, hfsP, hwfB⟩
            have hfAll : TyRelAll ctx.lvl γ aTy (.ty0 cA) := fun k => by
              have ht := hsigAll (k + 1); rw [tyRel_sigma_ty0_def] at ht; exact ht.2.2.2.1
            rcases check_from_synth (synth_sound fuel') hctx hA hwfA hfAll hchkA with ⟨aVal, hvalA⟩
            have haVAll := termValSem_eval_self hctx hvalA hevA
            let a0 : A := hAeq.symm ▸ aVal.down
            have hbTyAll : TyRelAll ctx.lvl γ bTy (.ty0 (cB a0)) :=
              tyRelAll_sigma0_apply (Nat.le_refl _) (extends_refl _ _) hAeq hsigAll (by cases hAeq; exact haVAll) hbTy
            rcases check_from_synth (synth_sound fuel') hctx hB (hwfB a0).2.1 hbTyAll hchkB with ⟨bVal, hvalB⟩
            let pr : El (.ty0 (.sigma fs' ss' A cA B cB)) := ⟨⟨a0, (hwfB a0).1.symm ▸ bVal.down⟩⟩
            refine ⟨.ty0 (.sigma fs' ss' A cA B cB), pr, ⟨hfsF, hAeq, hwfA, hfsP, hwfB⟩, hsigAll, ?_⟩
            intro f j lvl' γ' ρ v hρ hev
            cases f with
            | zero => simp [NbE.eval] at hev
            | succ f' =>
              unfold NbE.eval at hev
              rcases bind_ok_inv hev with ⟨aV', hevA', h7⟩
              rcases bind_ok_inv h7 with ⟨bV', hevB', h8⟩
              rcases bind_ok_inv h8 with ⟨sigV', hevS', h9⟩
              cases h9
              cases j with
              | zero => exact valRel_zero _ _ _ _ _
              | succ j' =>
                rw [valRel_sigma0_def]
                refine ⟨fun hA' => ?_, fun hB' => ?_, ?_⟩
                · have hr := hvalA f' j' lvl' γ' ρ aV'
                    (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevA'
                  have heq : (⟨hA' ▸ pr.down.1⟩ : El (.ty0 cA)) = aVal := by
                    cases aVal with | up av => exact congrArg ULift.up (cast_cast_symm hA' hAeq av)
                  rw [heq]; exact hr
                · have hr := hvalB f' j' lvl' γ' ρ bV'
                    (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevB'
                  have heq : (⟨hB' ▸ pr.down.2⟩ : El (.ty0 (cB pr.down.1))) = bVal := by
                    cases bVal with | up bv => exact congrArg ULift.up (cast_cast_symm hB' (hwfB a0).1 bv)
                  rw [heq]; exact hr
                · have hsigV' := hSemSig f' (j' + 1) lvl' γ' ρ sigV'
                    (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevS'
                  cases sigV' with
                  | sigma _ _ _ fstV' sndCl' =>
                    rw [tyRel_sigma_ty0_def] at hsigV'
                    exact ⟨hsigV'.2.2.2.1, hsigV'.2.2.2.2⟩
                  | unitS => unfold TyRel at hsigV'; cases hsigV'
                  | emptyS => unfold TyRel at hsigV'; cases hsigV'
                  | sort s => unfold TyRel at hsigV'; cases s with | sprop => cases hsigV' | type l => cases l <;> cases hsigV'
                  | neu _ => unfold TyRel at hsigV'; rcases hsigV' with ⟨_, hbad, _⟩; cases hbad
                  | _ => unfold TyRel at hsigV'; exact False.elim hsigV'
          | _ => exact False.elim hsig1
      | _ => cases h2
    | @fst pTerm hP =>
      rcases bind_ok_inv hs with ⟨pTyV, hsP, h1⟩
      cases pTyV with
      | sigma nm fs ss fstV sndCl =>
        cases h1
        rcases ih ctx γ pTerm (.sigma nm fs ss tyV sndCl) hctx hP hsP with ⟨cP, prVal, hwfP, htyP, hvalP⟩
        have htyP1 := htyP 1
        unfold TyRel at htyP1
        cases cP with
        | ty0 cP0 =>
          cases cP0 with
          | prop P =>
            have hPtrue : P := prVal.down.down
            have htyOut : TyRelAll ctx.lvl γ tyV (.ty0 (.prop True)) := by
              intro k
              have htk := htyP (k + 1)
              unfold TyRel at htk
              rcases htk with ⟨_, _, PA, PB, hfK, _, hiff⟩
              rcases hiff.mp hPtrue with ⟨⟨hpa⟩, _⟩
              have hPAtrue : PA = True := propext ⟨fun _ => trivial, fun _ => hpa⟩
              rw [hPAtrue] at hfK
              exact hfK
            exact ⟨.ty0 (.prop True), ⟨⟨trivial⟩⟩, trivial, htyOut, termValSem_prop _ _ _ _ _⟩
          | sigma fs' ss' A cA B cB =>
            rcases hwfP with ⟨hfsF, hAeq, hwfA, hfsP, hwfB⟩
            have htyOut : TyRelAll ctx.lvl γ tyV (.ty0 cA) := fun k => by
              have ht := htyP (k + 1); rw [tyRel_sigma_ty0_def] at ht; exact ht.2.2.2.1
            refine ⟨.ty0 cA, ⟨hAeq ▸ prVal.down.1⟩, hwfA, htyOut, ?_⟩
            intro f j lvl' γ' ρ v hρ hev
            cases f with
            | zero => simp [NbE.eval] at hev
            | succ f' =>
              unfold NbE.eval at hev
              rcases bind_ok_inv hev with ⟨pV', hevP', hpf⟩
              have hpRel := hvalP f' (j + 2) lvl' γ' ρ pV'
                (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevP'
              exact valRel_projFst0 ⟨hfsF, hAeq, hwfA, hfsP, hwfB⟩ hAeq hpRel hpf
          | _ => exact False.elim htyP1
        | _ => exact False.elim htyP1
      | _ => cases h1
    | @snd pTerm hP =>
      rcases bind_ok_inv hs with ⟨pTyV, hsP, h1⟩
      cases pTyV with
      | sigma nm fs ss fstV sndCl =>
        rcases bind_ok_inv h1 with ⟨pV, hevP, h2⟩
        rcases bind_ok_inv h2 with ⟨aV, hpf, happ⟩
        rcases ih ctx γ pTerm (.sigma nm fs ss fstV sndCl) hctx hP hsP with ⟨cP, prVal, hwfP, htyP, hvalP⟩
        have htyP1 := htyP 1
        unfold TyRel at htyP1
        cases cP with
        | ty0 cP0 =>
          cases cP0 with
          | prop P =>
            have hPtrue : P := prVal.down.down
            have htyOut : TyRelAll ctx.lvl γ tyV (.ty0 (.prop True)) := by
              intro k
              have htk := htyP (reqK fuel + k + 1)
              unfold TyRel at htk
              rcases htk with ⟨_, _, PA, PB, _, hsK, hiff⟩
              rcases hiff.mp hPtrue with ⟨pa, hpb⟩
              have htr := hsK fuel k (Nat.le_refl _) ctx.lvl γ (Nat.le_refl _) (extends_refl _ _)
                aV tyV pa (valRel_of_isProp0 _ _ _ _ (.prop PA) ⟨pa⟩ rfl) happ
              have hPBtrue : PB pa = True := propext ⟨fun _ => trivial, fun _ => hpb⟩
              rw [hPBtrue] at htr
              exact htr
            exact ⟨.ty0 (.prop True), ⟨⟨trivial⟩⟩, trivial, htyOut, termValSem_prop _ _ _ _ _⟩
          | sigma fs' ss' A cA B cB =>
            rcases hwfP with ⟨hfsF, hAeq, hwfA, hfsP, hwfB⟩
            have hpVAll := termValSem_eval_self hctx hvalP hevP
            have haVAll : ValRelAll ctx.lvl γ aV (.ty0 cA) ⟨hAeq ▸ prVal.down.1⟩ := fun k =>
              valRel_projFst0 ⟨hfsF, hAeq, hwfA, hfsP, hwfB⟩ hAeq (hpVAll (k + 2)) hpf
            have htyOut : TyRelAll ctx.lvl γ tyV (.ty0 (cB prVal.down.1)) :=
              tyRelAll_sigma0_apply (Nat.le_refl _) (extends_refl _ _) hAeq htyP haVAll happ
            refine ⟨.ty0 (cB prVal.down.1), ⟨(hwfB prVal.down.1).1 ▸ prVal.down.2⟩, (hwfB prVal.down.1).2.1, htyOut, ?_⟩
            intro f j lvl' γ' ρ v hρ hev
            cases f with
            | zero => simp [NbE.eval] at hev
            | succ f' =>
              unfold NbE.eval at hev
              rcases bind_ok_inv hev with ⟨pV', hevP', hps⟩
              have hpRel := hvalP f' (j + 2) lvl' γ' ρ pV'
                (envMatchesAt_mono (by simp only [reqK]; omega) (Nat.le_refl _) (extends_refl _ _) hρ) hevP'
              exact valRel_projSnd0 ⟨hfsF, hAeq, hwfA, hfsP, hwfB⟩ (hwfB prVal.down.1).1 hpRel hps
          | _ => exact False.elim htyP1
        | _ => exact False.elim htyP1
      | _ => cases h1

/-- Dummy semantic environment for the empty local context. -/
private def emptySEnv : SEnv := fun _ => ⟨SemTy.unitS, ⟨⟨trivial⟩⟩⟩

/-- **THEOREM (Unconditional, Zero-Assumption Logical Consistency of the Executable `Check` & `NbE` Kernel)**:
    Directly over `Aletheia.Check.check`, `Aletheia.Check.synth`, and `Aletheia.NbE.*`,
    with ZERO `NbESemModel` assumptions, ZERO `sorry`, and ZERO custom axioms:
    no closed `CoreExecTerm` can be accepted at type `EmptyS` by `Check.check` at any `fuel`. -/
theorem executable_consistency_core :
    ∀ (fuel : Nat) (t : Term),
      CoreExecTerm t →
      Check.check fuel Env.empty Check.LocalCtx.empty t .emptyS ≠ .ok () := by
  intro fuel t hcore hchk
  cases fuel with
  | zero => simp [Check.check] at hchk
  | succ fuel' =>
    rcases check_from_synth (c0 := .prop False) (synth_sound fuel') (ctxSat_empty emptySEnv) hcore trivial (tyRelAll_emptyS _ _) hchk with ⟨xEmpty, _⟩
    exact emptyS_uninhabited xEmpty

end Aletheia.Proofs.ExecModel
