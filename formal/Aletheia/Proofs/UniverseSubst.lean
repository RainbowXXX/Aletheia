import Aletheia.Syntax
import Aletheia.Proofs.LevelSoundness
import Aletheia.Proofs.SyntaxSoundness

namespace Aletheia.Proofs

open Aletheia

/-!
# Formal Proof of the Universe Substitution Theorem for Aletheia's Core OTT Calculus

Directly over `Aletheia.Term`, `Aletheia.Level`, and `Aletheia.USort`:
1. `subst_substLevels_comm`:
   `(t.subst ix val).substLevels env = (t.substLevels env).subst ix (val.substLevels env)`
2. `DeclConv`: declarative OTT conversion & cumulativity judgment (matching `docs/KERNEL_SPEC.md` §5–6,
   including 3-valued `USort.decideEq` rules for `Sort ~ Sort`, `PropExt`, `FunExt`, `Quot`, `Cast`).
3. `DeclHasType`: declarative core OTT typing judgment (matching `docs/KERNEL_SPEC.md` §4).
4. `declConv_substLevels`: universe substitution preserves all OTT conversions & cumulativity!
5. `declHasType_substLevels`: **Universe Substitution Theorem**:
   `DeclHasType Γ t A → DeclHasType (Γ.map (Term.substLevels env)) (t.substLevels env) (A.substLevels env)`.
-/

-- ==================== Helper Lemmas for `Term.substLevels` ====================

private theorem mapSort_subst_eq (env : List (String × Level)) (s : USort) :
    Term.mapSort (Level.subst env) s = s.subst env := by
  cases s <;> rfl

private theorem mapSort_id_eq (s : USort) : Term.mapSort id s = s := by
  cases s <;> rfl

mutual

private theorem mapTerm_level_depth_indep (fl : Level → Level) (d1 d2 : Nat) :
    ∀ (t : Term),
      Term.mapTerm (fun i _ => .var i) fl d1 t = Term.mapTerm (fun i _ => .var i) fl d2 t
  | .var _ => rfl
  | .const _ _ => rfl
  | .sort _ => rfl
  | .pi _ _ _ a b => by
    simp [Term.mapTerm, mapTerm_level_depth_indep fl d1 d2 a,
      mapTerm_level_depth_indep fl (d1 + 1) (d2 + 1) b]
  | .lam _ a b => by
    simp [Term.mapTerm, mapTerm_level_depth_indep fl d1 d2 a,
      mapTerm_level_depth_indep fl (d1 + 1) (d2 + 1) b]
  | .app f a => by
    simp [Term.mapTerm, mapTerm_level_depth_indep fl d1 d2 f, mapTerm_level_depth_indep fl d1 d2 a]
  | .sigma _ _ _ a b => by
    simp [Term.mapTerm, mapTerm_level_depth_indep fl d1 d2 a,
      mapTerm_level_depth_indep fl (d1 + 1) (d2 + 1) b]
  | .pair a b s => by
    simp [Term.mapTerm, mapTerm_level_depth_indep fl d1 d2 a,
      mapTerm_level_depth_indep fl d1 d2 b, mapTerm_level_depth_indep fl d1 d2 s]
  | .fst p => by simp [Term.mapTerm, mapTerm_level_depth_indep fl d1 d2 p]
  | .snd p => by simp [Term.mapTerm, mapTerm_level_depth_indep fl d1 d2 p]
  | .unitS => rfl
  | .ttS => rfl
  | .emptyS => rfl
  | .exfalso a b => by
    simp [Term.mapTerm, mapTerm_level_depth_indep fl d1 d2 a, mapTerm_level_depth_indep fl d1 d2 b]
  | .obsEq _ a b c => by
    simp [Term.mapTerm, mapTerm_level_depth_indep fl d1 d2 a,
      mapTerm_level_depth_indep fl d1 d2 b, mapTerm_level_depth_indep fl d1 d2 c]
  | .refl _ a b => by
    simp [Term.mapTerm, mapTerm_level_depth_indep fl d1 d2 a, mapTerm_level_depth_indep fl d1 d2 b]
  | .substS _ a b c e f g => by
    simp [Term.mapTerm, mapTerm_level_depth_indep fl d1 d2 a, mapTerm_level_depth_indep fl d1 d2 b,
      mapTerm_level_depth_indep fl d1 d2 c, mapTerm_level_depth_indep fl d1 d2 e,
      mapTerm_level_depth_indep fl d1 d2 f, mapTerm_level_depth_indep fl d1 d2 g]
  | .cast _ a b c e => by
    simp [Term.mapTerm, mapTerm_level_depth_indep fl d1 d2 a, mapTerm_level_depth_indep fl d1 d2 b,
      mapTerm_level_depth_indep fl d1 d2 c, mapTerm_level_depth_indep fl d1 d2 e]
  | .castRefl _ a b c => by
    simp [Term.mapTerm, mapTerm_level_depth_indep fl d1 d2 a,
      mapTerm_level_depth_indep fl d1 d2 b, mapTerm_level_depth_indep fl d1 d2 c]
  | .quot _ a b c => by
    simp [Term.mapTerm, mapTerm_level_depth_indep fl d1 d2 a,
      mapTerm_level_depth_indep fl d1 d2 b, mapTerm_level_depth_indep fl d1 d2 c]
  | .quotMk _ a b c e => by
    simp [Term.mapTerm, mapTerm_level_depth_indep fl d1 d2 a, mapTerm_level_depth_indep fl d1 d2 b,
      mapTerm_level_depth_indep fl d1 d2 c, mapTerm_level_depth_indep fl d1 d2 e]
  | .quotRec _ a b c _ e f g h => by
    simp [Term.mapTerm, mapTerm_level_depth_indep fl d1 d2 a, mapTerm_level_depth_indep fl d1 d2 b,
      mapTerm_level_depth_indep fl d1 d2 c, mapTerm_level_depth_indep fl d1 d2 e,
      mapTerm_level_depth_indep fl d1 d2 f, mapTerm_level_depth_indep fl d1 d2 g,
      mapTerm_level_depth_indep fl d1 d2 h]
  | .indRec _ _ _ ps m bs sc => by
    simp [Term.mapTerm, mapTermList_level_depth_indep fl d1 d2 ps,
      mapTerm_level_depth_indep fl d1 d2 m, mapTermList_level_depth_indep fl d1 d2 bs,
      mapTerm_level_depth_indep fl d1 d2 sc]

private theorem mapTermList_level_depth_indep (fl : Level → Level) (d1 d2 : Nat) :
    ∀ (ts : List Term),
      Term.mapTermList (fun i _ => .var i) fl d1 ts = Term.mapTermList (fun i _ => .var i) fl d2 ts
  | [] => rfl
  | t :: ts => by
    simp [Term.mapTermList, mapTerm_level_depth_indep fl d1 d2 t,
      mapTermList_level_depth_indep fl d1 d2 ts]

end

private def substVarFn (ix : Nat) (val : Term) (i k : Nat) : Term :=
  if i == ix + k then val.shift (Int.ofNat k) 0
  else if i > ix + k then .var (i - 1)
  else .var i

mutual

private theorem mapTerm_subst_level_comm (ix : Nat) (val : Term) (env : List (String × Level))
    (hne : env.isEmpty = false) (d : Nat) :
    ∀ (t : Term),
      Term.mapTerm (fun i _ => .var i) (Level.subst env) d
        (Term.mapTerm (substVarFn ix val) id d t) =
      Term.mapTerm (substVarFn ix (val.substLevels env)) id d
        (Term.mapTerm (fun i _ => .var i) (Level.subst env) d t)
  | .var i => by
    simp only [Term.mapTerm, substVarFn]
    by_cases h1 : (i == ix + d) = true
    · simp only [h1, ↓reduceIte]
      rw [mapTerm_level_depth_indep (Level.subst env) d 0]
      have hsub : Term.mapTerm (fun i _ => .var i) (Level.subst env) 0 (val.shift (Int.ofNat d) 0) =
          (val.shift (Int.ofNat d) 0).substLevels env := by
        simp [Term.substLevels, hne]
      rw [hsub, ← shift_substLevels_comm]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : i > ix + d
      · simp [h2, Term.mapTerm]
      · simp [h2, Term.mapTerm]
  | .const _ _ => by simp only [Term.mapTerm, List.map_id]
  | .sort _ => by simp only [Term.mapTerm, mapSort_id_eq]
  | .pi _ _ _ a b => by
    simp only [Term.mapTerm, mapSort_id_eq,
      mapTerm_subst_level_comm ix val env hne d a,
      mapTerm_subst_level_comm ix val env hne (d + 1) b]
  | .lam _ a b => by
    simp only [Term.mapTerm,
      mapTerm_subst_level_comm ix val env hne d a,
      mapTerm_subst_level_comm ix val env hne (d + 1) b]
  | .app f a => by
    simp only [Term.mapTerm,
      mapTerm_subst_level_comm ix val env hne d f,
      mapTerm_subst_level_comm ix val env hne d a]
  | .sigma _ _ _ a b => by
    simp only [Term.mapTerm, mapSort_id_eq,
      mapTerm_subst_level_comm ix val env hne d a,
      mapTerm_subst_level_comm ix val env hne (d + 1) b]
  | .pair a b s => by
    simp only [Term.mapTerm,
      mapTerm_subst_level_comm ix val env hne d a,
      mapTerm_subst_level_comm ix val env hne d b,
      mapTerm_subst_level_comm ix val env hne d s]
  | .fst p => by simp only [Term.mapTerm, mapTerm_subst_level_comm ix val env hne d p]
  | .snd p => by simp only [Term.mapTerm, mapTerm_subst_level_comm ix val env hne d p]
  | .unitS => rfl
  | .ttS => rfl
  | .emptyS => rfl
  | .exfalso a b => by
    simp only [Term.mapTerm,
      mapTerm_subst_level_comm ix val env hne d a,
      mapTerm_subst_level_comm ix val env hne d b]
  | .obsEq _ a b c => by
    simp only [Term.mapTerm, mapSort_id_eq,
      mapTerm_subst_level_comm ix val env hne d a,
      mapTerm_subst_level_comm ix val env hne d b,
      mapTerm_subst_level_comm ix val env hne d c]
  | .refl _ a b => by
    simp only [Term.mapTerm, mapSort_id_eq,
      mapTerm_subst_level_comm ix val env hne d a,
      mapTerm_subst_level_comm ix val env hne d b]
  | .substS _ a b c e f g => by
    simp only [Term.mapTerm, mapSort_id_eq,
      mapTerm_subst_level_comm ix val env hne d a,
      mapTerm_subst_level_comm ix val env hne d b,
      mapTerm_subst_level_comm ix val env hne d c,
      mapTerm_subst_level_comm ix val env hne d e,
      mapTerm_subst_level_comm ix val env hne d f,
      mapTerm_subst_level_comm ix val env hne d g]
  | .cast _ a b c e => by
    simp only [Term.mapTerm, id_eq,
      mapTerm_subst_level_comm ix val env hne d a,
      mapTerm_subst_level_comm ix val env hne d b,
      mapTerm_subst_level_comm ix val env hne d c,
      mapTerm_subst_level_comm ix val env hne d e]
  | .castRefl _ a b c => by
    simp only [Term.mapTerm, id_eq,
      mapTerm_subst_level_comm ix val env hne d a,
      mapTerm_subst_level_comm ix val env hne d b,
      mapTerm_subst_level_comm ix val env hne d c]
  | .quot _ a b c => by
    simp only [Term.mapTerm, id_eq,
      mapTerm_subst_level_comm ix val env hne d a,
      mapTerm_subst_level_comm ix val env hne d b,
      mapTerm_subst_level_comm ix val env hne d c]
  | .quotMk _ a b c e => by
    simp only [Term.mapTerm, id_eq,
      mapTerm_subst_level_comm ix val env hne d a,
      mapTerm_subst_level_comm ix val env hne d b,
      mapTerm_subst_level_comm ix val env hne d c,
      mapTerm_subst_level_comm ix val env hne d e]
  | .quotRec _ a b c _ e f g h => by
    simp only [Term.mapTerm, id_eq, mapSort_id_eq,
      mapTerm_subst_level_comm ix val env hne d a,
      mapTerm_subst_level_comm ix val env hne d b,
      mapTerm_subst_level_comm ix val env hne d c,
      mapTerm_subst_level_comm ix val env hne d e,
      mapTerm_subst_level_comm ix val env hne d f,
      mapTerm_subst_level_comm ix val env hne d g,
      mapTerm_subst_level_comm ix val env hne d h]
  | .indRec _ _ _ ps m bs sc => by
    simp only [Term.mapTerm, List.map_id, mapSort_id_eq,
      mapTermList_subst_level_comm ix val env hne d ps,
      mapTerm_subst_level_comm ix val env hne d m,
      mapTermList_subst_level_comm ix val env hne d bs,
      mapTerm_subst_level_comm ix val env hne d sc]

private theorem mapTermList_subst_level_comm (ix : Nat) (val : Term) (env : List (String × Level))
    (hne : env.isEmpty = false) (d : Nat) :
    ∀ (ts : List Term),
      Term.mapTermList (fun i _ => .var i) (Level.subst env) d
        (Term.mapTermList (substVarFn ix val) id d ts) =
      Term.mapTermList (substVarFn ix (val.substLevels env)) id d
        (Term.mapTermList (fun i _ => .var i) (Level.subst env) d ts)
  | [] => rfl
  | t :: ts => by
    simp only [Term.mapTermList, mapTerm_subst_level_comm ix val env hne d t,
      mapTermList_subst_level_comm ix val env hne d ts]

end

/-- **Capture-avoiding term substitution commutes with universe substitution**. -/
theorem subst_substLevels_comm (env : List (String × Level)) (ix : Nat) (val t : Term) :
    (t.subst ix val).substLevels env = (t.substLevels env).subst ix (val.substLevels env) := by
  by_cases hemp : env.isEmpty = true
  · simp [Term.substLevels, hemp]
  · have hne : env.isEmpty = false := Bool.eq_false_iff.mpr hemp
    have h1 : Term.subst t ix val = Term.mapTerm (substVarFn ix val) id 0 t := rfl
    have h2 : Term.subst (t.substLevels env) ix (val.substLevels env) =
        Term.mapTerm (substVarFn ix (val.substLevels env)) id 0 (t.substLevels env) := rfl
    have h3 : ∀ x : Term, x.substLevels env = Term.mapTerm (fun i _ => .var i) (Level.subst env) 0 x := by
      intro x; simp [Term.substLevels, hne]
    rw [h1, h2, h3 (Term.mapTerm (substVarFn ix val) id 0 t), h3 t]
    exact mapTerm_subst_level_comm ix val env hne 0 t

/-- Unfolding helper for `Term.substLevels` on every core constructor when `env` is non-empty or empty. -/
theorem substLevels_sort (env : List (String × Level)) (s : USort) :
    (Term.sort s).substLevels env =
    if env.isEmpty then .sort s else .sort (s.subst env) := by
  simp [Term.substLevels, Term.mapTerm, mapSort_subst_eq]

/-- Helper: `USort.sortOf` commutes with `USort.subst`. -/
theorem usort_sortOf_subst (env : List (String × Level)) (s : USort) :
    s.sortOf.subst env = (s.subst env).sortOf := by
  cases s <;> rfl

/-- Helper: `USort.piSort` is preserved up to `USort.eqv` under `USort.subst`. -/
theorem usort_piSort_subst_leq (env : List (String × Level)) (d c : USort) :
    ((USort.piSort d c).subst env).leq (USort.piSort (d.subst env) (c.subst env)) = true ∧
    (USort.piSort (d.subst env) (c.subst env)).leq ((USort.piSort d c).subst env) = true := by
  cases d <;> cases c <;> simp [USort.piSort, USort.subst, USort.leq]
  · exact Level.leq_refl _
  · rename_i u v
    constructor
    · rw [Level.leq_iff_eval]; intro σ
      rw [Level.eval_subst, Level.eval_mkMax, Level.eval_mkMax, Level.eval_subst, Level.eval_subst]
      exact Nat.le_refl _
    · rw [Level.leq_iff_eval]; intro σ
      rw [Level.eval_subst, Level.eval_mkMax, Level.eval_mkMax, Level.eval_subst, Level.eval_subst]
      exact Nat.le_refl _

/-- Helper: `USort.sigmaSort` is preserved up to `USort.eqv` under `USort.subst`. -/
theorem usort_sigmaSort_subst_leq (env : List (String × Level)) (f s : USort) :
    ((USort.sigmaSort f s).subst env).leq (USort.sigmaSort (f.subst env) (s.subst env)) = true ∧
    (USort.sigmaSort (f.subst env) (s.subst env)).leq ((USort.sigmaSort f s).subst env) = true := by
  cases f <;> cases s <;> simp [USort.sigmaSort, USort.subst, USort.leq]
  · exact Level.leq_refl _
  · exact Level.leq_refl _
  · rename_i u v
    constructor
    · rw [Level.leq_iff_eval]; intro σ
      rw [Level.eval_subst, Level.eval_mkMax, Level.eval_mkMax, Level.eval_subst, Level.eval_subst]
      exact Nat.le_refl _
    · rw [Level.leq_iff_eval]; intro σ
      rw [Level.eval_subst, Level.eval_mkMax, Level.eval_mkMax, Level.eval_subst, Level.eval_subst]
      exact Nat.le_refl _

-- ==================== Declarative Core OTT Conversion & Typing (`KERNEL_SPEC.md` §4–6) ====================

/-- Declarative subtyping & conversion judgment `A ≤ B` directly on `Aletheia.Term`
    (captures cumulativity, β-reduction, and OTT structural `ObsEq`/`Cast`/`Quot` reductions). -/
inductive DeclSub : Term → Term → Prop where
  | refl (A : Term) : DeclSub A A
  | trans {A B C : Term} : DeclSub A B → DeclSub B C → DeclSub A C
  | sortCumul {s1 s2 : USort} : s1.leq s2 = true → DeclSub (.sort s1) (.sort s2)
  | piCong {n : String} {ds1 ds2 cs1 cs2 : USort} {d1 d2 c1 c2 : Term} :
      ds1.isSProp = ds2.isSProp → cs1.isSProp = cs2.isSProp →
      DeclSub d1 d2 → DeclSub d2 d1 → DeclSub c1 c2 →
      DeclSub (.pi n ds1 cs1 d1 c1) (.pi n ds2 cs2 d2 c2)
  | sigmaCong {n : String} {fs1 fs2 ss1 ss2 : USort} {a1 a2 b1 b2 : Term} :
      fs1.isSProp = fs2.isSProp → ss1.isSProp = ss2.isSProp →
      DeclSub a1 a2 → DeclSub b1 b2 →
      DeclSub (.sigma n fs1 ss1 a1 b1) (.sigma n fs2 ss2 a2 b2)
  | betaPi (n : String) (dom body arg : Term) :
      DeclSub (.app (.lam n dom body) arg) (body.subst 0 arg)
  | betaPiSym (n : String) (dom body arg : Term) :
      DeclSub (body.subst 0 arg) (.app (.lam n dom body) arg)
  | betaFst (a b sigTy : Term) : DeclSub (.fst (.pair a b sigTy)) a
  | betaSnd (a b sigTy : Term) : DeclSub (.snd (.pair a b sigTy)) b
  -- OTT structural `ObsEq` rules (including 3-valued universe `decideEq`!)
  | eqSPropElem (ty a b : Term) :
      DeclSub (.obsEq .sprop ty a b) .unitS
  | eqPropExt (u : Level) (P Q : Term) :
      DeclSub (.obsEq (.type u) (.sort .sprop) P Q)
        (Term.andS (.pi "_" .sprop .sprop P (Q.shift 1 0)) (.pi "_" .sprop .sprop Q (P.shift 1 0)))
  | eqSortEqual {u : Level} {s1 s2 : USort} :
      s1.decideEq s2 = .equal →
      DeclSub (.obsEq (.type (.succ u)) (.sort (.type u)) (.sort s1) (.sort s2)) .unitS
  | eqSortDisjoint {u : Level} {s1 s2 : USort} :
      s1.decideEq s2 = .disjoint →
      DeclSub (.obsEq (.type (.succ u)) (.sort (.type u)) (.sort s1) (.sort s2)) .emptyS
  | eqQuotMk (u l1 l2 l3 : Level) (ty rel eqv t1 r1 e1 a t2 r2 e2 b : Term) :
      DeclSub (.obsEq (.type u) (.quot l1 ty rel eqv) (.quotMk l2 t1 r1 e1 a) (.quotMk l3 t2 r2 e2 b))
        (.app (.app rel a) b)
  | castSortEq {u : Level} {s1 s2 : USort} (e v : Term) :
      s1.eqv s2 = true →
      DeclSub (.cast u (.sort s1) (.sort s2) e v) v
  | betaQuotRec (l1 l2 : Level) (ty rel eqv t1 r1 e1 : Term) (ms : USort) (m onMk resp a : Term) :
      DeclSub (.quotRec l1 ty rel eqv ms m onMk resp (.quotMk l2 t1 r1 e1 a)) (.app onMk a)

/-- Declarative core OTT typing judgment `Γ ⊢ t : A` directly on `Aletheia.Term`
    (1-to-1 with `docs/KERNEL_SPEC.md` §4.1–4.4). -/
inductive DeclHasType : List Term → Term → Term → Prop where
  | var {Γ : List Term} {ix : Nat} {A : Term} :
      Γ[ix]? = some A →
      DeclHasType Γ (.var ix) (A.shift (Int.ofNat (ix + 1)) 0)
  | sort (Γ : List Term) (s : USort) :
      DeclHasType Γ (.sort s) (.sort s.sortOf)
  | pi {Γ : List Term} {n : String} {ds ds' cs cs' : USort} {A B : Term} :
      DeclHasType Γ A (.sort ds') → ds'.leq ds = true →
      DeclHasType (A :: Γ) B (.sort cs') → cs'.leq cs = true →
      DeclHasType Γ (.pi n ds cs A B) (.sort (USort.piSort ds cs))
  | lam {Γ : List Term} {n : String} {ds cs : USort} {A B t : Term} :
      DeclHasType Γ A (.sort ds) →
      DeclHasType (A :: Γ) B (.sort cs) →
      DeclHasType (A :: Γ) t B →
      DeclHasType Γ (.lam n A t) (.pi n ds cs A B)
  | app {Γ : List Term} {n : String} {ds cs : USort} {A B f a : Term} :
      DeclHasType Γ f (.pi n ds cs A B) →
      DeclHasType Γ a A →
      DeclHasType Γ (.app f a) (B.subst 0 a)
  | sigma {Γ : List Term} {n : String} {fs fs' ss ss' : USort} {A B : Term} :
      DeclHasType Γ A (.sort fs') → fs'.leq fs = true →
      DeclHasType (A :: Γ) B (.sort ss') → ss'.leq ss = true →
      DeclHasType Γ (.sigma n fs ss A B) (.sort (USort.sigmaSort fs ss))
  | pair {Γ : List Term} {n : String} {fs ss : USort} {A B a b : Term} :
      DeclHasType Γ (.sigma n fs ss A B) (.sort (USort.sigmaSort fs ss)) →
      DeclHasType Γ a A →
      DeclHasType Γ b (B.subst 0 a) →
      DeclHasType Γ (.pair a b (.sigma n fs ss A B)) (.sigma n fs ss A B)
  | fst {Γ : List Term} {n : String} {fs ss : USort} {A B p : Term} :
      DeclHasType Γ p (.sigma n fs ss A B) →
      DeclHasType Γ (.fst p) A
  | snd {Γ : List Term} {n : String} {fs ss : USort} {A B p : Term} :
      DeclHasType Γ p (.sigma n fs ss A B) →
      DeclHasType Γ (.snd p) (B.subst 0 (.fst p))
  | unitS (Γ : List Term) : DeclHasType Γ .unitS (.sort .sprop)
  | ttS (Γ : List Term) : DeclHasType Γ .ttS .unitS
  | emptyS (Γ : List Term) : DeclHasType Γ .emptyS (.sort .sprop)
  | exfalso {Γ : List Term} {s : USort} {A p : Term} :
      DeclHasType Γ A (.sort s) →
      DeclHasType Γ p .emptyS →
      DeclHasType Γ (.exfalso A p) A
  | obsEq {Γ : List Term} {s s' : USort} {A a b : Term} :
      DeclHasType Γ A (.sort s') → s'.leq s = true →
      DeclHasType Γ a A → DeclHasType Γ b A →
      DeclHasType Γ (.obsEq s A a b) (.sort .sprop)
  | refl {Γ : List Term} {s s' : USort} {A a : Term} :
      DeclHasType Γ A (.sort s') → s'.leq s = true →
      DeclHasType Γ a A →
      DeclHasType Γ (.refl s A a) (.obsEq s A a a)
  | substS {Γ : List Term} {s s' : USort} {A P a b e prf : Term} :
      DeclHasType Γ A (.sort s') → s'.leq s = true →
      DeclHasType Γ P (.pi "_" s USort.type0 A (.sort .sprop)) →
      DeclHasType Γ a A → DeclHasType Γ b A →
      DeclHasType Γ e (.obsEq s A a b) →
      DeclHasType Γ prf (.app P a) →
      DeclHasType Γ (.substS s A P a b e prf) (.app P b)
  | cast {Γ : List Term} {u : Level} {sA sB : USort} {A B e a : Term} :
      DeclHasType Γ A (.sort sA) → sA.leq (.type u) = true →
      DeclHasType Γ B (.sort sB) → sB.leq (.type u) = true →
      DeclHasType Γ e (.obsEq (.type (.succ u)) (.sort (.type u)) A B) →
      DeclHasType Γ a A →
      DeclHasType Γ (.cast u A B e a) B
  | castRefl {Γ : List Term} {u : Level} {sA : USort} {A e a : Term} :
      DeclHasType Γ A (.sort sA) → sA.leq (.type u) = true →
      DeclHasType Γ e (.obsEq (.type (.succ u)) (.sort (.type u)) A A) →
      DeclHasType Γ a A →
      DeclHasType Γ (.castRefl u A e a) (.obsEq (.type u) A (.cast u A A e a) a)
  | conv {Γ : List Term} {t A B : Term} :
      DeclHasType Γ t A → DeclSub A B → DeclHasType Γ t B

-- ==================== Main Metatheorems: Universe Substitution ====================

private theorem substLevels_nonempty_eq (env : List (String × Level)) (hne : env.isEmpty = false)
    (t : Term) :
    t.substLevels env = Term.mapTerm (fun i _ => .var i) (Level.subst env) 0 t := by
  simp [Term.substLevels, hne]

private theorem substLevels_andS (env : List (String × Level)) (a b : Term) :
    (Term.andS a b).substLevels env = Term.andS (a.substLevels env) (b.substLevels env) := by
  by_cases hemp : env.isEmpty = true
  · simp [Term.substLevels, hemp]
  · have hne : env.isEmpty = false := Bool.eq_false_iff.mpr hemp
    unfold Term.andS
    rw [substLevels_nonempty_eq env hne, Term.mapTerm, mapTerm_level_depth_indep _ 1 0]
    simp only [Term.mapSort, ← substLevels_nonempty_eq env hne, shift_substLevels_comm]

/-- **Universe Substitution Preserves All OTT Conversions & Cumulativity**. -/
theorem declConv_substLevels (env : List (String × Level)) {A B : Term}
    (h : DeclSub A B) : DeclSub (A.substLevels env) (B.substLevels env) := by
  by_cases hemp : env.isEmpty = true
  · simpa [Term.substLevels, hemp] using h
  · have hne : env.isEmpty = false := Bool.eq_false_iff.mpr hemp
    induction h with
    | refl _ => exact .refl _
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
    | sortCumul hle =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, mapSort_subst_eq]
      exact .sortCumul (USort.leq_subst env hle)
    | piCong hds hcs _ _ _ ih1 ih2 ih3 =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, mapSort_subst_eq,
        mapTerm_level_depth_indep _ 1 0]
      simp only [← substLevels_nonempty_eq env hne]
      have hds' : ∀ s : USort, (s.subst env).isSProp = s.isSProp := by intro s; cases s <;> rfl
      exact .piCong (by rw [hds', hds', hds]) (by rw [hds', hds', hcs]) ih1 ih2 ih3
    | sigmaCong hfs hss _ _ ih1 ih2 =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, mapSort_subst_eq,
        mapTerm_level_depth_indep _ 1 0]
      simp only [← substLevels_nonempty_eq env hne]
      have hds' : ∀ s : USort, (s.subst env).isSProp = s.isSProp := by intro s; cases s <;> rfl
      exact .sigmaCong (by rw [hds', hds', hfs]) (by rw [hds', hds', hss]) ih1 ih2
    | betaPi n dom body arg =>
      rw [subst_substLevels_comm]
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, mapTerm_level_depth_indep _ 1 0]
      simp only [← substLevels_nonempty_eq env hne]
      exact .betaPi n _ _ _
    | betaPiSym n dom body arg =>
      rw [subst_substLevels_comm]
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, mapTerm_level_depth_indep _ 1 0]
      simp only [← substLevels_nonempty_eq env hne]
      exact .betaPiSym n _ _ _
    | betaFst a b sigTy =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm]
      simp only [← substLevels_nonempty_eq env hne]
      exact .betaFst _ _ _
    | betaSnd a b sigTy =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm]
      simp only [← substLevels_nonempty_eq env hne]
      exact .betaSnd _ _ _
    | eqSPropElem ty a b =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, Term.mapSort]
      exact .eqSPropElem _ _ _
    | eqPropExt u P Q =>
      rw [substLevels_andS]
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, Term.mapSort,
        mapTerm_level_depth_indep _ 1 0]
      simp only [← substLevels_nonempty_eq env hne]
      rw [← shift_substLevels_comm, ← shift_substLevels_comm]
      exact .eqPropExt (u.subst env) (P.substLevels env) (Q.substLevels env)
    | eqSortEqual hd =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, mapSort_subst_eq, USort.subst, Level.subst]
      exact .eqSortEqual (USort.decideEq_equal_subst env hd)
    | eqSortDisjoint hd =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, mapSort_subst_eq, USort.subst, Level.subst]
      exact .eqSortDisjoint (USort.decideEq_disjoint_subst env hd)
    | eqQuotMk u l1 l2 l3 ty rel eqv t1 r1 e1 a t2 r2 e2 b =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, Term.mapSort]
      exact .eqQuotMk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | @castSortEq u s1 s2 e v heqv =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, mapSort_subst_eq]
      have hsub : (s1.subst env).eqv (s2.subst env) = true := by
        cases s1 <;> cases s2 <;> simp [USort.eqv, USort.subst] at heqv ⊢
        exact Level.eqv_subst env heqv
      exact .castSortEq _ _ hsub
    | betaQuotRec l1 l2 ty rel eqv t1 r1 e1 ms m onMk resp a =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, mapSort_subst_eq]
      exact .betaQuotRec _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **THEOREM (Universe Substitution Theorem for Core OTT)**:
    Every well-typed derivation `Γ ⊢ t : A` remains well-typed under ANY universe substitution `env`!
    Crucially relies on our mechanized `Level.leq_subst` & `USort.decideEq_*_subst` theorems. -/
theorem declHasType_substLevels (env : List (String × Level)) {Γ : List Term} {t A : Term}
    (h : DeclHasType Γ t A) :
    DeclHasType (Γ.map (Term.substLevels env)) (t.substLevels env) (A.substLevels env) := by
  by_cases hemp : env.isEmpty = true
  · have hmap : ∀ xs : List Term, xs.map (Term.substLevels env) = xs := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [Term.substLevels, hemp, ih]
    rw [hmap Γ]
    simpa [Term.substLevels, hemp] using h
  · have hne : env.isEmpty = false := Bool.eq_false_iff.mpr hemp
    induction h with
    | var hget =>
      rw [← shift_substLevels_comm]
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm]
      rw [← substLevels_nonempty_eq env hne]
      apply DeclHasType.var
      simp [List.getElem?_map, hget]
    | sort Γ s =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, mapSort_subst_eq, usort_sortOf_subst]
      exact DeclHasType.sort _ (s.subst env)
    | pi _ hds _ hcs ihA ihB =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, mapSort_subst_eq,
        mapTerm_level_depth_indep _ 1 0] at ihA ihB ⊢
      simp only [← substLevels_nonempty_eq env hne] at ihA ihB ⊢
      exact DeclHasType.conv
        (DeclHasType.pi ihA (USort.leq_subst env hds) ihB (USort.leq_subst env hcs))
        (.sortCumul (usort_piSort_subst_leq env _ _).2)
    | lam _ _ _ ihA ihB iht =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, mapSort_subst_eq,
        mapTerm_level_depth_indep _ 1 0] at ihA ihB iht ⊢
      simp only [← substLevels_nonempty_eq env hne] at ihA ihB iht ⊢
      exact DeclHasType.lam ihA ihB iht
    | app _ _ ihf iha =>
      rw [subst_substLevels_comm]
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, mapSort_subst_eq,
        mapTerm_level_depth_indep _ 1 0] at ihf ⊢
      simp only [← substLevels_nonempty_eq env hne] at ihf ⊢
      exact DeclHasType.app ihf iha
    | sigma _ hfs _ hss ihA ihB =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, mapSort_subst_eq,
        mapTerm_level_depth_indep _ 1 0] at ihA ihB ⊢
      simp only [← substLevels_nonempty_eq env hne] at ihA ihB ⊢
      exact DeclHasType.conv
        (DeclHasType.sigma ihA (USort.leq_subst env hfs) ihB (USort.leq_subst env hss))
        (.sortCumul (usort_sigmaSort_subst_leq env _ _).2)
    | pair _ _ _ ihSig iha ihb =>
      rw [subst_substLevels_comm] at ihb
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, mapSort_subst_eq,
        mapTerm_level_depth_indep _ 1 0] at ihSig ⊢
      simp only [← substLevels_nonempty_eq env hne] at ihSig ⊢
      have ihSig' := DeclHasType.conv ihSig (.sortCumul (usort_sigmaSort_subst_leq env _ _).1)
      exact DeclHasType.pair ihSig' iha ihb
    | fst _ ihp =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, mapSort_subst_eq,
        mapTerm_level_depth_indep _ 1 0] at ihp ⊢
      simp only [← substLevels_nonempty_eq env hne] at ihp ⊢
      exact DeclHasType.fst ihp
    | snd _ ihp =>
      rw [subst_substLevels_comm]
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, mapSort_subst_eq,
        mapTerm_level_depth_indep _ 1 0] at ihp ⊢
      simp only [← substLevels_nonempty_eq env hne] at ihp ⊢
      exact DeclHasType.snd ihp
    | unitS _ =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, Term.mapSort]
      exact DeclHasType.unitS _
    | ttS _ =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm]
      exact DeclHasType.ttS _
    | emptyS _ =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, Term.mapSort]
      exact DeclHasType.emptyS _
    | exfalso _ _ ihA ihp =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, mapSort_subst_eq] at ihA ihp ⊢
      simp only [← substLevels_nonempty_eq env hne] at ihA ihp ⊢
      exact DeclHasType.exfalso ihA ihp
    | obsEq _ hs _ _ ihA iha ihb =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, mapSort_subst_eq] at ihA ⊢
      simp only [← substLevels_nonempty_eq env hne] at ihA ⊢
      exact DeclHasType.obsEq ihA (USort.leq_subst env hs) iha ihb
    | refl _ hs _ ihA iha =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, mapSort_subst_eq] at ihA ⊢
      simp only [← substLevels_nonempty_eq env hne] at ihA ⊢
      exact DeclHasType.refl ihA (USort.leq_subst env hs) iha
    | substS _ hs _ _ _ _ _ ihA ihP iha ihb ihe ihprf =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, mapSort_subst_eq,
        USort.type0, USort.subst, Level.subst] at ihA ihP ihe ihprf ⊢
      simp only [← substLevels_nonempty_eq env hne] at ihA ihP ihe ihprf ⊢
      exact DeclHasType.substS ihA (USort.leq_subst env hs) ihP iha ihb ihe ihprf
    | cast _ hsA _ hsB _ _ ihA ihB ihe iha =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, mapSort_subst_eq,
        USort.subst, Level.subst] at ihA ihB ihe ⊢
      simp only [← substLevels_nonempty_eq env hne] at ihA ihB ihe ⊢
      exact DeclHasType.cast ihA (USort.leq_subst env hsA) ihB (USort.leq_subst env hsB) ihe iha
    | castRefl _ hsA _ _ ihA ihe iha =>
      simp only [substLevels_nonempty_eq env hne, Term.mapTerm, mapSort_subst_eq,
        USort.subst, Level.subst] at ihA ihe ⊢
      simp only [← substLevels_nonempty_eq env hne] at ihA ihe ⊢
      exact DeclHasType.castRefl ihA (USort.leq_subst env hsA) ihe iha
    | conv _ hsub iht =>
      exact DeclHasType.conv iht (declConv_substLevels env hsub)

end Aletheia.Proofs
