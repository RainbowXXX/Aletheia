import Aletheia.Syntax
import Aletheia.Proofs.LevelSoundness
import Aletheia.Proofs.SyntaxSoundness
import Aletheia.Proofs.UniverseSubst

namespace Aletheia.Proofs

open Aletheia

/-!
# Formal Proof of De Bruijn Algebra, Parallel Reduction Confluence (Church–Rosser),
# and Cumulativity Disjointness / Injectivity for Aletheia's Core OTT Calculus

Directly over `Aletheia.Term`, `Term.shift`, `Term.subst`, and `DeclSub`:
1. **De Bruijn Algebra** (`renTerm` / `subTerm` bridged to exact `Term.shift` and `Term.subst`):
   - `shift_zero`, `shift_add`, `shift_shift`, `shift_subst`, `subst_shift_cancel`, `subst_subst`
2. **Parallel Reduction `ParRed` & Takahashi Complete Development `takahashi`**:
   - Covers β-reductions (`Pi`, `Fst`, `Snd`, `QuotRec`) and OTT structural reductions
     (`ObsEq` on `SProp`, `PropExt`, `Sort` with 3-valued `decideEq`, `QuotMk`, and `Cast` on `Sort`).
   - `parRed_ren`, `parRed_shift`, `parRed_subst`
   - `parRed_takahashi`: `ParRed t u → ParRed u (takahashi t)`
   - `parRed_diamond` and **`parRedStar_confluence` (Church–Rosser Theorem)**
3. **Syntactic Cumulativity Model `SubConv` & Soundness of `DeclSub`**:
   - `subConv_trans` (proved via Church–Rosser!)
   - `declSub_sound_subConv : DeclSub A B → SubConv A B`
4. **Canonical Type-Former Disjointness & Injectivity (for both `ParConv` and `DeclSub`)**:
   - `declSub_unitS_neq_emptyS : ¬ DeclSub .unitS .emptyS`
   - `declSub_sort_leq : DeclSub (.sort s1) (.sort s2) → s1.leq s2 = true`
   - `declSub_sprop_isolated`
   - `declSub_pi_inj`, `declSub_sigma_inj`, `parConv_quot_inj`
   - `declSub_pi_neq_sigma`, `declSub_pi_neq_sort`, `declSub_sort_neq_emptyS`, `declSub_pi_neq_emptyS`
-/

-- ==================== 1. Renaming & Substitution Algebra (Bridged to `Term.shift` / `Term.subst`) ====================

/-- Lift a variable renaming under one binder. -/
def upRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ρ i + 1

/-- Lift a variable renaming under `k` binders. -/
def upRenN : Nat → (Nat → Nat) → Nat → Nat
  | 0, ρ => ρ
  | k + 1, ρ => upRen (upRenN k ρ)

theorem upRenN_spec (k : Nat) (ρ : Nat → Nat) (i : Nat) :
    upRenN k ρ i = if i < k then i else ρ (i - k) + k := by
  induction k generalizing i with
  | zero => simp [upRenN]
  | succ k ih =>
    cases i with
    | zero => simp [upRenN, upRen]
    | succ i =>
      simp only [upRenN, upRen, ih]
      by_cases h : i < k
      · have h' : i + 1 < k + 1 := Nat.succ_lt_succ h
        simp [h, h']
      · have h' : ¬ (i + 1 < k + 1) := fun hc => h (Nat.lt_of_succ_lt_succ hc)
        simp only [h, h', ↓reduceIte]
        have hsub : i + 1 - (k + 1) = i - k := Nat.succ_sub_succ i k
        rw [hsub]
        omega

theorem upRen_id : upRen id = id := by
  funext i; cases i <;> rfl

theorem upRen_comp (ρ2 ρ1 : Nat → Nat) : upRen (ρ2 ∘ ρ1) = upRen ρ2 ∘ upRen ρ1 := by
  funext i; cases i <;> rfl

theorem upRenN_id (k : Nat) : upRenN k id = id := by
  induction k with
  | zero => rfl
  | succ k ih => simp [upRenN, ih, upRen_id]

/-- Pure variable renaming on `Term`, directly implemented via `Term.mapTerm`. -/
def renTerm (ρ : Nat → Nat) (t : Term) : Term :=
  Term.mapTerm (fun i d => .var (upRenN d ρ i)) id 0 t

private theorem mapSort_id (s : USort) : Term.mapSort id s = s := by
  cases s <;> rfl

mutual

private theorem mapTerm_ext (f1 f2 : Ix → Nat → Term) (d : Nat)
    (heq : ∀ (i : Nat) (k : Nat), f1 i (d + k) = f2 i (d + k)) :
    ∀ t : Term, Term.mapTerm f1 id d t = Term.mapTerm f2 id d t
  | .var i => by simpa [Term.mapTerm] using heq i 0
  | .const _ _ => rfl
  | .sort _ => rfl
  | .pi _ _ _ a b => by
    have heq1 : ∀ i k, f1 i (d + 1 + k) = f2 i (d + 1 + k) := fun i k => by
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using heq i (k + 1)
    simp [Term.mapTerm, mapTerm_ext f1 f2 d heq a, mapTerm_ext f1 f2 (d + 1) heq1 b]
  | .lam _ a b => by
    have heq1 : ∀ i k, f1 i (d + 1 + k) = f2 i (d + 1 + k) := fun i k => by
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using heq i (k + 1)
    simp [Term.mapTerm, mapTerm_ext f1 f2 d heq a, mapTerm_ext f1 f2 (d + 1) heq1 b]
  | .app f a => by
    simp [Term.mapTerm, mapTerm_ext f1 f2 d heq f, mapTerm_ext f1 f2 d heq a]
  | .sigma _ _ _ a b => by
    have heq1 : ∀ i k, f1 i (d + 1 + k) = f2 i (d + 1 + k) := fun i k => by
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using heq i (k + 1)
    simp [Term.mapTerm, mapTerm_ext f1 f2 d heq a, mapTerm_ext f1 f2 (d + 1) heq1 b]
  | .pair a b s => by
    simp [Term.mapTerm, mapTerm_ext f1 f2 d heq a, mapTerm_ext f1 f2 d heq b, mapTerm_ext f1 f2 d heq s]
  | .fst p => by simp [Term.mapTerm, mapTerm_ext f1 f2 d heq p]
  | .snd p => by simp [Term.mapTerm, mapTerm_ext f1 f2 d heq p]
  | .unitS => rfl
  | .ttS => rfl
  | .emptyS => rfl
  | .exfalso a b => by simp [Term.mapTerm, mapTerm_ext f1 f2 d heq a, mapTerm_ext f1 f2 d heq b]
  | .obsEq _ a b c => by
    simp [Term.mapTerm, mapTerm_ext f1 f2 d heq a, mapTerm_ext f1 f2 d heq b, mapTerm_ext f1 f2 d heq c]
  | .refl _ a b => by simp [Term.mapTerm, mapTerm_ext f1 f2 d heq a, mapTerm_ext f1 f2 d heq b]
  | .substS _ a b c e f g => by
    simp [Term.mapTerm, mapTerm_ext f1 f2 d heq a, mapTerm_ext f1 f2 d heq b,
      mapTerm_ext f1 f2 d heq c, mapTerm_ext f1 f2 d heq e, mapTerm_ext f1 f2 d heq f, mapTerm_ext f1 f2 d heq g]
  | .cast _ a b c e => by
    simp [Term.mapTerm, mapTerm_ext f1 f2 d heq a, mapTerm_ext f1 f2 d heq b,
      mapTerm_ext f1 f2 d heq c, mapTerm_ext f1 f2 d heq e]
  | .castRefl _ a b c => by
    simp [Term.mapTerm, mapTerm_ext f1 f2 d heq a, mapTerm_ext f1 f2 d heq b, mapTerm_ext f1 f2 d heq c]
  | .quot _ a b c => by
    simp [Term.mapTerm, mapTerm_ext f1 f2 d heq a, mapTerm_ext f1 f2 d heq b, mapTerm_ext f1 f2 d heq c]
  | .quotMk _ a b c e => by
    simp [Term.mapTerm, mapTerm_ext f1 f2 d heq a, mapTerm_ext f1 f2 d heq b,
      mapTerm_ext f1 f2 d heq c, mapTerm_ext f1 f2 d heq e]
  | .quotRec _ a b c _ e f g h => by
    simp [Term.mapTerm, mapTerm_ext f1 f2 d heq a, mapTerm_ext f1 f2 d heq b,
      mapTerm_ext f1 f2 d heq c, mapTerm_ext f1 f2 d heq e, mapTerm_ext f1 f2 d heq f,
      mapTerm_ext f1 f2 d heq g, mapTerm_ext f1 f2 d heq h]
  | .indRec _ _ _ ps m bs sc => by
    simp [Term.mapTerm, mapTermList_ext f1 f2 d heq ps, mapTerm_ext f1 f2 d heq m,
      mapTermList_ext f1 f2 d heq bs, mapTerm_ext f1 f2 d heq sc]

private theorem mapTermList_ext (f1 f2 : Ix → Nat → Term) (d : Nat)
    (heq : ∀ i k, f1 i (d + k) = f2 i (d + k)) :
    ∀ ts : List Term, Term.mapTermList f1 id d ts = Term.mapTermList f2 id d ts
  | [] => rfl
  | t :: ts => by
    simp [Term.mapTermList, mapTerm_ext f1 f2 d heq t, mapTermList_ext f1 f2 d heq ts]

end

mutual

private theorem mapTerm_shift_depth (f : Ix → Nat → Term) (k d : Nat) :
    ∀ t : Term,
      Term.mapTerm f id (k + d) t = Term.mapTerm (fun i j => f i (k + j)) id d t
  | .var _ => rfl
  | .const _ _ => rfl
  | .sort _ => rfl
  | .pi _ _ _ a b => by
    simp only [Term.mapTerm, Nat.add_assoc, mapTerm_shift_depth f k d a, mapTerm_shift_depth f k (d + 1) b]
  | .lam _ a b => by
    simp only [Term.mapTerm, Nat.add_assoc, mapTerm_shift_depth f k d a, mapTerm_shift_depth f k (d + 1) b]
  | .app fn a => by
    simp [Term.mapTerm, mapTerm_shift_depth f k d fn, mapTerm_shift_depth f k d a]
  | .sigma _ _ _ a b => by
    simp only [Term.mapTerm, Nat.add_assoc, mapTerm_shift_depth f k d a, mapTerm_shift_depth f k (d + 1) b]
  | .pair a b s => by
    simp [Term.mapTerm, mapTerm_shift_depth f k d a, mapTerm_shift_depth f k d b, mapTerm_shift_depth f k d s]
  | .fst p => by simp [Term.mapTerm, mapTerm_shift_depth f k d p]
  | .snd p => by simp [Term.mapTerm, mapTerm_shift_depth f k d p]
  | .unitS => rfl
  | .ttS => rfl
  | .emptyS => rfl
  | .exfalso a b => by
    simp [Term.mapTerm, mapTerm_shift_depth f k d a, mapTerm_shift_depth f k d b]
  | .obsEq _ a b c => by
    simp [Term.mapTerm, mapTerm_shift_depth f k d a, mapTerm_shift_depth f k d b, mapTerm_shift_depth f k d c]
  | .refl _ a b => by
    simp [Term.mapTerm, mapTerm_shift_depth f k d a, mapTerm_shift_depth f k d b]
  | .substS _ a b c e fn g => by
    simp [Term.mapTerm, mapTerm_shift_depth f k d a, mapTerm_shift_depth f k d b,
      mapTerm_shift_depth f k d c, mapTerm_shift_depth f k d e, mapTerm_shift_depth f k d fn,
      mapTerm_shift_depth f k d g]
  | .cast _ a b c e => by
    simp [Term.mapTerm, mapTerm_shift_depth f k d a, mapTerm_shift_depth f k d b,
      mapTerm_shift_depth f k d c, mapTerm_shift_depth f k d e]
  | .castRefl _ a b c => by
    simp [Term.mapTerm, mapTerm_shift_depth f k d a, mapTerm_shift_depth f k d b, mapTerm_shift_depth f k d c]
  | .quot _ a b c => by
    simp [Term.mapTerm, mapTerm_shift_depth f k d a, mapTerm_shift_depth f k d b, mapTerm_shift_depth f k d c]
  | .quotMk _ a b c e => by
    simp [Term.mapTerm, mapTerm_shift_depth f k d a, mapTerm_shift_depth f k d b,
      mapTerm_shift_depth f k d c, mapTerm_shift_depth f k d e]
  | .quotRec _ a b c _ e fn g h => by
    simp [Term.mapTerm, mapTerm_shift_depth f k d a, mapTerm_shift_depth f k d b,
      mapTerm_shift_depth f k d c, mapTerm_shift_depth f k d e, mapTerm_shift_depth f k d fn,
      mapTerm_shift_depth f k d g, mapTerm_shift_depth f k d h]
  | .indRec _ _ _ ps m bs sc => by
    simp [Term.mapTerm, mapTermList_shift_depth f k d ps, mapTerm_shift_depth f k d m,
      mapTermList_shift_depth f k d bs, mapTerm_shift_depth f k d sc]

private theorem mapTermList_shift_depth (f : Ix → Nat → Term) (k d : Nat) :
    ∀ ts : List Term,
      Term.mapTermList f id (k + d) ts = Term.mapTermList (fun i j => f i (k + j)) id d ts
  | [] => rfl
  | t :: ts => by
    simp [Term.mapTermList, mapTerm_shift_depth f k d t, mapTermList_shift_depth f k d ts]

end

private theorem upRenN_add (k j : Nat) (ρ : Nat → Nat) :
    upRenN (k + j) ρ = upRenN j (upRenN k ρ) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [upRenN, ih]

theorem renTerm_var (ρ : Nat → Nat) (i : Nat) : renTerm ρ (.var i) = .var (ρ i) := rfl
theorem renTerm_const (ρ : Nat → Nat) (n : String) (ls : List Level) :
    renTerm ρ (.const n ls) = .const n ls := by simp [renTerm, Term.mapTerm]
theorem renTerm_sort (ρ : Nat → Nat) (s : USort) :
    renTerm ρ (.sort s) = .sort s := by simp [renTerm, Term.mapTerm, mapSort_id]
theorem renTerm_pi (ρ : Nat → Nat) (n : String) (ds cs : USort) (d c : Term) :
    renTerm ρ (.pi n ds cs d c) = .pi n ds cs (renTerm ρ d) (renTerm (upRen ρ) c) := by
  unfold renTerm
  simp only [Term.mapTerm, mapSort_id]
  congr 1
  have h1 : Term.mapTerm (fun i d => Term.var (upRenN d ρ i)) id (1 + 0) c =
      Term.mapTerm (fun i j => Term.var (upRenN (1 + j) ρ i)) id 0 c :=
    mapTerm_shift_depth (fun i d => Term.var (upRenN d ρ i)) 1 0 c
  rw [h1]
  exact mapTerm_ext _ _ 0 (fun i k => by simp [upRenN_add, upRenN]) c
theorem renTerm_lam (ρ : Nat → Nat) (n : String) (d b : Term) :
    renTerm ρ (.lam n d b) = .lam n (renTerm ρ d) (renTerm (upRen ρ) b) := by
  unfold renTerm
  simp only [Term.mapTerm]
  congr 1
  have h1 : Term.mapTerm (fun i d => Term.var (upRenN d ρ i)) id (1 + 0) b =
      Term.mapTerm (fun i j => Term.var (upRenN (1 + j) ρ i)) id 0 b :=
    mapTerm_shift_depth (fun i d => Term.var (upRenN d ρ i)) 1 0 b
  rw [h1]
  exact mapTerm_ext _ _ 0 (fun i k => by simp [upRenN_add, upRenN]) b
theorem renTerm_app (ρ : Nat → Nat) (f a : Term) :
    renTerm ρ (.app f a) = .app (renTerm ρ f) (renTerm ρ a) := rfl
theorem renTerm_sigma (ρ : Nat → Nat) (n : String) (fs ss : USort) (a b : Term) :
    renTerm ρ (.sigma n fs ss a b) = .sigma n fs ss (renTerm ρ a) (renTerm (upRen ρ) b) := by
  unfold renTerm
  simp only [Term.mapTerm, mapSort_id]
  congr 1
  have h1 : Term.mapTerm (fun i d => Term.var (upRenN d ρ i)) id (1 + 0) b =
      Term.mapTerm (fun i j => Term.var (upRenN (1 + j) ρ i)) id 0 b :=
    mapTerm_shift_depth (fun i d => Term.var (upRenN d ρ i)) 1 0 b
  rw [h1]
  exact mapTerm_ext _ _ 0 (fun i k => by simp [upRenN_add, upRenN]) b
theorem renTerm_pair (ρ : Nat → Nat) (a b s : Term) :
    renTerm ρ (.pair a b s) = .pair (renTerm ρ a) (renTerm ρ b) (renTerm ρ s) := rfl
theorem renTerm_fst (ρ : Nat → Nat) (p : Term) : renTerm ρ (.fst p) = .fst (renTerm ρ p) := rfl
theorem renTerm_snd (ρ : Nat → Nat) (p : Term) : renTerm ρ (.snd p) = .snd (renTerm ρ p) := rfl
theorem renTerm_unitS (ρ : Nat → Nat) : renTerm ρ .unitS = .unitS := rfl
theorem renTerm_ttS (ρ : Nat → Nat) : renTerm ρ .ttS = .ttS := rfl
theorem renTerm_emptyS (ρ : Nat → Nat) : renTerm ρ .emptyS = .emptyS := rfl
theorem renTerm_exfalso (ρ : Nat → Nat) (a b : Term) :
    renTerm ρ (.exfalso a b) = .exfalso (renTerm ρ a) (renTerm ρ b) := rfl
theorem renTerm_obsEq (ρ : Nat → Nat) (s : USort) (t l r : Term) :
    renTerm ρ (.obsEq s t l r) = .obsEq s (renTerm ρ t) (renTerm ρ l) (renTerm ρ r) := by
  simp [renTerm, Term.mapTerm, mapSort_id]
theorem renTerm_refl (ρ : Nat → Nat) (s : USort) (t v : Term) :
    renTerm ρ (.refl s t v) = .refl s (renTerm ρ t) (renTerm ρ v) := by
  simp [renTerm, Term.mapTerm, mapSort_id]
theorem renTerm_substS (ρ : Nat → Nat) (s : USort) (t m l r e p : Term) :
    renTerm ρ (.substS s t m l r e p) =
      .substS s (renTerm ρ t) (renTerm ρ m) (renTerm ρ l) (renTerm ρ r) (renTerm ρ e) (renTerm ρ p) := by
  simp [renTerm, Term.mapTerm, mapSort_id]
theorem renTerm_cast (ρ : Nat → Nat) (u : Level) (f t e v : Term) :
    renTerm ρ (.cast u f t e v) = .cast u (renTerm ρ f) (renTerm ρ t) (renTerm ρ e) (renTerm ρ v) := rfl
theorem renTerm_castRefl (ρ : Nat → Nat) (u : Level) (t e v : Term) :
    renTerm ρ (.castRefl u t e v) = .castRefl u (renTerm ρ t) (renTerm ρ e) (renTerm ρ v) := rfl
theorem renTerm_quot (ρ : Nat → Nat) (u : Level) (t r e : Term) :
    renTerm ρ (.quot u t r e) = .quot u (renTerm ρ t) (renTerm ρ r) (renTerm ρ e) := rfl
theorem renTerm_quotMk (ρ : Nat → Nat) (u : Level) (t r e v : Term) :
    renTerm ρ (.quotMk u t r e v) = .quotMk u (renTerm ρ t) (renTerm ρ r) (renTerm ρ e) (renTerm ρ v) := rfl
theorem renTerm_quotRec (ρ : Nat → Nat) (u : Level) (t r e : Term) (ms : USort) (m o rp sc : Term) :
    renTerm ρ (.quotRec u t r e ms m o rp sc) =
      .quotRec u (renTerm ρ t) (renTerm ρ r) (renTerm ρ e) ms
        (renTerm ρ m) (renTerm ρ o) (renTerm ρ rp) (renTerm ρ sc) := by
  simp [renTerm, Term.mapTerm, mapSort_id]

private theorem mapTermList_eq_map (f : Ix → Nat → Term) (d : Nat) (ts : List Term) :
    Term.mapTermList f id d ts = ts.map (Term.mapTerm f id d) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Term.mapTermList, ih]

theorem renTerm_indRec (ρ : Nat → Nat) (ind : String) (ls : List Level) (ms : USort)
    (ps : List Term) (m : Term) (bs : List Term) (sc : Term) :
    renTerm ρ (.indRec ind ls ms ps m bs sc) =
      .indRec ind ls ms (ps.map (renTerm ρ)) (renTerm ρ m) (bs.map (renTerm ρ)) (renTerm ρ sc) := by
  simp [renTerm, Term.mapTerm, mapSort_id, mapTermList_eq_map]

theorem renTerm_id (t : Term) : renTerm id t = t := by
  unfold renTerm
  rw [mapTerm_ext _ (fun i _ => .var i) 0 (fun i k => by simp [upRenN_id])]
  exact mapTerm_id 0 t

theorem renTerm_ext {ρ1 ρ2 : Nat → Nat} (h : ∀ i, ρ1 i = ρ2 i) (t : Term) :
    renTerm ρ1 t = renTerm ρ2 t := by
  have heq : ρ1 = ρ2 := funext h
  rw [heq]

theorem renTerm_comp (ρ2 ρ1 : Nat → Nat) (t : Term) :
    renTerm ρ2 (renTerm ρ1 t) = renTerm (ρ2 ∘ ρ1) t := by
  revert ρ2 ρ1
  refine Term.rec
    (motive_1 := fun t => ∀ ρ2 ρ1, renTerm ρ2 (renTerm ρ1 t) = renTerm (ρ2 ∘ ρ1) t)
    (motive_2 := fun ts => ∀ ρ2 ρ1, ts.map (renTerm ρ2 ∘ renTerm ρ1) = ts.map (renTerm (ρ2 ∘ ρ1)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro _ _ _; rfl
  · intro _ _ _ _; simp [renTerm_const]
  · intro _ _ _; simp [renTerm_sort]
  · intro _ _ _ _ _ ihd ihc ρ2 ρ1; simp only [renTerm_pi, ihd, ihc, upRen_comp]
  · intro _ _ _ ihd ihb ρ2 ρ1; simp only [renTerm_lam, ihd, ihb, upRen_comp]
  · intro _ _ ihf iha ρ2 ρ1; simp only [renTerm_app, ihf, iha]
  · intro _ _ _ _ _ iha ihb ρ2 ρ1; simp only [renTerm_sigma, iha, ihb, upRen_comp]
  · intro _ _ _ iha ihb ihs ρ2 ρ1; simp only [renTerm_pair, iha, ihb, ihs]
  · intro _ ihp ρ2 ρ1; simp only [renTerm_fst, ihp]
  · intro _ ihp ρ2 ρ1; simp only [renTerm_snd, ihp]
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _ iha ihb ρ2 ρ1; simp only [renTerm_exfalso, iha, ihb]
  · intro _ _ _ _ iht ihl ihr ρ2 ρ1; simp only [renTerm_obsEq, iht, ihl, ihr]
  · intro _ _ _ iht ihv ρ2 ρ1; simp only [renTerm_refl, iht, ihv]
  · intro _ _ _ _ _ _ _ iht ihm ihl ihr ihe ihp ρ2 ρ1
    simp only [renTerm_substS, iht, ihm, ihl, ihr, ihe, ihp]
  · intro _ _ _ _ _ ihf iht ihe ihv ρ2 ρ1; simp only [renTerm_cast, ihf, iht, ihe, ihv]
  · intro _ _ _ _ iht ihe ihv ρ2 ρ1; simp only [renTerm_castRefl, iht, ihe, ihv]
  · intro _ _ _ _ iht ihr ihe ρ2 ρ1; simp only [renTerm_quot, iht, ihr, ihe]
  · intro _ _ _ _ _ iht ihr ihe ihv ρ2 ρ1; simp only [renTerm_quotMk, iht, ihr, ihe, ihv]
  · intro _ _ _ _ _ _ _ _ _ iht ihr ihe ihm iho ihrp ihsc ρ2 ρ1
    simp only [renTerm_quotRec, iht, ihr, ihe, ihm, iho, ihrp, ihsc]
  · intro _ _ _ _ _ _ _ ihps ihm ihbs ihsc ρ2 ρ1
    simp only [renTerm_indRec, List.map_map, ihps, ihm, ihbs, ihsc]
  · intro _ _; rfl
  · intro _ _ iht ihts ρ2 ρ1; simp only [List.map_cons, Function.comp_apply, iht, ihts]

/-- Lift a parallel substitution under one binder. -/
def upSub (σ : Nat → Term) : Nat → Term
  | 0 => .var 0
  | i + 1 => renTerm (· + 1) (σ i)

/-- Lift a parallel substitution under `k` binders. -/
def upSubN : Nat → (Nat → Term) → Nat → Term
  | 0, σ => σ
  | k + 1, σ => upSub (upSubN k σ)

theorem upSub_var : upSub Term.var = Term.var := by
  funext i; cases i <;> rfl

theorem upSubN_spec (k : Nat) (σ : Nat → Term) (i : Nat) :
    upSubN k σ i = if i < k then .var i else renTerm (· + k) (σ (i - k)) := by
  induction k generalizing i with
  | zero =>
    simp only [upSubN, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    rw [renTerm_ext (ρ2 := id) (fun j => Nat.add_zero j), renTerm_id]
  | succ k ih =>
    cases i with
    | zero => simp [upSubN, upSub]
    | succ i =>
      simp only [upSubN, upSub, ih]
      by_cases h : i < k
      · have h' : i + 1 < k + 1 := Nat.succ_lt_succ h
        simp [h, h', renTerm_var]
      · have h' : ¬ (i + 1 < k + 1) := fun hc => h (Nat.lt_of_succ_lt_succ hc)
        simp only [h, h', ↓reduceIte, renTerm_comp]
        have hsub : i + 1 - (k + 1) = i - k := Nat.succ_sub_succ i k
        rw [hsub]
        exact renTerm_ext (fun j => by simp only [Function.comp_apply]; omega) _

theorem upSubN_add (k j : Nat) (σ : Nat → Term) :
    upSubN (k + j) σ = upSubN j (upSubN k σ) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [upSubN, ih]

/-- Parallel substitution on `Term`, directly implemented via `Term.mapTerm`. -/
def subTerm (σ : Nat → Term) (t : Term) : Term :=
  Term.mapTerm (fun i d => upSubN d σ i) id 0 t

theorem subTerm_var (σ : Nat → Term) (i : Nat) : subTerm σ (.var i) = σ i := rfl
theorem subTerm_const (σ : Nat → Term) (n : String) (ls : List Level) :
    subTerm σ (.const n ls) = .const n ls := by simp [subTerm, Term.mapTerm]
theorem subTerm_sort (σ : Nat → Term) (s : USort) :
    subTerm σ (.sort s) = .sort s := by simp [subTerm, Term.mapTerm, mapSort_id]
theorem subTerm_pi (σ : Nat → Term) (n : String) (ds cs : USort) (d c : Term) :
    subTerm σ (.pi n ds cs d c) = .pi n ds cs (subTerm σ d) (subTerm (upSub σ) c) := by
  unfold subTerm
  simp only [Term.mapTerm, mapSort_id]
  congr 1
  have h1 : Term.mapTerm (fun i d => upSubN d σ i) id (1 + 0) c =
      Term.mapTerm (fun i j => upSubN (1 + j) σ i) id 0 c :=
    mapTerm_shift_depth (fun i d => upSubN d σ i) 1 0 c
  rw [h1]
  exact mapTerm_ext _ _ 0 (fun i k => by simp [upSubN_add, upSubN]) c
theorem subTerm_lam (σ : Nat → Term) (n : String) (d b : Term) :
    subTerm σ (.lam n d b) = .lam n (subTerm σ d) (subTerm (upSub σ) b) := by
  unfold subTerm
  simp only [Term.mapTerm]
  congr 1
  have h1 : Term.mapTerm (fun i d => upSubN d σ i) id (1 + 0) b =
      Term.mapTerm (fun i j => upSubN (1 + j) σ i) id 0 b :=
    mapTerm_shift_depth (fun i d => upSubN d σ i) 1 0 b
  rw [h1]
  exact mapTerm_ext _ _ 0 (fun i k => by simp [upSubN_add, upSubN]) b
theorem subTerm_app (σ : Nat → Term) (f a : Term) :
    subTerm σ (.app f a) = .app (subTerm σ f) (subTerm σ a) := rfl
theorem subTerm_sigma (σ : Nat → Term) (n : String) (fs ss : USort) (a b : Term) :
    subTerm σ (.sigma n fs ss a b) = .sigma n fs ss (subTerm σ a) (subTerm (upSub σ) b) := by
  unfold subTerm
  simp only [Term.mapTerm, mapSort_id]
  congr 1
  have h1 : Term.mapTerm (fun i d => upSubN d σ i) id (1 + 0) b =
      Term.mapTerm (fun i j => upSubN (1 + j) σ i) id 0 b :=
    mapTerm_shift_depth (fun i d => upSubN d σ i) 1 0 b
  rw [h1]
  exact mapTerm_ext _ _ 0 (fun i k => by simp [upSubN_add, upSubN]) b
theorem subTerm_pair (σ : Nat → Term) (a b s : Term) :
    subTerm σ (.pair a b s) = .pair (subTerm σ a) (subTerm σ b) (subTerm σ s) := rfl
theorem subTerm_fst (σ : Nat → Term) (p : Term) : subTerm σ (.fst p) = .fst (subTerm σ p) := rfl
theorem subTerm_snd (σ : Nat → Term) (p : Term) : subTerm σ (.snd p) = .snd (subTerm σ p) := rfl
theorem subTerm_unitS (σ : Nat → Term) : subTerm σ .unitS = .unitS := rfl
theorem subTerm_ttS (σ : Nat → Term) : subTerm σ .ttS = .ttS := rfl
theorem subTerm_emptyS (σ : Nat → Term) : subTerm σ .emptyS = .emptyS := rfl
theorem subTerm_exfalso (σ : Nat → Term) (a b : Term) :
    subTerm σ (.exfalso a b) = .exfalso (subTerm σ a) (subTerm σ b) := rfl
theorem subTerm_obsEq (σ : Nat → Term) (s : USort) (t l r : Term) :
    subTerm σ (.obsEq s t l r) = .obsEq s (subTerm σ t) (subTerm σ l) (subTerm σ r) := by
  simp [subTerm, Term.mapTerm, mapSort_id]
theorem subTerm_refl (σ : Nat → Term) (s : USort) (t v : Term) :
    subTerm σ (.refl s t v) = .refl s (subTerm σ t) (subTerm σ v) := by
  simp [subTerm, Term.mapTerm, mapSort_id]
theorem subTerm_substS (σ : Nat → Term) (s : USort) (t m l r e p : Term) :
    subTerm σ (.substS s t m l r e p) =
      .substS s (subTerm σ t) (subTerm σ m) (subTerm σ l) (subTerm σ r) (subTerm σ e) (subTerm σ p) := by
  simp [subTerm, Term.mapTerm, mapSort_id]
theorem subTerm_cast (σ : Nat → Term) (u : Level) (f t e v : Term) :
    subTerm σ (.cast u f t e v) = .cast u (subTerm σ f) (subTerm σ t) (subTerm σ e) (subTerm σ v) := rfl
theorem subTerm_castRefl (σ : Nat → Term) (u : Level) (t e v : Term) :
    subTerm σ (.castRefl u t e v) = .castRefl u (subTerm σ t) (subTerm σ e) (subTerm σ v) := rfl
theorem subTerm_quot (σ : Nat → Term) (u : Level) (t r e : Term) :
    subTerm σ (.quot u t r e) = .quot u (subTerm σ t) (subTerm σ r) (subTerm σ e) := rfl
theorem subTerm_quotMk (σ : Nat → Term) (u : Level) (t r e v : Term) :
    subTerm σ (.quotMk u t r e v) = .quotMk u (subTerm σ t) (subTerm σ r) (subTerm σ e) (subTerm σ v) := rfl
theorem subTerm_quotRec (σ : Nat → Term) (u : Level) (t r e : Term) (ms : USort) (m o rp sc : Term) :
    subTerm σ (.quotRec u t r e ms m o rp sc) =
      .quotRec u (subTerm σ t) (subTerm σ r) (subTerm σ e) ms
        (subTerm σ m) (subTerm σ o) (subTerm σ rp) (subTerm σ sc) := by
  simp [subTerm, Term.mapTerm, mapSort_id]
theorem subTerm_indRec (σ : Nat → Term) (ind : String) (ls : List Level) (ms : USort)
    (ps : List Term) (m : Term) (bs : List Term) (sc : Term) :
    subTerm σ (.indRec ind ls ms ps m bs sc) =
      .indRec ind ls ms (ps.map (subTerm σ)) (subTerm σ m) (bs.map (subTerm σ)) (subTerm σ sc) := by
  simp [subTerm, Term.mapTerm, mapSort_id, mapTermList_eq_map]

theorem subTerm_ext {σ1 σ2 : Nat → Term} (h : ∀ i, σ1 i = σ2 i) (t : Term) :
    subTerm σ1 t = subTerm σ2 t := by
  have heq : σ1 = σ2 := funext h
  rw [heq]

theorem subTerm_var_id (t : Term) : subTerm Term.var t = t := by
  have hup : ∀ k, upSubN k Term.var = Term.var := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [upSubN, ih, upSub_var]
  unfold subTerm
  rw [mapTerm_ext _ (fun i _ => .var i) 0 (fun i k => by simp [hup])]
  exact mapTerm_id 0 t

private theorem upSub_ren (ρ : Nat → Nat) (σ : Nat → Term) :
    upSub (fun i => renTerm ρ (σ i)) = fun i => renTerm (upRen ρ) (upSub σ i) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [upSub, renTerm_comp]
    exact renTerm_ext (fun _ => rfl) _

theorem renTerm_subTerm (ρ : Nat → Nat) (σ : Nat → Term) (t : Term) :
    renTerm ρ (subTerm σ t) = subTerm (fun i => renTerm ρ (σ i)) t := by
  revert ρ σ
  refine Term.rec
    (motive_1 := fun t => ∀ ρ σ, renTerm ρ (subTerm σ t) = subTerm (fun i => renTerm ρ (σ i)) t)
    (motive_2 := fun ts => ∀ ρ σ, ts.map (renTerm ρ ∘ subTerm σ) = ts.map (subTerm (fun i => renTerm ρ (σ i))))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro _ _ _; rfl
  · intro _ _ _ _; simp [renTerm_const, subTerm_const]
  · intro _ _ _; simp [renTerm_sort, subTerm_sort]
  · intro _ _ _ _ _ ihd ihc ρ σ; simp only [renTerm_pi, subTerm_pi, ihd, ihc, upSub_ren]
  · intro _ _ _ ihd ihb ρ σ; simp only [renTerm_lam, subTerm_lam, ihd, ihb, upSub_ren]
  · intro _ _ ihf iha ρ σ; simp only [renTerm_app, subTerm_app, ihf, iha]
  · intro _ _ _ _ _ iha ihb ρ σ; simp only [renTerm_sigma, subTerm_sigma, iha, ihb, upSub_ren]
  · intro _ _ _ iha ihb ihs ρ σ; simp only [renTerm_pair, subTerm_pair, iha, ihb, ihs]
  · intro _ ihp ρ σ; simp only [renTerm_fst, subTerm_fst, ihp]
  · intro _ ihp ρ σ; simp only [renTerm_snd, subTerm_snd, ihp]
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _ iha ihb ρ σ; simp only [renTerm_exfalso, subTerm_exfalso, iha, ihb]
  · intro _ _ _ _ iht ihl ihr ρ σ; simp only [renTerm_obsEq, subTerm_obsEq, iht, ihl, ihr]
  · intro _ _ _ iht ihv ρ σ; simp only [renTerm_refl, subTerm_refl, iht, ihv]
  · intro _ _ _ _ _ _ _ iht ihm ihl ihr ihe ihp ρ σ
    simp only [renTerm_substS, subTerm_substS, iht, ihm, ihl, ihr, ihe, ihp]
  · intro _ _ _ _ _ ihf iht ihe ihv ρ σ; simp only [renTerm_cast, subTerm_cast, ihf, iht, ihe, ihv]
  · intro _ _ _ _ iht ihe ihv ρ σ; simp only [renTerm_castRefl, subTerm_castRefl, iht, ihe, ihv]
  · intro _ _ _ _ iht ihr ihe ρ σ; simp only [renTerm_quot, subTerm_quot, iht, ihr, ihe]
  · intro _ _ _ _ _ iht ihr ihe ihv ρ σ; simp only [renTerm_quotMk, subTerm_quotMk, iht, ihr, ihe, ihv]
  · intro _ _ _ _ _ _ _ _ _ iht ihr ihe ihm iho ihrp ihsc ρ σ
    simp only [renTerm_quotRec, subTerm_quotRec, iht, ihr, ihe, ihm, iho, ihrp, ihsc]
  · intro _ _ _ _ _ _ _ ihps ihm ihbs ihsc ρ σ
    simp only [renTerm_indRec, subTerm_indRec, List.map_map, ihps, ihm, ihbs, ihsc]
  · intro _ _; rfl
  · intro _ _ iht ihts ρ σ; simp only [List.map_cons, Function.comp_apply, iht, ihts]

private theorem upSub_comp_upRen (σ : Nat → Term) (ρ : Nat → Nat) :
    upSub (fun i => σ (ρ i)) = fun i => upSub σ (upRen ρ i) := by
  funext i; cases i <;> rfl

theorem subTerm_renTerm (σ : Nat → Term) (ρ : Nat → Nat) (t : Term) :
    subTerm σ (renTerm ρ t) = subTerm (fun i => σ (ρ i)) t := by
  revert σ ρ
  refine Term.rec
    (motive_1 := fun t => ∀ σ ρ, subTerm σ (renTerm ρ t) = subTerm (fun i => σ (ρ i)) t)
    (motive_2 := fun ts => ∀ σ ρ, ts.map (subTerm σ ∘ renTerm ρ) = ts.map (subTerm (fun i => σ (ρ i))))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro _ _ _; rfl
  · intro _ _ _ _; simp [renTerm_const, subTerm_const]
  · intro _ _ _; simp [renTerm_sort, subTerm_sort]
  · intro _ _ _ _ _ ihd ihc σ ρ; simp only [renTerm_pi, subTerm_pi, ihd, ihc, upSub_comp_upRen]
  · intro _ _ _ ihd ihb σ ρ; simp only [renTerm_lam, subTerm_lam, ihd, ihb, upSub_comp_upRen]
  · intro _ _ ihf iha σ ρ; simp only [renTerm_app, subTerm_app, ihf, iha]
  · intro _ _ _ _ _ iha ihb σ ρ; simp only [renTerm_sigma, subTerm_sigma, iha, ihb, upSub_comp_upRen]
  · intro _ _ _ iha ihb ihs σ ρ; simp only [renTerm_pair, subTerm_pair, iha, ihb, ihs]
  · intro _ ihp σ ρ; simp only [renTerm_fst, subTerm_fst, ihp]
  · intro _ ihp σ ρ; simp only [renTerm_snd, subTerm_snd, ihp]
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _ iha ihb σ ρ; simp only [renTerm_exfalso, subTerm_exfalso, iha, ihb]
  · intro _ _ _ _ iht ihl ihr σ ρ; simp only [renTerm_obsEq, subTerm_obsEq, iht, ihl, ihr]
  · intro _ _ _ iht ihv σ ρ; simp only [renTerm_refl, subTerm_refl, iht, ihv]
  · intro _ _ _ _ _ _ _ iht ihm ihl ihr ihe ihp σ ρ
    simp only [renTerm_substS, subTerm_substS, iht, ihm, ihl, ihr, ihe, ihp]
  · intro _ _ _ _ _ ihf iht ihe ihv σ ρ; simp only [renTerm_cast, subTerm_cast, ihf, iht, ihe, ihv]
  · intro _ _ _ _ iht ihe ihv σ ρ; simp only [renTerm_castRefl, subTerm_castRefl, iht, ihe, ihv]
  · intro _ _ _ _ iht ihr ihe σ ρ; simp only [renTerm_quot, subTerm_quot, iht, ihr, ihe]
  · intro _ _ _ _ _ iht ihr ihe ihv σ ρ; simp only [renTerm_quotMk, subTerm_quotMk, iht, ihr, ihe, ihv]
  · intro _ _ _ _ _ _ _ _ _ iht ihr ihe ihm iho ihrp ihsc σ ρ
    simp only [renTerm_quotRec, subTerm_quotRec, iht, ihr, ihe, ihm, iho, ihrp, ihsc]
  · intro _ _ _ _ _ _ _ ihps ihm ihbs ihsc σ ρ
    simp only [renTerm_indRec, subTerm_indRec, List.map_map, ihps, ihm, ihbs, ihsc]
  · intro _ _; rfl
  · intro _ _ iht ihts σ ρ; simp only [List.map_cons, Function.comp_apply, iht, ihts]

private theorem upSub_comp (τ σ : Nat → Term) :
    upSub (fun i => subTerm τ (σ i)) = fun i => subTerm (upSub τ) (upSub σ i) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [upSub, renTerm_subTerm, subTerm_renTerm]

theorem subTerm_comp (τ σ : Nat → Term) (t : Term) :
    subTerm τ (subTerm σ t) = subTerm (fun i => subTerm τ (σ i)) t := by
  revert τ σ
  refine Term.rec
    (motive_1 := fun t => ∀ τ σ, subTerm τ (subTerm σ t) = subTerm (fun i => subTerm τ (σ i)) t)
    (motive_2 := fun ts => ∀ τ σ, ts.map (subTerm τ ∘ subTerm σ) = ts.map (subTerm (fun i => subTerm τ (σ i))))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro _ _ _; rfl
  · intro _ _ _ _; simp [subTerm_const]
  · intro _ _ _; simp [subTerm_sort]
  · intro _ _ _ _ _ ihd ihc τ σ; simp only [subTerm_pi, ihd, ihc, upSub_comp]
  · intro _ _ _ ihd ihb τ σ; simp only [subTerm_lam, ihd, ihb, upSub_comp]
  · intro _ _ ihf iha τ σ; simp only [subTerm_app, ihf, iha]
  · intro _ _ _ _ _ iha ihb τ σ; simp only [subTerm_sigma, iha, ihb, upSub_comp]
  · intro _ _ _ iha ihb ihs τ σ; simp only [subTerm_pair, iha, ihb, ihs]
  · intro _ ihp τ σ; simp only [subTerm_fst, ihp]
  · intro _ ihp τ σ; simp only [subTerm_snd, ihp]
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _ iha ihb τ σ; simp only [subTerm_exfalso, iha, ihb]
  · intro _ _ _ _ iht ihl ihr τ σ; simp only [subTerm_obsEq, iht, ihl, ihr]
  · intro _ _ _ iht ihv τ σ; simp only [subTerm_refl, iht, ihv]
  · intro _ _ _ _ _ _ _ iht ihm ihl ihr ihe ihp τ σ
    simp only [subTerm_substS, iht, ihm, ihl, ihr, ihe, ihp]
  · intro _ _ _ _ _ ihf iht ihe ihv τ σ; simp only [subTerm_cast, ihf, iht, ihe, ihv]
  · intro _ _ _ _ iht ihe ihv τ σ; simp only [subTerm_castRefl, iht, ihe, ihv]
  · intro _ _ _ _ iht ihr ihe τ σ; simp only [subTerm_quot, iht, ihr, ihe]
  · intro _ _ _ _ _ iht ihr ihe ihv τ σ; simp only [subTerm_quotMk, iht, ihr, ihe, ihv]
  · intro _ _ _ _ _ _ _ _ _ iht ihr ihe ihm iho ihrp ihsc τ σ
    simp only [subTerm_quotRec, iht, ihr, ihe, ihm, iho, ihrp, ihsc]
  · intro _ _ _ _ _ _ _ ihps ihm ihbs ihsc τ σ
    simp only [subTerm_indRec, List.map_map, ihps, ihm, ihbs, ihsc]
  · intro _ _; rfl
  · intro _ _ iht ihts τ σ; simp only [List.map_cons, Function.comp_apply, iht, ihts]

-- ==================== Bridge to Exact `Term.shift` and `Term.subst` ====================

def shiftRen (k c : Nat) (i : Nat) : Nat :=
  if i >= c then i + k else i

def substSub (ix : Nat) (val : Term) (i : Nat) : Term :=
  if i == ix then val
  else if i > ix then .var (i - 1)
  else .var i

/-- Exact bridge: `Term.shift (Int.ofNat k) c t = renTerm (shiftRen k c) t`. -/
theorem shift_eq_renTerm (k c : Nat) (t : Term) :
    t.shift (Int.ofNat k) c = renTerm (shiftRen k c) t := by
  cases k with
  | zero =>
    simp only [Term.shift]
    change t = renTerm (shiftRen 0 c) t
    symm
    rw [renTerm_ext (ρ2 := id) (fun i => by simp [shiftRen])]
    exact renTerm_id t
  | succ k =>
    have hne : (Int.ofNat (k + 1) == 0) = false := by
      cases h : (Int.ofNat (k + 1) == 0)
      · rfl
      · exfalso; have h0 := beq_iff_eq.mp h; cases h0
    simp only [Term.shift, hne, Bool.false_eq_true, ↓reduceIte]
    unfold renTerm
    apply mapTerm_ext
    intro i d
    simp only [Nat.zero_add]
    change (if (i : Nat) >= c + d then Term.var ((Int.ofNat i + Int.ofNat (k + 1)).toNat) else Term.var i) =
      Term.var (upRenN d (shiftRen (k + 1) c) i)
    simp only [upRenN_spec, shiftRen]
    by_cases hd : (i : Nat) < d
    · have hge : ¬ ((i : Nat) >= c + d) := by omega
      simp [hd, hge]
    · by_cases hge : (i : Nat) >= c + d
      · have hsub : (i : Nat) - d >= c := by omega
        simp only [hd, hge, hsub, ↓reduceIte]
        exact congrArg Term.var (show (Int.ofNat i + Int.ofNat (k + 1)).toNat = i - d + (k + 1) + d by
          have hadd : Int.ofNat i + Int.ofNat (k + 1) = Int.ofNat (i + (k + 1)) := rfl
          rw [hadd]; change i + (k + 1) = _; omega)
      · have hsub : ¬ ((i : Nat) - d >= c) := by omega
        simp only [hd, hge, hsub, ↓reduceIte]
        exact congrArg Term.var (show i = i - d + d by omega)

/-- Exact bridge: `t.subst ix val = subTerm (substSub ix val) t`. -/
theorem subst_eq_subTerm (t : Term) (ix : Nat) (val : Term) :
    t.subst ix val = subTerm (substSub ix val) t := by
  unfold Term.subst subTerm
  apply mapTerm_ext
  intro i d
  simp only [Nat.zero_add]
  change (if ((i : Nat) == ix + d) then val.shift (Int.ofNat d) 0
          else if (i : Nat) > ix + d then Term.var ((i : Nat) - 1)
          else Term.var i) = upSubN d (substSub ix val) i
  simp only [upSubN_spec, substSub, shift_eq_renTerm]
  by_cases hd : (i : Nat) < d
  · have h1 : ((i : Nat) == ix + d) = false := beq_false_of_ne (by omega)
    have h2 : ¬ ((i : Nat) > ix + d) := by omega
    simp [hd, h1, h2]
  · simp only [hd, ↓reduceIte]
    by_cases heq : (i : Nat) = ix + d
    · have h1 : ((i : Nat) == ix + d) = true := beq_iff_eq.mpr heq
      have h2 : ((i : Nat) - d == ix) = true := beq_iff_eq.mpr (by omega)
      simp only [h1, h2, ↓reduceIte]
      exact renTerm_ext (fun j => by simp [shiftRen]) val
    · have h1 : ((i : Nat) == ix + d) = false := beq_false_of_ne heq
      have h2 : ((i : Nat) - d == ix) = false := beq_false_of_ne (by omega)
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      by_cases hgt : (i : Nat) > ix + d
      · have hgt' : (i : Nat) - d > ix := by omega
        simp only [hgt, hgt', ↓reduceIte, renTerm_var]
        exact congrArg Term.var (show i - 1 = i - d - 1 + d by omega)
      · have hgt' : ¬ ((i : Nat) - d > ix) := by omega
        simp only [hgt, hgt', ↓reduceIte, renTerm_var]
        exact congrArg Term.var (show i = i - d + d by omega)

/-- Corollary: consecutive shifts at the same cutoff add. -/
theorem shift_add (k1 k2 c : Nat) (t : Term) :
    (t.shift (Int.ofNat k1) c).shift (Int.ofNat k2) c = t.shift (Int.ofNat (k1 + k2)) c := by
  simp only [shift_eq_renTerm, renTerm_comp]
  apply renTerm_ext; intro i
  simp only [Function.comp_apply, shiftRen]
  by_cases h : i >= c
  · have h2 : i + k1 >= c := by omega
    simp only [h, h2, ↓reduceIte]; omega
  · simp [h]

/-- Corollary: shifting above `0` commutes with shifting at `0`. -/
theorem shift_shift_comm (k1 k2 c : Nat) (t : Term) :
    (t.shift (Int.ofNat k1) c).shift (Int.ofNat k2) 0 =
      (t.shift (Int.ofNat k2) 0).shift (Int.ofNat k1) (c + k2) := by
  simp only [shift_eq_renTerm, renTerm_comp]
  apply renTerm_ext; intro i
  simp only [Function.comp_apply, shiftRen]
  by_cases h : i >= c
  · have h2 : i + k2 >= c + k2 := by omega
    simp only [h, h2, Nat.zero_le, ↓reduceIte]; omega
  · have h2 : ¬ (i + k2 >= c + k2) := by omega
    simp only [h, h2, Nat.zero_le, ↓reduceIte]

/-- Corollary: substituting into a shifted-past variable cancels the shift! -/
theorem subst_shift_cancel (t val : Term) (ix : Nat) :
    (t.shift 1 ix).subst ix val = t := by
  have h1 : (1 : Int) = Int.ofNat 1 := rfl
  rw [h1, shift_eq_renTerm, subst_eq_subTerm, subTerm_renTerm]
  rw [subTerm_ext (σ2 := Term.var)]
  · exact subTerm_var_id t
  · intro i
    simp only [substSub, shiftRen]
    by_cases h : i >= ix
    · have hne : (i + 1 == ix) = false := beq_false_of_ne (by omega)
      have hgt : i + 1 > ix := by omega
      simp [h, hne, hgt]
    · have hne : (i == ix) = false := beq_false_of_ne (by omega)
      have hng : ¬ (i > ix) := by omega
      simp [h, hne, hng]

/-- Corollary: shifting commutes with `Term.subst` (when cutoff `c ≤ ix`). -/
theorem shift_subst_le (k c ix : Nat) (h : c ≤ ix) (t val : Term) :
    (t.subst ix val).shift (Int.ofNat k) c =
      (t.shift (Int.ofNat k) c).subst (ix + k) (val.shift (Int.ofNat k) c) := by
  simp only [shift_eq_renTerm, subst_eq_subTerm, renTerm_subTerm, subTerm_renTerm]
  apply subTerm_ext; intro i
  simp only [substSub, shiftRen]
  by_cases heq : i = ix
  · subst heq
    have hge : i >= c := by omega
    simp [hge]
  · have hne1 : (i == ix) = false := beq_false_of_ne heq
    simp only [hne1, Bool.false_eq_true, ↓reduceIte]
    by_cases hgt : i > ix
    · have hge1 : i >= c := by omega
      have hge2 : i - 1 >= c := by omega
      have hne2 : (i + k == ix + k) = false := beq_false_of_ne (by omega)
      have hgt2 : i + k > ix + k := by omega
      simp only [hgt, hge1, hne2, hgt2, ↓reduceIte, renTerm_var, shiftRen, hge2]
      exact congrArg Term.var (show i - 1 + k = i + k - 1 by omega)
    · simp only [hgt, ↓reduceIte, renTerm_var, shiftRen]
      by_cases hge : i >= c
      · have hne2 : (i + k == ix + k) = false := beq_false_of_ne (by omega)
        have hgt2 : ¬ (i + k > ix + k) := by omega
        simp [hge, hne2, hgt2]
      · have hne2 : (i == ix + k) = false := beq_false_of_ne (by omega)
        have hgt2 : ¬ (i > ix + k) := by omega
        simp [hge, hne2, hgt2]

/-- Corollary: shifting commutes with `Term.subst` (when cutoff `c > ix`). -/
theorem shift_subst_gt (k c ix : Nat) (h : ix < c) (t val : Term) :
    (t.subst ix val).shift (Int.ofNat k) (c - 1) =
      (t.shift (Int.ofNat k) c).subst ix (val.shift (Int.ofNat k) (c - 1)) := by
  simp only [shift_eq_renTerm, subst_eq_subTerm, renTerm_subTerm, subTerm_renTerm]
  apply subTerm_ext; intro i
  simp only [substSub, shiftRen]
  by_cases heq : i = ix
  · subst heq
    have hng : ¬ (i >= c) := by omega
    simp [hng]
  · have hne1 : (i == ix) = false := beq_false_of_ne heq
    simp only [hne1, Bool.false_eq_true, ↓reduceIte]
    by_cases hgt : i > ix
    · simp only [hgt, ↓reduceIte, renTerm_var, shiftRen]
      by_cases hge : i >= c
      · have hge' : i - 1 >= c - 1 := by omega
        have hne2 : (i + k == ix) = false := beq_false_of_ne (by omega)
        have hgt2 : i + k > ix := by omega
        simp only [hge, hne2, hgt2, ↓reduceIte, hge']
        exact congrArg Term.var (show i - 1 + k = i + k - 1 by omega)
      · have hge' : ¬ (i - 1 >= c - 1) := by omega
        simp [hge, hge', hne1, hgt]
    · have hng1 : ¬ (i >= c - 1) := by omega
      have hng2 : ¬ (i >= c) := by omega
      simp [hgt, hng2, hne1, renTerm_var, shiftRen, hng1]

/-- **Substitution Commutation Lemma**:
    `(t.subst (ix + 1) u).subst ix v = (t.subst ix (v.shift 1 0)).subst ix (u.subst ix v)` —
    generalized for `ix1 ≤ ix2`:
    `(t.subst ix1 v).subst ix2 u = (t.subst (ix2 + 1) (u.shift 1 ix1)).subst ix1 (v.subst ix2 u)`. -/
theorem subst_subst_comm (ix1 ix2 : Nat) (hle : ix1 ≤ ix2) (t v u : Term) :
    (t.subst ix1 v).subst ix2 u =
      (t.subst (ix2 + 1) (u.shift 1 ix1)).subst ix1 (v.subst ix2 u) := by
  simp only [subst_eq_subTerm, subTerm_comp]
  apply subTerm_ext; intro i
  simp only [substSub]
  by_cases h1 : i = ix1
  · subst h1
    have hne : (i == ix2 + 1) = false := beq_false_of_ne (by omega)
    have hng : ¬ (i > ix2 + 1) := by omega
    simp [hne, hng, subTerm_var, substSub]
  · have hne1 : (i == ix1) = false := beq_false_of_ne h1
    simp only [hne1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : i = ix2 + 1
    · subst h2
      have hgt1 : ix2 + 1 > ix1 := by omega
      have hsub : ix2 + 1 - 1 = ix2 := Nat.add_sub_cancel ix2 1
      simp only [hgt1, ↓reduceIte, subTerm_var, substSub, hsub, beq_self_eq_true]
      rw [← subst_eq_subTerm, subst_shift_cancel]
    · have hne2 : (i == ix2 + 1) = false := beq_false_of_ne h2
      simp only [hne2, Bool.false_eq_true, ↓reduceIte]
      by_cases hgt2 : i > ix2 + 1
      · have hgt1 : i > ix1 := by omega
        have hne_l : (i - 1 == ix2) = false := beq_false_of_ne (by omega)
        have hgt_l : i - 1 > ix2 := by omega
        have hne_r : (i - 1 == ix1) = false := beq_false_of_ne (by omega)
        have hgt_r : i - 1 > ix1 := by omega
        simp [hgt1, hgt2, subTerm_var, substSub, hne_l, hgt_l, hne_r, hgt_r]
      · by_cases hgt1 : i > ix1
        · have hne_l : (i - 1 == ix2) = false := beq_false_of_ne (by omega)
          have hng_l : ¬ (i - 1 > ix2) := by omega
          simp [hgt1, hgt2, subTerm_var, substSub, hne_l, hng_l, hne1]
        · have hne_l : (i == ix2) = false := beq_false_of_ne (by omega)
          have hng_l : ¬ (i > ix2) := by omega
          simp [hgt1, hgt2, subTerm_var, substSub, hne_l, hng_l, hne1]

/-- Renaming distributes over `Term.subst 0`. -/
theorem renTerm_subst0 (ρ : Nat → Nat) (t a : Term) :
    renTerm ρ (t.subst 0 a) = (renTerm (upRen ρ) t).subst 0 (renTerm ρ a) := by
  simp only [subst_eq_subTerm, renTerm_subTerm, subTerm_renTerm]
  apply subTerm_ext; intro i
  cases i with
  | zero => simp [upRen, substSub]
  | succ i => simp [upRen, substSub, renTerm_var]

/-- Parallel substitution commutes with `Term.subst 0`. -/
theorem subTerm_subst0 (σ : Nat → Term) (t a : Term) :
    subTerm σ (t.subst 0 a) = (subTerm (upSub σ) t).subst 0 (subTerm σ a) := by
  simp only [subst_eq_subTerm, subTerm_comp]
  apply subTerm_ext; intro i
  cases i with
  | zero => simp [upSub, substSub, subTerm_var]
  | succ i =>
    simp only [upSub, substSub, subTerm_renTerm]
    change subTerm σ (.var i) = subTerm (fun j => substSub 0 (subTerm σ a) (j + 1)) (σ i)
    rw [subTerm_var]
    symm
    rw [subTerm_ext (σ2 := Term.var) (fun j => by simp [substSub])]
    exact subTerm_var_id (σ i)

-- ==================== 2. Parallel Reduction `ParRed` & Takahashi Confluence ====================

mutual

/-- Parallel single-step reduction directly on `Aletheia.Term`, covering all core
    β-reductions and OTT structural `ObsEq` / `Cast` / `Quot` reductions. -/
inductive ParRed : Term → Term → Prop where
  | var (i : Nat) : ParRed (.var i) (.var i)
  | const (n : String) (ls : List Level) : ParRed (.const n ls) (.const n ls)
  | sort (s : USort) : ParRed (.sort s) (.sort s)
  | pi {n : String} {ds cs : USort} {d d' c c' : Term} :
      ParRed d d' → ParRed c c' → ParRed (.pi n ds cs d c) (.pi n ds cs d' c')
  | lam {n : String} {d d' b b' : Term} :
      ParRed d d' → ParRed b b' → ParRed (.lam n d b) (.lam n d' b')
  | app {f f' a a' : Term} :
      ParRed f f' → ParRed a a' → ParRed (.app f a) (.app f' a')
  | betaPi {n : String} {dom body body' arg arg' : Term} :
      ParRed body body' → ParRed arg arg' →
      ParRed (.app (.lam n dom body) arg) (body'.subst 0 arg')
  | sigma {n : String} {fs ss : USort} {a a' b b' : Term} :
      ParRed a a' → ParRed b b' → ParRed (.sigma n fs ss a b) (.sigma n fs ss a' b')
  | pair {a a' b b' s s' : Term} :
      ParRed a a' → ParRed b b' → ParRed s s' → ParRed (.pair a b s) (.pair a' b' s')
  | fst {p p' : Term} : ParRed p p' → ParRed (.fst p) (.fst p')
  | betaFst {a a' b sigTy : Term} : ParRed a a' → ParRed (.fst (.pair a b sigTy)) a'
  | snd {p p' : Term} : ParRed p p' → ParRed (.snd p) (.snd p')
  | betaSnd {a b b' sigTy : Term} : ParRed b b' → ParRed (.snd (.pair a b sigTy)) b'
  | unitS : ParRed .unitS .unitS
  | ttS : ParRed .ttS .ttS
  | emptyS : ParRed .emptyS .emptyS
  | exfalso {t t' p p' : Term} : ParRed t t' → ParRed p p' → ParRed (.exfalso t p) (.exfalso t' p')
  | obsEq {s : USort} {t t' l l' r r' : Term} :
      ParRed t t' → ParRed l l' → ParRed r r' → ParRed (.obsEq s t l r) (.obsEq s t' l' r')
  | obsEqSProp (ty l r : Term) : ParRed (.obsEq .sprop ty l r) .unitS
  | obsEqPropExt {u : Level} {P P' Q Q' : Term} :
      ParRed P P' → ParRed Q Q' →
      ParRed (.obsEq (.type u) (.sort .sprop) P Q)
        (Term.andS (.pi "_" .sprop .sprop P' (Q'.shift 1 0)) (.pi "_" .sprop .sprop Q' (P'.shift 1 0)))
  | obsEqSortEq {u u' : Level} {s1 s2 : USort} :
      (u == u') = true → s1.decideEq s2 = .equal →
      ParRed (.obsEq (.type (.succ u)) (.sort (.type u')) (.sort s1) (.sort s2)) .unitS
  | obsEqSortDisj {u u' : Level} {s1 s2 : USort} :
      (u == u') = true → s1.decideEq s2 = .disjoint →
      ParRed (.obsEq (.type (.succ u)) (.sort (.type u')) (.sort s1) (.sort s2)) .emptyS
  | obsEqQuotMk {u l1 l2 l3 : Level} {ty rel rel' eqv t1 r1 e1 a a' t2 r2 e2 b b' : Term} :
      ParRed rel rel' → ParRed a a' → ParRed b b' →
      ParRed (.obsEq (.type u) (.quot l1 ty rel eqv) (.quotMk l2 t1 r1 e1 a) (.quotMk l3 t2 r2 e2 b))
        (.app (.app rel' a') b')
  | refl {s : USort} {t t' v v' : Term} :
      ParRed t t' → ParRed v v' → ParRed (.refl s t v) (.refl s t' v')
  | substS {s : USort} {t t' m m' l l' r r' e e' p p' : Term} :
      ParRed t t' → ParRed m m' → ParRed l l' → ParRed r r' → ParRed e e' → ParRed p p' →
      ParRed (.substS s t m l r e p) (.substS s t' m' l' r' e' p')
  | cast {u : Level} {f f' t t' e e' v v' : Term} :
      ParRed f f' → ParRed t t' → ParRed e e' → ParRed v v' →
      ParRed (.cast u f t e v) (.cast u f' t' e' v')
  | castSortEq {u : Level} {s1 s2 : USort} {e v v' : Term} :
      s1.eqv s2 = true → ParRed v v' → ParRed (.cast u (.sort s1) (.sort s2) e v) v'
  | castRefl {u : Level} {t t' e e' v v' : Term} :
      ParRed t t' → ParRed e e' → ParRed v v' →
      ParRed (.castRefl u t e v) (.castRefl u t' e' v')
  | quot {u : Level} {t t' r r' e e' : Term} :
      ParRed t t' → ParRed r r' → ParRed e e' → ParRed (.quot u t r e) (.quot u t' r' e')
  | quotMk {u : Level} {t t' r r' e e' v v' : Term} :
      ParRed t t' → ParRed r r' → ParRed e e' → ParRed v v' →
      ParRed (.quotMk u t r e v) (.quotMk u t' r' e' v')
  | quotMkErase {u : Level} {t t' r r' e v v' : Term} :
      ParRed t t' → ParRed r r' → ParRed v v' →
      ParRed (.quotMk u t r e v) (.quotMk .zero t' r' .ttS v')
  | quotRec {u : Level} {t t' r r' e e' : Term} {ms : USort} {m m' o o' rp rp' sc sc' : Term} :
      ParRed t t' → ParRed r r' → ParRed e e' → ParRed m m' →
      ParRed o o' → ParRed rp rp' → ParRed sc sc' →
      ParRed (.quotRec u t r e ms m o rp sc) (.quotRec u t' r' e' ms m' o' rp' sc')
  | betaQuotRec {l1 l2 : Level} {ty rel eqv t1 r1 e1 : Term} {ms : USort} {m o o' resp x x' : Term} :
      ParRed o o' → ParRed x x' →
      ParRed (.quotRec l1 ty rel eqv ms m o resp (.quotMk l2 t1 r1 e1 x)) (.app o' x')
  | indRec {ind : String} {ls : List Level} {ms : USort}
      {ps ps' : List Term} {m m' : Term} {bs bs' : List Term} {sc sc' : Term} :
      ParRedList ps ps' → ParRed m m' → ParRedList bs bs' → ParRed sc sc' →
      ParRed (.indRec ind ls ms ps m bs sc) (.indRec ind ls ms ps' m' bs' sc')

inductive ParRedList : List Term → List Term → Prop where
  | nil : ParRedList [] []
  | cons {t t' : Term} {ts ts' : List Term} :
      ParRed t t' → ParRedList ts ts' → ParRedList (t :: ts) (t' :: ts')

end

theorem parRed_refl (t : Term) : ParRed t t := by
  induction t using Term.recOn (motive_2 := fun ts => ParRedList ts ts) with
  | var i => exact .var i
  | const n ls => exact .const n ls
  | sort s => exact .sort s
  | pi _ _ _ _ _ ihd ihc => exact .pi ihd ihc
  | lam _ _ _ ihd ihb => exact .lam ihd ihb
  | app _ _ ihf iha => exact .app ihf iha
  | sigma _ _ _ _ _ iha ihb => exact .sigma iha ihb
  | pair _ _ _ iha ihb ihs => exact .pair iha ihb ihs
  | fst _ ihp => exact .fst ihp
  | snd _ ihp => exact .snd ihp
  | unitS => exact .unitS
  | ttS => exact .ttS
  | emptyS => exact .emptyS
  | exfalso _ _ iha ihb => exact .exfalso iha ihb
  | obsEq _ _ _ _ iht ihl ihr => exact .obsEq iht ihl ihr
  | refl _ _ _ iht ihv => exact .refl iht ihv
  | substS _ _ _ _ _ _ _ iht ihm ihl ihr ihe ihp => exact .substS iht ihm ihl ihr ihe ihp
  | cast _ _ _ _ _ ihf iht ihe ihv => exact .cast ihf iht ihe ihv
  | castRefl _ _ _ _ iht ihe ihv => exact .castRefl iht ihe ihv
  | quot _ _ _ _ iht ihr ihe => exact .quot iht ihr ihe
  | quotMk _ _ _ _ _ iht ihr ihe ihv => exact .quotMk iht ihr ihe ihv
  | quotRec _ _ _ _ _ _ _ _ _ iht ihr ihe ihm iho ihrp ihsc =>
    exact .quotRec iht ihr ihe ihm iho ihrp ihsc
  | indRec _ _ _ _ _ _ _ ihps ihm ihbs ihsc => exact .indRec ihps ihm ihbs ihsc
  | nil => exact .nil
  | cons _ _ iht ihts => exact .cons iht ihts

theorem parRedList_refl (ts : List Term) : ParRedList ts ts := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih => exact .cons (parRed_refl t) ih

private theorem renTerm_shift1 (ρ : Nat → Nat) (t : Term) :
    renTerm (upRen ρ) (t.shift 1 0) = (renTerm ρ t).shift 1 0 := by
  have h1 : (1 : Int) = Int.ofNat 1 := rfl
  rw [h1, shift_eq_renTerm, shift_eq_renTerm, renTerm_comp, renTerm_comp]
  exact renTerm_ext (fun i => by simp [upRen, shiftRen]) t

private theorem subTerm_shift1 (σ : Nat → Term) (t : Term) :
    subTerm (upSub σ) (t.shift 1 0) = (subTerm σ t).shift 1 0 := by
  have h1 : (1 : Int) = Int.ofNat 1 := rfl
  rw [h1, shift_eq_renTerm, shift_eq_renTerm, subTerm_renTerm, renTerm_subTerm]
  apply subTerm_ext; intro i
  simp only [shiftRen, Nat.zero_le, ↓reduceIte, upSub]
  exact renTerm_ext (fun j => by simp [shiftRen]) _

private theorem renTerm_andS (ρ : Nat → Nat) (a b : Term) :
    renTerm ρ (Term.andS a b) = Term.andS (renTerm ρ a) (renTerm ρ b) := by
  unfold Term.andS
  rw [renTerm_sigma, renTerm_shift1]

private theorem subTerm_andS (σ : Nat → Term) (a b : Term) :
    subTerm σ (Term.andS a b) = Term.andS (subTerm σ a) (subTerm σ b) := by
  unfold Term.andS
  rw [subTerm_sigma, subTerm_shift1]

/-- `ParRed` is preserved by all variable renamings. -/
theorem parRed_ren {t u : Term} (h : ParRed t u) : ∀ (ρ : Nat → Nat), ParRed (renTerm ρ t) (renTerm ρ u) := by
  refine ParRed.rec
    (motive_1 := fun t u _ => ∀ ρ, ParRed (renTerm ρ t) (renTerm ρ u))
    (motive_2 := fun ts us _ => ∀ ρ, ParRedList (ts.map (renTerm ρ)) (us.map (renTerm ρ)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro i ρ; exact .var (ρ i)
  · intro n ls ρ; rw [renTerm_const]; exact .const n ls
  · intro s ρ; rw [renTerm_sort]; exact .sort s
  · intro _ _ _ _ _ _ _ _ _ ihd ihc ρ; rw [renTerm_pi, renTerm_pi]; exact .pi (ihd ρ) (ihc (upRen ρ))
  · intro _ _ _ _ _ _ _ ihd ihb ρ; rw [renTerm_lam, renTerm_lam]; exact .lam (ihd ρ) (ihb (upRen ρ))
  · intro _ _ _ _ _ _ ihf iha ρ; rw [renTerm_app, renTerm_app]; exact .app (ihf ρ) (iha ρ)
  · intro _ _ _ _ _ _ _ _ ihb iha ρ
    rw [renTerm_app, renTerm_lam, renTerm_subst0]; exact .betaPi (ihb (upRen ρ)) (iha ρ)
  · intro _ _ _ _ _ _ _ _ _ iha ihb ρ; rw [renTerm_sigma, renTerm_sigma]; exact .sigma (iha ρ) (ihb (upRen ρ))
  · intro _ _ _ _ _ _ _ _ _ iha ihb ihs ρ; rw [renTerm_pair, renTerm_pair]; exact .pair (iha ρ) (ihb ρ) (ihs ρ)
  · intro _ _ _ ihp ρ; rw [renTerm_fst, renTerm_fst]; exact .fst (ihp ρ)
  · intro _ _ _ _ _ iha ρ; rw [renTerm_fst, renTerm_pair]; exact .betaFst (iha ρ)
  · intro _ _ _ ihp ρ; rw [renTerm_snd, renTerm_snd]; exact .snd (ihp ρ)
  · intro _ _ _ _ _ ihb ρ; rw [renTerm_snd, renTerm_pair]; exact .betaSnd (ihb ρ)
  · intro ρ; exact .unitS
  · intro ρ; exact .ttS
  · intro ρ; exact .emptyS
  · intro _ _ _ _ _ _ iht ihp ρ; rw [renTerm_exfalso, renTerm_exfalso]; exact .exfalso (iht ρ) (ihp ρ)
  · intro _ _ _ _ _ _ _ _ _ _ iht ihl ihr ρ; rw [renTerm_obsEq, renTerm_obsEq]; exact .obsEq (iht ρ) (ihl ρ) (ihr ρ)
  · intro _ _ _ ρ; rw [renTerm_obsEq, renTerm_unitS]; exact .obsEqSProp _ _ _
  · intro _ _ _ _ _ _ _ ihP ihQ ρ
    rw [renTerm_obsEq, renTerm_sort, renTerm_andS, renTerm_pi, renTerm_pi, renTerm_shift1, renTerm_shift1]
    exact .obsEqPropExt (ihP ρ) (ihQ ρ)
  · intro _ _ _ _ hu hd ρ; rw [renTerm_obsEq, renTerm_sort, renTerm_sort, renTerm_sort, renTerm_unitS]; exact .obsEqSortEq hu hd
  · intro _ _ _ _ hu hd ρ; rw [renTerm_obsEq, renTerm_sort, renTerm_sort, renTerm_sort, renTerm_emptyS]; exact .obsEqSortDisj hu hd
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihr iha ihb ρ
    rw [renTerm_obsEq, renTerm_quot, renTerm_quotMk, renTerm_quotMk, renTerm_app, renTerm_app]
    exact .obsEqQuotMk (ihr ρ) (iha ρ) (ihb ρ)
  · intro _ _ _ _ _ _ _ iht ihv ρ; rw [renTerm_refl, renTerm_refl]; exact .refl (iht ρ) (ihv ρ)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iht ihm ihl ihr ihe ihp ρ
    rw [renTerm_substS, renTerm_substS]; exact .substS (iht ρ) (ihm ρ) (ihl ρ) (ihr ρ) (ihe ρ) (ihp ρ)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ ihf iht ihe ihv ρ
    rw [renTerm_cast, renTerm_cast]; exact .cast (ihf ρ) (iht ρ) (ihe ρ) (ihv ρ)
  · intro _ _ _ _ _ _ heqv _ ihv ρ
    rw [renTerm_cast, renTerm_sort, renTerm_sort]; exact .castSortEq heqv (ihv ρ)
  · intro _ _ _ _ _ _ _ _ _ _ iht ihe ihv ρ
    rw [renTerm_castRefl, renTerm_castRefl]; exact .castRefl (iht ρ) (ihe ρ) (ihv ρ)
  · intro _ _ _ _ _ _ _ _ _ _ iht ihr ihe ρ; rw [renTerm_quot, renTerm_quot]; exact .quot (iht ρ) (ihr ρ) (ihe ρ)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ iht ihr ihe ihv ρ
    rw [renTerm_quotMk, renTerm_quotMk]; exact .quotMk (iht ρ) (ihr ρ) (ihe ρ) (ihv ρ)
  · intro _ _ _ _ _ _ _ _ _ _ _ iht ihr ihv ρ
    rw [renTerm_quotMk, renTerm_quotMk, renTerm_ttS]; exact .quotMkErase (iht ρ) (ihr ρ) (ihv ρ)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iht ihr ihe ihm iho ihrp ihsc ρ
    rw [renTerm_quotRec, renTerm_quotRec]; exact .quotRec (iht ρ) (ihr ρ) (ihe ρ) (ihm ρ) (iho ρ) (ihrp ρ) (ihsc ρ)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iho ihx ρ
    rw [renTerm_quotRec, renTerm_quotMk, renTerm_app]; exact .betaQuotRec (iho ρ) (ihx ρ)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihps ihm ihbs ihsc ρ
    rw [renTerm_indRec, renTerm_indRec]; exact .indRec (ihps ρ) (ihm ρ) (ihbs ρ) (ihsc ρ)
  · intro ρ; exact .nil
  · intro _ _ _ _ _ _ iht ihts ρ; exact .cons (iht ρ) (ihts ρ)

/-- `ParRed` is preserved by `Term.shift`. -/
theorem parRed_shift {t u : Term} (k c : Nat) (h : ParRed t u) :
    ParRed (t.shift (Int.ofNat k) c) (u.shift (Int.ofNat k) c) := by
  rw [shift_eq_renTerm, shift_eq_renTerm]
  exact parRed_ren h (shiftRen k c)

private theorem upSub_parRed {σ1 σ2 : Nat → Term} (hσ : ∀ i, ParRed (σ1 i) (σ2 i)) :
    ∀ i, ParRed (upSub σ1 i) (upSub σ2 i)
  | 0 => .var 0
  | i + 1 => parRed_ren (hσ i) (· + 1)

/-- **Parallel Substitution Lemma for `ParRed`**:
    If `ParRed t u` and `∀ i, ParRed (σ1 i) (σ2 i)` then `ParRed (subTerm σ1 t) (subTerm σ2 u)`. -/
theorem parRed_subTerm {t u : Term} (h : ParRed t u) :
    ∀ {σ1 σ2 : Nat → Term}, (∀ i, ParRed (σ1 i) (σ2 i)) → ParRed (subTerm σ1 t) (subTerm σ2 u) := by
  refine ParRed.rec
    (motive_1 := fun t u _ => ∀ {σ1 σ2}, (∀ i, ParRed (σ1 i) (σ2 i)) → ParRed (subTerm σ1 t) (subTerm σ2 u))
    (motive_2 := fun ts us _ => ∀ {σ1 σ2}, (∀ i, ParRed (σ1 i) (σ2 i)) → ParRedList (ts.map (subTerm σ1)) (us.map (subTerm σ2)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro i _ _ hσ; exact hσ i
  · intro n ls _ _ _; rw [subTerm_const, subTerm_const]; exact .const n ls
  · intro s _ _ _; rw [subTerm_sort, subTerm_sort]; exact .sort s
  · intro _ _ _ _ _ _ _ _ _ ihd ihc _ _ hσ
    rw [subTerm_pi, subTerm_pi]; exact .pi (ihd hσ) (ihc (upSub_parRed hσ))
  · intro _ _ _ _ _ _ _ ihd ihb _ _ hσ
    rw [subTerm_lam, subTerm_lam]; exact .lam (ihd hσ) (ihb (upSub_parRed hσ))
  · intro _ _ _ _ _ _ ihf iha _ _ hσ; rw [subTerm_app, subTerm_app]; exact .app (ihf hσ) (iha hσ)
  · intro _ _ _ _ _ _ _ _ ihb iha _ _ hσ
    rw [subTerm_app, subTerm_lam, subTerm_subst0]; exact .betaPi (ihb (upSub_parRed hσ)) (iha hσ)
  · intro _ _ _ _ _ _ _ _ _ iha ihb _ _ hσ
    rw [subTerm_sigma, subTerm_sigma]; exact .sigma (iha hσ) (ihb (upSub_parRed hσ))
  · intro _ _ _ _ _ _ _ _ _ iha ihb ihs _ _ hσ
    rw [subTerm_pair, subTerm_pair]; exact .pair (iha hσ) (ihb hσ) (ihs hσ)
  · intro _ _ _ ihp _ _ hσ; rw [subTerm_fst, subTerm_fst]; exact .fst (ihp hσ)
  · intro _ _ _ _ _ iha _ _ hσ; rw [subTerm_fst, subTerm_pair]; exact .betaFst (iha hσ)
  · intro _ _ _ ihp _ _ hσ; rw [subTerm_snd, subTerm_snd]; exact .snd (ihp hσ)
  · intro _ _ _ _ _ ihb _ _ hσ; rw [subTerm_snd, subTerm_pair]; exact .betaSnd (ihb hσ)
  · intro _ _ _; exact .unitS
  · intro _ _ _; exact .ttS
  · intro _ _ _; exact .emptyS
  · intro _ _ _ _ _ _ iht ihp _ _ hσ; rw [subTerm_exfalso, subTerm_exfalso]; exact .exfalso (iht hσ) (ihp hσ)
  · intro _ _ _ _ _ _ _ _ _ _ iht ihl ihr _ _ hσ
    rw [subTerm_obsEq, subTerm_obsEq]; exact .obsEq (iht hσ) (ihl hσ) (ihr hσ)
  · intro _ _ _ _ _ _; rw [subTerm_obsEq, subTerm_unitS]; exact .obsEqSProp _ _ _
  · intro _ _ _ _ _ _ _ ihP ihQ _ _ hσ
    rw [subTerm_obsEq, subTerm_sort, subTerm_andS, subTerm_pi, subTerm_pi, subTerm_shift1, subTerm_shift1]
    exact .obsEqPropExt (ihP hσ) (ihQ hσ)
  · intro _ _ _ _ hu hd _ _ _; rw [subTerm_obsEq, subTerm_sort, subTerm_sort, subTerm_sort, subTerm_unitS]; exact .obsEqSortEq hu hd
  · intro _ _ _ _ hu hd _ _ _; rw [subTerm_obsEq, subTerm_sort, subTerm_sort, subTerm_sort, subTerm_emptyS]; exact .obsEqSortDisj hu hd
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihr iha ihb _ _ hσ
    rw [subTerm_obsEq, subTerm_quot, subTerm_quotMk, subTerm_quotMk, subTerm_app, subTerm_app]
    exact .obsEqQuotMk (ihr hσ) (iha hσ) (ihb hσ)
  · intro _ _ _ _ _ _ _ iht ihv _ _ hσ; rw [subTerm_refl, subTerm_refl]; exact .refl (iht hσ) (ihv hσ)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iht ihm ihl ihr ihe ihp _ _ hσ
    rw [subTerm_substS, subTerm_substS]; exact .substS (iht hσ) (ihm hσ) (ihl hσ) (ihr hσ) (ihe hσ) (ihp hσ)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ ihf iht ihe ihv _ _ hσ
    rw [subTerm_cast, subTerm_cast]; exact .cast (ihf hσ) (iht hσ) (ihe hσ) (ihv hσ)
  · intro _ _ _ _ _ _ heqv _ ihv _ _ hσ
    rw [subTerm_cast, subTerm_sort, subTerm_sort]; exact .castSortEq heqv (ihv hσ)
  · intro _ _ _ _ _ _ _ _ _ _ iht ihe ihv _ _ hσ
    rw [subTerm_castRefl, subTerm_castRefl]; exact .castRefl (iht hσ) (ihe hσ) (ihv hσ)
  · intro _ _ _ _ _ _ _ _ _ _ iht ihr ihe _ _ hσ; rw [subTerm_quot, subTerm_quot]; exact .quot (iht hσ) (ihr hσ) (ihe hσ)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ iht ihr ihe ihv _ _ hσ
    rw [subTerm_quotMk, subTerm_quotMk]; exact .quotMk (iht hσ) (ihr hσ) (ihe hσ) (ihv hσ)
  · intro _ _ _ _ _ _ _ _ _ _ _ iht ihr ihv _ _ hσ
    rw [subTerm_quotMk, subTerm_quotMk, subTerm_ttS]; exact .quotMkErase (iht hσ) (ihr hσ) (ihv hσ)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iht ihr ihe ihm iho ihrp ihsc _ _ hσ
    rw [subTerm_quotRec, subTerm_quotRec]; exact .quotRec (iht hσ) (ihr hσ) (ihe hσ) (ihm hσ) (iho hσ) (ihrp hσ) (ihsc hσ)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iho ihx _ _ hσ
    rw [subTerm_quotRec, subTerm_quotMk, subTerm_app]; exact .betaQuotRec (iho hσ) (ihx hσ)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihps ihm ihbs ihsc _ _ hσ
    rw [subTerm_indRec, subTerm_indRec]; exact .indRec (ihps hσ) (ihm hσ) (ihbs hσ) (ihsc hσ)
  · intro _ _ _; exact .nil
  · intro _ _ _ _ _ _ iht ihts _ _ hσ; exact .cons (iht hσ) (ihts hσ)

/-- Corollary: `ParRed` is preserved by single substitution `Term.subst`. -/
theorem parRed_subst {t t' v v' : Term} (ix : Nat) (ht : ParRed t t') (hv : ParRed v v') :
    ParRed (t.subst ix v) (t'.subst ix v') := by
  rw [subst_eq_subTerm, subst_eq_subTerm]
  apply parRed_subTerm ht
  intro i
  simp only [substSub]
  by_cases h1 : (i == ix) = true
  · simp [h1, hv]
  · simp only [h1]
    by_cases h2 : i > ix
    · simp [h2, ParRed.var]
    · simp [h2, ParRed.var]

-- ==================== Takahashi Complete Development ====================

mutual

/-- Total Takahashi complete development: simultaneously contracts every visible redex. -/
def takahashi : Term → Term
  | .var i => .var i
  | .const n ls => .const n ls
  | .sort s => .sort s
  | .pi n ds cs d c => .pi n ds cs (takahashi d) (takahashi c)
  | .lam n d b => .lam n (takahashi d) (takahashi b)
  | .app (.lam _ _ body) arg => (takahashi body).subst 0 (takahashi arg)
  | .app f a => .app (takahashi f) (takahashi a)
  | .sigma n fs ss a b => .sigma n fs ss (takahashi a) (takahashi b)
  | .pair a b s => .pair (takahashi a) (takahashi b) (takahashi s)
  | .fst (.pair a _ _) => takahashi a
  | .fst p => .fst (takahashi p)
  | .snd (.pair _ b _) => takahashi b
  | .snd p => .snd (takahashi p)
  | .unitS => .unitS
  | .ttS => .ttS
  | .emptyS => .emptyS
  | .exfalso t p => .exfalso (takahashi t) (takahashi p)
  | .obsEq .sprop _ _ _ => .unitS
  | .obsEq (.type _) (.sort .sprop) P Q =>
      let P' := takahashi P
      let Q' := takahashi Q
      Term.andS (.pi "_" .sprop .sprop P' (Q'.shift 1 0)) (.pi "_" .sprop .sprop Q' (P'.shift 1 0))
  | .obsEq (.type (.succ u)) (.sort (.type u')) (.sort s1) (.sort s2) =>
      if u == u' then
        match s1.decideEq s2 with
        | .equal => .unitS
        | .disjoint => .emptyS
        | .unknown => .obsEq (.type (.succ u)) (.sort (.type u')) (.sort s1) (.sort s2)
      else
        .obsEq (.type (.succ u)) (.sort (.type u')) (.sort s1) (.sort s2)
  | .obsEq (.type _) (.quot _ _ rel _) (.quotMk _ _ _ _ a) (.quotMk _ _ _ _ b) =>
      .app (.app (takahashi rel) (takahashi a)) (takahashi b)
  | .obsEq s t l r => .obsEq s (takahashi t) (takahashi l) (takahashi r)
  | .refl s t v => .refl s (takahashi t) (takahashi v)
  | .substS s t m l r e p =>
      .substS s (takahashi t) (takahashi m) (takahashi l) (takahashi r) (takahashi e) (takahashi p)
  | .cast u (.sort s1) (.sort s2) e v =>
      if s1.eqv s2 then takahashi v
      else .cast u (.sort s1) (.sort s2) (takahashi e) (takahashi v)
  | .cast u f t e v => .cast u (takahashi f) (takahashi t) (takahashi e) (takahashi v)
  | .castRefl u t e v => .castRefl u (takahashi t) (takahashi e) (takahashi v)
  | .quot u t r e => .quot u (takahashi t) (takahashi r) (takahashi e)
  | .quotMk _ t r _ v => .quotMk .zero (takahashi t) (takahashi r) .ttS (takahashi v)
  | .quotRec _ _ _ _ _ _ o _ (.quotMk _ _ _ _ x) => .app (takahashi o) (takahashi x)
  | .quotRec u t r e ms m o rp sc =>
      .quotRec u (takahashi t) (takahashi r) (takahashi e) ms
        (takahashi m) (takahashi o) (takahashi rp) (takahashi sc)
  | .indRec ind ls ms ps m bs sc =>
      .indRec ind ls ms (takahashiList ps) (takahashi m) (takahashiList bs) (takahashi sc)

def takahashiList : List Term → List Term
  | [] => []
  | t :: ts => takahashi t :: takahashiList ts

end

-- Inversion lemmas for canonical head constructors under `ParRed`
private theorem parRed_sort_inv {s : USort} {u : Term} (h : ParRed (.sort s) u) : u = .sort s := by
  cases h; rfl

private theorem parRed_lam_inv {n : String} {d b u : Term} (h : ParRed (.lam n d b) u) :
    ∃ d' b', u = .lam n d' b' ∧ ParRed d d' ∧ ParRed b b' := by
  cases h with
  | lam hd hb => exact ⟨_, _, rfl, hd, hb⟩

private theorem parRed_pair_inv {a b s u : Term} (h : ParRed (.pair a b s) u) :
    ∃ a' b' s', u = .pair a' b' s' ∧ ParRed a a' ∧ ParRed b b' ∧ ParRed s s' := by
  cases h with
  | pair ha hb hs => exact ⟨_, _, _, rfl, ha, hb, hs⟩

private theorem parRed_quot_inv {u : Level} {t r e w : Term} (h : ParRed (.quot u t r e) w) :
    ∃ t' r' e', w = .quot u t' r' e' ∧ ParRed t t' ∧ ParRed r r' ∧ ParRed e e' := by
  cases h with
  | quot ht hr he => exact ⟨_, _, _, rfl, ht, hr, he⟩

private theorem parRed_quotMk_inv {u : Level} {t r e v w : Term} (h : ParRed (.quotMk u t r e v) w) :
    ∃ u' t' r' e' v', w = .quotMk u' t' r' e' v' ∧ ParRed t t' ∧ ParRed r r' ∧ ParRed v v' := by
  cases h with
  | quotMk ht hr _ hv => exact ⟨_, _, _, _, _, rfl, ht, hr, hv⟩
  | quotMkErase ht hr hv => exact ⟨_, _, _, _, _, rfl, ht, hr, hv⟩

/-- **Takahashi Triangle Property**: every parallel step `t ⇒ u` can be completed to `u ⇒ takahashi t`! -/
theorem parRed_takahashi {t u : Term} (h : ParRed t u) : ParRed u (takahashi t) := by
  refine ParRed.rec
    (motive_1 := fun t u _ => ParRed u (takahashi t))
    (motive_2 := fun ts us _ => ParRedList us (takahashiList ts))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  -- var, const, sort
  · intro i; exact .var i
  · intro n ls; exact .const n ls
  · intro s; exact .sort s
  -- pi, lam
  · intro _ _ _ _ _ _ _ _ _ ihd ihc; exact .pi ihd ihc
  · intro _ _ _ _ _ _ _ ihd ihb; exact .lam ihd ihb
  -- app (must check if f is a lam!)
  · intro f f' a a' hf _ ihf iha
    cases f with
    | lam n dom body =>
      rcases parRed_lam_inv hf with ⟨d', b', rfl, _, _⟩
      cases ihf with
      | lam _ ihb => exact .betaPi ihb iha
    | _ => exact .app ihf iha
  -- betaPi
  · intro _ _ _ _ _ _ _ _ ihb iha
    exact parRed_subst 0 ihb iha
  -- sigma, pair
  · intro _ _ _ _ _ _ _ _ _ iha ihb; exact .sigma iha ihb
  · intro _ _ _ _ _ _ _ _ _ iha ihb ihs; exact .pair iha ihb ihs
  -- fst (check if p is a pair!)
  · intro p p' hp ihp
    cases p with
    | pair a b s =>
      rcases parRed_pair_inv hp with ⟨a', b', s', rfl, _, _, _⟩
      cases ihp with
      | pair iha _ _ => exact .betaFst iha
    | _ => exact .fst ihp
  -- betaFst
  · intro _ _ _ _ _ iha; exact iha
  -- snd (check if p is a pair!)
  · intro p p' hp ihp
    cases p with
    | pair a b s =>
      rcases parRed_pair_inv hp with ⟨a', b', s', rfl, _, _, _⟩
      cases ihp with
      | pair _ ihb _ => exact .betaSnd ihb
    | _ => exact .snd ihp
  -- betaSnd
  · intro _ _ _ _ _ ihb; exact ihb
  -- unitS, ttS, emptyS, exfalso
  · exact .unitS
  · exact .ttS
  · exact .emptyS
  · intro _ _ _ _ _ _ iht ihp; exact .exfalso iht ihp
  -- obsEq (check all 4 OTT structural redex shapes!)
  · intro s ty ty' l l' r r' hty hl hr ihty ihl ihr
    cases s with
    | sprop => exact .obsEqSProp ty' l' r'
    | type u =>
      cases ty with
      | sort s0 =>
        have htyEq := parRed_sort_inv hty
        subst htyEq
        cases s0 with
        | sprop => exact .obsEqPropExt ihl ihr
        | type u' =>
          cases u with
          | succ u0 =>
            cases l with
            | sort s1 =>
              have hlEq := parRed_sort_inv hl; subst hlEq
              cases r with
              | sort s2 =>
                have hrEq := parRed_sort_inv hr; subst hrEq
                simp only [takahashi]
                by_cases hu : (u0 == u') = true
                · simp only [hu, ↓reduceIte]
                  cases hd : s1.decideEq s2 with
                  | equal => exact .obsEqSortEq hu hd
                  | disjoint => exact .obsEqSortDisj hu hd
                  | unknown => exact .obsEq (.sort _) (.sort _) (.sort _)
                · simp only [hu]
                  exact .obsEq (.sort _) (.sort _) (.sort _)
              | _ => exact .obsEq ihty ihl ihr
            | _ => exact .obsEq ihty ihl ihr
          | _ => exact .obsEq ihty ihl ihr
      | quot ql qty qrel qeqv =>
        rcases parRed_quot_inv hty with ⟨qty', qrel', qeqv', rfl, _, _, _⟩
        cases l with
        | quotMk l2 t1 r1 e1 a =>
          rcases parRed_quotMk_inv hl with ⟨u1', t1', r1', e1', a', rfl, _, _, _⟩
          cases r with
          | quotMk l3 t2 r2 e2 b =>
            rcases parRed_quotMk_inv hr with ⟨u2', t2', r2', e2', b', rfl, _, _, _⟩
            cases ihty with
            | quot _ ihrel _ =>
              have iha : ParRed a' (takahashi a) := by
                cases ihl with
                | quotMk _ _ _ h => exact h
                | quotMkErase _ _ h => exact h
              have ihb : ParRed b' (takahashi b) := by
                cases ihr with
                | quotMk _ _ _ h => exact h
                | quotMkErase _ _ h => exact h
              exact .obsEqQuotMk ihrel iha ihb
          | _ => exact .obsEq ihty ihl ihr
        | _ => exact .obsEq ihty ihl ihr
      | _ => exact .obsEq ihty ihl ihr
  -- obsEqSProp
  · intro _ _ _; exact .unitS
  -- obsEqPropExt
  · intro _ _ _ _ _ _ _ ihP ihQ
    unfold Term.andS takahashi
    exact .sigma (.pi ihP (parRed_shift 1 0 ihQ)) (parRed_shift 1 0 (.pi ihQ (parRed_shift 1 0 ihP)))
  -- obsEqSortEq
  · intro u u' s1 s2 hu hd
    simp only [takahashi, hu, ↓reduceIte, hd]
    exact .unitS
  -- obsEqSortDisj
  · intro u u' s1 s2 hu hd
    simp only [takahashi, hu, ↓reduceIte, hd]
    exact .emptyS
  -- obsEqQuotMk
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihr iha ihb
    exact .app (.app ihr iha) ihb
  -- refl, substS
  · intro _ _ _ _ _ _ _ iht ihv; exact .refl iht ihv
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iht ihm ihl ihr ihe ihp
    exact .substS iht ihm ihl ihr ihe ihp
  -- cast (check if fromTy and toTy are Sorts!)
  · intro u f f' t t' e e' v v' hf ht _ _ ihf iht ihe ihv
    cases f with
    | sort s1 =>
      have hfEq := parRed_sort_inv hf; subst hfEq
      cases t with
      | sort s2 =>
        have htEq := parRed_sort_inv ht; subst htEq
        simp only [takahashi]
        cases heqv : s1.eqv s2 with
        | true => exact .castSortEq heqv ihv
        | false => exact .cast (.sort s1) (.sort s2) ihe ihv
      | _ => exact .cast ihf iht ihe ihv
    | _ => exact .cast ihf iht ihe ihv
  -- castSortEq
  · intro u s1 s2 e v v' heqv _ ihv
    simp only [takahashi, heqv, ↓reduceIte]
    exact ihv
  -- castRefl, quot, quotMk, quotMkErase
  · intro _ _ _ _ _ _ _ _ _ _ iht ihe ihv; exact .castRefl iht ihe ihv
  · intro _ _ _ _ _ _ _ _ _ _ iht ihr ihe; exact .quot iht ihr ihe
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ iht ihr _ ihv; exact .quotMkErase iht ihr ihv
  · intro _ _ _ _ _ _ _ _ _ _ _ iht ihr ihv; exact .quotMkErase iht ihr ihv
  -- quotRec (check if scrut is quotMk!)
  · intro u t t' r r' e e' ms m m' o o' rp rp' sc sc' _ _ _ _ _ _ hsc iht ihr ihe ihm iho ihrp ihsc
    cases sc with
    | quotMk l2 t1 r1 e1 x =>
      rcases parRed_quotMk_inv hsc with ⟨u1', t1', r1', e1', x', rfl, _, _, _⟩
      have ihx : ParRed x' (takahashi x) := by
        cases ihsc with
        | quotMk _ _ _ h => exact h
        | quotMkErase _ _ h => exact h
      exact .betaQuotRec iho ihx
    | _ => exact .quotRec iht ihr ihe ihm iho ihrp ihsc
  -- betaQuotRec
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iho ihx
    exact .app iho ihx
  -- indRec
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihps ihm ihbs ihsc
    exact .indRec ihps ihm ihbs ihsc
  -- ParRedList nil, cons
  · exact .nil
  · intro _ _ _ _ _ _ iht ihts; exact .cons iht ihts

/-- **Diamond Property of `ParRed`**. -/
theorem parRed_diamond {t u1 u2 : Term} (h1 : ParRed t u1) (h2 : ParRed t u2) :
    ∃ w, ParRed u1 w ∧ ParRed u2 w :=
  ⟨takahashi t, parRed_takahashi h1, parRed_takahashi h2⟩

/-- Reflexive-transitive closure of `ParRed`. -/
inductive ParRedStar : Term → Term → Prop where
  | refl (t : Term) : ParRedStar t t
  | step {t u v : Term} : ParRed t u → ParRedStar u v → ParRedStar t v

theorem parRedStar_single {t u : Term} (h : ParRed t u) : ParRedStar t u :=
  .step h (.refl u)

theorem parRedStar_trans {t u v : Term} (h1 : ParRedStar t u) (h2 : ParRedStar u v) :
    ParRedStar t v := by
  induction h1 with
  | refl _ => exact h2
  | step h _ ih => exact .step h (ih h2)

/-- Strip Lemma: `ParRed t u1` and `ParRedStar t u2` join. -/
theorem parRed_strip {t u1 u2 : Term} (h1 : ParRed t u1) (h2 : ParRedStar t u2) :
    ∃ w, ParRedStar u1 w ∧ ParRed u2 w := by
  induction h2 generalizing u1 with
  | refl _ => exact ⟨u1, .refl u1, h1⟩
  | step htu _ ih =>
    rcases parRed_diamond h1 htu with ⟨m, hm1, hm2⟩
    rcases ih hm2 with ⟨w, hw1, hw2⟩
    exact ⟨w, .step hm1 hw1, hw2⟩

/-- **THEOREM (Church–Rosser Confluence of Core OTT Parallel Reduction)**:
    If `t →* u1` and `t →* u2`, there exists a common reduct `w` with `u1 →* w` and `u2 →* w`. -/
theorem parRedStar_confluence {t u1 u2 : Term}
    (h1 : ParRedStar t u1) (h2 : ParRedStar t u2) :
    ∃ w, ParRedStar u1 w ∧ ParRedStar u2 w := by
  induction h1 generalizing u2 with
  | refl _ => exact ⟨u2, h2, .refl u2⟩
  | step htu _ ih =>
    rcases parRed_strip htu h2 with ⟨m, hm1, hm2⟩
    rcases ih hm1 with ⟨w, hw1, hw2⟩
    exact ⟨w, hw1, .step hm2 hw2⟩

/-- Equivalence closure (conversion) of `ParRed`. -/
inductive ParConv : Term → Term → Prop where
  | red {t u : Term} : ParRed t u → ParConv t u
  | symm {t u : Term} : ParConv t u → ParConv u t
  | trans {t u v : Term} : ParConv t u → ParConv u v → ParConv t v

theorem parConv_refl (t : Term) : ParConv t t := .red (parRed_refl t)

theorem parConv_of_star {t u : Term} (h : ParRedStar t u) : ParConv t u := by
  induction h with
  | refl t => exact parConv_refl t
  | step hr _ ih => exact .trans (.red hr) ih

/-- **Church–Rosser Joinability**: `ParConv t u ↔ ∃ w, ParRedStar t w ∧ ParRedStar u w`. -/
theorem parConv_joinable {t u : Term} (h : ParConv t u) :
    ∃ w, ParRedStar t w ∧ ParRedStar u w := by
  induction h with
  | red hr => exact ⟨_, parRedStar_single hr, .refl _⟩
  | symm _ ih => rcases ih with ⟨w, h1, h2⟩; exact ⟨w, h2, h1⟩
  | trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨w1, htw1, huw1⟩
    rcases ih2 with ⟨w2, huw2, hvw2⟩
    rcases parRedStar_confluence huw1 huw2 with ⟨w, h1, h2⟩
    exact ⟨w, parRedStar_trans htw1 h1, parRedStar_trans hvw2 h2⟩

-- ==================== 3. Head Preservation, Disjointness & Injectivity for `ParConv` ====================

theorem parRedStar_sort {s : USort} {w : Term} (h : ParRedStar (.sort s) w) : w = .sort s := by
  generalize ht : Term.sort s = t at h
  induction h with
  | refl _ => exact ht.symm ▸ rfl
  | step hr _ ih =>
    subst ht
    have heq := parRed_sort_inv hr
    subst heq
    exact ih rfl

theorem parRedStar_unitS {w : Term} (h : ParRedStar .unitS w) : w = .unitS := by
  generalize ht : Term.unitS = t at h
  induction h with
  | refl _ => exact ht.symm ▸ rfl
  | step hr _ ih =>
    subst ht; cases hr; exact ih rfl

theorem parRedStar_emptyS {w : Term} (h : ParRedStar .emptyS w) : w = .emptyS := by
  generalize ht : Term.emptyS = t at h
  induction h with
  | refl _ => exact ht.symm ▸ rfl
  | step hr _ ih =>
    subst ht; cases hr; exact ih rfl

theorem parRedStar_pi {n : String} {ds cs : USort} {d c w : Term}
    (h : ParRedStar (.pi n ds cs d c) w) :
    ∃ d' c', w = .pi n ds cs d' c' ∧ ParRedStar d d' ∧ ParRedStar c c' := by
  generalize ht : Term.pi n ds cs d c = t at h
  induction h generalizing d c with
  | refl _ => exact ⟨d, c, ht.symm, .refl d, .refl c⟩
  | step hr _ ih =>
    subst ht
    cases hr with
    | pi hd hc =>
      rcases ih rfl with ⟨d', c', hw, hd', hc'⟩
      exact ⟨d', c', hw, .step hd hd', .step hc hc'⟩

theorem parRedStar_sigma {n : String} {fs ss : USort} {a b w : Term}
    (h : ParRedStar (.sigma n fs ss a b) w) :
    ∃ a' b', w = .sigma n fs ss a' b' ∧ ParRedStar a a' ∧ ParRedStar b b' := by
  generalize ht : Term.sigma n fs ss a b = t at h
  induction h generalizing a b with
  | refl _ => exact ⟨a, b, ht.symm, .refl a, .refl b⟩
  | step hr _ ih =>
    subst ht
    cases hr with
    | sigma ha hb =>
      rcases ih rfl with ⟨a', b', hw, ha', hb'⟩
      exact ⟨a', b', hw, .step ha ha', .step hb hb'⟩

theorem parRedStar_quot {u : Level} {t r e w : Term}
    (h : ParRedStar (.quot u t r e) w) :
    ∃ t' r' e', w = .quot u t' r' e' ∧ ParRedStar t t' ∧ ParRedStar r r' ∧ ParRedStar e e' := by
  generalize hq : Term.quot u t r e = q at h
  induction h generalizing t r e with
  | refl _ => exact ⟨t, r, e, hq.symm, .refl t, .refl r, .refl e⟩
  | step hr _ ih =>
    subst hq
    cases hr with
    | quot ht' hr' he' =>
      rcases ih rfl with ⟨t', r', e', hw, ht2, hr2, he2⟩
      exact ⟨t', r', e', hw, .step ht' ht2, .step hr' hr2, .step he' he2⟩

/-- `ParConv` never confuses `UnitS` with `EmptyS`. -/
theorem parConv_unitS_neq_emptyS : ¬ ParConv .unitS .emptyS := by
  intro h
  rcases parConv_joinable h with ⟨w, h1, h2⟩
  rw [parRedStar_unitS h1] at h2
  have := parRedStar_emptyS h2
  cases this

/-- `ParConv` is injective on `Sort`. -/
theorem parConv_sort_inj {s1 s2 : USort} (h : ParConv (.sort s1) (.sort s2)) : s1 = s2 := by
  rcases parConv_joinable h with ⟨w, h1, h2⟩
  have e1 := parRedStar_sort h1
  have e2 := parRedStar_sort h2
  rw [e1] at e2
  exact Term.sort.inj e2

/-- `ParConv` is injective on `Pi`. -/
theorem parConv_pi_inj {n1 n2 : String} {ds1 ds2 cs1 cs2 : USort} {d1 d2 c1 c2 : Term}
    (h : ParConv (.pi n1 ds1 cs1 d1 c1) (.pi n2 ds2 cs2 d2 c2)) :
    n1 = n2 ∧ ds1 = ds2 ∧ cs1 = cs2 ∧ ParConv d1 d2 ∧ ParConv c1 c2 := by
  rcases parConv_joinable h with ⟨w, h1, h2⟩
  rcases parRedStar_pi h1 with ⟨d1', c1', ew1, hd1, hc1⟩
  rcases parRedStar_pi h2 with ⟨d2', c2', ew2, hd2, hc2⟩
  rw [ew1] at ew2
  cases ew2
  exact ⟨rfl, rfl, rfl,
    .trans (parConv_of_star hd1) (.symm (parConv_of_star hd2)),
    .trans (parConv_of_star hc1) (.symm (parConv_of_star hc2))⟩

/-- `ParConv` is injective on `Sigma`. -/
theorem parConv_sigma_inj {n1 n2 : String} {fs1 fs2 ss1 ss2 : USort} {a1 a2 b1 b2 : Term}
    (h : ParConv (.sigma n1 fs1 ss1 a1 b1) (.sigma n2 fs2 ss2 a2 b2)) :
    n1 = n2 ∧ fs1 = fs2 ∧ ss1 = ss2 ∧ ParConv a1 a2 ∧ ParConv b1 b2 := by
  rcases parConv_joinable h with ⟨w, h1, h2⟩
  rcases parRedStar_sigma h1 with ⟨a1', b1', ew1, ha1, hb1⟩
  rcases parRedStar_sigma h2 with ⟨a2', b2', ew2, ha2, hb2⟩
  rw [ew1] at ew2
  cases ew2
  exact ⟨rfl, rfl, rfl,
    .trans (parConv_of_star ha1) (.symm (parConv_of_star ha2)),
    .trans (parConv_of_star hb1) (.symm (parConv_of_star hb2))⟩

/-- `ParConv` is injective on `Quot`. -/
theorem parConv_quot_inj {u1 u2 : Level} {t1 t2 r1 r2 e1 e2 : Term}
    (h : ParConv (.quot u1 t1 r1 e1) (.quot u2 t2 r2 e2)) :
    u1 = u2 ∧ ParConv t1 t2 ∧ ParConv r1 r2 ∧ ParConv e1 e2 := by
  rcases parConv_joinable h with ⟨w, h1, h2⟩
  rcases parRedStar_quot h1 with ⟨t1', r1', e1', ew1, ht1, hr1, he1⟩
  rcases parRedStar_quot h2 with ⟨t2', r2', e2', ew2, ht2, hr2, he2⟩
  rw [ew1] at ew2
  cases ew2
  exact ⟨rfl,
    .trans (parConv_of_star ht1) (.symm (parConv_of_star ht2)),
    .trans (parConv_of_star hr1) (.symm (parConv_of_star hr2)),
    .trans (parConv_of_star he1) (.symm (parConv_of_star he2))⟩

theorem parConv_sort_neq_pi {s n ds cs d c} : ¬ ParConv (.sort s) (.pi n ds cs d c) := by
  intro h; rcases parConv_joinable h with ⟨w, h1, h2⟩
  rcases parRedStar_pi h2 with ⟨_, _, ew, _, _⟩
  rw [parRedStar_sort h1] at ew; cases ew

theorem parConv_sort_neq_sigma {s n fs ss a b} : ¬ ParConv (.sort s) (.sigma n fs ss a b) := by
  intro h; rcases parConv_joinable h with ⟨w, h1, h2⟩
  rcases parRedStar_sigma h2 with ⟨_, _, ew, _, _⟩
  rw [parRedStar_sort h1] at ew; cases ew

theorem parConv_pi_neq_sigma {n1 ds cs d c n2 fs ss a b} :
    ¬ ParConv (.pi n1 ds cs d c) (.sigma n2 fs ss a b) := by
  intro h; rcases parConv_joinable h with ⟨w, h1, h2⟩
  rcases parRedStar_pi h1 with ⟨_, _, ew1, _, _⟩
  rcases parRedStar_sigma h2 with ⟨_, _, ew2, _, _⟩
  rw [ew1] at ew2; cases ew2

theorem parConv_sort_neq_emptyS {s} : ¬ ParConv (.sort s) .emptyS := by
  intro h; rcases parConv_joinable h with ⟨w, h1, h2⟩
  rw [parRedStar_sort h1] at h2; cases parRedStar_emptyS h2

theorem parConv_pi_neq_emptyS {n ds cs d c} : ¬ ParConv (.pi n ds cs d c) .emptyS := by
  intro h; rcases parConv_joinable h with ⟨w, h1, h2⟩
  rcases parRedStar_pi h1 with ⟨_, _, ew, _, _⟩
  rw [parRedStar_emptyS h2] at ew; cases ew

theorem parConv_sigma_neq_emptyS {n fs ss a b} : ¬ ParConv (.sigma n fs ss a b) .emptyS := by
  intro h; rcases parConv_joinable h with ⟨w, h1, h2⟩
  rcases parRedStar_sigma h1 with ⟨_, _, ew, _, _⟩
  rw [parRedStar_emptyS h2] at ew; cases ew

theorem parConv_quot_neq_emptyS {u t r e} : ¬ ParConv (.quot u t r e) .emptyS := by
  intro h; rcases parConv_joinable h with ⟨w, h1, h2⟩
  rcases parRedStar_quot h1 with ⟨_, _, _, ew, _, _, _⟩
  rw [parRedStar_emptyS h2] at ew; cases ew

theorem parConv_quot_neq_sort {u t r e s} : ¬ ParConv (.quot u t r e) (.sort s) := by
  intro h; rcases parConv_joinable h with ⟨w, h1, h2⟩
  rcases parRedStar_quot h1 with ⟨_, _, _, ew, _, _, _⟩
  rw [parRedStar_sort h2] at ew; cases ew

theorem parConv_quot_neq_pi {u t r e n ds cs d c} : ¬ ParConv (.quot u t r e) (.pi n ds cs d c) := by
  intro h; rcases parConv_joinable h with ⟨w, h1, h2⟩
  rcases parRedStar_quot h1 with ⟨_, _, _, ew1, _, _, _⟩
  rcases parRedStar_pi h2 with ⟨_, _, ew2, _, _⟩
  rw [ew1] at ew2; cases ew2

theorem parConv_quot_neq_sigma {u t r e n fs ss a b} : ¬ ParConv (.quot u t r e) (.sigma n fs ss a b) := by
  intro h; rcases parConv_joinable h with ⟨w, h1, h2⟩
  rcases parRedStar_quot h1 with ⟨_, _, _, ew1, _, _, _⟩
  rcases parRedStar_sigma h2 with ⟨_, _, ew2, _, _⟩
  rw [ew1] at ew2; cases ew2

-- ==================== 4. Cumulative Conversion `SubConv` & Soundness of `DeclSub` ====================

/-- Canonical syntactic cumulativity built on confluent `ParConv` (Siles–Herbelin / MetaCoq style),
    matching Rust `src/nbe.rs` and Lean `NbE.lean` 1-to-1 (including cumulative `Quot` with
    covariant level `l1.leq l2` and invariant base type & relation!). -/
inductive SubConv : Term → Term → Prop where
  | conv {A B : Term} : ParConv A B → SubConv A B
  | sort {A B : Term} {s1 s2 : USort} :
      ParConv A (.sort s1) → ParConv B (.sort s2) → s1.leq s2 = true → SubConv A B
  | pi {A B : Term} {n : String} {ds1 ds2 cs1 cs2 : USort} {d1 d2 c1 c2 : Term} :
      ParConv A (.pi n ds1 cs1 d1 c1) → ParConv B (.pi n ds2 cs2 d2 c2) →
      ds1.isSProp = ds2.isSProp → cs1.isSProp = cs2.isSProp →
      SubConv d1 d2 → SubConv d2 d1 → SubConv c1 c2 → SubConv A B
  | sigma {A B : Term} {n : String} {fs1 fs2 ss1 ss2 : USort} {a1 a2 b1 b2 : Term} :
      ParConv A (.sigma n fs1 ss1 a1 b1) → ParConv B (.sigma n fs2 ss2 a2 b2) →
      fs1.isSProp = fs2.isSProp → ss1.isSProp = ss2.isSProp →
      SubConv a1 a2 → SubConv b1 b2 → SubConv A B
  | quot {A B : Term} {l1 l2 : Level} {t1 t2 r1 r2 e1 e2 : Term} :
      ParConv A (.quot l1 t1 r1 e1) → ParConv B (.quot l2 t2 r2 e2) →
      l1.leq l2 = true → ParConv t1 t2 → ParConv r1 r2 → SubConv A B

theorem subConv_conv_left {A A' B : Term} (hA : ParConv A A') (h : SubConv A' B) : SubConv A B := by
  cases h with
  | conv h1 => exact .conv (.trans hA h1)
  | sort h1 h2 hle => exact .sort (.trans hA h1) h2 hle
  | pi h1 h2 hds hcs hd1 hd2 hc => exact .pi (.trans hA h1) h2 hds hcs hd1 hd2 hc
  | sigma h1 h2 hfs hss ha hb => exact .sigma (.trans hA h1) h2 hfs hss ha hb
  | quot h1 h2 hle ht hr => exact .quot (.trans hA h1) h2 hle ht hr

theorem subConv_conv_right {A B B' : Term} (h : SubConv A B) (hB : ParConv B B') : SubConv A B' := by
  cases h with
  | conv h1 => exact .conv (.trans h1 hB)
  | sort h1 h2 hle => exact .sort h1 (.trans (.symm hB) h2) hle
  | pi h1 h2 hds hcs hd1 hd2 hc => exact .pi h1 (.trans (.symm hB) h2) hds hcs hd1 hd2 hc
  | sigma h1 h2 hfs hss ha hb => exact .sigma h1 (.trans (.symm hB) h2) hfs hss ha hb
  | quot h1 h2 hle ht hr => exact .quot h1 (.trans (.symm hB) h2) hle ht hr

private theorem subConv_trans_both {A B : Term} (h1 : SubConv A B) :
    (∀ {C}, SubConv B C → SubConv A C) ∧ (∀ {X}, SubConv X A → SubConv X B) := by
  induction h1 with
  | conv hAB =>
    exact ⟨fun hBC => subConv_conv_left hAB hBC, fun hXA => subConv_conv_right hXA hAB⟩
  | sort hA hB1 hle1 =>
    constructor
    · intro C h2
      cases h2 with
      | conv hBC => exact .sort hA (.trans (.symm hBC) hB1) hle1
      | sort hB2 hC hle2 =>
        have hs := parConv_sort_inj (.trans (.symm hB1) hB2)
        subst hs
        exact .sort hA hC (USort.leq_trans hle1 hle2)
      | pi hB2 _ _ _ _ _ _ => exact absurd (.trans (.symm hB1) hB2) parConv_sort_neq_pi
      | sigma hB2 _ _ _ _ _ => exact absurd (.trans (.symm hB1) hB2) parConv_sort_neq_sigma
      | quot hB2 _ _ _ _ => exact absurd (.symm (.trans (.symm hB1) hB2)) parConv_quot_neq_sort
    · intro X h0
      cases h0 with
      | conv hXA => exact .sort (.trans hXA hA) hB1 hle1
      | sort hX hA0 hle0 =>
        have hs := parConv_sort_inj (.trans (.symm hA0) hA)
        subst hs
        exact .sort hX hB1 (USort.leq_trans hle0 hle1)
      | pi _ hA0 _ _ _ _ _ => exact absurd (.symm (.trans (.symm hA0) hA)) parConv_sort_neq_pi
      | sigma _ hA0 _ _ _ _ => exact absurd (.symm (.trans (.symm hA0) hA)) parConv_sort_neq_sigma
      | quot _ hA0 _ _ _ => exact absurd (.trans (.symm hA0) hA) parConv_quot_neq_sort
  | pi hA hB1 hds1 hcs1 hd12 hd21 hc12 ihd12 ihd21 ihc12 =>
    constructor
    · intro C h2
      cases h2 with
      | conv hBC => exact .pi hA (.trans (.symm hBC) hB1) hds1 hcs1 hd12 hd21 hc12
      | sort hB2 _ _ => exact absurd (.symm (.trans (.symm hB1) hB2)) parConv_sort_neq_pi
      | pi hB2 hC hds2 hcs2 hd23 hd32 hc23 =>
        rcases parConv_pi_inj (.trans (.symm hB1) hB2) with ⟨hn, hds, hcs, hdm, hcm⟩
        subst hn; subst hds; subst hcs
        exact .pi hA hC (hds1.trans hds2) (hcs1.trans hcs2)
          (ihd12.1 (subConv_conv_left hdm hd23))
          (ihd21.2 (subConv_conv_right hd32 (.symm hdm)))
          (ihc12.1 (subConv_conv_left hcm hc23))
      | sigma hB2 _ _ _ _ _ => exact absurd (.trans (.symm hB1) hB2) parConv_pi_neq_sigma
      | quot hB2 _ _ _ _ => exact absurd (.symm (.trans (.symm hB1) hB2)) parConv_quot_neq_pi
    · intro X h0
      cases h0 with
      | conv hXA => exact .pi (.trans hXA hA) hB1 hds1 hcs1 hd12 hd21 hc12
      | sort _ hA0 _ => exact absurd (.trans (.symm hA0) hA) parConv_sort_neq_pi
      | pi hX hA0 hds0 hcs0 hd01 hd10 hc01 =>
        rcases parConv_pi_inj (.trans (.symm hA0) hA) with ⟨hn, hds, hcs, hdm, hcm⟩
        subst hn; subst hds; subst hcs
        exact .pi hX hB1 (hds0.trans hds1) (hcs0.trans hcs1)
          (ihd12.2 (subConv_conv_right hd01 hdm))
          (ihd21.1 (subConv_conv_left (.symm hdm) hd10))
          (ihc12.2 (subConv_conv_right hc01 hcm))
      | sigma _ hA0 _ _ _ _ => exact absurd (.symm (.trans (.symm hA0) hA)) parConv_pi_neq_sigma
      | quot _ hA0 _ _ _ => exact absurd (.trans (.symm hA0) hA) parConv_quot_neq_pi
  | sigma hA hB1 hfs1 hss1 ha12 hb12 iha ihb =>
    constructor
    · intro C h2
      cases h2 with
      | conv hBC => exact .sigma hA (.trans (.symm hBC) hB1) hfs1 hss1 ha12 hb12
      | sort hB2 _ _ => exact absurd (.symm (.trans (.symm hB1) hB2)) parConv_sort_neq_sigma
      | pi hB2 _ _ _ _ _ _ => exact absurd (.symm (.trans (.symm hB1) hB2)) parConv_pi_neq_sigma
      | sigma hB2 hC hfs2 hss2 ha23 hb23 =>
        rcases parConv_sigma_inj (.trans (.symm hB1) hB2) with ⟨hn, hfs, hss, ham, hbm⟩
        subst hn; subst hfs; subst hss
        exact .sigma hA hC (hfs1.trans hfs2) (hss1.trans hss2)
          (iha.1 (subConv_conv_left ham ha23))
          (ihb.1 (subConv_conv_left hbm hb23))
      | quot hB2 _ _ _ _ => exact absurd (.symm (.trans (.symm hB1) hB2)) parConv_quot_neq_sigma
    · intro X h0
      cases h0 with
      | conv hXA => exact .sigma (.trans hXA hA) hB1 hfs1 hss1 ha12 hb12
      | sort _ hA0 _ => exact absurd (.trans (.symm hA0) hA) parConv_sort_neq_sigma
      | pi _ hA0 _ _ _ _ _ => exact absurd (.trans (.symm hA0) hA) parConv_pi_neq_sigma
      | sigma hX hA0 hfs0 hss0 ha01 hb01 =>
        rcases parConv_sigma_inj (.trans (.symm hA0) hA) with ⟨hn, hfs, hss, ham, hbm⟩
        subst hn; subst hfs; subst hss
        exact .sigma hX hB1 (hfs0.trans hfs1) (hss0.trans hss1)
          (iha.2 (subConv_conv_right ha01 ham))
          (ihb.2 (subConv_conv_right hb01 hbm))
      | quot _ hA0 _ _ _ => exact absurd (.trans (.symm hA0) hA) parConv_quot_neq_sigma
  | quot hA hB1 hle1 ht1 hr1 =>
    constructor
    · intro C h2
      cases h2 with
      | conv hBC => exact .quot hA (.trans (.symm hBC) hB1) hle1 ht1 hr1
      | sort hB2 _ _ => exact absurd (.trans (.symm hB1) hB2) parConv_quot_neq_sort
      | pi hB2 _ _ _ _ _ _ => exact absurd (.trans (.symm hB1) hB2) parConv_quot_neq_pi
      | sigma hB2 _ _ _ _ _ => exact absurd (.trans (.symm hB1) hB2) parConv_quot_neq_sigma
      | quot hB2 hC hle2 ht2 hr2 =>
        rcases parConv_quot_inj (.trans (.symm hB1) hB2) with ⟨hl, htm, hrm, _⟩
        subst hl
        exact .quot hA hC (Level.leq_trans hle1 hle2) (.trans ht1 (.trans htm ht2)) (.trans hr1 (.trans hrm hr2))
    · intro X h0
      cases h0 with
      | conv hXA => exact .quot (.trans hXA hA) hB1 hle1 ht1 hr1
      | sort _ hA0 _ => exact absurd (.symm (.trans (.symm hA0) hA)) parConv_quot_neq_sort
      | pi _ hA0 _ _ _ _ _ => exact absurd (.symm (.trans (.symm hA0) hA)) parConv_quot_neq_pi
      | sigma _ hA0 _ _ _ _ => exact absurd (.symm (.trans (.symm hA0) hA)) parConv_quot_neq_sigma
      | quot hX hA0 hle0 ht0 hr0 =>
        rcases parConv_quot_inj (.trans (.symm hA0) hA) with ⟨hl, htm, hrm, _⟩
        subst hl
        exact .quot hX hB1 (Level.leq_trans hle0 hle1) (.trans ht0 (.trans htm ht1)) (.trans hr0 (.trans hrm hr1))

/-- **Transitivity of `SubConv`**, proved via Church–Rosser injectivity & disjointness! -/
theorem subConv_trans {A B C : Term} (h1 : SubConv A B) (h2 : SubConv B C) : SubConv A C :=
  (subConv_trans_both h1).1 h2

/-- **Soundness of `DeclSub` into Confluent `SubConv`**:
    Every declarative OTT subtyping / conversion derivation is realized by `SubConv`. -/
theorem declSub_sound_subConv {A B : Term} (h : DeclSub A B) : SubConv A B := by
  induction h with
  | refl A => exact .conv (parConv_refl A)
  | trans _ _ ih1 ih2 => exact subConv_trans ih1 ih2
  | sortCumul hle => exact .sort (parConv_refl _) (parConv_refl _) hle
  | piCong hds hcs _ _ _ ihd1 ihd2 ihc =>
    exact .pi (parConv_refl _) (parConv_refl _) hds hcs ihd1 ihd2 ihc
  | sigmaCong hfs hss _ _ iha ihb =>
    exact .sigma (parConv_refl _) (parConv_refl _) hfs hss iha ihb
  | betaPi n dom body arg =>
    exact .conv (.red (.betaPi (parRed_refl body) (parRed_refl arg)))
  | betaPiSym n dom body arg =>
    exact .conv (.symm (.red (.betaPi (parRed_refl body) (parRed_refl arg))))
  | betaFst a b sigTy =>
    exact .conv (.red (.betaFst (parRed_refl a)))
  | betaSnd a b sigTy =>
    exact .conv (.red (.betaSnd (parRed_refl b)))
  | eqSPropElem ty a b =>
    exact .conv (.red (.obsEqSProp ty a b))
  | eqPropExt u P Q =>
    exact .conv (.red (.obsEqPropExt (parRed_refl P) (parRed_refl Q)))
  | eqSortEqual hd =>
    exact .conv (.red (.obsEqSortEq (Level.eqv_refl _) hd))
  | eqSortDisjoint hd =>
    exact .conv (.red (.obsEqSortDisj (Level.eqv_refl _) hd))
  | eqQuotMk _ _ _ _ _ rel _ _ _ _ a _ _ _ b =>
    exact .conv (.red (.obsEqQuotMk (parRed_refl rel) (parRed_refl a) (parRed_refl b)))
  | castSortEq _ v heqv =>
    exact .conv (.red (.castSortEq heqv (parRed_refl v)))
  | betaQuotRec _ _ _ _ _ _ _ _ _ _ o _ a =>
    exact .conv (.red (.betaQuotRec (parRed_refl o) (parRed_refl a)))

-- ==================== 5. Canonical Disjointness & Injectivity for `DeclSub` (With Cumulativity!) ====================

/-- **THEOREM (Logical Non-Collapse of `DeclSub`)**: `UnitS` is NEVER a subtype of `EmptyS`! -/
theorem declSub_unitS_neq_emptyS : ¬ DeclSub .unitS .emptyS := by
  intro h
  cases declSub_sound_subConv h with
  | conv hc => exact parConv_unitS_neq_emptyS hc
  | sort _ h2 _ => exact parConv_sort_neq_emptyS (.symm h2)
  | pi _ h2 _ _ _ _ _ => exact parConv_pi_neq_emptyS (.symm h2)
  | sigma _ h2 _ _ _ _ => exact parConv_sigma_neq_emptyS (.symm h2)
  | quot _ h2 _ _ _ => exact parConv_quot_neq_emptyS (.symm h2)

/-- **THEOREM (Cumulativity Soundness on Sorts)**:
    `DeclSub (.sort s1) (.sort s2)` implies `s1.leq s2 = true`! -/
theorem declSub_sort_leq {s1 s2 : USort} (h : DeclSub (.sort s1) (.sort s2)) :
    s1.leq s2 = true := by
  cases declSub_sound_subConv h with
  | conv hc =>
    have heq := parConv_sort_inj hc
    subst heq
    exact USort.leq_refl s1
  | sort h1 h2 hle =>
    have e1 := parConv_sort_inj h1
    have e2 := parConv_sort_inj h2
    subst e1; subst e2
    exact hle
  | pi h1 _ _ _ _ _ _ => exact absurd h1 parConv_sort_neq_pi
  | sigma h1 _ _ _ _ _ => exact absurd h1 parConv_sort_neq_sigma
  | quot h1 _ _ _ _ => exact absurd (.symm h1) parConv_quot_neq_sort

/-- **THEOREM (SProp / Type Isolation in `DeclSub`)**:
    `SProp` is NEVER convertible to or a subtype/supertype of `Type u`! -/
theorem declSub_sprop_isolated (u : Level) :
    ¬ DeclSub (.sort .sprop) (.sort (.type u)) ∧ ¬ DeclSub (.sort (.type u)) (.sort .sprop) := by
  constructor
  · intro h; have hle := declSub_sort_leq h; simp [USort.leq] at hle
  · intro h; have hle := declSub_sort_leq h; simp [USort.leq] at hle

/-- **THEOREM (Pi Injectivity under Cumulativity)**:
    `DeclSub (.pi n1 ds1 cs1 d1 c1) (.pi n2 ds2 cs2 d2 c2)` implies matching binder/sprop flags
    and `SubConv d1 d2 ∧ SubConv d2 d1 ∧ SubConv c1 c2`! -/
theorem declSub_pi_inj {n1 n2 : String} {ds1 ds2 cs1 cs2 : USort} {d1 d2 c1 c2 : Term}
    (h : DeclSub (.pi n1 ds1 cs1 d1 c1) (.pi n2 ds2 cs2 d2 c2)) :
    n1 = n2 ∧ ds1.isSProp = ds2.isSProp ∧ cs1.isSProp = cs2.isSProp ∧
    SubConv d1 d2 ∧ SubConv d2 d1 ∧ SubConv c1 c2 := by
  cases declSub_sound_subConv h with
  | conv hc =>
    rcases parConv_pi_inj hc with ⟨hn, hds, hcs, hd, hc'⟩
    exact ⟨hn, congrArg USort.isSProp hds, congrArg USort.isSProp hcs,
      .conv hd, .conv (.symm hd), .conv hc'⟩
  | sort h1 _ _ => exact absurd (.symm h1) parConv_sort_neq_pi
  | pi h1 h2 hds hcs hd12 hd21 hc12 =>
    rcases parConv_pi_inj h1 with ⟨hn1, hds1, hcs1, hd1, hc1⟩
    rcases parConv_pi_inj h2 with ⟨hn2, hds2, hcs2, hd2, hc2⟩
    subst hn1; subst hn2; subst hds1; subst hds2; subst hcs1; subst hcs2
    exact ⟨rfl, hds, hcs,
      subConv_conv_right (subConv_conv_left hd1 hd12) (.symm hd2),
      subConv_conv_right (subConv_conv_left hd2 hd21) (.symm hd1),
      subConv_conv_right (subConv_conv_left hc1 hc12) (.symm hc2)⟩
  | sigma h1 _ _ _ _ _ => exact absurd h1 parConv_pi_neq_sigma
  | quot h1 _ _ _ _ => exact absurd (.symm h1) parConv_quot_neq_pi

/-- **THEOREM (Sigma Injectivity under Cumulativity)**:
    `DeclSub (.sigma n1 fs1 ss1 a1 b1) (.sigma n2 fs2 ss2 a2 b2)` implies matching binder/sprop flags
    and `SubConv a1 a2 ∧ SubConv b1 b2`! -/
theorem declSub_sigma_inj {n1 n2 : String} {fs1 fs2 ss1 ss2 : USort} {a1 a2 b1 b2 : Term}
    (h : DeclSub (.sigma n1 fs1 ss1 a1 b1) (.sigma n2 fs2 ss2 a2 b2)) :
    n1 = n2 ∧ fs1.isSProp = fs2.isSProp ∧ ss1.isSProp = ss2.isSProp ∧
    SubConv a1 a2 ∧ SubConv b1 b2 := by
  cases declSub_sound_subConv h with
  | conv hc =>
    rcases parConv_sigma_inj hc with ⟨hn, hfs, hss, ha, hb⟩
    exact ⟨hn, congrArg USort.isSProp hfs, congrArg USort.isSProp hss, .conv ha, .conv hb⟩
  | sort h1 _ _ => exact absurd (.symm h1) parConv_sort_neq_sigma
  | pi h1 _ _ _ _ _ _ => exact absurd (.symm h1) parConv_pi_neq_sigma
  | sigma h1 h2 hfs hss ha12 hb12 =>
    rcases parConv_sigma_inj h1 with ⟨hn1, hfs1, hss1, ha1, hb1⟩
    rcases parConv_sigma_inj h2 with ⟨hn2, hfs2, hss2, ha2, hb2⟩
    subst hn1; subst hn2; subst hfs1; subst hfs2; subst hss1; subst hss2
    exact ⟨rfl, hfs, hss,
      subConv_conv_right (subConv_conv_left ha1 ha12) (.symm ha2),
      subConv_conv_right (subConv_conv_left hb1 hb12) (.symm hb2)⟩
  | quot h1 _ _ _ _ => exact absurd (.symm h1) parConv_quot_neq_sigma

theorem declSub_pi_neq_sigma {n1 ds cs d c n2 fs ss a b} :
    ¬ DeclSub (.pi n1 ds cs d c) (.sigma n2 fs ss a b) := by
  intro h
  cases declSub_sound_subConv h with
  | conv hc => exact parConv_pi_neq_sigma hc
  | sort h1 _ _ => exact parConv_sort_neq_pi (.symm h1)
  | pi _ h2 _ _ _ _ _ => exact parConv_pi_neq_sigma (.symm h2)
  | sigma h1 _ _ _ _ _ => exact parConv_pi_neq_sigma h1
  | quot h1 _ _ _ _ => exact parConv_quot_neq_pi (.symm h1)

theorem declSub_pi_neq_sort {n ds cs d c s} :
    ¬ DeclSub (.pi n ds cs d c) (.sort s) := by
  intro h
  cases declSub_sound_subConv h with
  | conv hc => exact parConv_sort_neq_pi (.symm hc)
  | sort h1 _ _ => exact parConv_sort_neq_pi (.symm h1)
  | pi _ h2 _ _ _ _ _ => exact parConv_sort_neq_pi h2
  | sigma h1 _ _ _ _ _ => exact parConv_pi_neq_sigma h1
  | quot h1 _ _ _ _ => exact parConv_quot_neq_pi (.symm h1)

theorem declSub_sort_neq_emptyS {s} : ¬ DeclSub (.sort s) .emptyS := by
  intro h
  cases declSub_sound_subConv h with
  | conv hc => exact parConv_sort_neq_emptyS hc
  | sort _ h2 _ => exact parConv_sort_neq_emptyS (.symm h2)
  | pi h1 _ _ _ _ _ _ => exact parConv_sort_neq_pi h1
  | sigma h1 _ _ _ _ _ => exact parConv_sort_neq_sigma h1
  | quot h1 _ _ _ _ => exact parConv_quot_neq_sort (.symm h1)

theorem declSub_pi_neq_emptyS {n ds cs d c} : ¬ DeclSub (.pi n ds cs d c) .emptyS := by
  intro h
  cases declSub_sound_subConv h with
  | conv hc => exact parConv_pi_neq_emptyS hc
  | sort _ h2 _ => exact parConv_sort_neq_emptyS (.symm h2)
  | pi _ h2 _ _ _ _ _ => exact parConv_pi_neq_emptyS (.symm h2)
  | sigma h1 _ _ _ _ _ => exact parConv_pi_neq_sigma h1
  | quot h1 _ _ _ _ => exact parConv_quot_neq_pi (.symm h1)

end Aletheia.Proofs
