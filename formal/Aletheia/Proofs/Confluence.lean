import Aletheia.Spec
import Aletheia.Proofs.LevelSoundness

namespace Aletheia.Proofs

/-!
# De Bruijn Algebra & Church–Rosser Confluence for `ParRed` (`Confluence.lean`)

Proves with **zero `sorry`** and **zero custom axioms** directly on `Aletheia.Term` and `ParRed env`:
1. Complete De Bruijn renaming (`renTerm`) and parallel substitution (`subTerm`) algebra,
   bridged exactly to `Term.shift` and `Term.subst`.
2. Stability of `ParRed env` under renaming, parallel substitution, and `Term.subst 0`
   (for any closed environment `ClosedEnv env`, including `Env.empty`).
3. Takahashi's complete development `dev env`, the diamond property `parRed_diamond`,
   and full **Church–Rosser confluence `parRedStar_confluence`** covering β, ι, δ, and ALL
   value-level & type-level OTT `ObsEq` / `Cast` reductions.
4. Canonical head preservation and syntactic non-confusion (`parRedStar_unitS_neq_emptyS`, etc.).
-/

-- ==================== 1. De Bruijn Renaming & Parallel Substitution Algebra ====================

def upRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ρ i + 1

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
        rw [hsub]; omega

theorem upRen_id : upRen id = id := by
  funext i; cases i <;> rfl

theorem upRen_comp (ρ2 ρ1 : Nat → Nat) : upRen (ρ2 ∘ ρ1) = upRen ρ2 ∘ upRen ρ1 := by
  funext i; cases i <;> rfl

theorem upRenN_id (k : Nat) : upRenN k id = id := by
  induction k with
  | zero => rfl
  | succ k ih => simp [upRenN, ih, upRen_id]

theorem upRenN_add (k j : Nat) (ρ : Nat → Nat) :
    upRenN (k + j) ρ = upRenN j (upRenN k ρ) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [upRenN, ih]

/-- Pure variable renaming on `Term`, implemented via `Term.mapTerm`. -/
def renTerm (ρ : Nat → Nat) (t : Term) : Term :=
  Term.mapTerm (fun i d => .var (upRenN d ρ i)) id 0 t

private theorem mapSort_id (s : USort) : Term.mapSort id s = s := by
  cases s <;> rfl

private theorem mapTerm_ext (f1 f2 : Ix → Nat → Term) (d : Nat)
    (heq : ∀ (i k : Nat), f1 i (d + k) = f2 i (d + k)) (t : Term) :
    Term.mapTerm f1 id d t = Term.mapTerm f2 id d t := by
  induction t generalizing d with
  | var i => simpa [Term.mapTerm] using heq i 0
  | pi _ _ _ _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | sigma _ _ _ _ _ ih1 ih2 =>
    have heq1 : ∀ i k, f1 i (d + 1 + k) = f2 i (d + 1 + k) := fun i k => by
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using heq i (k + 1)
    simp [Term.mapTerm, ih1 d heq, ih2 (d + 1) heq1]
  | _ => simp [Term.mapTerm, *]

private theorem mapTerm_shift_depth (f : Ix → Nat → Term) (k d : Nat) (t : Term) :
    Term.mapTerm f id (k + d) t = Term.mapTerm (fun i j => f i (k + j)) id d t := by
  induction t generalizing d with
  | pi _ _ _ _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | sigma _ _ _ _ _ ih1 ih2 =>
    simp only [Term.mapTerm, ih1 d]
    congr 1
    rw [show k + d + 1 = k + (d + 1) by omega]
    exact ih2 (d + 1)
  | _ => simp [Term.mapTerm, *]

private theorem mapTerm_id_var (d : Nat) (t : Term) :
    Term.mapTerm (fun i _ => .var i) id d t = t := by
  induction t generalizing d with
  | _ => simp [Term.mapTerm, mapSort_id, *]

theorem renTerm_ext {ρ1 ρ2 : Nat → Nat} (h : ∀ i, ρ1 i = ρ2 i) (t : Term) :
    renTerm ρ1 t = renTerm ρ2 t := by
  have heq : ρ1 = ρ2 := funext h
  subst heq; rfl

theorem renTerm_var (ρ : Nat → Nat) (i : Nat) : renTerm ρ (.var i) = .var (ρ i) := rfl
theorem renTerm_const (ρ : Nat → Nat) (n : String) (ls : List Level) :
    renTerm ρ (.const n ls) = .const n ls := by simp [renTerm, Term.mapTerm]
theorem renTerm_sort (ρ : Nat → Nat) (s : USort) :
    renTerm ρ (.sort s) = .sort s := by simp [renTerm, Term.mapTerm, mapSort_id]
theorem renTerm_ulift (ρ : Nat → Nat) (u v : Level) (t : Term) :
    renTerm ρ (.ulift u v t) = .ulift u v (renTerm ρ t) := rfl
theorem renTerm_uliftMk (ρ : Nat → Nat) (u v : Level) (t x : Term) :
    renTerm ρ (.uliftMk u v t x) = .uliftMk u v (renTerm ρ t) (renTerm ρ x) := rfl
theorem renTerm_uliftDown (ρ : Nat → Nat) (u v : Level) (t x : Term) :
    renTerm ρ (.uliftDown u v t x) = .uliftDown u v (renTerm ρ t) (renTerm ρ x) := rfl

private theorem renTerm_binder (ρ : Nat → Nat) (t : Term) :
    Term.mapTerm (fun i d => .var (upRenN d ρ i)) id 1 t = renTerm (upRen ρ) t := by
  have h1 : Term.mapTerm (fun i d => .var (upRenN d ρ i)) id (1 + 0) t =
      Term.mapTerm (fun i j => .var (upRenN (1 + j) ρ i)) id 0 t :=
    mapTerm_shift_depth _ 1 0 t
  rw [show (1 : Nat) = 1 + 0 from rfl, h1]
  exact mapTerm_ext _ _ 0 (fun i k => by simp [upRenN_add, upRenN]) t

theorem renTerm_pi (ρ : Nat → Nat) (n : String) (ds cs : USort) (d c : Term) :
    renTerm ρ (.pi n ds cs d c) = .pi n ds cs (renTerm ρ d) (renTerm (upRen ρ) c) := by
  unfold renTerm; simp only [Term.mapTerm, mapSort_id, Nat.zero_add, renTerm_binder]; rfl
theorem renTerm_lam (ρ : Nat → Nat) (n : String) (d b : Term) :
    renTerm ρ (.lam n d b) = .lam n (renTerm ρ d) (renTerm (upRen ρ) b) := by
  unfold renTerm; simp only [Term.mapTerm, Nat.zero_add, renTerm_binder]; rfl
theorem renTerm_app (ρ : Nat → Nat) (f a : Term) :
    renTerm ρ (.app f a) = .app (renTerm ρ f) (renTerm ρ a) := rfl
theorem renTerm_sigma (ρ : Nat → Nat) (n : String) (fs ss : USort) (a b : Term) :
    renTerm ρ (.sigma n fs ss a b) = .sigma n fs ss (renTerm ρ a) (renTerm (upRen ρ) b) := by
  unfold renTerm; simp only [Term.mapTerm, mapSort_id, Nat.zero_add, renTerm_binder]; rfl
theorem renTerm_pair (ρ : Nat → Nat) (a b s : Term) :
    renTerm ρ (.pair a b s) = .pair (renTerm ρ a) (renTerm ρ b) (renTerm ρ s) := rfl
theorem renTerm_fst (ρ : Nat → Nat) (p : Term) : renTerm ρ (.fst p) = .fst (renTerm ρ p) := rfl
theorem renTerm_snd (ρ : Nat → Nat) (p : Term) : renTerm ρ (.snd p) = .snd (renTerm ρ p) := rfl
theorem renTerm_unitS (ρ : Nat → Nat) : renTerm ρ .unitS = .unitS := rfl
theorem renTerm_ttS (ρ : Nat → Nat) : renTerm ρ .ttS = .ttS := rfl
theorem renTerm_emptyS (ρ : Nat → Nat) : renTerm ρ .emptyS = .emptyS := rfl
theorem renTerm_exfalso (ρ : Nat → Nat) (t p : Term) :
    renTerm ρ (.exfalso t p) = .exfalso (renTerm ρ t) (renTerm ρ p) := rfl
theorem renTerm_unit (ρ : Nat → Nat) : renTerm ρ .unit = .unit := rfl
theorem renTerm_tt (ρ : Nat → Nat) : renTerm ρ .tt = .tt := rfl
theorem renTerm_unitRec (ρ : Nat → Nat) (ms : USort) (m o sc : Term) :
    renTerm ρ (.unitRec ms m o sc) = .unitRec ms (renTerm ρ m) (renTerm ρ o) (renTerm ρ sc) := by
  simp [renTerm, Term.mapTerm, mapSort_id]
theorem renTerm_empty (ρ : Nat → Nat) : renTerm ρ .empty = .empty := rfl
theorem renTerm_emptyRec (ρ : Nat → Nat) (ms : USort) (m sc : Term) :
    renTerm ρ (.emptyRec ms m sc) = .emptyRec ms (renTerm ρ m) (renTerm ρ sc) := by
  simp [renTerm, Term.mapTerm, mapSort_id]
theorem renTerm_bool (ρ : Nat → Nat) : renTerm ρ .bool = .bool := rfl
theorem renTerm_btrue (ρ : Nat → Nat) : renTerm ρ .btrue = .btrue := rfl
theorem renTerm_bfalse (ρ : Nat → Nat) : renTerm ρ .bfalse = .bfalse := rfl
theorem renTerm_boolRec (ρ : Nat → Nat) (ms : USort) (m t f sc : Term) :
    renTerm ρ (.boolRec ms m t f sc) =
      .boolRec ms (renTerm ρ m) (renTerm ρ t) (renTerm ρ f) (renTerm ρ sc) := by
  simp [renTerm, Term.mapTerm, mapSort_id]
theorem renTerm_wType (ρ : Nat → Nat) (u : Level) (a b : Term) :
    renTerm ρ (.wType u a b) = .wType u (renTerm ρ a) (renTerm ρ b) := rfl
theorem renTerm_sup (ρ : Nat → Nat) (u : Level) (a b x f : Term) :
    renTerm ρ (.sup u a b x f) = .sup u (renTerm ρ a) (renTerm ρ b) (renTerm ρ x) (renTerm ρ f) := rfl
theorem renTerm_wRec (ρ : Nat → Nat) (u : Level) (a b : Term) (ms : USort) (m st sc : Term) :
    renTerm ρ (.wRec u a b ms m st sc) =
      .wRec u (renTerm ρ a) (renTerm ρ b) ms (renTerm ρ m) (renTerm ρ st) (renTerm ρ sc) := by
  simp [renTerm, Term.mapTerm, mapSort_id]
theorem renTerm_quot (ρ : Nat → Nat) (u : Level) (t r e : Term) :
    renTerm ρ (.quot u t r e) = .quot u (renTerm ρ t) (renTerm ρ r) (renTerm ρ e) := rfl
theorem renTerm_quotMk (ρ : Nat → Nat) (u : Level) (t r e v : Term) :
    renTerm ρ (.quotMk u t r e v) = .quotMk u (renTerm ρ t) (renTerm ρ r) (renTerm ρ e) (renTerm ρ v) := rfl
theorem renTerm_quotRec (ρ : Nat → Nat) (u : Level) (t r e : Term) (ms : USort) (m o rp sc : Term) :
    renTerm ρ (.quotRec u t r e ms m o rp sc) =
      .quotRec u (renTerm ρ t) (renTerm ρ r) (renTerm ρ e) ms
        (renTerm ρ m) (renTerm ρ o) (renTerm ρ rp) (renTerm ρ sc) := by
  simp [renTerm, Term.mapTerm, mapSort_id]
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

theorem renTerm_id (t : Term) : renTerm id t = t := by
  unfold renTerm
  rw [mapTerm_ext _ (fun i _ => .var i) 0 (fun i k => by simp [upRenN_id])]
  exact mapTerm_id_var 0 t

theorem renTerm_comp (ρ2 ρ1 : Nat → Nat) (t : Term) :
    renTerm ρ2 (renTerm ρ1 t) = renTerm (ρ2 ∘ ρ1) t := by
  induction t generalizing ρ1 ρ2 with
  | var _ => rfl
  | const _ _ => simp [renTerm_const]
  | sort _ => simp [renTerm_sort]
  | pi _ _ _ _ _ ih1 ih2 => simp [renTerm_pi, ih1, ih2, upRen_comp]
  | lam _ _ _ ih1 ih2 => simp [renTerm_lam, ih1, ih2, upRen_comp]
  | sigma _ _ _ _ _ ih1 ih2 => simp [renTerm_sigma, ih1, ih2, upRen_comp]
  | unitRec _ _ _ _ ih1 ih2 ih3 => simp [renTerm_unitRec, ih1, ih2, ih3]
  | emptyRec _ _ _ ih1 ih2 => simp [renTerm_emptyRec, ih1, ih2]
  | boolRec _ _ _ _ _ ih1 ih2 ih3 ih4 => simp [renTerm_boolRec, ih1, ih2, ih3, ih4]
  | wRec _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 => simp [renTerm_wRec, ih1, ih2, ih3, ih4, ih5]
  | quotRec _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    simp [renTerm_quotRec, ih1, ih2, ih3, ih4, ih5, ih6, ih7]
  | obsEq _ _ _ _ ih1 ih2 ih3 => simp [renTerm_obsEq, ih1, ih2, ih3]
  | refl _ _ _ ih1 ih2 => simp [renTerm_refl, ih1, ih2]
  | substS _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    simp [renTerm_substS, ih1, ih2, ih3, ih4, ih5, ih6]
  | _ => simp [renTerm_ulift, renTerm_uliftMk, renTerm_uliftDown, renTerm_app, renTerm_pair,
      renTerm_fst, renTerm_snd, renTerm_unitS, renTerm_ttS, renTerm_emptyS, renTerm_exfalso,
      renTerm_unit, renTerm_tt, renTerm_empty, renTerm_bool, renTerm_btrue, renTerm_bfalse,
      renTerm_wType, renTerm_sup, renTerm_quot, renTerm_quotMk, renTerm_cast, renTerm_castRefl, *]

-- Parallel substitution
def upSub (σ : Nat → Term) : Nat → Term
  | 0 => .var 0
  | i + 1 => renTerm (· + 1) (σ i)

def upSubN : Nat → (Nat → Term) → Nat → Term
  | 0, σ => σ
  | k + 1, σ => upSub (upSubN k σ)

theorem upSub_id : upSub Term.var = Term.var := by
  funext i; cases i <;> rfl

theorem upSubN_id (k : Nat) : upSubN k Term.var = Term.var := by
  induction k with
  | zero => rfl
  | succ k ih => simp [upSubN, ih, upSub_id]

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

/-- Parallel substitution on `Term`, implemented via `Term.mapTerm`. -/
def subTerm (σ : Nat → Term) (t : Term) : Term :=
  Term.mapTerm (fun i d => upSubN d σ i) id 0 t

theorem subTerm_ext {σ1 σ2 : Nat → Term} (h : ∀ i, σ1 i = σ2 i) (t : Term) :
    subTerm σ1 t = subTerm σ2 t := by
  have heq : σ1 = σ2 := funext h
  subst heq; rfl

theorem subTerm_var (σ : Nat → Term) (i : Nat) : subTerm σ (.var i) = σ i := rfl
theorem subTerm_const (σ : Nat → Term) (n : String) (ls : List Level) :
    subTerm σ (.const n ls) = .const n ls := by simp [subTerm, Term.mapTerm]
theorem subTerm_sort (σ : Nat → Term) (s : USort) :
    subTerm σ (.sort s) = .sort s := by simp [subTerm, Term.mapTerm, mapSort_id]
theorem subTerm_ulift (σ : Nat → Term) (u v : Level) (t : Term) :
    subTerm σ (.ulift u v t) = .ulift u v (subTerm σ t) := rfl
theorem subTerm_uliftMk (σ : Nat → Term) (u v : Level) (t x : Term) :
    subTerm σ (.uliftMk u v t x) = .uliftMk u v (subTerm σ t) (subTerm σ x) := rfl
theorem subTerm_uliftDown (σ : Nat → Term) (u v : Level) (t x : Term) :
    subTerm σ (.uliftDown u v t x) = .uliftDown u v (subTerm σ t) (subTerm σ x) := rfl

private theorem subTerm_binder (σ : Nat → Term) (t : Term) :
    Term.mapTerm (fun i d => upSubN d σ i) id 1 t = subTerm (upSub σ) t := by
  have h1 : Term.mapTerm (fun i d => upSubN d σ i) id (1 + 0) t =
      Term.mapTerm (fun i j => upSubN (1 + j) σ i) id 0 t :=
    mapTerm_shift_depth _ 1 0 t
  rw [show (1 : Nat) = 1 + 0 from rfl, h1]
  exact mapTerm_ext _ _ 0 (fun i k => by simp [upSubN_add, upSubN]) t

theorem subTerm_pi (σ : Nat → Term) (n : String) (ds cs : USort) (d c : Term) :
    subTerm σ (.pi n ds cs d c) = .pi n ds cs (subTerm σ d) (subTerm (upSub σ) c) := by
  unfold subTerm; simp only [Term.mapTerm, mapSort_id, Nat.zero_add, subTerm_binder]; rfl
theorem subTerm_lam (σ : Nat → Term) (n : String) (d b : Term) :
    subTerm σ (.lam n d b) = .lam n (subTerm σ d) (subTerm (upSub σ) b) := by
  unfold subTerm; simp only [Term.mapTerm, Nat.zero_add, subTerm_binder]; rfl
theorem subTerm_app (σ : Nat → Term) (f a : Term) :
    subTerm σ (.app f a) = .app (subTerm σ f) (subTerm σ a) := rfl
theorem subTerm_sigma (σ : Nat → Term) (n : String) (fs ss : USort) (a b : Term) :
    subTerm σ (.sigma n fs ss a b) = .sigma n fs ss (subTerm σ a) (subTerm (upSub σ) b) := by
  unfold subTerm; simp only [Term.mapTerm, mapSort_id, Nat.zero_add, subTerm_binder]; rfl
theorem subTerm_pair (σ : Nat → Term) (a b s : Term) :
    subTerm σ (.pair a b s) = .pair (subTerm σ a) (subTerm σ b) (subTerm σ s) := rfl
theorem subTerm_fst (σ : Nat → Term) (p : Term) : subTerm σ (.fst p) = .fst (subTerm σ p) := rfl
theorem subTerm_snd (σ : Nat → Term) (p : Term) : subTerm σ (.snd p) = .snd (subTerm σ p) := rfl
theorem subTerm_unitS (σ : Nat → Term) : subTerm σ .unitS = .unitS := rfl
theorem subTerm_ttS (σ : Nat → Term) : subTerm σ .ttS = .ttS := rfl
theorem subTerm_emptyS (σ : Nat → Term) : subTerm σ .emptyS = .emptyS := rfl
theorem subTerm_exfalso (σ : Nat → Term) (t p : Term) :
    subTerm σ (.exfalso t p) = .exfalso (subTerm σ t) (subTerm σ p) := rfl
theorem subTerm_unit (σ : Nat → Term) : subTerm σ .unit = .unit := rfl
theorem subTerm_tt (σ : Nat → Term) : subTerm σ .tt = .tt := rfl
theorem subTerm_unitRec (σ : Nat → Term) (ms : USort) (m o sc : Term) :
    subTerm σ (.unitRec ms m o sc) = .unitRec ms (subTerm σ m) (subTerm σ o) (subTerm σ sc) := by
  simp [subTerm, Term.mapTerm, mapSort_id]
theorem subTerm_empty (σ : Nat → Term) : subTerm σ .empty = .empty := rfl
theorem subTerm_emptyRec (σ : Nat → Term) (ms : USort) (m sc : Term) :
    subTerm σ (.emptyRec ms m sc) = .emptyRec ms (subTerm σ m) (subTerm σ sc) := by
  simp [subTerm, Term.mapTerm, mapSort_id]
theorem subTerm_bool (σ : Nat → Term) : subTerm σ .bool = .bool := rfl
theorem subTerm_btrue (σ : Nat → Term) : subTerm σ .btrue = .btrue := rfl
theorem subTerm_bfalse (σ : Nat → Term) : subTerm σ .bfalse = .bfalse := rfl
theorem subTerm_boolRec (σ : Nat → Term) (ms : USort) (m t f sc : Term) :
    subTerm σ (.boolRec ms m t f sc) =
      .boolRec ms (subTerm σ m) (subTerm σ t) (subTerm σ f) (subTerm σ sc) := by
  simp [subTerm, Term.mapTerm, mapSort_id]
theorem subTerm_wType (σ : Nat → Term) (u : Level) (a b : Term) :
    subTerm σ (.wType u a b) = .wType u (subTerm σ a) (subTerm σ b) := rfl
theorem subTerm_sup (σ : Nat → Term) (u : Level) (a b x f : Term) :
    subTerm σ (.sup u a b x f) = .sup u (subTerm σ a) (subTerm σ b) (subTerm σ x) (subTerm σ f) := rfl
theorem subTerm_wRec (σ : Nat → Term) (u : Level) (a b : Term) (ms : USort) (m st sc : Term) :
    subTerm σ (.wRec u a b ms m st sc) =
      .wRec u (subTerm σ a) (subTerm σ b) ms (subTerm σ m) (subTerm σ st) (subTerm σ sc) := by
  simp [subTerm, Term.mapTerm, mapSort_id]
theorem subTerm_quot (σ : Nat → Term) (u : Level) (t r e : Term) :
    subTerm σ (.quot u t r e) = .quot u (subTerm σ t) (subTerm σ r) (subTerm σ e) := rfl
theorem subTerm_quotMk (σ : Nat → Term) (u : Level) (t r e v : Term) :
    subTerm σ (.quotMk u t r e v) = .quotMk u (subTerm σ t) (subTerm σ r) (subTerm σ e) (subTerm σ v) := rfl
theorem subTerm_quotRec (σ : Nat → Term) (u : Level) (t r e : Term) (ms : USort) (m o rp sc : Term) :
    subTerm σ (.quotRec u t r e ms m o rp sc) =
      .quotRec u (subTerm σ t) (subTerm σ r) (subTerm σ e) ms
        (subTerm σ m) (subTerm σ o) (subTerm σ rp) (subTerm σ sc) := by
  simp [subTerm, Term.mapTerm, mapSort_id]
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

theorem subTerm_id (t : Term) : subTerm Term.var t = t := by
  unfold subTerm
  rw [mapTerm_ext _ (fun i _ => .var i) 0 (fun i k => by simp [upSubN_id])]
  exact mapTerm_id_var 0 t

theorem renTerm_eq_subTerm (ρ : Nat → Nat) (t : Term) :
    renTerm ρ t = subTerm (fun i => .var (ρ i)) t := by
  unfold renTerm subTerm
  exact mapTerm_ext _ _ 0 (fun i k => by
    simp only [Nat.zero_add, upRenN_spec, upSubN_spec]
    split <;> simp [renTerm_var]) t

private theorem upRen_comp_upSub (ρ : Nat → Nat) (σ : Nat → Term) :
    upSub (fun i => renTerm ρ (σ i)) = fun i => renTerm (upRen ρ) (upSub σ i) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [upSub, renTerm_comp]
    exact renTerm_ext (fun _ => rfl) _

theorem renTerm_subTerm (ρ : Nat → Nat) (σ : Nat → Term) (t : Term) :
    renTerm ρ (subTerm σ t) = subTerm (fun i => renTerm ρ (σ i)) t := by
  induction t generalizing ρ σ with
  | var _ => rfl
  | const _ _ => simp [renTerm_const, subTerm_const]
  | sort _ => simp [renTerm_sort, subTerm_sort]
  | pi _ _ _ _ _ ih1 ih2 => simp [renTerm_pi, subTerm_pi, ih1, ih2, upRen_comp_upSub]
  | lam _ _ _ ih1 ih2 => simp [renTerm_lam, subTerm_lam, ih1, ih2, upRen_comp_upSub]
  | sigma _ _ _ _ _ ih1 ih2 => simp [renTerm_sigma, subTerm_sigma, ih1, ih2, upRen_comp_upSub]
  | unitRec _ _ _ _ ih1 ih2 ih3 => simp [renTerm_unitRec, subTerm_unitRec, ih1, ih2, ih3]
  | emptyRec _ _ _ ih1 ih2 => simp [renTerm_emptyRec, subTerm_emptyRec, ih1, ih2]
  | boolRec _ _ _ _ _ ih1 ih2 ih3 ih4 => simp [renTerm_boolRec, subTerm_boolRec, ih1, ih2, ih3, ih4]
  | wRec _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 => simp [renTerm_wRec, subTerm_wRec, ih1, ih2, ih3, ih4, ih5]
  | quotRec _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    simp [renTerm_quotRec, subTerm_quotRec, ih1, ih2, ih3, ih4, ih5, ih6, ih7]
  | obsEq _ _ _ _ ih1 ih2 ih3 => simp [renTerm_obsEq, subTerm_obsEq, ih1, ih2, ih3]
  | refl _ _ _ ih1 ih2 => simp [renTerm_refl, subTerm_refl, ih1, ih2]
  | substS _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    simp [renTerm_substS, subTerm_substS, ih1, ih2, ih3, ih4, ih5, ih6]
  | _ => simp [renTerm_ulift, subTerm_ulift, renTerm_uliftMk, subTerm_uliftMk,
      renTerm_uliftDown, subTerm_uliftDown, renTerm_app, subTerm_app, renTerm_pair, subTerm_pair,
      renTerm_fst, subTerm_fst, renTerm_snd, subTerm_snd, renTerm_unitS, subTerm_unitS,
      renTerm_ttS, subTerm_ttS, renTerm_emptyS, subTerm_emptyS, renTerm_exfalso, subTerm_exfalso,
      renTerm_unit, subTerm_unit, renTerm_tt, subTerm_tt, renTerm_empty, subTerm_empty,
      renTerm_bool, subTerm_bool, renTerm_btrue, subTerm_btrue, renTerm_bfalse, subTerm_bfalse,
      renTerm_wType, subTerm_wType, renTerm_sup, subTerm_sup, renTerm_quot, subTerm_quot,
      renTerm_quotMk, subTerm_quotMk, renTerm_cast, subTerm_cast, renTerm_castRefl, subTerm_castRefl, *]

private theorem upSub_comp_upRen (σ : Nat → Term) (ρ : Nat → Nat) :
    upSub (fun i => σ (ρ i)) = fun i => upSub σ (upRen ρ i) := by
  funext i; cases i <;> rfl

theorem subTerm_renTerm (σ : Nat → Term) (ρ : Nat → Nat) (t : Term) :
    subTerm σ (renTerm ρ t) = subTerm (fun i => σ (ρ i)) t := by
  induction t generalizing σ ρ with
  | var _ => rfl
  | const _ _ => simp [renTerm_const, subTerm_const]
  | sort _ => simp [renTerm_sort, subTerm_sort]
  | pi _ _ _ _ _ ih1 ih2 => simp [renTerm_pi, subTerm_pi, ih1, ih2, upSub_comp_upRen]
  | lam _ _ _ ih1 ih2 => simp [renTerm_lam, subTerm_lam, ih1, ih2, upSub_comp_upRen]
  | sigma _ _ _ _ _ ih1 ih2 => simp [renTerm_sigma, subTerm_sigma, ih1, ih2, upSub_comp_upRen]
  | unitRec _ _ _ _ ih1 ih2 ih3 => simp [renTerm_unitRec, subTerm_unitRec, ih1, ih2, ih3]
  | emptyRec _ _ _ ih1 ih2 => simp [renTerm_emptyRec, subTerm_emptyRec, ih1, ih2]
  | boolRec _ _ _ _ _ ih1 ih2 ih3 ih4 => simp [renTerm_boolRec, subTerm_boolRec, ih1, ih2, ih3, ih4]
  | wRec _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 => simp [renTerm_wRec, subTerm_wRec, ih1, ih2, ih3, ih4, ih5]
  | quotRec _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    simp [renTerm_quotRec, subTerm_quotRec, ih1, ih2, ih3, ih4, ih5, ih6, ih7]
  | obsEq _ _ _ _ ih1 ih2 ih3 => simp [renTerm_obsEq, subTerm_obsEq, ih1, ih2, ih3]
  | refl _ _ _ ih1 ih2 => simp [renTerm_refl, subTerm_refl, ih1, ih2]
  | substS _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    simp [renTerm_substS, subTerm_substS, ih1, ih2, ih3, ih4, ih5, ih6]
  | _ => simp [renTerm_ulift, subTerm_ulift, renTerm_uliftMk, subTerm_uliftMk,
      renTerm_uliftDown, subTerm_uliftDown, renTerm_app, subTerm_app, renTerm_pair, subTerm_pair,
      renTerm_fst, subTerm_fst, renTerm_snd, subTerm_snd, renTerm_unitS, subTerm_unitS,
      renTerm_ttS, subTerm_ttS, renTerm_emptyS, subTerm_emptyS, renTerm_exfalso, subTerm_exfalso,
      renTerm_unit, subTerm_unit, renTerm_tt, subTerm_tt, renTerm_empty, subTerm_empty,
      renTerm_bool, subTerm_bool, renTerm_btrue, subTerm_btrue, renTerm_bfalse, subTerm_bfalse,
      renTerm_wType, subTerm_wType, renTerm_sup, subTerm_sup, renTerm_quot, subTerm_quot,
      renTerm_quotMk, subTerm_quotMk, renTerm_cast, subTerm_cast, renTerm_castRefl, subTerm_castRefl, *]

private theorem upSub_comp (τ σ : Nat → Term) :
    upSub (fun i => subTerm τ (σ i)) = fun i => subTerm (upSub τ) (upSub σ i) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [upSub, renTerm_subTerm, subTerm_renTerm]

theorem subTerm_comp (τ σ : Nat → Term) (t : Term) :
    subTerm τ (subTerm σ t) = subTerm (fun i => subTerm τ (σ i)) t := by
  induction t generalizing τ σ with
  | var _ => rfl
  | const _ _ => simp [subTerm_const]
  | sort _ => simp [subTerm_sort]
  | pi _ _ _ _ _ ih1 ih2 => simp [subTerm_pi, ih1, ih2, upSub_comp]
  | lam _ _ _ ih1 ih2 => simp [subTerm_lam, ih1, ih2, upSub_comp]
  | sigma _ _ _ _ _ ih1 ih2 => simp [subTerm_sigma, ih1, ih2, upSub_comp]
  | unitRec _ _ _ _ ih1 ih2 ih3 => simp [subTerm_unitRec, ih1, ih2, ih3]
  | emptyRec _ _ _ ih1 ih2 => simp [subTerm_emptyRec, ih1, ih2]
  | boolRec _ _ _ _ _ ih1 ih2 ih3 ih4 => simp [subTerm_boolRec, ih1, ih2, ih3, ih4]
  | wRec _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 => simp [subTerm_wRec, ih1, ih2, ih3, ih4, ih5]
  | quotRec _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    simp [subTerm_quotRec, ih1, ih2, ih3, ih4, ih5, ih6, ih7]
  | obsEq _ _ _ _ ih1 ih2 ih3 => simp [subTerm_obsEq, ih1, ih2, ih3]
  | refl _ _ _ ih1 ih2 => simp [subTerm_refl, ih1, ih2]
  | substS _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    simp [subTerm_substS, ih1, ih2, ih3, ih4, ih5, ih6]
  | _ => simp [subTerm_ulift, subTerm_uliftMk, subTerm_uliftDown, subTerm_app, subTerm_pair,
      subTerm_fst, subTerm_snd, subTerm_unitS, subTerm_ttS, subTerm_emptyS, subTerm_exfalso,
      subTerm_unit, subTerm_tt, subTerm_empty, subTerm_bool, subTerm_btrue, subTerm_bfalse,
      subTerm_wType, subTerm_sup, subTerm_quot, subTerm_quotMk, subTerm_cast, subTerm_castRefl, *]

-- Exact bridge to `Term.shift` and `Term.subst`
def shiftRen (k c : Nat) (i : Nat) : Nat :=
  if i >= c then i + k else i

def substSub (ix : Nat) (val : Term) (i : Nat) : Term :=
  if i == ix then val
  else if i > ix then .var (i - 1)
  else .var i

theorem shift_eq_renTerm (k c : Nat) (t : Term) :
    t.shift k c = renTerm (shiftRen k c) t := by
  cases k with
  | zero =>
    simp only [Term.shift, beq_self_eq_true, ↓reduceIte]
    symm
    rw [renTerm_ext (ρ2 := id) (fun i => by simp [shiftRen])]
    exact renTerm_id t
  | succ k =>
    simp only [Term.shift, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
    unfold renTerm
    exact mapTerm_ext _ _ 0 (fun i d => by
      simp only [Nat.zero_add, upRenN_spec, shiftRen]
      by_cases hd : i < d
      · have hng : ¬ (i >= c + d) := by omega
        simp [hd, hng]
      · by_cases hge : i >= c + d
        · have hge' : i - d >= c := by omega
          simp only [hd, ↓reduceIte, hge, hge']
          exact congrArg Term.var (show (i + (k + 1) : Nat) = i - d + (k + 1) + d by omega)
        · have hge' : ¬ (i - d >= c) := by omega
          simp only [hd, ↓reduceIte, hge, hge']
          exact congrArg Term.var (show (i : Nat) = i - d + d by omega)) t

theorem subst_eq_subTerm (ix : Nat) (val t : Term) :
    t.subst ix val = subTerm (substSub ix val) t := by
  unfold Term.subst subTerm
  exact mapTerm_ext _ _ 0 (fun i d => by
    simp only [Nat.zero_add, upSubN_spec, substSub, shift_eq_renTerm]
    by_cases hd : i < d
    · have hne : (i == ix + d) = false := beq_false_of_ne (by omega)
      have hgt : ¬ (i > ix + d) := by omega
      simp [hd, hne, hgt]
    · simp only [hd, ↓reduceIte]
      by_cases heq : i = ix + d
      · subst heq
        have hsub : ix + d - d = ix := Nat.add_sub_cancel ix d
        simp only [beq_self_eq_true, ↓reduceIte, hsub]
        exact renTerm_ext (fun j => by simp [shiftRen]) val
      · have hne1 : (i == ix + d) = false := beq_false_of_ne heq
        have hne2 : (i - d == ix) = false := beq_false_of_ne (by omega)
        simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
        by_cases hgt : i > ix + d
        · have hgt2 : i - d > ix := by omega
          simp only [hgt, hgt2, ↓reduceIte, renTerm_var]
          exact congrArg Term.var (show (i - 1 : Nat) = i - d - 1 + d by omega)
        · have hgt2 : ¬ (i - d > ix) := by omega
          simp only [hgt, hgt2, ↓reduceIte, renTerm_var]
          exact congrArg Term.var (show (i : Nat) = i - d + d by omega)) t

theorem shift_zero (c : Nat) (t : Term) : t.shift 0 c = t := rfl

theorem shift_add (k1 k2 c : Nat) (t : Term) :
    (t.shift k1 c).shift k2 c = t.shift (k1 + k2) c := by
  simp only [shift_eq_renTerm, renTerm_comp]
  apply renTerm_ext; intro i
  simp only [Function.comp_apply, shiftRen]
  split <;> rename_i h
  · have h2 : i + k1 >= c := by omega
    simp only [h2, ↓reduceIte]; omega
  · simp

theorem subst_shift_cancel (ix : Nat) (t val : Term) :
    (t.shift 1 ix).subst ix val = t := by
  rw [shift_eq_renTerm, subst_eq_subTerm, subTerm_renTerm]
  rw [subTerm_ext (σ2 := Term.var) (fun i => by
    simp only [shiftRen, substSub]
    by_cases h : i >= ix
    · have hne : (i + 1 == ix) = false := beq_false_of_ne (by omega)
      have hgt : i + 1 > ix := by omega
      simp only [h, hne, hgt, ↓reduceIte, Bool.false_eq_true]
      exact congrArg Term.var (Nat.add_sub_cancel i 1)
    · have hne : (i == ix) = false := beq_false_of_ne (by omega)
      have hgt : ¬ (i > ix) := by omega
      simp [h, hne, hgt])]
  exact subTerm_id t

theorem renTerm_subst0 (ρ : Nat → Nat) (t a : Term) :
    renTerm ρ (t.subst 0 a) = (renTerm (upRen ρ) t).subst 0 (renTerm ρ a) := by
  simp only [subst_eq_subTerm, renTerm_subTerm, subTerm_renTerm]
  apply subTerm_ext; intro i
  cases i with
  | zero => simp [upRen, substSub]
  | succ i => simp [upRen, substSub, renTerm_var]

theorem subTerm_subst0 (σ : Nat → Term) (t a : Term) :
    subTerm σ (t.subst 0 a) = (subTerm (upSub σ) t).subst 0 (subTerm σ a) := by
  simp only [subst_eq_subTerm, subTerm_comp]
  apply subTerm_ext; intro i
  cases i with
  | zero => simp [upSub, substSub, subTerm_var]
  | succ i =>
    simp only [upSub, substSub, subTerm_renTerm]
    change σ i = subTerm (fun j => substSub 0 (subTerm σ a) (j + 1)) (σ i)
    symm
    rw [subTerm_ext (σ2 := Term.var) (fun j => by simp [substSub])]
    exact subTerm_id (σ i)

theorem subTerm_shift (σ : Nat → Term) (k : Nat) (t : Term) :
    subTerm (upSubN k σ) (t.shift k 0) = (subTerm σ t).shift k 0 := by
  simp only [shift_eq_renTerm, subTerm_renTerm, renTerm_subTerm]
  apply subTerm_ext; intro i
  simp only [shiftRen, Nat.zero_le, ↓reduceIte, upSubN_spec]
  have h1 : ¬ (i + k < k) := by omega
  have h2 : i + k - k = i := Nat.add_sub_cancel i k
  simp only [h1, ↓reduceIte, h2]
  exact renTerm_ext (fun j => by simp [shiftRen]) _

theorem subTerm_shift_c1 (σ : Nat → Term) (k : Nat) (t : Term) :
    subTerm (upSub (upSubN k σ)) (t.shift k 1) = (subTerm (upSub σ) t).shift k 1 := by
  simp only [shift_eq_renTerm, subTerm_renTerm, renTerm_subTerm]
  apply subTerm_ext; intro i
  cases i with
  | zero => simp [shiftRen, upSub, renTerm_var]
  | succ i =>
    simp only [shiftRen, show i + 1 >= 1 by omega, ↓reduceIte, upSub]
    have h1 : i + 1 + k = (i + k) + 1 := by omega
    rw [h1]
    simp only [upSubN_spec]
    have h2 : ¬ (i + k < k) := by omega
    have h3 : i + k - k = i := Nat.add_sub_cancel i k
    simp only [h2, ↓reduceIte, h3, renTerm_comp]
    exact renTerm_ext (fun j => by simp [Function.comp_apply, shiftRen]; omega) _

theorem renTerm_shift (ρ : Nat → Nat) (k : Nat) (t : Term) :
    renTerm (upRenN k ρ) (t.shift k 0) = (renTerm ρ t).shift k 0 := by
  simp only [shift_eq_renTerm, renTerm_comp]
  apply renTerm_ext; intro i
  simp only [Function.comp_apply, shiftRen, Nat.zero_le, ↓reduceIte, upRenN_spec]
  have h1 : ¬ (i + k < k) := by omega
  have h2 : i + k - k = i := Nat.add_sub_cancel i k
  simp [h1, h2]

theorem renTerm_shift_c1 (ρ : Nat → Nat) (k : Nat) (t : Term) :
    renTerm (upRen (upRenN k ρ)) (t.shift k 1) = (renTerm (upRen ρ) t).shift k 1 := by
  simp only [shift_eq_renTerm, renTerm_comp]
  apply renTerm_ext; intro i
  cases i with
  | zero => simp [shiftRen, upRen]
  | succ i =>
    simp only [Function.comp_apply, shiftRen, show i + 1 >= 1 by omega, ↓reduceIte, upRen]
    have h1 : i + 1 + k = (i + k) + 1 := by omega
    rw [h1]
    simp only [upRenN_spec]
    have h2 : ¬ (i + k < k) := by omega
    have h3 : i + k - k = i := Nat.add_sub_cancel i k
    simp [h2, h3]; omega

-- Convenience shift-commutation lemmas for `upSub`
private theorem subTerm_up1_sh1 (σ : Nat → Term) (t : Term) :
    subTerm (upSub σ) (t.shift 1 0) = (subTerm σ t).shift 1 0 := subTerm_shift σ 1 t
private theorem subTerm_up2_sh2 (σ : Nat → Term) (t : Term) :
    subTerm (upSub (upSub σ)) (t.shift 2 0) = (subTerm σ t).shift 2 0 := subTerm_shift σ 2 t
private theorem subTerm_up3_sh3 (σ : Nat → Term) (t : Term) :
    subTerm (upSub (upSub (upSub σ))) (t.shift 3 0) = (subTerm σ t).shift 3 0 := subTerm_shift σ 3 t
private theorem subTerm_up2_sh1_c1 (σ : Nat → Term) (t : Term) :
    subTerm (upSub (upSub σ)) (t.shift 1 1) = (subTerm (upSub σ) t).shift 1 1 := subTerm_shift_c1 σ 1 t
private theorem subTerm_up3_sh2_c1 (σ : Nat → Term) (t : Term) :
    subTerm (upSub (upSub (upSub σ))) (t.shift 2 1) = (subTerm (upSub σ) t).shift 2 1 := subTerm_shift_c1 σ 2 t

-- Commutation of `subTerm` with all canonical OTT RHS builders
theorem subTerm_andS (σ : Nat → Term) (p q : Term) :
    subTerm σ (Term.andS p q) = Term.andS (subTerm σ p) (subTerm σ q) := by
  unfold Term.andS; rw [subTerm_sigma, subTerm_up1_sh1]

theorem subTerm_impS (σ : Nat → Term) (p q : Term) :
    subTerm σ (Term.impS p q) = Term.impS (subTerm σ p) (subTerm σ q) := by
  unfold Term.impS; rw [subTerm_pi, subTerm_up1_sh1]

theorem subTerm_transportSort (σ : Nat → Term) (s : USort) (f t e v : Term) :
    subTerm σ (Term.transportSort s f t e v) =
      Term.transportSort s (subTerm σ f) (subTerm σ t) (subTerm σ e) (subTerm σ v) := by
  cases s <;> rfl

theorem subTerm_obsCongFam (σ : Nat → Term) (ds cs : USort) (A B a1 a2 e : Term) :
    subTerm σ (Term.obsCongFam ds cs A B a1 a2 e) =
      Term.obsCongFam ds cs (subTerm σ A) (subTerm (upSub σ) B) (subTerm σ a1) (subTerm σ a2) (subTerm σ e) := by
  unfold Term.obsCongFam
  simp only [subTerm_substS, subTerm_lam, subTerm_obsEq, subTerm_sort, subTerm_refl,
    subTerm_up1_sh1, subTerm_subst0]

theorem subTerm_obsEqPiValRHS (σ : Nat → Term) (nm : String) (ds cs : USort) (A B f g : Term) :
    subTerm σ (Term.obsEqPiValRHS nm ds cs A B f g) =
      Term.obsEqPiValRHS nm ds cs (subTerm σ A) (subTerm (upSub σ) B) (subTerm σ f) (subTerm σ g) := by
  unfold Term.obsEqPiValRHS
  simp only [subTerm_pi, subTerm_obsEq, subTerm_app, subTerm_var, upSub, subTerm_up1_sh1]

theorem subTerm_obsEqSigmaValRHS (σ : Nat → Term) (fs ss : USort) (A B p q : Term) :
    subTerm σ (Term.obsEqSigmaValRHS fs ss A B p q) =
      Term.obsEqSigmaValRHS fs ss (subTerm σ A) (subTerm (upSub σ) B) (subTerm σ p) (subTerm σ q) := by
  unfold Term.obsEqSigmaValRHS
  cases ss with
  | sprop => simp only [subTerm_obsEq, subTerm_fst]
  | type su =>
    simp only [subTerm_sigma, subTerm_obsEq, subTerm_cast, subTerm_obsCongFam, subTerm_var, upSub,
      subTerm_up1_sh1, subTerm_up2_sh1_c1, subTerm_subst0, subTerm_fst, subTerm_snd]

theorem subTerm_obsEqWValRHS (σ : Nat → Term) (u : Level) (A B a1 f1 a2 f2 : Term) :
    subTerm σ (Term.obsEqWValRHS u A B a1 f1 a2 f2) =
      Term.obsEqWValRHS u (subTerm σ A) (subTerm σ B)
        (subTerm σ a1) (subTerm σ f1) (subTerm σ a2) (subTerm σ f2) := by
  unfold Term.obsEqWValRHS
  simp only [subTerm_sigma, subTerm_obsEq, subTerm_pi, subTerm_app, subTerm_cast,
    subTerm_var, upSub, subTerm_up2_sh2, subTerm_up1_sh1, subTerm_wType, subTerm_obsCongFam]

theorem subTerm_obsEqPiTyRHS (σ : Nat → Term) (ds cs : USort) (A1 B1 A2 B2 : Term) :
    subTerm σ (Term.obsEqPiTyRHS ds cs A1 B1 A2 B2) =
      Term.obsEqPiTyRHS ds cs (subTerm σ A1) (subTerm (upSub σ) B1) (subTerm σ A2) (subTerm (upSub σ) B2) := by
  unfold Term.obsEqPiTyRHS
  simp only [subTerm_sigma, subTerm_obsEq, subTerm_sort, subTerm_pi, subTerm_subst0,
    subTerm_transportSort, subTerm_up3_sh2_c1, subTerm_up2_sh1_c1, subTerm_up2_sh2, subTerm_up1_sh1,
    subTerm_var, upSub, renTerm_var]

theorem subTerm_obsEqSigmaTyRHS (σ : Nat → Term) (fs ss : USort) (A1 B1 A2 B2 : Term) :
    subTerm σ (Term.obsEqSigmaTyRHS fs ss A1 B1 A2 B2) =
      Term.obsEqSigmaTyRHS fs ss (subTerm σ A1) (subTerm (upSub σ) B1) (subTerm σ A2) (subTerm (upSub σ) B2) := by
  unfold Term.obsEqSigmaTyRHS
  simp only [subTerm_sigma, subTerm_obsEq, subTerm_sort, subTerm_pi, subTerm_subst0,
    subTerm_transportSort, subTerm_up3_sh2_c1, subTerm_up2_sh1_c1, subTerm_up2_sh2, subTerm_up1_sh1,
    subTerm_var, upSub, renTerm_var]

theorem subTerm_obsEqWTyRHS (σ : Nat → Term) (u1 : Level) (A1 B1 A2 B2 : Term) :
    subTerm σ (Term.obsEqWTyRHS u1 A1 B1 A2 B2) =
      Term.obsEqWTyRHS u1 (subTerm σ A1) (subTerm σ B1) (subTerm σ A2) (subTerm σ B2) := by
  unfold Term.obsEqWTyRHS
  simp only [subTerm_sigma, subTerm_obsEq, subTerm_sort, subTerm_pi, subTerm_app, subTerm_cast,
    subTerm_up2_sh2, subTerm_up1_sh1, subTerm_var, upSub, renTerm_var]

theorem subTerm_obsEqQuotTyRHS (σ : Nat → Term) (u1 : Level) (A1 R1 A2 R2 : Term) :
    subTerm σ (Term.obsEqQuotTyRHS u1 A1 R1 A2 R2) =
      Term.obsEqQuotTyRHS u1 (subTerm σ A1) (subTerm σ R1) (subTerm σ A2) (subTerm σ R2) := by
  unfold Term.obsEqQuotTyRHS
  simp only [subTerm_sigma, subTerm_obsEq, subTerm_sort, subTerm_pi, subTerm_app, subTerm_cast,
    subTerm_up3_sh3, subTerm_up2_sh2, subTerm_up1_sh1, subTerm_var, upSub, renTerm_var]

theorem subTerm_castPiRHS (σ : Nat → Term) (nm : String) (ds cs : USort) (A1 B1 A2 B2 eq f : Term) :
    subTerm σ (Term.castPiRHS nm ds cs A1 B1 A2 B2 eq f) =
      Term.castPiRHS nm ds cs (subTerm σ A1) (subTerm (upSub σ) B1)
        (subTerm σ A2) (subTerm (upSub σ) B2) (subTerm σ eq) (subTerm σ f) := by
  unfold Term.castPiRHS
  simp only [subTerm_lam, subTerm_transportSort, subTerm_app, subTerm_fst, subTerm_snd,
    subTerm_subst0, subTerm_up2_sh1_c1, subTerm_up1_sh1, subTerm_var, upSub]

theorem subTerm_castSigmaRHS (σ : Nat → Term) (nm : String) (fs ss : USort) (A1 B1 A2 B2 eq p : Term) :
    subTerm σ (Term.castSigmaRHS nm fs ss A1 B1 A2 B2 eq p) =
      Term.castSigmaRHS nm fs ss (subTerm σ A1) (subTerm (upSub σ) B1)
        (subTerm σ A2) (subTerm (upSub σ) B2) (subTerm σ eq) (subTerm σ p) := by
  unfold Term.castSigmaRHS
  simp only [subTerm_pair, subTerm_sigma, subTerm_transportSort, subTerm_app,
    subTerm_fst, subTerm_snd, subTerm_subst0]

theorem subTerm_castWRHS (σ : Nat → Term) (u u1 u2 : Level) (A1 B1 A2 B2 eq a f : Term) :
    subTerm σ (Term.castWRHS u u1 u2 A1 B1 A2 B2 eq a f) =
      Term.castWRHS u u1 u2 (subTerm σ A1) (subTerm σ B1) (subTerm σ A2) (subTerm σ B2)
        (subTerm σ eq) (subTerm σ a) (subTerm σ f) := by
  unfold Term.castWRHS
  simp only [subTerm_sup, subTerm_lam, subTerm_app, subTerm_cast, subTerm_wType,
    subTerm_fst, subTerm_snd, subTerm_up1_sh1, subTerm_var, upSub]

theorem subTerm_castQuotRHS (σ : Nat → Term) (u1 u2 : Level) (A1 A2 R2 E2 eq a : Term) :
    subTerm σ (Term.castQuotRHS u1 u2 A1 A2 R2 E2 eq a) =
      Term.castQuotRHS u1 u2 (subTerm σ A1) (subTerm σ A2) (subTerm σ R2) (subTerm σ E2)
        (subTerm σ eq) (subTerm σ a) := by
  unfold Term.castQuotRHS
  simp only [subTerm_quotMk, subTerm_cast, subTerm_fst]

theorem subTerm_wRecSupRHS (σ : Nat → Term) (u : Level) (A B : Term) (ms : USort) (m st a f : Term) :
    subTerm σ (Term.wRecSupRHS u A B ms m st a f) =
      Term.wRecSupRHS u (subTerm σ A) (subTerm σ B) ms
        (subTerm σ m) (subTerm σ st) (subTerm σ a) (subTerm σ f) := by
  unfold Term.wRecSupRHS
  simp only [subTerm_app, subTerm_lam, subTerm_wRec, subTerm_up1_sh1, subTerm_var, upSub]

theorem subTerm_typeHeadTag? (σ : Nat → Term) {t : Term} {tag : Term.TypeHeadTag}
    (h : Term.typeHeadTag? t = some tag) :
    Term.typeHeadTag? (subTerm σ t) = some tag := by
  cases t <;> simp [Term.typeHeadTag?, subTerm_sort, subTerm_ulift, subTerm_pi, subTerm_sigma,
    subTerm_unit, subTerm_empty, subTerm_bool, subTerm_wType, subTerm_quot] at h ⊢
  all_goals exact h

-- ==================== 2. Stability of `ParRed env` under Parallel Substitution ====================

/-- A global environment is closed when every `defDecl` body is invariant under term substitution
    (holds trivially for `Env.empty` and for every `WfEnv`). -/
def ClosedEnv (env : Env) : Prop :=
  ∀ n ups ty body isThm isNc,
    env.lookup n = some (.defDecl ups ty body isThm isNc) →
    ∀ (ls : List Level) (σ : Nat → Term),
      subTerm σ (body.substLevels (Env.levelMap ups ls)) = body.substLevels (Env.levelMap ups ls)

theorem closedEnv_empty : ClosedEnv Env.empty := by
  intro n ups ty body isThm isNc h; simp [Env.empty, Env.lookup] at h

/-- Parallel reduction of substitution environments. -/
def ParRedSub (env : Env) (σ1 σ2 : Nat → Term) : Prop :=
  ∀ i, ParRed env (σ1 i) (σ2 i)

theorem parRedSub_refl (env : Env) (σ : Nat → Term) : ParRedSub env σ σ :=
  fun i => parRed_refl env (σ i)

theorem parRed_ren {env : Env} (hclosed : ClosedEnv env) (ρ : Nat → Nat) {t t' : Term}
    (h : ParRed env t t') : ParRed env (renTerm ρ t) (renTerm ρ t') := by
  induction h generalizing ρ with
  | var i => exact .var (ρ i)
  | const n ls => rw [renTerm_const]; exact .const n ls
  | delta hlu hlen =>
    rw [renTerm_const, renTerm_eq_subTerm, hclosed _ _ _ _ _ _ hlu _ _]
    exact .delta hlu hlen
  | sort s => rw [renTerm_sort]; exact .sort s
  | ulift _ ih => exact .ulift (ih ρ)
  | uliftMk _ _ ih1 ih2 => exact .uliftMk (ih1 ρ) (ih2 ρ)
  | uliftDown _ _ ih1 ih2 => exact .uliftDown (ih1 ρ) (ih2 ρ)
  | betaULift _ ih => exact .betaULift (ih ρ)
  | pi _ _ ih1 ih2 => rw [renTerm_pi, renTerm_pi]; exact .pi (ih1 ρ) (ih2 (upRen ρ))
  | lam _ _ ih1 ih2 => rw [renTerm_lam, renTerm_lam]; exact .lam (ih1 ρ) (ih2 (upRen ρ))
  | app _ _ ih1 ih2 => exact .app (ih1 ρ) (ih2 ρ)
  | betaPi _ _ ih1 ih2 =>
    rw [renTerm_app, renTerm_lam, renTerm_subst0]
    exact .betaPi (ih1 (upRen ρ)) (ih2 ρ)
  | sigma _ _ ih1 ih2 => rw [renTerm_sigma, renTerm_sigma]; exact .sigma (ih1 ρ) (ih2 (upRen ρ))
  | pair _ _ _ ih1 ih2 ih3 => exact .pair (ih1 ρ) (ih2 ρ) (ih3 ρ)
  | fst _ ih => exact .fst (ih ρ)
  | betaFst _ ih => exact .betaFst (ih ρ)
  | snd _ ih => exact .snd (ih ρ)
  | betaSnd _ ih => exact .betaSnd (ih ρ)
  | unitS => exact .unitS
  | ttS => exact .ttS
  | emptyS => exact .emptyS
  | exfalso _ _ ih1 ih2 => exact .exfalso (ih1 ρ) (ih2 ρ)
  | unit => exact .unit
  | tt => exact .tt
  | unitRec _ _ _ ih1 ih2 ih3 => exact .unitRec (ih1 ρ) (ih2 ρ) (ih3 ρ)
  | betaUnitRec _ ih => exact .betaUnitRec (ih ρ)
  | empty => exact .empty
  | emptyRec _ _ ih1 ih2 => exact .emptyRec (ih1 ρ) (ih2 ρ)
  | bool => exact .bool
  | btrue => exact .btrue
  | bfalse => exact .bfalse
  | boolRec _ _ _ _ ih1 ih2 ih3 ih4 => exact .boolRec (ih1 ρ) (ih2 ρ) (ih3 ρ) (ih4 ρ)
  | betaBoolTrue _ ih => exact .betaBoolTrue (ih ρ)
  | betaBoolFalse _ ih => exact .betaBoolFalse (ih ρ)
  | wType _ _ ih1 ih2 => exact .wType (ih1 ρ) (ih2 ρ)
  | sup _ _ _ _ ih1 ih2 ih3 ih4 => exact .sup (ih1 ρ) (ih2 ρ) (ih3 ρ) (ih4 ρ)
  | wRec _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 => exact .wRec (ih1 ρ) (ih2 ρ) (ih3 ρ) (ih4 ρ) (ih5 ρ)
  | betaWRec _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    rw [renTerm_wRec, renTerm_sup, renTerm_eq_subTerm (t := Term.wRecSupRHS ..), subTerm_wRecSupRHS]
    simp only [← renTerm_eq_subTerm]
    exact .betaWRec (ih1 ρ) (ih2 ρ) (ih3 ρ) (ih4 ρ) (ih5 ρ) (ih6 ρ)
  | quot _ _ _ ih1 ih2 ih3 => exact .quot (ih1 ρ) (ih2 ρ) (ih3 ρ)
  | quotMk _ _ _ _ ih1 ih2 ih3 ih4 => exact .quotMk (ih1 ρ) (ih2 ρ) (ih3 ρ) (ih4 ρ)
  | quotRec _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact .quotRec (ih1 ρ) (ih2 ρ) (ih3 ρ) (ih4 ρ) (ih5 ρ) (ih6 ρ) (ih7 ρ)
  | betaQuotRec _ _ ih1 ih2 => exact .betaQuotRec (ih1 ρ) (ih2 ρ)
  | obsEq _ _ _ ih1 ih2 ih3 => rw [renTerm_obsEq, renTerm_obsEq]; exact .obsEq (ih1 ρ) (ih2 ρ) (ih3 ρ)
  | obsEqSProp _ _ _ => rw [renTerm_obsEq]; exact .obsEqSProp _ _ _
  | obsEqPropExt hu _ _ ih1 ih2 =>
    rw [renTerm_obsEq, renTerm_sort, renTerm_eq_subTerm (t := Term.andS ..), subTerm_andS, subTerm_impS, subTerm_impS]
    simp only [← renTerm_eq_subTerm]
    exact .obsEqPropExt hu (ih1 ρ) (ih2 ρ)
  | obsEqULiftVal _ _ _ ih1 ih2 ih3 =>
    rw [renTerm_obsEq, renTerm_ulift, renTerm_obsEq, renTerm_uliftDown, renTerm_uliftDown]
    exact .obsEqULiftVal (ih1 ρ) (ih2 ρ) (ih3 ρ)
  | obsEqPiVal hcs _ _ _ _ ih1 ih2 ih3 ih4 =>
    have hup : upSub (fun i => Term.var (ρ i)) = fun i => Term.var (upRen ρ i) := by
      funext i; cases i <;> rfl
    rw [renTerm_obsEq, renTerm_pi, renTerm_eq_subTerm (t := Term.obsEqPiValRHS ..), subTerm_obsEqPiValRHS, hup]
    simp only [← renTerm_eq_subTerm]
    exact .obsEqPiVal hcs (ih1 ρ) (ih2 (upRen ρ)) (ih3 ρ) (ih4 ρ)
  | obsEqSigmaVal hfs _ _ _ _ ih1 ih2 ih3 ih4 =>
    have hup : upSub (fun i => Term.var (ρ i)) = fun i => Term.var (upRen ρ i) := by
      funext i; cases i <;> rfl
    rw [renTerm_obsEq, renTerm_sigma, renTerm_eq_subTerm (t := Term.obsEqSigmaValRHS ..), subTerm_obsEqSigmaValRHS, hup]
    simp only [← renTerm_eq_subTerm]
    exact .obsEqSigmaVal hfs (ih1 ρ) (ih2 (upRen ρ)) (ih3 ρ) (ih4 ρ)
  | obsEqUnitVal _ _ => rw [renTerm_obsEq]; exact .obsEqUnitVal _ _
  | obsEqEmptyVal _ _ => rw [renTerm_obsEq]; exact .obsEqEmptyVal _ _
  | obsEqBoolTT => rw [renTerm_obsEq]; exact .obsEqBoolTT
  | obsEqBoolFF => rw [renTerm_obsEq]; exact .obsEqBoolFF
  | obsEqBoolTF => rw [renTerm_obsEq]; exact .obsEqBoolTF
  | obsEqBoolFT => rw [renTerm_obsEq]; exact .obsEqBoolFT
  | obsEqWVal _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    rw [renTerm_obsEq, renTerm_wType, renTerm_sup, renTerm_sup,
        renTerm_eq_subTerm (t := Term.obsEqWValRHS ..), subTerm_obsEqWValRHS]
    simp only [← renTerm_eq_subTerm]
    exact .obsEqWVal (ih1 ρ) (ih2 ρ) (ih3 ρ) (ih4 ρ) (ih5 ρ) (ih6 ρ)
  | obsEqQuotVal _ _ _ ih1 ih2 ih3 => rw [renTerm_obsEq]; exact .obsEqQuotVal (ih1 ρ) (ih2 ρ) (ih3 ρ)
  | obsEqSortEq hlu hd => rw [renTerm_obsEq, renTerm_sort, renTerm_sort, renTerm_sort]; exact .obsEqSortEq hlu hd
  | obsEqSortDisj hlu hd => rw [renTerm_obsEq, renTerm_sort, renTerm_sort, renTerm_sort]; exact .obsEqSortDisj hlu hd
  | obsEqUnitTy hlu => rw [renTerm_obsEq, renTerm_sort]; exact .obsEqUnitTy hlu
  | obsEqEmptyTy hlu => rw [renTerm_obsEq, renTerm_sort]; exact .obsEqEmptyTy hlu
  | obsEqBoolTy hlu => rw [renTerm_obsEq, renTerm_sort]; exact .obsEqBoolTy hlu
  | obsEqULiftTyEq hlu hu hv _ _ ih1 ih2 =>
    rw [renTerm_obsEq, renTerm_sort, renTerm_obsEq, renTerm_sort]
    exact .obsEqULiftTyEq hlu hu hv (ih1 ρ) (ih2 ρ)
  | obsEqULiftTyDisj hlu hd => rw [renTerm_obsEq, renTerm_sort]; exact .obsEqULiftTyDisj hlu hd
  | obsEqPiTyEq hlu hd hc _ _ _ _ ih1 ih2 ih3 ih4 =>
    have hup : upSub (fun i => Term.var (ρ i)) = fun i => Term.var (upRen ρ i) := by
      funext i; cases i <;> rfl
    rw [renTerm_obsEq, renTerm_sort, renTerm_pi, renTerm_pi,
        renTerm_eq_subTerm (t := Term.obsEqPiTyRHS ..), subTerm_obsEqPiTyRHS, hup]
    simp only [← renTerm_eq_subTerm]
    exact .obsEqPiTyEq hlu hd hc (ih1 ρ) (ih2 (upRen ρ)) (ih3 ρ) (ih4 (upRen ρ))
  | obsEqPiTyDisj hlu hd => rw [renTerm_obsEq, renTerm_sort, renTerm_pi, renTerm_pi]; exact .obsEqPiTyDisj hlu hd
  | obsEqSigmaTyEq hlu hf hs _ _ _ _ ih1 ih2 ih3 ih4 =>
    have hup : upSub (fun i => Term.var (ρ i)) = fun i => Term.var (upRen ρ i) := by
      funext i; cases i <;> rfl
    rw [renTerm_obsEq, renTerm_sort, renTerm_sigma, renTerm_sigma,
        renTerm_eq_subTerm (t := Term.obsEqSigmaTyRHS ..), subTerm_obsEqSigmaTyRHS, hup]
    simp only [← renTerm_eq_subTerm]
    exact .obsEqSigmaTyEq hlu hf hs (ih1 ρ) (ih2 (upRen ρ)) (ih3 ρ) (ih4 (upRen ρ))
  | obsEqSigmaTyDisj hlu hd => rw [renTerm_obsEq, renTerm_sort, renTerm_sigma, renTerm_sigma]; exact .obsEqSigmaTyDisj hlu hd
  | obsEqWTyEq hlu hu _ _ _ _ ih1 ih2 ih3 ih4 =>
    rw [renTerm_obsEq, renTerm_sort, renTerm_wType, renTerm_wType,
        renTerm_eq_subTerm (t := Term.obsEqWTyRHS ..), subTerm_obsEqWTyRHS]
    simp only [← renTerm_eq_subTerm]
    exact .obsEqWTyEq hlu hu (ih1 ρ) (ih2 ρ) (ih3 ρ) (ih4 ρ)
  | obsEqWTyDisj hlu hd => rw [renTerm_obsEq, renTerm_sort]; exact .obsEqWTyDisj hlu hd
  | obsEqQuotTyEq hlu hu _ _ _ _ ih1 ih2 ih3 ih4 =>
    rw [renTerm_obsEq, renTerm_sort, renTerm_quot, renTerm_quot,
        renTerm_eq_subTerm (t := Term.obsEqQuotTyRHS ..), subTerm_obsEqQuotTyRHS]
    simp only [← renTerm_eq_subTerm]
    exact .obsEqQuotTyEq hlu hu (ih1 ρ) (ih2 ρ) (ih3 ρ) (ih4 ρ)
  | obsEqQuotTyDisj hlu hd => rw [renTerm_obsEq, renTerm_sort]; exact .obsEqQuotTyDisj hlu hd
  | obsEqTyDisj hlu ht1 ht2 hne =>
    rw [renTerm_obsEq, renTerm_sort, renTerm_emptyS]
    simp only [renTerm_eq_subTerm]
    exact .obsEqTyDisj hlu (subTerm_typeHeadTag? _ ht1) (subTerm_typeHeadTag? _ ht2) hne
  | refl _ _ ih1 ih2 => rw [renTerm_refl, renTerm_refl]; exact .refl (ih1 ρ) (ih2 ρ)
  | substS _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    rw [renTerm_substS, renTerm_substS]; exact .substS (ih1 ρ) (ih2 ρ) (ih3 ρ) (ih4 ρ) (ih5 ρ) (ih6 ρ)
  | cast _ _ _ _ ih1 ih2 ih3 ih4 => exact .cast (ih1 ρ) (ih2 ρ) (ih3 ρ) (ih4 ρ)
  | castSort hs _ ih => rw [renTerm_cast, renTerm_sort, renTerm_sort]; exact .castSort hs (ih ρ)
  | castUnit _ ih => exact .castUnit (ih ρ)
  | castEmpty _ ih => exact .castEmpty (ih ρ)
  | castBool _ ih => exact .castBool (ih ρ)
  | castULift hu hv _ _ _ _ ih1 ih2 ih3 ih4 => exact .castULift hu hv (ih1 ρ) (ih2 ρ) (ih3 ρ) (ih4 ρ)
  | castPi hd hc _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    have hup : upSub (fun i => Term.var (ρ i)) = fun i => Term.var (upRen ρ i) := by
      funext i; cases i <;> rfl
    rw [renTerm_cast, renTerm_pi, renTerm_pi, renTerm_eq_subTerm (t := Term.castPiRHS ..), subTerm_castPiRHS, hup]
    simp only [← renTerm_eq_subTerm]
    exact .castPi hd hc (ih1 ρ) (ih2 (upRen ρ)) (ih3 ρ) (ih4 (upRen ρ)) (ih5 ρ) (ih6 ρ)
  | castSigma hf hs _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    have hup : upSub (fun i => Term.var (ρ i)) = fun i => Term.var (upRen ρ i) := by
      funext i; cases i <;> rfl
    rw [renTerm_cast, renTerm_sigma, renTerm_sigma, renTerm_eq_subTerm (t := Term.castSigmaRHS ..), subTerm_castSigmaRHS, hup]
    simp only [← renTerm_eq_subTerm]
    exact .castSigma hf hs (ih1 ρ) (ih2 (upRen ρ)) (ih3 ρ) (ih4 (upRen ρ)) (ih5 ρ) (ih6 ρ)
  | castW hu _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    rw [renTerm_cast, renTerm_wType, renTerm_wType, renTerm_sup,
        renTerm_eq_subTerm (t := Term.castWRHS ..), subTerm_castWRHS]
    simp only [← renTerm_eq_subTerm]
    exact .castW hu (ih1 ρ) (ih2 ρ) (ih3 ρ) (ih4 ρ) (ih5 ρ) (ih6 ρ) (ih7 ρ)
  | castQuot hu _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    rw [renTerm_cast, renTerm_quot, renTerm_quot, renTerm_quotMk,
        renTerm_eq_subTerm (t := Term.castQuotRHS ..), subTerm_castQuotRHS]
    simp only [← renTerm_eq_subTerm]
    exact .castQuot hu (ih1 ρ) (ih2 ρ) (ih3 ρ) (ih4 ρ) (ih5 ρ) (ih6 ρ)
  | castRefl _ _ _ ih1 ih2 ih3 => exact .castRefl (ih1 ρ) (ih2 ρ) (ih3 ρ)

theorem parRedSub_up {env : Env} (hclosed : ClosedEnv env) {σ1 σ2 : Nat → Term}
    (h : ParRedSub env σ1 σ2) : ParRedSub env (upSub σ1) (upSub σ2) := by
  intro i
  cases i with
  | zero => exact .var 0
  | succ i => exact parRed_ren hclosed (· + 1) (h i)

/-- **Parallel Substitution Stability of `ParRed env`**:
    if `t ⇉ t'` and `σ1 ⇉ σ2`, then `subTerm σ1 t ⇉ subTerm σ2 t'`. -/
theorem parRed_sub {env : Env} (hclosed : ClosedEnv env) {t t' : Term} (ht : ParRed env t t') :
    ∀ {σ1 σ2 : Nat → Term}, ParRedSub env σ1 σ2 → ParRed env (subTerm σ1 t) (subTerm σ2 t') := by
  induction ht with
  | var i => intro σ1 σ2 hσ; exact hσ i
  | const n ls => intro σ1 σ2 _; rw [subTerm_const, subTerm_const]; exact .const n ls
  | delta hlu hlen =>
    intro σ1 σ2 _
    rw [subTerm_const, hclosed _ _ _ _ _ _ hlu _ _]
    exact .delta hlu hlen
  | sort s => intro σ1 σ2 _; rw [subTerm_sort, subTerm_sort]; exact .sort s
  | ulift _ ih => intro σ1 σ2 hσ; exact .ulift (ih hσ)
  | uliftMk _ _ ih1 ih2 => intro σ1 σ2 hσ; exact .uliftMk (ih1 hσ) (ih2 hσ)
  | uliftDown _ _ ih1 ih2 => intro σ1 σ2 hσ; exact .uliftDown (ih1 hσ) (ih2 hσ)
  | betaULift _ ih => intro σ1 σ2 hσ; exact .betaULift (ih hσ)
  | pi _ _ ih1 ih2 =>
    intro σ1 σ2 hσ; rw [subTerm_pi, subTerm_pi]; exact .pi (ih1 hσ) (ih2 (parRedSub_up hclosed hσ))
  | lam _ _ ih1 ih2 =>
    intro σ1 σ2 hσ; rw [subTerm_lam, subTerm_lam]; exact .lam (ih1 hσ) (ih2 (parRedSub_up hclosed hσ))
  | app _ _ ih1 ih2 => intro σ1 σ2 hσ; exact .app (ih1 hσ) (ih2 hσ)
  | betaPi _ _ ih1 ih2 =>
    intro σ1 σ2 hσ
    rw [subTerm_app, subTerm_lam, subTerm_subst0]
    exact .betaPi (ih1 (parRedSub_up hclosed hσ)) (ih2 hσ)
  | sigma _ _ ih1 ih2 =>
    intro σ1 σ2 hσ; rw [subTerm_sigma, subTerm_sigma]; exact .sigma (ih1 hσ) (ih2 (parRedSub_up hclosed hσ))
  | pair _ _ _ ih1 ih2 ih3 => intro σ1 σ2 hσ; exact .pair (ih1 hσ) (ih2 hσ) (ih3 hσ)
  | fst _ ih => intro σ1 σ2 hσ; exact .fst (ih hσ)
  | betaFst _ ih => intro σ1 σ2 hσ; exact .betaFst (ih hσ)
  | snd _ ih => intro σ1 σ2 hσ; exact .snd (ih hσ)
  | betaSnd _ ih => intro σ1 σ2 hσ; exact .betaSnd (ih hσ)
  | unitS => intro _ _ _; exact .unitS
  | ttS => intro _ _ _; exact .ttS
  | emptyS => intro _ _ _; exact .emptyS
  | exfalso _ _ ih1 ih2 => intro σ1 σ2 hσ; exact .exfalso (ih1 hσ) (ih2 hσ)
  | unit => intro _ _ _; exact .unit
  | tt => intro _ _ _; exact .tt
  | unitRec _ _ _ ih1 ih2 ih3 =>
    intro σ1 σ2 hσ; rw [subTerm_unitRec, subTerm_unitRec]; exact .unitRec (ih1 hσ) (ih2 hσ) (ih3 hσ)
  | betaUnitRec _ ih => intro σ1 σ2 hσ; rw [subTerm_unitRec, subTerm_tt]; exact .betaUnitRec (ih hσ)
  | empty => intro _ _ _; exact .empty
  | emptyRec _ _ ih1 ih2 =>
    intro σ1 σ2 hσ; rw [subTerm_emptyRec, subTerm_emptyRec]; exact .emptyRec (ih1 hσ) (ih2 hσ)
  | bool => intro _ _ _; exact .bool
  | btrue => intro _ _ _; exact .btrue
  | bfalse => intro _ _ _; exact .bfalse
  | boolRec _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro σ1 σ2 hσ; rw [subTerm_boolRec, subTerm_boolRec]
    exact .boolRec (ih1 hσ) (ih2 hσ) (ih3 hσ) (ih4 hσ)
  | betaBoolTrue _ ih => intro σ1 σ2 hσ; rw [subTerm_boolRec, subTerm_btrue]; exact .betaBoolTrue (ih hσ)
  | betaBoolFalse _ ih => intro σ1 σ2 hσ; rw [subTerm_boolRec, subTerm_bfalse]; exact .betaBoolFalse (ih hσ)
  | wType _ _ ih1 ih2 => intro σ1 σ2 hσ; exact .wType (ih1 hσ) (ih2 hσ)
  | sup _ _ _ _ ih1 ih2 ih3 ih4 => intro σ1 σ2 hσ; exact .sup (ih1 hσ) (ih2 hσ) (ih3 hσ) (ih4 hσ)
  | wRec _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro σ1 σ2 hσ; rw [subTerm_wRec, subTerm_wRec]
    exact .wRec (ih1 hσ) (ih2 hσ) (ih3 hσ) (ih4 hσ) (ih5 hσ)
  | betaWRec _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro σ1 σ2 hσ
    rw [subTerm_wRec, subTerm_sup, subTerm_wRecSupRHS]
    exact .betaWRec (ih1 hσ) (ih2 hσ) (ih3 hσ) (ih4 hσ) (ih5 hσ) (ih6 hσ)
  | quot _ _ _ ih1 ih2 ih3 => intro σ1 σ2 hσ; exact .quot (ih1 hσ) (ih2 hσ) (ih3 hσ)
  | quotMk _ _ _ _ ih1 ih2 ih3 ih4 => intro σ1 σ2 hσ; exact .quotMk (ih1 hσ) (ih2 hσ) (ih3 hσ) (ih4 hσ)
  | quotRec _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro σ1 σ2 hσ; rw [subTerm_quotRec, subTerm_quotRec]
    exact .quotRec (ih1 hσ) (ih2 hσ) (ih3 hσ) (ih4 hσ) (ih5 hσ) (ih6 hσ) (ih7 hσ)
  | betaQuotRec _ _ ih1 ih2 =>
    intro σ1 σ2 hσ; rw [subTerm_quotRec, subTerm_quotMk, subTerm_app]; exact .betaQuotRec (ih1 hσ) (ih2 hσ)
  | obsEq _ _ _ ih1 ih2 ih3 =>
    intro σ1 σ2 hσ; rw [subTerm_obsEq, subTerm_obsEq]; exact .obsEq (ih1 hσ) (ih2 hσ) (ih3 hσ)
  | obsEqSProp _ _ _ => intro _ _ _; rw [subTerm_obsEq, subTerm_unitS]; exact .obsEqSProp _ _ _
  | obsEqPropExt hu _ _ ih1 ih2 =>
    intro σ1 σ2 hσ
    rw [subTerm_obsEq, subTerm_sort, subTerm_andS, subTerm_impS, subTerm_impS]
    exact .obsEqPropExt hu (ih1 hσ) (ih2 hσ)
  | obsEqULiftVal _ _ _ ih1 ih2 ih3 =>
    intro σ1 σ2 hσ
    rw [subTerm_obsEq, subTerm_ulift, subTerm_obsEq, subTerm_uliftDown, subTerm_uliftDown]
    exact .obsEqULiftVal (ih1 hσ) (ih2 hσ) (ih3 hσ)
  | obsEqPiVal hcs _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro σ1 σ2 hσ
    rw [subTerm_obsEq, subTerm_pi, subTerm_obsEqPiValRHS]
    exact .obsEqPiVal hcs (ih1 hσ) (ih2 (parRedSub_up hclosed hσ)) (ih3 hσ) (ih4 hσ)
  | obsEqSigmaVal hfs _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro σ1 σ2 hσ
    rw [subTerm_obsEq, subTerm_sigma, subTerm_obsEqSigmaValRHS]
    exact .obsEqSigmaVal hfs (ih1 hσ) (ih2 (parRedSub_up hclosed hσ)) (ih3 hσ) (ih4 hσ)
  | obsEqUnitVal _ _ => intro _ _ _; rw [subTerm_obsEq, subTerm_unit, subTerm_unitS]; exact .obsEqUnitVal _ _
  | obsEqEmptyVal _ _ => intro _ _ _; rw [subTerm_obsEq, subTerm_empty, subTerm_unitS]; exact .obsEqEmptyVal _ _
  | obsEqBoolTT => intro _ _ _; rw [subTerm_obsEq, subTerm_bool, subTerm_btrue, subTerm_unitS]; exact .obsEqBoolTT
  | obsEqBoolFF => intro _ _ _; rw [subTerm_obsEq, subTerm_bool, subTerm_bfalse, subTerm_unitS]; exact .obsEqBoolFF
  | obsEqBoolTF => intro _ _ _; rw [subTerm_obsEq, subTerm_bool, subTerm_btrue, subTerm_bfalse, subTerm_emptyS]; exact .obsEqBoolTF
  | obsEqBoolFT => intro _ _ _; rw [subTerm_obsEq, subTerm_bool, subTerm_bfalse, subTerm_btrue, subTerm_emptyS]; exact .obsEqBoolFT
  | obsEqWVal _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro σ1 σ2 hσ
    rw [subTerm_obsEq, subTerm_wType, subTerm_sup, subTerm_sup, subTerm_obsEqWValRHS]
    exact .obsEqWVal (ih1 hσ) (ih2 hσ) (ih3 hσ) (ih4 hσ) (ih5 hσ) (ih6 hσ)
  | obsEqQuotVal _ _ _ ih1 ih2 ih3 =>
    intro σ1 σ2 hσ
    rw [subTerm_obsEq, subTerm_quot, subTerm_quotMk, subTerm_quotMk, subTerm_app, subTerm_app]
    exact .obsEqQuotVal (ih1 hσ) (ih2 hσ) (ih3 hσ)
  | obsEqSortEq hlu hd =>
    intro _ _ _; rw [subTerm_obsEq, subTerm_sort, subTerm_sort, subTerm_sort, subTerm_unitS]
    exact .obsEqSortEq hlu hd
  | obsEqSortDisj hlu hd =>
    intro _ _ _; rw [subTerm_obsEq, subTerm_sort, subTerm_sort, subTerm_sort, subTerm_emptyS]
    exact .obsEqSortDisj hlu hd
  | obsEqUnitTy hlu => intro _ _ _; rw [subTerm_obsEq, subTerm_sort, subTerm_unit, subTerm_unitS]; exact .obsEqUnitTy hlu
  | obsEqEmptyTy hlu => intro _ _ _; rw [subTerm_obsEq, subTerm_sort, subTerm_empty, subTerm_unitS]; exact .obsEqEmptyTy hlu
  | obsEqBoolTy hlu => intro _ _ _; rw [subTerm_obsEq, subTerm_sort, subTerm_bool, subTerm_unitS]; exact .obsEqBoolTy hlu
  | obsEqULiftTyEq hlu hu hv _ _ ih1 ih2 =>
    intro σ1 σ2 hσ
    rw [subTerm_obsEq, subTerm_sort, subTerm_ulift, subTerm_ulift, subTerm_obsEq, subTerm_sort]
    exact .obsEqULiftTyEq hlu hu hv (ih1 hσ) (ih2 hσ)
  | obsEqULiftTyDisj hlu hd =>
    intro _ _ _; rw [subTerm_obsEq, subTerm_sort, subTerm_ulift, subTerm_ulift, subTerm_emptyS]
    exact .obsEqULiftTyDisj hlu hd
  | obsEqPiTyEq hlu hd hc _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro σ1 σ2 hσ
    rw [subTerm_obsEq, subTerm_sort, subTerm_pi, subTerm_pi, subTerm_obsEqPiTyRHS]
    exact .obsEqPiTyEq hlu hd hc (ih1 hσ) (ih2 (parRedSub_up hclosed hσ)) (ih3 hσ) (ih4 (parRedSub_up hclosed hσ))
  | obsEqPiTyDisj hlu hd =>
    intro _ _ _; rw [subTerm_obsEq, subTerm_sort, subTerm_pi, subTerm_pi, subTerm_emptyS]
    exact .obsEqPiTyDisj hlu hd
  | obsEqSigmaTyEq hlu hf hs _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro σ1 σ2 hσ
    rw [subTerm_obsEq, subTerm_sort, subTerm_sigma, subTerm_sigma, subTerm_obsEqSigmaTyRHS]
    exact .obsEqSigmaTyEq hlu hf hs (ih1 hσ) (ih2 (parRedSub_up hclosed hσ)) (ih3 hσ) (ih4 (parRedSub_up hclosed hσ))
  | obsEqSigmaTyDisj hlu hd =>
    intro _ _ _; rw [subTerm_obsEq, subTerm_sort, subTerm_sigma, subTerm_sigma, subTerm_emptyS]
    exact .obsEqSigmaTyDisj hlu hd
  | obsEqWTyEq hlu hu _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro σ1 σ2 hσ
    rw [subTerm_obsEq, subTerm_sort, subTerm_wType, subTerm_wType, subTerm_obsEqWTyRHS]
    exact .obsEqWTyEq hlu hu (ih1 hσ) (ih2 hσ) (ih3 hσ) (ih4 hσ)
  | obsEqWTyDisj hlu hd =>
    intro _ _ _; rw [subTerm_obsEq, subTerm_sort, subTerm_wType, subTerm_wType, subTerm_emptyS]
    exact .obsEqWTyDisj hlu hd
  | obsEqQuotTyEq hlu hu _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro σ1 σ2 hσ
    rw [subTerm_obsEq, subTerm_sort, subTerm_quot, subTerm_quot, subTerm_obsEqQuotTyRHS]
    exact .obsEqQuotTyEq hlu hu (ih1 hσ) (ih2 hσ) (ih3 hσ) (ih4 hσ)
  | obsEqQuotTyDisj hlu hd =>
    intro _ _ _; rw [subTerm_obsEq, subTerm_sort, subTerm_quot, subTerm_quot, subTerm_emptyS]
    exact .obsEqQuotTyDisj hlu hd
  | obsEqTyDisj hlu ht1 ht2 hne =>
    intro σ1 σ2 _
    rw [subTerm_obsEq, subTerm_sort, subTerm_emptyS]
    exact .obsEqTyDisj hlu (subTerm_typeHeadTag? σ1 ht1) (subTerm_typeHeadTag? σ1 ht2) hne
  | refl _ _ ih1 ih2 => intro σ1 σ2 hσ; rw [subTerm_refl, subTerm_refl]; exact .refl (ih1 hσ) (ih2 hσ)
  | substS _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro σ1 σ2 hσ; rw [subTerm_substS, subTerm_substS]
    exact .substS (ih1 hσ) (ih2 hσ) (ih3 hσ) (ih4 hσ) (ih5 hσ) (ih6 hσ)
  | cast _ _ _ _ ih1 ih2 ih3 ih4 => intro σ1 σ2 hσ; exact .cast (ih1 hσ) (ih2 hσ) (ih3 hσ) (ih4 hσ)
  | castSort hs _ ih =>
    intro σ1 σ2 hσ; rw [subTerm_cast, subTerm_sort, subTerm_sort]; exact .castSort hs (ih hσ)
  | castUnit _ ih => intro σ1 σ2 hσ; exact .castUnit (ih hσ)
  | castEmpty _ ih => intro σ1 σ2 hσ; exact .castEmpty (ih hσ)
  | castBool _ ih => intro σ1 σ2 hσ; exact .castBool (ih hσ)
  | castULift hu hv _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro σ1 σ2 hσ; exact .castULift hu hv (ih1 hσ) (ih2 hσ) (ih3 hσ) (ih4 hσ)
  | castPi hd hc _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro σ1 σ2 hσ
    rw [subTerm_cast, subTerm_pi, subTerm_pi, subTerm_castPiRHS]
    exact .castPi hd hc (ih1 hσ) (ih2 (parRedSub_up hclosed hσ)) (ih3 hσ)
      (ih4 (parRedSub_up hclosed hσ)) (ih5 hσ) (ih6 hσ)
  | castSigma hf hs _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro σ1 σ2 hσ
    rw [subTerm_cast, subTerm_sigma, subTerm_sigma, subTerm_castSigmaRHS]
    exact .castSigma hf hs (ih1 hσ) (ih2 (parRedSub_up hclosed hσ)) (ih3 hσ)
      (ih4 (parRedSub_up hclosed hσ)) (ih5 hσ) (ih6 hσ)
  | castW hu _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro σ1 σ2 hσ
    rw [subTerm_cast, subTerm_wType, subTerm_wType, subTerm_sup, subTerm_castWRHS]
    exact .castW hu (ih1 hσ) (ih2 hσ) (ih3 hσ) (ih4 hσ) (ih5 hσ) (ih6 hσ) (ih7 hσ)
  | castQuot hu _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro σ1 σ2 hσ
    rw [subTerm_cast, subTerm_quot, subTerm_quot, subTerm_quotMk, subTerm_castQuotRHS]
    exact .castQuot hu (ih1 hσ) (ih2 hσ) (ih3 hσ) (ih4 hσ) (ih5 hσ) (ih6 hσ)
  | castRefl _ _ _ ih1 ih2 ih3 => intro σ1 σ2 hσ; exact .castRefl (ih1 hσ) (ih2 hσ) (ih3 hσ)

theorem parRed_subst0 {env : Env} (hclosed : ClosedEnv env) {b b' a a' : Term}
    (hb : ParRed env b b') (ha : ParRed env a a') :
    ParRed env (b.subst 0 a) (b'.subst 0 a') := by
  rw [subst_eq_subTerm, subst_eq_subTerm]
  exact parRed_sub hclosed hb (fun i => by
    cases i with
    | zero => simpa [substSub] using ha
    | succ i => simp [substSub]; exact .var i)

-- ==================== 3. Congruence Helpers for `ParRed` on Canonical OTT RHSes ====================

theorem parRed_shift {env : Env} (hclosed : ClosedEnv env) (k c : Nat) {t t' : Term}
    (h : ParRed env t t') : ParRed env (t.shift k c) (t'.shift k c) := by
  rw [shift_eq_renTerm, shift_eq_renTerm]
  exact parRed_ren hclosed (shiftRen k c) h

theorem parRed_andS {env : Env} (hclosed : ClosedEnv env) {p p' q q' : Term}
    (hp : ParRed env p p') (hq : ParRed env q q') : ParRed env (Term.andS p q) (Term.andS p' q') :=
  .sigma hp (parRed_shift hclosed 1 0 hq)

theorem parRed_impS {env : Env} (hclosed : ClosedEnv env) {p p' q q' : Term}
    (hp : ParRed env p p') (hq : ParRed env q q') : ParRed env (Term.impS p q) (Term.impS p' q') :=
  .pi hp (parRed_shift hclosed 1 0 hq)

theorem parRed_transportSort {env : Env} (s : USort) {f f' t t' e e' v v' : Term}
    (hf : ParRed env f f') (ht : ParRed env t t') (he : ParRed env e e') (hv : ParRed env v v') :
    ParRed env (Term.transportSort s f t e v) (Term.transportSort s f' t' e' v') := by
  cases s with
  | sprop => exact .app (.fst he) hv
  | type _ => exact .cast hf ht he hv

theorem parRed_obsCongFam {env : Env} (hclosed : ClosedEnv env) (ds cs : USort)
    {A A' B B' a1 a1' a2 a2' e e' : Term}
    (hA : ParRed env A A') (hB : ParRed env B B')
    (ha1 : ParRed env a1 a1') (ha2 : ParRed env a2 a2') (he : ParRed env e e') :
    ParRed env (Term.obsCongFam ds cs A B a1 a2 e) (Term.obsCongFam ds cs A' B' a1' a2' e') := by
  unfold Term.obsCongFam
  have hb1 := parRed_subst0 hclosed hB ha1
  exact .substS hA
    (.lam hA (.obsEq (.sort cs) (parRed_shift hclosed 1 0 hb1) hB))
    ha1 ha2 he (.refl (.sort cs) hb1)

theorem parRed_obsEqPiValRHS {env : Env} (hclosed : ClosedEnv env) {nm : String} {ds cs : USort}
    {A A' B B' f f' g g' : Term}
    (hA : ParRed env A A') (hB : ParRed env B B') (hf : ParRed env f f') (hg : ParRed env g g') :
    ParRed env (Term.obsEqPiValRHS nm ds cs A B f g) (Term.obsEqPiValRHS nm ds cs A' B' f' g') :=
  .pi hA (.obsEq hB (.app (parRed_shift hclosed 1 0 hf) (.var 0)) (.app (parRed_shift hclosed 1 0 hg) (.var 0)))

theorem parRed_obsEqSigmaValRHS {env : Env} (hclosed : ClosedEnv env) {fs ss : USort}
    {A A' B B' p p' q q' : Term}
    (hA : ParRed env A A') (hB : ParRed env B B') (hp : ParRed env p p') (hq : ParRed env q q') :
    ParRed env (Term.obsEqSigmaValRHS fs ss A B p q) (Term.obsEqSigmaValRHS fs ss A' B' p' q') := by
  unfold Term.obsEqSigmaValRHS
  cases ss with
  | sprop => exact .obsEq hA (.fst hp) (.fst hq)
  | type su =>
    have hb1 := parRed_subst0 hclosed hB (.fst hp)
    have hb2 := parRed_subst0 hclosed hB (.fst hq)
    have htyEq := parRed_obsCongFam hclosed fs (.type su) (parRed_shift hclosed 1 0 hA) (parRed_shift hclosed 1 1 hB)
      (parRed_shift hclosed 1 0 (.fst hp)) (parRed_shift hclosed 1 0 (.fst hq)) (.var 0)
    exact .sigma (.obsEq hA (.fst hp) (.fst hq))
      (.obsEq (parRed_shift hclosed 1 0 hb2)
        (.cast (parRed_shift hclosed 1 0 hb1) (parRed_shift hclosed 1 0 hb2) htyEq (parRed_shift hclosed 1 0 (.snd hp)))
        (parRed_shift hclosed 1 0 (.snd hq)))

theorem parRed_obsEqWValRHS {env : Env} (hclosed : ClosedEnv env) {u : Level}
    {A A' B B' a1 a1' f1 f1' a2 a2' f2 f2' : Term}
    (hA : ParRed env A A') (hB : ParRed env B B')
    (ha1 : ParRed env a1 a1') (hf1 : ParRed env f1 f1')
    (ha2 : ParRed env a2 a2') (hf2 : ParRed env f2 f2') :
    ParRed env (Term.obsEqWValRHS u A B a1 f1 a2 f2) (Term.obsEqWValRHS u A' B' a1' f1' a2' f2') := by
  unfold Term.obsEqWValRHS
  have htyEq := parRed_obsCongFam hclosed (.type u) (.type u) (parRed_shift hclosed 1 0 hA)
    (.app (parRed_shift hclosed 2 0 hB) (.var 0))
    (parRed_shift hclosed 1 0 ha1) (parRed_shift hclosed 1 0 ha2) (.var 0)
  exact .sigma (.obsEq hA ha1 ha2)
    (.pi (.app (parRed_shift hclosed 1 0 hB) (parRed_shift hclosed 1 0 ha1))
      (.obsEq (parRed_shift hclosed 2 0 (.wType hA hB))
        (.app (parRed_shift hclosed 2 0 hf1) (.var 0))
        (.app (parRed_shift hclosed 2 0 hf2)
          (.cast (.app (parRed_shift hclosed 2 0 hB) (parRed_shift hclosed 2 0 ha1))
            (.app (parRed_shift hclosed 2 0 hB) (parRed_shift hclosed 2 0 ha2))
            (parRed_shift hclosed 1 0 htyEq) (.var 0)))))

theorem parRed_obsEqPiTyRHS {env : Env} (hclosed : ClosedEnv env) {ds cs : USort}
    {A1 A1' B1 B1' A2 A2' B2 B2' : Term}
    (hA1 : ParRed env A1 A1') (hB1 : ParRed env B1 B1')
    (hA2 : ParRed env A2 A2') (hB2 : ParRed env B2 B2') :
    ParRed env (Term.obsEqPiTyRHS ds cs A1 B1 A2 B2) (Term.obsEqPiTyRHS ds cs A1' B1' A2' B2') := by
  unfold Term.obsEqPiTyRHS
  have hx1 := parRed_transportSort ds (parRed_shift hclosed 2 0 hA2) (parRed_shift hclosed 2 0 hA1) (.var 1) (.var 0)
  exact .sigma (.obsEq (.sort ds) hA2 hA1)
    (.pi (parRed_shift hclosed 1 0 hA2)
      (.obsEq (.sort cs) (parRed_subst0 hclosed (parRed_shift hclosed 2 1 hB1) hx1) (parRed_shift hclosed 1 1 hB2)))

theorem parRed_obsEqSigmaTyRHS {env : Env} (hclosed : ClosedEnv env) {fs ss : USort}
    {A1 A1' B1 B1' A2 A2' B2 B2' : Term}
    (hA1 : ParRed env A1 A1') (hB1 : ParRed env B1 B1')
    (hA2 : ParRed env A2 A2') (hB2 : ParRed env B2 B2') :
    ParRed env (Term.obsEqSigmaTyRHS fs ss A1 B1 A2 B2) (Term.obsEqSigmaTyRHS fs ss A1' B1' A2' B2') := by
  unfold Term.obsEqSigmaTyRHS
  have hx2 := parRed_transportSort fs (parRed_shift hclosed 2 0 hA1) (parRed_shift hclosed 2 0 hA2) (.var 1) (.var 0)
  exact .sigma (.obsEq (.sort fs) hA1 hA2)
    (.pi (parRed_shift hclosed 1 0 hA1)
      (.obsEq (.sort ss) (parRed_shift hclosed 1 1 hB1) (parRed_subst0 hclosed (parRed_shift hclosed 2 1 hB2) hx2)))

theorem parRed_obsEqWTyRHS {env : Env} (hclosed : ClosedEnv env) {u1 : Level}
    {A1 A1' B1 B1' A2 A2' B2 B2' : Term}
    (hA1 : ParRed env A1 A1') (hB1 : ParRed env B1 B1')
    (hA2 : ParRed env A2 A2') (hB2 : ParRed env B2 B2') :
    ParRed env (Term.obsEqWTyRHS u1 A1 B1 A2 B2) (Term.obsEqWTyRHS u1 A1' B1' A2' B2') := by
  unfold Term.obsEqWTyRHS
  exact .sigma (.obsEq (.sort (.type u1)) hA1 hA2)
    (.pi (parRed_shift hclosed 1 0 hA1)
      (.obsEq (.sort (.type u1))
        (.app (parRed_shift hclosed 2 0 hB2)
          (.cast (parRed_shift hclosed 2 0 hA1) (parRed_shift hclosed 2 0 hA2) (.var 1) (.var 0)))
        (.app (parRed_shift hclosed 2 0 hB1) (.var 0))))

theorem parRed_obsEqQuotTyRHS {env : Env} (hclosed : ClosedEnv env) {u1 : Level}
    {A1 A1' R1 R1' A2 A2' R2 R2' : Term}
    (hA1 : ParRed env A1 A1') (hR1 : ParRed env R1 R1')
    (hA2 : ParRed env A2 A2') (hR2 : ParRed env R2 R2') :
    ParRed env (Term.obsEqQuotTyRHS u1 A1 R1 A2 R2) (Term.obsEqQuotTyRHS u1 A1' R1' A2' R2') := by
  unfold Term.obsEqQuotTyRHS
  exact .sigma (.obsEq (.sort (.type u1)) hA1 hA2)
    (.pi (parRed_shift hclosed 1 0 hA1)
      (.pi (parRed_shift hclosed 2 0 hA1)
        (.obsEq (.sort .sprop)
          (.app (.app (parRed_shift hclosed 3 0 hR1) (.var 1)) (.var 0))
          (.app (.app (parRed_shift hclosed 3 0 hR2)
            (.cast (parRed_shift hclosed 3 0 hA1) (parRed_shift hclosed 3 0 hA2) (.var 2) (.var 1)))
            (.cast (parRed_shift hclosed 3 0 hA1) (parRed_shift hclosed 3 0 hA2) (.var 2) (.var 0))))))

theorem parRed_castPiRHS {env : Env} (hclosed : ClosedEnv env) {nm : String} {ds cs : USort}
    {A1 A1' B1 B1' A2 A2' B2 B2' e e' f f' : Term}
    (hA1 : ParRed env A1 A1') (hB1 : ParRed env B1 B1')
    (hA2 : ParRed env A2 A2') (hB2 : ParRed env B2 B2')
    (he : ParRed env e e') (hf : ParRed env f f') :
    ParRed env (Term.castPiRHS nm ds cs A1 B1 A2 B2 e f) (Term.castPiRHS nm ds cs A1' B1' A2' B2' e' f') := by
  unfold Term.castPiRHS
  have hx1 := parRed_transportSort ds (parRed_shift hclosed 1 0 hA2) (parRed_shift hclosed 1 0 hA1)
    (.fst (parRed_shift hclosed 1 0 he)) (.var 0)
  exact .lam hA2
    (parRed_transportSort cs (parRed_subst0 hclosed (parRed_shift hclosed 1 1 hB1) hx1) hB2
      (.app (.snd (parRed_shift hclosed 1 0 he)) (.var 0))
      (.app (parRed_shift hclosed 1 0 hf) hx1))

theorem parRed_castSigmaRHS {env : Env} (hclosed : ClosedEnv env) {nm : String} {fs ss : USort}
    {A1 A1' B1 B1' A2 A2' B2 B2' e e' p p' : Term}
    (hA1 : ParRed env A1 A1') (hB1 : ParRed env B1 B1')
    (hA2 : ParRed env A2 A2') (hB2 : ParRed env B2 B2')
    (he : ParRed env e e') (hp : ParRed env p p') :
    ParRed env (Term.castSigmaRHS nm fs ss A1 B1 A2 B2 e p) (Term.castSigmaRHS nm fs ss A1' B1' A2' B2' e' p') := by
  unfold Term.castSigmaRHS
  have ha2 := parRed_transportSort fs hA1 hA2 (.fst he) (.fst hp)
  exact .pair ha2
    (parRed_transportSort ss (parRed_subst0 hclosed hB1 (.fst hp)) (parRed_subst0 hclosed hB2 ha2)
      (.app (.snd he) (.fst hp)) (.snd hp))
    (.sigma hA2 hB2)

theorem parRed_castWRHS {env : Env} (hclosed : ClosedEnv env) {u u1 u2 : Level}
    {A1 A1' B1 B1' A2 A2' B2 B2' e e' a a' f f' : Term}
    (hA1 : ParRed env A1 A1') (hB1 : ParRed env B1 B1')
    (hA2 : ParRed env A2 A2') (hB2 : ParRed env B2 B2')
    (he : ParRed env e e') (ha : ParRed env a a') (hf : ParRed env f f') :
    ParRed env (Term.castWRHS u u1 u2 A1 B1 A2 B2 e a f) (Term.castWRHS u u1 u2 A1' B1' A2' B2' e' a' f') := by
  unfold Term.castWRHS
  have ha2 := @ParRed.cast env u1 _ _ _ _ _ _ _ _ hA1 hA2 (.fst he) ha
  have hb1 := @ParRed.cast env u1 _ _ _ _ _ _ _ _
    (.app (parRed_shift hclosed 1 0 hB2) (parRed_shift hclosed 1 0 ha2))
    (.app (parRed_shift hclosed 1 0 hB1) (parRed_shift hclosed 1 0 ha))
    (.app (.snd (parRed_shift hclosed 1 0 he)) (parRed_shift hclosed 1 0 ha))
    (.var 0)
  exact .sup hA2 hB2 ha2
    (.lam (.app hB2 ha2)
      (.cast (.wType (parRed_shift hclosed 1 0 hA1) (parRed_shift hclosed 1 0 hB1))
        (.wType (parRed_shift hclosed 1 0 hA2) (parRed_shift hclosed 1 0 hB2))
        (parRed_shift hclosed 1 0 he)
        (.app (parRed_shift hclosed 1 0 hf) hb1)))

theorem parRed_castQuotRHS {env : Env} {u1 u2 : Level}
    {A1 A1' A2 A2' R2 R2' E2 E2' e e' a a' : Term}
    (hA1 : ParRed env A1 A1') (hA2 : ParRed env A2 A2')
    (hR2 : ParRed env R2 R2') (hE2 : ParRed env E2 E2')
    (he : ParRed env e e') (ha : ParRed env a a') :
    ParRed env (Term.castQuotRHS u1 u2 A1 A2 R2 E2 e a) (Term.castQuotRHS u1 u2 A1' A2' R2' E2' e' a') :=
  .quotMk hA2 hR2 hE2 (.cast hA1 hA2 (.fst he) ha)

theorem parRed_wRecSupRHS {env : Env} (hclosed : ClosedEnv env) {u : Level}
    {A A' B B' : Term} {ms : USort} {m m' st st' a a' f f' : Term}
    (hA : ParRed env A A') (hB : ParRed env B B')
    (hm : ParRed env m m') (hst : ParRed env st st')
    (ha : ParRed env a a') (hf : ParRed env f f') :
    ParRed env (Term.wRecSupRHS u A B ms m st a f) (Term.wRecSupRHS u A' B' ms m' st' a' f') :=
  .app (.app (.app hst ha) hf)
    (.lam (.app hB ha)
      (.wRec (parRed_shift hclosed 1 0 hA) (parRed_shift hclosed 1 0 hB)
        (parRed_shift hclosed 1 0 hm) (parRed_shift hclosed 1 0 hst)
        (.app (parRed_shift hclosed 1 0 hf) (.var 0))))

-- ==================== 4. Takahashi Complete Development & Church–Rosser Confluence ====================

/-- Canonical head tags are strictly preserved by `ParRed env`. -/
theorem parRed_typeHeadTag? {env : Env} {t t' : Term} {tag : Term.TypeHeadTag}
    (ht : Term.typeHeadTag? t = some tag) (h : ParRed env t t') :
    Term.typeHeadTag? t' = some tag := by
  cases t <;> simp [Term.typeHeadTag?] at ht
  all_goals subst ht; cases h; rfl

/-- Takahashi complete development `dev env t`: contracts EVERY redex present in `t` simultaneously! -/
def dev (env : Env) : Term → Term
  | .var i => .var i
  | .const n ls =>
    match env.lookup n with
    | some (.defDecl ups _ body _ _) =>
      if ups.length == ls.length then body.substLevels (Env.levelMap ups ls) else .const n ls
    | _ => .const n ls
  | .sort s => .sort s
  | .ulift u v t => .ulift u v (dev env t)
  | .uliftMk u v t x => .uliftMk u v (dev env t) (dev env x)
  | .uliftDown u v t x =>
    match x with
    | .uliftMk _ _ _ val => dev env val
    | x => .uliftDown u v (dev env t) (dev env x)
  | .pi nm ds cs d c => .pi nm ds cs (dev env d) (dev env c)
  | .lam nm d b => .lam nm (dev env d) (dev env b)
  | .app f a =>
    match f with
    | .lam _ _ b => (dev env b).subst 0 (dev env a)
    | f => .app (dev env f) (dev env a)
  | .sigma nm fs ss a b => .sigma nm fs ss (dev env a) (dev env b)
  | .pair a b s => .pair (dev env a) (dev env b) (dev env s)
  | .fst p =>
    match p with
    | .pair a _ _ => dev env a
    | p => .fst (dev env p)
  | .snd p =>
    match p with
    | .pair _ b _ => dev env b
    | p => .snd (dev env p)
  | .unitS => .unitS
  | .ttS => .ttS
  | .emptyS => .emptyS
  | .exfalso t p => .exfalso (dev env t) (dev env p)
  | .unit => .unit
  | .tt => .tt
  | .unitRec ms m o sc =>
    match sc with
    | .tt => dev env o
    | sc => .unitRec ms (dev env m) (dev env o) (dev env sc)
  | .empty => .empty
  | .emptyRec ms m sc => .emptyRec ms (dev env m) (dev env sc)
  | .bool => .bool
  | .btrue => .btrue
  | .bfalse => .bfalse
  | .boolRec ms m t f sc =>
    match sc with
    | .btrue => dev env t
    | .bfalse => dev env f
    | sc => .boolRec ms (dev env m) (dev env t) (dev env f) (dev env sc)
  | .wType u a b => .wType u (dev env a) (dev env b)
  | .sup u a b x f => .sup u (dev env a) (dev env b) (dev env x) (dev env f)
  | .wRec u a b ms m st sc =>
    match sc with
    | .sup _ _ _ x f =>
      Term.wRecSupRHS u (dev env a) (dev env b) ms (dev env m) (dev env st) (dev env x) (dev env f)
    | sc => .wRec u (dev env a) (dev env b) ms (dev env m) (dev env st) (dev env sc)
  | .quot u t r e => .quot u (dev env t) (dev env r) (dev env e)
  | .quotMk u t r e v => .quotMk u (dev env t) (dev env r) (dev env e) (dev env v)
  | .quotRec u t r e ms m o rp sc =>
    match sc with
    | .quotMk _ _ _ _ x => .app (dev env o) (dev env x)
    | sc => .quotRec u (dev env t) (dev env r) (dev env e) ms (dev env m) (dev env o) (dev env rp) (dev env sc)
  | .obsEq s ty l r =>
    match s with
    | .sprop => .unitS
    | .type lu =>
      match ty with
      | .sort .sprop =>
        if lu.eqv .zero then Term.andS (Term.impS (dev env l) (dev env r)) (Term.impS (dev env r) (dev env l))
        else .obsEq (.type lu) (.sort .sprop) (dev env l) (dev env r)
      | .ulift u v A =>
        .obsEq (.type u) (dev env A) (.uliftDown u v (dev env A) (dev env l)) (.uliftDown u v (dev env A) (dev env r))
      | .pi nm ds cs A B =>
        if !cs.isSProp then Term.obsEqPiValRHS nm ds cs (dev env A) (dev env B) (dev env l) (dev env r)
        else .obsEq (.type lu) (.pi nm ds cs (dev env A) (dev env B)) (dev env l) (dev env r)
      | .sigma nm fs ss A B =>
        if !(fs.isSProp && ss.isSProp) then Term.obsEqSigmaValRHS fs ss (dev env A) (dev env B) (dev env l) (dev env r)
        else .obsEq (.type lu) (.sigma nm fs ss (dev env A) (dev env B)) (dev env l) (dev env r)
      | .unit => .unitS
      | .empty => .unitS
      | .bool =>
        match l, r with
        | .btrue, .btrue => .unitS
        | .bfalse, .bfalse => .unitS
        | .btrue, .bfalse => .emptyS
        | .bfalse, .btrue => .emptyS
        | l, r => .obsEq (.type lu) .bool (dev env l) (dev env r)
      | .wType u A B =>
        match l, r with
        | .sup _ _ _ a1 f1, .sup _ _ _ a2 f2 =>
          Term.obsEqWValRHS u (dev env A) (dev env B) (dev env a1) (dev env f1) (dev env a2) (dev env f2)
        | l, r => .obsEq (.type lu) (.wType u (dev env A) (dev env B)) (dev env l) (dev env r)
      | .quot u A R E =>
        match l, r with
        | .quotMk _ _ _ _ a, .quotMk _ _ _ _ b => .app (.app (dev env R) (dev env a)) (dev env b)
        | l, r => .obsEq (.type lu) (.quot u (dev env A) (dev env R) (dev env E)) (dev env l) (dev env r)
      | .sort (.type u) =>
        if lu.eqv (.succ u) then
          match l, r with
          | .sort s1, .sort s2 =>
            match s1.decideEq s2 with
            | .equal => .unitS
            | .disjoint => .emptyS
            | .unknown => .obsEq (.type lu) (.sort (.type u)) (.sort s1) (.sort s2)
          | .unit, .unit => .unitS
          | .empty, .empty => .unitS
          | .bool, .bool => .unitS
          | .ulift u1 v1 A1, .ulift u2 v2 A2 =>
            match u1.decideEq u2, v1.decideEq v2 with
            | .equal, .equal => .obsEq (.type (.succ u1)) (.sort (.type u1)) (dev env A1) (dev env A2)
            | .disjoint, _ => .emptyS
            | _, .disjoint => .emptyS
            | _, _ => .obsEq (.type lu) (.sort (.type u)) (.ulift u1 v1 (dev env A1)) (.ulift u2 v2 (dev env A2))
          | .pi n1 ds1 cs1 A1 B1, .pi n2 ds2 cs2 A2 B2 =>
            match ds1.decideEq ds2, cs1.decideEq cs2 with
            | .equal, .equal => Term.obsEqPiTyRHS ds1 cs1 (dev env A1) (dev env B1) (dev env A2) (dev env B2)
            | .disjoint, _ => .emptyS
            | _, .disjoint => .emptyS
            | _, _ => .obsEq (.type lu) (.sort (.type u)) (.pi n1 ds1 cs1 (dev env A1) (dev env B1)) (.pi n2 ds2 cs2 (dev env A2) (dev env B2))
          | .sigma n1 fs1 ss1 A1 B1, .sigma n2 fs2 ss2 A2 B2 =>
            match fs1.decideEq fs2, ss1.decideEq ss2 with
            | .equal, .equal => Term.obsEqSigmaTyRHS fs1 ss1 (dev env A1) (dev env B1) (dev env A2) (dev env B2)
            | .disjoint, _ => .emptyS
            | _, .disjoint => .emptyS
            | _, _ => .obsEq (.type lu) (.sort (.type u)) (.sigma n1 fs1 ss1 (dev env A1) (dev env B1)) (.sigma n2 fs2 ss2 (dev env A2) (dev env B2))
          | .wType u1 A1 B1, .wType u2 A2 B2 =>
            match u1.decideEq u2 with
            | .equal => Term.obsEqWTyRHS u1 (dev env A1) (dev env B1) (dev env A2) (dev env B2)
            | .disjoint => .emptyS
            | .unknown => .obsEq (.type lu) (.sort (.type u)) (.wType u1 (dev env A1) (dev env B1)) (.wType u2 (dev env A2) (dev env B2))
          | .quot u1 A1 R1 E1, .quot u2 A2 R2 E2 =>
            match u1.decideEq u2 with
            | .equal => Term.obsEqQuotTyRHS u1 (dev env A1) (dev env R1) (dev env A2) (dev env R2)
            | .disjoint => .emptyS
            | .unknown => .obsEq (.type lu) (.sort (.type u)) (.quot u1 (dev env A1) (dev env R1) (dev env E1)) (.quot u2 (dev env A2) (dev env R2) (dev env E2))
          | l, r =>
            match Term.typeHeadTag? l, Term.typeHeadTag? r with
            | some t1, some t2 =>
              if t1 != t2 then .emptyS else .obsEq (.type lu) (.sort (.type u)) (dev env l) (dev env r)
            | _, _ => .obsEq (.type lu) (.sort (.type u)) (dev env l) (dev env r)
        else .obsEq (.type lu) (.sort (.type u)) (dev env l) (dev env r)
      | ty => .obsEq (.type lu) (dev env ty) (dev env l) (dev env r)
  | .refl s t v => .refl s (dev env t) (dev env v)
  | .substS s t m l r e p =>
    .substS s (dev env t) (dev env m) (dev env l) (dev env r) (dev env e) (dev env p)
  | .cast u f t e v =>
    match f, t with
    | .sort s1, .sort s2 =>
      if s1.eqv s2 then dev env v else .cast u (.sort s1) (.sort s2) (dev env e) (dev env v)
    | .unit, .unit => dev env v
    | .empty, .empty => dev env v
    | .bool, .bool => dev env v
    | .ulift u1 v1 A1, .ulift u2 v2 A2 =>
      if u1.eqv u2 && v1.eqv v2 then
        .uliftMk u2 v2 (dev env A2) (.cast u1 (dev env A1) (dev env A2) (dev env e) (.uliftDown u1 v1 (dev env A1) (dev env v)))
      else .cast u (.ulift u1 v1 (dev env A1)) (.ulift u2 v2 (dev env A2)) (dev env e) (dev env v)
    | .pi n1 ds1 cs1 A1 B1, .pi n2 ds2 cs2 A2 B2 =>
      if ds1.eqv ds2 && cs1.eqv cs2 then
        Term.castPiRHS n1 ds1 cs1 (dev env A1) (dev env B1) (dev env A2) (dev env B2) (dev env e) (dev env v)
      else .cast u (.pi n1 ds1 cs1 (dev env A1) (dev env B1)) (.pi n2 ds2 cs2 (dev env A2) (dev env B2)) (dev env e) (dev env v)
    | .sigma n1 fs1 ss1 A1 B1, .sigma n2 fs2 ss2 A2 B2 =>
      if fs1.eqv fs2 && ss1.eqv ss2 then
        Term.castSigmaRHS n1 fs1 ss1 (dev env A1) (dev env B1) (dev env A2) (dev env B2) (dev env e) (dev env v)
      else .cast u (.sigma n1 fs1 ss1 (dev env A1) (dev env B1)) (.sigma n2 fs2 ss2 (dev env A2) (dev env B2)) (dev env e) (dev env v)
    | .wType u1 A1 B1, .wType u2 A2 B2 =>
      if u1.eqv u2 then
        match v with
        | .sup _ _ _ a f0 =>
          Term.castWRHS u u1 u2 (dev env A1) (dev env B1) (dev env A2) (dev env B2) (dev env e) (dev env a) (dev env f0)
        | v => .cast u (.wType u1 (dev env A1) (dev env B1)) (.wType u2 (dev env A2) (dev env B2)) (dev env e) (dev env v)
      else .cast u (.wType u1 (dev env A1) (dev env B1)) (.wType u2 (dev env A2) (dev env B2)) (dev env e) (dev env v)
    | .quot u1 A1 R1 E1, .quot u2 A2 R2 E2 =>
      if u1.eqv u2 then
        match v with
        | .quotMk _ _ _ _ a =>
          Term.castQuotRHS u1 u2 (dev env A1) (dev env A2) (dev env R2) (dev env E2) (dev env e) (dev env a)
        | v => .cast u (.quot u1 (dev env A1) (dev env R1) (dev env E1)) (.quot u2 (dev env A2) (dev env R2) (dev env E2)) (dev env e) (dev env v)
      else .cast u (.quot u1 (dev env A1) (dev env R1) (dev env E1)) (.quot u2 (dev env A2) (dev env R2) (dev env E2)) (dev env e) (dev env v)
    | f, t => .cast u (dev env f) (dev env t) (dev env e) (dev env v)
  | .castRefl u t e v => .castRefl u (dev env t) (dev env e) (dev env v)

private theorem dev_obsEq_tyDisj (env : Env) {lu u : Level} {A B : Term} {t1 t2 : Term.TypeHeadTag}
    (hlu : lu.eqv (.succ u) = true)
    (ht1 : Term.typeHeadTag? A = some t1) (ht2 : Term.typeHeadTag? B = some t2) (hne : t1 ≠ t2) :
    dev env (.obsEq (.type lu) (.sort (.type u)) A B) = .emptyS := by
  cases A <;> simp only [Term.typeHeadTag?, Option.some.injEq, reduceCtorEq] at ht1
  all_goals subst ht1
  all_goals (cases B <;> simp only [Term.typeHeadTag?, Option.some.injEq, reduceCtorEq] at ht2)
  all_goals subst ht2
  all_goals
    first
    | exact absurd rfl hne
    | (simp only [dev, hlu, ↓reduceIte, Term.typeHeadTag?]; rfl)

/-- **Takahashi Triangle Property**: every parallel reduction `t ⇉ u` completes in one step to `dev env t`. -/
theorem parRed_takahashi {env : Env} (hclosed : ClosedEnv env) {t u : Term}
    (h : ParRed env t u) : ParRed env u (dev env t) := by
  induction h with
  | var i => exact .var i
  | const n ls =>
    simp only [dev]
    cases hlu : env.lookup n with
    | none => exact .const n ls
    | some d =>
      cases d with
      | axiomDecl _ _ _ => exact .const n ls
      | defDecl ups ty body isThm isNc =>
        by_cases hlen : (ups.length == ls.length) = true
        · simp only [hlen, ↓reduceIte]; exact .delta hlu (beq_iff_eq.mp hlen)
        · simp only [hlen, Bool.false_eq_true, ↓reduceIte]; exact .const n ls
  | delta hlu hlen =>
    simp only [dev, hlu, beq_iff_eq.mpr hlen, ↓reduceIte]
    exact parRed_refl env _
  | sort s => exact .sort s
  | ulift _ ih => exact .ulift ih
  | uliftMk _ _ ih1 ih2 => exact .uliftMk ih1 ih2
  | uliftDown ht hx iht ihx =>
    unfold dev; split
    · cases hx; cases ihx with | uliftMk _ ihv => exact .betaULift ihv
    · exact .uliftDown iht ihx
  | betaULift _ ih => exact ih
  | pi _ _ ih1 ih2 => exact .pi ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | app hf ha ihf iha =>
    unfold dev; split
    · cases hf; cases ihf with | lam _ ihb => exact .betaPi ihb iha
    · exact .app ihf iha
  | betaPi _ _ ihb iha => exact parRed_subst0 hclosed ihb iha
  | sigma _ _ ih1 ih2 => exact .sigma ih1 ih2
  | pair _ _ _ ih1 ih2 ih3 => exact .pair ih1 ih2 ih3
  | fst hp ihp =>
    unfold dev; split
    · cases hp; cases ihp with | pair iha _ _ => exact .betaFst iha
    · exact .fst ihp
  | betaFst _ ih => exact ih
  | snd hp ihp =>
    unfold dev; split
    · cases hp; cases ihp with | pair _ ihb _ => exact .betaSnd ihb
    · exact .snd ihp
  | betaSnd _ ih => exact ih
  | unitS => exact .unitS
  | ttS => exact .ttS
  | emptyS => exact .emptyS
  | exfalso _ _ ih1 ih2 => exact .exfalso ih1 ih2
  | unit => exact .unit
  | tt => exact .tt
  | unitRec _ _ hsc ihm iho ihsc =>
    unfold dev; split
    · cases hsc; exact .betaUnitRec iho
    · exact .unitRec ihm iho ihsc
  | betaUnitRec _ ih => exact ih
  | empty => exact .empty
  | emptyRec _ _ ih1 ih2 => exact .emptyRec ih1 ih2
  | bool => exact .bool
  | btrue => exact .btrue
  | bfalse => exact .bfalse
  | boolRec _ _ _ hsc ihm iht ihf ihsc =>
    unfold dev; split
    · cases hsc; exact .betaBoolTrue iht
    · cases hsc; exact .betaBoolFalse ihf
    · exact .boolRec ihm iht ihf ihsc
  | betaBoolTrue _ ih => exact ih
  | betaBoolFalse _ ih => exact ih
  | wType _ _ ih1 ih2 => exact .wType ih1 ih2
  | sup _ _ _ _ ih1 ih2 ih3 ih4 => exact .sup ih1 ih2 ih3 ih4
  | wRec _ _ _ _ hsc iha ihb ihm ihst ihsc =>
    unfold dev; split
    · cases hsc; cases ihsc with | sup _ _ ihx ihf => exact .betaWRec iha ihb ihm ihst ihx ihf
    · exact .wRec iha ihb ihm ihst ihsc
  | betaWRec _ _ _ _ _ _ iha ihb ihm ihst ihx ihf =>
    exact parRed_wRecSupRHS hclosed iha ihb ihm ihst ihx ihf
  | quot _ _ _ ih1 ih2 ih3 => exact .quot ih1 ih2 ih3
  | quotMk _ _ _ _ ih1 ih2 ih3 ih4 => exact .quotMk ih1 ih2 ih3 ih4
  | quotRec _ _ _ _ _ _ hsc iha ihr ihe ihm iho ihrp ihsc =>
    unfold dev; split
    · cases hsc; cases ihsc with | quotMk _ _ _ ihx => exact .betaQuotRec iho ihx
    · exact .quotRec iha ihr ihe ihm iho ihrp ihsc
  | betaQuotRec _ _ iho ihx => exact .app iho ihx
  | @obsEq s ty ty' l l' r r' hty hl hr ihty ihl ihr =>
    cases s with
    | sprop => exact .obsEqSProp ty' l' r'
    | type lu =>
      unfold dev; dsimp only; split
      · -- ty = .sort .sprop
        cases hty
        by_cases hu : lu.eqv .zero = true
        · simp only [hu, ↓reduceIte]; exact .obsEqPropExt hu ihl ihr
        · simp only [hu, Bool.false_eq_true, ↓reduceIte]; exact .obsEq (.sort .sprop) ihl ihr
      · -- ty = .ulift u v A
        cases hty; cases ihty with | ulift ihA => exact .obsEqULiftVal ihA ihl ihr
      · -- ty = .pi nm ds cs A B
        cases hty; cases ihty with | pi ihA ihB =>
        split
        · rename_i hcs; simp only [Bool.not_eq_true'] at hcs
          exact .obsEqPiVal hcs ihA ihB ihl ihr
        · exact .obsEq (.pi ihA ihB) ihl ihr
      · -- ty = .sigma nm fs ss A B
        cases hty; cases ihty with | sigma ihA ihB =>
        split
        · rename_i hfs; simp only [Bool.not_eq_true'] at hfs
          exact .obsEqSigmaVal hfs ihA ihB ihl ihr
        · exact .obsEq (.sigma ihA ihB) ihl ihr
      · -- ty = .unit
        cases hty; exact .obsEqUnitVal l' r'
      · -- ty = .empty
        cases hty; exact .obsEqEmptyVal l' r'
      · -- ty = .bool
        cases hty; split
        · cases hl; cases hr; exact .obsEqBoolTT
        · cases hl; cases hr; exact .obsEqBoolFF
        · cases hl; cases hr; exact .obsEqBoolTF
        · cases hl; cases hr; exact .obsEqBoolFT
        · exact .obsEq .bool ihl ihr
      · -- ty = .wType u A B
        cases hty; cases ihty with | wType ihA ihB =>
        split
        · cases hl; cases hr
          cases ihl with | sup _ _ iha1 ihf1 =>
          cases ihr with | sup _ _ iha2 ihf2 =>
          exact .obsEqWVal ihA ihB iha1 ihf1 iha2 ihf2
        · exact .obsEq (.wType ihA ihB) ihl ihr
      · -- ty = .quot u A R E
        cases hty; cases ihty with | quot ihA ihR ihE =>
        split
        · cases hl; cases hr
          cases ihl with | quotMk _ _ _ iha =>
          cases ihr with | quotMk _ _ _ ihb =>
          exact .obsEqQuotVal ihR iha ihb
        · exact .obsEq (.quot ihA ihR ihE) ihl ihr
      · -- ty = .sort (.type u)
        cases hty
        split
        · rename_i hlu
          split
          · -- sort, sort
            cases hl; cases hr
            split
            · rename_i hd; exact .obsEqSortEq hlu hd
            · rename_i hd; exact .obsEqSortDisj hlu hd
            · exact .obsEq (.sort (.type _)) (.sort _) (.sort _)
          · -- unit, unit
            cases hl; cases hr; exact .obsEqUnitTy hlu
          · -- empty, empty
            cases hl; cases hr; exact .obsEqEmptyTy hlu
          · -- bool, bool
            cases hl; cases hr; exact .obsEqBoolTy hlu
          · -- ulift, ulift
            cases hl; cases hr
            cases ihl with | ulift ihA1 =>
            cases ihr with | ulift ihA2 =>
            split
            · rename_i hu hv; exact .obsEqULiftTyEq hlu hu hv ihA1 ihA2
            · rename_i hu; exact .obsEqULiftTyDisj hlu (Or.inl hu)
            · rename_i hv _; exact .obsEqULiftTyDisj hlu (Or.inr hv)
            · exact .obsEq (.sort (.type _)) (.ulift ihA1) (.ulift ihA2)
          · -- pi, pi
            cases hl; cases hr
            cases ihl with | pi ihA1 ihB1 =>
            cases ihr with | pi ihA2 ihB2 =>
            split
            · rename_i hd hc; exact .obsEqPiTyEq hlu hd hc ihA1 ihB1 ihA2 ihB2
            · rename_i hd; exact .obsEqPiTyDisj hlu (Or.inl hd)
            · rename_i hc _; exact .obsEqPiTyDisj hlu (Or.inr hc)
            · exact .obsEq (.sort (.type _)) (.pi ihA1 ihB1) (.pi ihA2 ihB2)
          · -- sigma, sigma
            cases hl; cases hr
            cases ihl with | sigma ihA1 ihB1 =>
            cases ihr with | sigma ihA2 ihB2 =>
            split
            · rename_i hf hs; exact .obsEqSigmaTyEq hlu hf hs ihA1 ihB1 ihA2 ihB2
            · rename_i hf; exact .obsEqSigmaTyDisj hlu (Or.inl hf)
            · rename_i hs _; exact .obsEqSigmaTyDisj hlu (Or.inr hs)
            · exact .obsEq (.sort (.type _)) (.sigma ihA1 ihB1) (.sigma ihA2 ihB2)
          · -- wType, wType
            cases hl; cases hr
            cases ihl with | wType ihA1 ihB1 =>
            cases ihr with | wType ihA2 ihB2 =>
            split
            · rename_i hu; exact .obsEqWTyEq hlu hu ihA1 ihB1 ihA2 ihB2
            · rename_i hu; exact .obsEqWTyDisj hlu hu
            · exact .obsEq (.sort (.type _)) (.wType ihA1 ihB1) (.wType ihA2 ihB2)
          · -- quot, quot
            cases hl; cases hr
            cases ihl with | quot ihA1 ihR1 ihE1 =>
            cases ihr with | quot ihA2 ihR2 ihE2 =>
            split
            · rename_i hu; exact .obsEqQuotTyEq hlu hu ihA1 ihR1 ihA2 ihR2
            · rename_i hu; exact .obsEqQuotTyDisj hlu hu
            · exact .obsEq (.sort (.type _)) (.quot ihA1 ihR1 ihE1) (.quot ihA2 ihR2 ihE2)
          · -- catch-all (disjoint tags or stuck)
            split
            · rename_i t1 t2 ht1 ht2
              split
              · rename_i hne
                exact .obsEqTyDisj hlu (parRed_typeHeadTag? ht1 hl) (parRed_typeHeadTag? ht2 hr)
                  (by intro heq; subst heq; cases t1 <;> contradiction)
              · exact .obsEq (.sort (.type _)) ihl ihr
            · exact .obsEq (.sort (.type _)) ihl ihr
        · exact .obsEq (.sort (.type _)) ihl ihr
      · -- catch-all ty
        exact .obsEq ihty ihl ihr
  | obsEqSProp _ _ _ => exact .unitS
  | obsEqPropExt hu _ _ ih1 ih2 =>
    simp only [dev, hu, ↓reduceIte]
    exact parRed_andS hclosed (parRed_impS hclosed ih1 ih2) (parRed_impS hclosed ih2 ih1)
  | obsEqULiftVal _ _ _ ih1 ih2 ih3 =>
    exact .obsEq ih1 (.uliftDown ih1 ih2) (.uliftDown ih1 ih3)
  | obsEqPiVal hcs _ _ _ _ ih1 ih2 ih3 ih4 =>
    simp only [dev, hcs, Bool.not_false, ↓reduceIte]
    exact parRed_obsEqPiValRHS hclosed ih1 ih2 ih3 ih4
  | obsEqSigmaVal hfs _ _ _ _ ih1 ih2 ih3 ih4 =>
    simp only [dev, hfs, Bool.not_false, ↓reduceIte]
    exact parRed_obsEqSigmaValRHS hclosed ih1 ih2 ih3 ih4
  | obsEqUnitVal _ _ => exact .unitS
  | obsEqEmptyVal _ _ => exact .unitS
  | obsEqBoolTT => exact .unitS
  | obsEqBoolFF => exact .unitS
  | obsEqBoolTF => exact .emptyS
  | obsEqBoolFT => exact .emptyS
  | obsEqWVal _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    exact parRed_obsEqWValRHS hclosed ih1 ih2 ih3 ih4 ih5 ih6
  | obsEqQuotVal _ _ _ ih1 ih2 ih3 => exact .app (.app ih1 ih2) ih3
  | obsEqSortEq hlu hd => simp only [dev, hlu, hd, ↓reduceIte]; exact .unitS
  | obsEqSortDisj hlu hd => simp only [dev, hlu, hd, ↓reduceIte]; exact .emptyS
  | obsEqUnitTy hlu => simp only [dev, hlu, ↓reduceIte]; exact .unitS
  | obsEqEmptyTy hlu => simp only [dev, hlu, ↓reduceIte]; exact .unitS
  | obsEqBoolTy hlu => simp only [dev, hlu, ↓reduceIte]; exact .unitS
  | obsEqULiftTyEq hlu hu hv _ _ ih1 ih2 =>
    simp only [dev, hlu, hu, hv, ↓reduceIte]; exact .obsEq (.sort _) ih1 ih2
  | @obsEqULiftTyDisj lu u u1 v1 u2 v2 A1 A2 hlu hd =>
    rcases hd with h1 | h2
    · simp only [dev, hlu, h1, ↓reduceIte]; exact .emptyS
    · simp only [dev, hlu, h2, ↓reduceIte]
      cases u1.decideEq u2 <;> exact .emptyS
  | obsEqPiTyEq hlu hd hc _ _ _ _ ih1 ih2 ih3 ih4 =>
    simp only [dev, hlu, hd, hc, ↓reduceIte]
    exact parRed_obsEqPiTyRHS hclosed ih1 ih2 ih3 ih4
  | @obsEqPiTyDisj lu u n1 n2 ds1 cs1 ds2 cs2 A1 B1 A2 B2 hlu hd =>
    rcases hd with h1 | h2
    · simp only [dev, hlu, h1, ↓reduceIte]; exact .emptyS
    · simp only [dev, hlu, h2, ↓reduceIte]
      cases ds1.decideEq ds2 <;> exact .emptyS
  | obsEqSigmaTyEq hlu hf hs _ _ _ _ ih1 ih2 ih3 ih4 =>
    simp only [dev, hlu, hf, hs, ↓reduceIte]
    exact parRed_obsEqSigmaTyRHS hclosed ih1 ih2 ih3 ih4
  | @obsEqSigmaTyDisj lu u n1 n2 fs1 ss1 fs2 ss2 A1 B1 A2 B2 hlu hd =>
    rcases hd with h1 | h2
    · simp only [dev, hlu, h1, ↓reduceIte]; exact .emptyS
    · simp only [dev, hlu, h2, ↓reduceIte]
      cases fs1.decideEq fs2 <;> exact .emptyS
  | obsEqWTyEq hlu hu _ _ _ _ ih1 ih2 ih3 ih4 =>
    simp only [dev, hlu, hu, ↓reduceIte]
    exact parRed_obsEqWTyRHS hclosed ih1 ih2 ih3 ih4
  | obsEqWTyDisj hlu hd => simp only [dev, hlu, hd, ↓reduceIte]; exact .emptyS
  | obsEqQuotTyEq hlu hu _ _ _ _ ih1 ih2 ih3 ih4 =>
    simp only [dev, hlu, hu, ↓reduceIte]
    exact parRed_obsEqQuotTyRHS hclosed ih1 ih2 ih3 ih4
  | obsEqQuotTyDisj hlu hd => simp only [dev, hlu, hd, ↓reduceIte]; exact .emptyS
  | obsEqTyDisj hlu ht1 ht2 hne =>
    rw [dev_obsEq_tyDisj env hlu ht1 ht2 hne]; exact .emptyS
  | refl _ _ ih1 ih2 => exact .refl ih1 ih2
  | substS _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 => exact .substS ih1 ih2 ih3 ih4 ih5 ih6
  | cast hf ht he hv ihf iht ihe ihv =>
    unfold dev; split
    · -- sort, sort
      cases hf; cases ht
      split
      · rename_i hs; exact .castSort hs ihv
      · exact .cast (.sort _) (.sort _) ihe ihv
    · -- unit, unit
      cases hf; cases ht; exact .castUnit ihv
    · -- empty, empty
      cases hf; cases ht; exact .castEmpty ihv
    · -- bool, bool
      cases hf; cases ht; exact .castBool ihv
    · -- ulift, ulift
      cases hf; cases ht
      cases ihf with | ulift ihA1 =>
      cases iht with | ulift ihA2 =>
      split
      · rename_i h; simp only [Bool.and_eq_true] at h
        exact .castULift h.1 h.2 ihA1 ihA2 ihe ihv
      · exact .cast (.ulift ihA1) (.ulift ihA2) ihe ihv
    · -- pi, pi
      cases hf; cases ht
      cases ihf with | pi ihA1 ihB1 =>
      cases iht with | pi ihA2 ihB2 =>
      split
      · rename_i h; simp only [Bool.and_eq_true] at h
        exact .castPi h.1 h.2 ihA1 ihB1 ihA2 ihB2 ihe ihv
      · exact .cast (.pi ihA1 ihB1) (.pi ihA2 ihB2) ihe ihv
    · -- sigma, sigma
      cases hf; cases ht
      cases ihf with | sigma ihA1 ihB1 =>
      cases iht with | sigma ihA2 ihB2 =>
      split
      · rename_i h; simp only [Bool.and_eq_true] at h
        exact .castSigma h.1 h.2 ihA1 ihB1 ihA2 ihB2 ihe ihv
      · exact .cast (.sigma ihA1 ihB1) (.sigma ihA2 ihB2) ihe ihv
    · -- wType, wType
      cases hf; cases ht
      cases ihf with | wType ihA1 ihB1 =>
      cases iht with | wType ihA2 ihB2 =>
      split
      · rename_i hu
        split
        · cases hv; cases ihv with | sup _ _ iha ihf0 => exact .castW hu ihA1 ihB1 ihA2 ihB2 ihe iha ihf0
        · exact .cast (.wType ihA1 ihB1) (.wType ihA2 ihB2) ihe ihv
      · exact .cast (.wType ihA1 ihB1) (.wType ihA2 ihB2) ihe ihv
    · -- quot, quot
      cases hf; cases ht
      cases ihf with | quot ihA1 ihR1 ihE1 =>
      cases iht with | quot ihA2 ihR2 ihE2 =>
      split
      · rename_i hu
        split
        · cases hv; cases ihv with | quotMk _ _ _ iha => exact .castQuot hu ihA1 ihA2 ihR2 ihE2 ihe iha
        · exact .cast (.quot ihA1 ihR1 ihE1) (.quot ihA2 ihR2 ihE2) ihe ihv
      · exact .cast (.quot ihA1 ihR1 ihE1) (.quot ihA2 ihR2 ihE2) ihe ihv
    · -- catch-all
      exact .cast ihf iht ihe ihv
  | castSort hs _ ih => simp only [dev, hs, ↓reduceIte]; exact ih
  | castUnit _ ih => exact ih
  | castEmpty _ ih => exact ih
  | castBool _ ih => exact ih
  | castULift hu hv _ _ _ _ ih1 ih2 ih3 ih4 =>
    simp only [dev, hu, hv, Bool.and_self, ↓reduceIte]
    exact .uliftMk ih2 (.cast ih1 ih2 ih3 (.uliftDown ih1 ih4))
  | castPi hd hc _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    simp only [dev, hd, hc, Bool.and_self, ↓reduceIte]
    exact parRed_castPiRHS hclosed ih1 ih2 ih3 ih4 ih5 ih6
  | castSigma hf hs _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    simp only [dev, hf, hs, Bool.and_self, ↓reduceIte]
    exact parRed_castSigmaRHS hclosed ih1 ih2 ih3 ih4 ih5 ih6
  | castW hu _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    simp only [dev, hu, ↓reduceIte]
    exact parRed_castWRHS hclosed ih1 ih2 ih3 ih4 ih5 ih6 ih7
  | castQuot hu _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    simp only [dev, hu, ↓reduceIte]
    exact parRed_castQuotRHS ih1 ih2 ih3 ih4 ih5 ih6
  | castRefl _ _ _ ih1 ih2 ih3 => exact .castRefl ih1 ih2 ih3

/-- **Diamond Property** for `ParRed env`. -/
theorem parRed_diamond {env : Env} (hclosed : ClosedEnv env) {t u1 u2 : Term}
    (h1 : ParRed env t u1) (h2 : ParRed env t u2) :
    ∃ w, ParRed env u1 w ∧ ParRed env u2 w :=
  ⟨dev env t, parRed_takahashi hclosed h1, parRed_takahashi hclosed h2⟩

private theorem strip_lemma {env : Env} (hclosed : ClosedEnv env) {t u1 u2 : Term}
    (h1 : ParRed env t u1) (h2 : ParRedStar env t u2) :
    ∃ w, ParRedStar env u1 w ∧ ParRed env u2 w := by
  induction h2 generalizing u1 with
  | refl _ => exact ⟨u1, .refl u1, h1⟩
  | step hab _ ih =>
    rcases parRed_diamond hclosed h1 hab with ⟨w1, h1w, hbw⟩
    rcases ih hbw with ⟨w, hw1w, hcw⟩
    exact ⟨w, .step h1w hw1w, hcw⟩

/-- **CHURCH–ROSSER CONFLUENCE THEOREM** for `ParRedStar env`
    (covering β, ι, δ, and ALL value-level & type-level OTT `ObsEq`/`Cast` rules). -/
theorem parRedStar_confluence {env : Env} (hclosed : ClosedEnv env) {t u1 u2 : Term}
    (h1 : ParRedStar env t u1) (h2 : ParRedStar env t u2) :
    ∃ w, ParRedStar env u1 w ∧ ParRedStar env u2 w := by
  induction h1 generalizing u2 with
  | refl _ => exact ⟨u2, h2, .refl u2⟩
  | step hab _ ih =>
    rcases strip_lemma hclosed hab h2 with ⟨w1, hbw1, hu2w1⟩
    rcases ih hbw1 with ⟨w, hu1w, hw1w⟩
    exact ⟨w, hu1w, .step hu2w1 hw1w⟩

-- ==================== 5. Canonical Head Preservation & Syntactic Non-Confusion ====================

private theorem parRedStar_sort_aux {env : Env} {a t : Term} (h : ParRedStar env a t) :
    ∀ {s}, a = .sort s → t = .sort s := by
  induction h with
  | refl => intro s hs; exact hs
  | step hab _ ih => intro s hs; subst hs; cases hab; exact ih rfl

theorem parRedStar_sort {env : Env} {s : USort} {t : Term} (h : ParRedStar env (.sort s) t) :
    t = .sort s := parRedStar_sort_aux h rfl

private theorem parRedStar_unitS_aux {env : Env} {a t : Term} (h : ParRedStar env a t) :
    a = .unitS → t = .unitS := by
  induction h with
  | refl => intro hs; exact hs
  | step hab _ ih => intro hs; subst hs; cases hab; exact ih rfl

theorem parRedStar_unitS {env : Env} {t : Term} (h : ParRedStar env .unitS t) : t = .unitS :=
  parRedStar_unitS_aux h rfl

private theorem parRedStar_emptyS_aux {env : Env} {a t : Term} (h : ParRedStar env a t) :
    a = .emptyS → t = .emptyS := by
  induction h with
  | refl => intro hs; exact hs
  | step hab _ ih => intro hs; subst hs; cases hab; exact ih rfl

theorem parRedStar_emptyS {env : Env} {t : Term} (h : ParRedStar env .emptyS t) : t = .emptyS :=
  parRedStar_emptyS_aux h rfl

theorem parRedStar_unitS_neq_emptyS {env : Env} :
    ¬ (∃ w, ParRedStar env .unitS w ∧ ParRedStar env .emptyS w) := by
  rintro ⟨w, h1, h2⟩
  have e1 := parRedStar_unitS h1
  have e2 := parRedStar_emptyS h2
  rw [e1] at e2; cases e2

end Aletheia.Proofs
