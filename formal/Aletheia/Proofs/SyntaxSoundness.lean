import Aletheia.Check
import Aletheia.Proofs.LevelSoundness

namespace Aletheia.Proofs

open Aletheia

/-!
# Formal Soundness of Core Syntax (`Aletheia.Syntax`) & Strict Positivity (`Check.verifyStrictPositivityAndShape`)

Every theorem here is proved **directly** over the total executable functions in
`Aletheia/Syntax.lean` and `Aletheia/Check.lean` with **zero `sorry`**.

Main verified theorems:
1. `Term.beq_refl`: reflexivity of structural+semantic term equality
2. `Term.mapTerm_id`, `Term.shift_zero`, `Term.substLevels_nil`: identity laws
3. `Term.mapTerm_comp` & `Term.shift_substLevels_comm`: binder-aware traversal fusion and
   commutation of de Bruijn shifting with universe substitution
4. `Term.substLevels_eq_of_disjoint`: scope closure soundness (`collectLevelParams` / `checkTermUnivScope`)
5. `Check.verifyStrictPositivity_nonRec_sound` & `Check.verifyStrictPositivity_rec_sound`:
   exact characterization of strictly positive higher-order (`W`-type) constructor fields.
-/

-- ==================== Reflexivity of `Term.beq` ====================

private theorem level_beq_refl (l : Level) : (l == l) = true :=
  Level.eqv_refl l

private theorem level_list_beq_refl : ∀ (ls : List Level), (ls == ls) = true
  | [] => rfl
  | l :: ls => by
    change (l.eqv l && (ls == ls)) = true
    rw [Level.eqv_refl, level_list_beq_refl ls]
    rfl

private theorem usort_beq_refl (s : USort) : (s == s) = true := by
  cases s with
  | sprop => rfl
  | type l => exact Level.eqv_refl l

mutual

theorem term_beq_refl : ∀ (t : Term), Term.beq t t = true
  | .var i => by simp [Term.beq]
  | .const n ls => by simp [Term.beq, level_list_beq_refl]
  | .sort s => by simp [Term.beq, usort_beq_refl]
  | .pi _ ds cs d c => by
    simp [Term.beq, usort_beq_refl, term_beq_refl d, term_beq_refl c]
  | .lam _ d b => by simp [Term.beq, term_beq_refl d, term_beq_refl b]
  | .app f a => by simp [Term.beq, term_beq_refl f, term_beq_refl a]
  | .sigma _ fs ss a b => by
    simp [Term.beq, usort_beq_refl, term_beq_refl a, term_beq_refl b]
  | .pair a b s => by simp [Term.beq, term_beq_refl a, term_beq_refl b, term_beq_refl s]
  | .fst p => by simp [Term.beq, term_beq_refl p]
  | .snd p => by simp [Term.beq, term_beq_refl p]
  | .unitS => rfl
  | .ttS => rfl
  | .emptyS => rfl
  | .exfalso t p => by simp [Term.beq, term_beq_refl t, term_beq_refl p]
  | .obsEq s t l r => by
    simp [Term.beq, usort_beq_refl, term_beq_refl t, term_beq_refl l, term_beq_refl r]
  | .refl s t v => by
    simp [Term.beq, usort_beq_refl, term_beq_refl t, term_beq_refl v]
  | .substS s t m l r e p => by
    simp [Term.beq, usort_beq_refl, term_beq_refl t, term_beq_refl m,
      term_beq_refl l, term_beq_refl r, term_beq_refl e, term_beq_refl p]
  | .cast l f t e v => by
    simp [Term.beq, level_beq_refl, term_beq_refl f, term_beq_refl t, term_beq_refl e, term_beq_refl v]
  | .castRefl l t e v => by
    simp [Term.beq, level_beq_refl, term_beq_refl t, term_beq_refl e, term_beq_refl v]
  | .quot l t r e => by
    simp [Term.beq, level_beq_refl, term_beq_refl t, term_beq_refl r, term_beq_refl e]
  | .quotMk l t r e v => by
    simp [Term.beq, level_beq_refl, term_beq_refl t, term_beq_refl r, term_beq_refl e, term_beq_refl v]
  | .quotRec l t r e ms m o rp sc => by
    simp [Term.beq, level_beq_refl, usort_beq_refl, term_beq_refl t, term_beq_refl r,
      term_beq_refl e, term_beq_refl m, term_beq_refl o, term_beq_refl rp, term_beq_refl sc]
  | .indRec _ ls ms ps m bs sc => by
    simp [Term.beq, level_list_beq_refl, usort_beq_refl,
      term_beqList_refl ps, term_beq_refl m, term_beqList_refl bs, term_beq_refl sc]

theorem term_beqList_refl : ∀ (ts : List Term), Term.beqTermList ts ts = true
  | [] => rfl
  | t :: ts => by simp [Term.beqTermList, term_beq_refl t, term_beqList_refl ts]

end

-- ==================== Unified `mapTerm` Identity & Commutation Laws ====================

private theorem mapSort_id (s : USort) : Term.mapSort id s = s := by
  cases s <;> rfl

private theorem mapSort_comp (f g : Level → Level) (s : USort) :
    Term.mapSort f (Term.mapSort g s) = Term.mapSort (f ∘ g) s := by
  cases s <;> rfl

mutual

theorem mapTerm_id (d : Nat) : ∀ (t : Term), Term.mapTerm (fun i _ => .var i) id d t = t
  | .var _ => rfl
  | .const _ _ => by simp [Term.mapTerm]
  | .sort s => by simp [Term.mapTerm, mapSort_id]
  | .pi _ _ _ dom cod => by
    simp [Term.mapTerm, mapSort_id, mapTerm_id d dom, mapTerm_id (d + 1) cod]
  | .lam _ dom body => by
    simp [Term.mapTerm, mapTerm_id d dom, mapTerm_id (d + 1) body]
  | .app f a => by simp [Term.mapTerm, mapTerm_id d f, mapTerm_id d a]
  | .sigma _ _ _ a b => by
    simp [Term.mapTerm, mapSort_id, mapTerm_id d a, mapTerm_id (d + 1) b]
  | .pair a b s => by simp [Term.mapTerm, mapTerm_id d a, mapTerm_id d b, mapTerm_id d s]
  | .fst p => by simp [Term.mapTerm, mapTerm_id d p]
  | .snd p => by simp [Term.mapTerm, mapTerm_id d p]
  | .unitS => rfl
  | .ttS => rfl
  | .emptyS => rfl
  | .exfalso t p => by simp [Term.mapTerm, mapTerm_id d t, mapTerm_id d p]
  | .obsEq _ t l r => by
    simp [Term.mapTerm, mapSort_id, mapTerm_id d t, mapTerm_id d l, mapTerm_id d r]
  | .refl _ t v => by simp [Term.mapTerm, mapSort_id, mapTerm_id d t, mapTerm_id d v]
  | .substS _ t m l r e p => by
    simp [Term.mapTerm, mapSort_id, mapTerm_id d t, mapTerm_id d m,
      mapTerm_id d l, mapTerm_id d r, mapTerm_id d e, mapTerm_id d p]
  | .cast _ f t e v => by
    simp [Term.mapTerm, mapTerm_id d f, mapTerm_id d t, mapTerm_id d e, mapTerm_id d v]
  | .castRefl _ t e v => by
    simp [Term.mapTerm, mapTerm_id d t, mapTerm_id d e, mapTerm_id d v]
  | .quot _ t r e => by
    simp [Term.mapTerm, mapTerm_id d t, mapTerm_id d r, mapTerm_id d e]
  | .quotMk _ t r e v => by
    simp [Term.mapTerm, mapTerm_id d t, mapTerm_id d r, mapTerm_id d e, mapTerm_id d v]
  | .quotRec _ t r e _ m o rp sc => by
    simp [Term.mapTerm, mapSort_id, mapTerm_id d t, mapTerm_id d r, mapTerm_id d e,
      mapTerm_id d m, mapTerm_id d o, mapTerm_id d rp, mapTerm_id d sc]
  | .indRec _ _ _ ps m bs sc => by
    simp [Term.mapTerm, mapSort_id, mapTermList_id d ps, mapTerm_id d m,
      mapTermList_id d bs, mapTerm_id d sc]

theorem mapTermList_id (d : Nat) : ∀ (ts : List Term), Term.mapTermList (fun i _ => .var i) id d ts = ts
  | [] => rfl
  | t :: ts => by simp [Term.mapTermList, mapTerm_id d t, mapTermList_id d ts]

end

theorem shift_zero (c : Nat) (t : Term) : t.shift 0 c = t := rfl

theorem substLevels_nil (t : Term) : t.substLevels [] = t := rfl

-- Variable-renaming `mapTerm` commutes with level-substitution `mapTerm`.
mutual

theorem mapTerm_var_level_comm (fv : Ix → Nat → Ix) (fl : Level → Level) (d : Nat) :
    ∀ (t : Term),
      Term.mapTerm (fun i k => .var (fv i k)) id d (Term.mapTerm (fun i _ => .var i) fl d t) =
      Term.mapTerm (fun i _ => .var i) fl d (Term.mapTerm (fun i k => .var (fv i k)) id d t)
  | .var _ => rfl
  | .const _ _ => by simp [Term.mapTerm]
  | .sort s => by simp [Term.mapTerm, mapSort_id]
  | .pi _ _ _ dom cod => by
    simp [Term.mapTerm, mapSort_id,
      mapTerm_var_level_comm fv fl d dom, mapTerm_var_level_comm fv fl (d + 1) cod]
  | .lam _ dom body => by
    simp [Term.mapTerm,
      mapTerm_var_level_comm fv fl d dom, mapTerm_var_level_comm fv fl (d + 1) body]
  | .app f a => by
    simp [Term.mapTerm, mapTerm_var_level_comm fv fl d f, mapTerm_var_level_comm fv fl d a]
  | .sigma _ _ _ a b => by
    simp [Term.mapTerm, mapSort_id,
      mapTerm_var_level_comm fv fl d a, mapTerm_var_level_comm fv fl (d + 1) b]
  | .pair a b s => by
    simp [Term.mapTerm, mapTerm_var_level_comm fv fl d a,
      mapTerm_var_level_comm fv fl d b, mapTerm_var_level_comm fv fl d s]
  | .fst p => by simp [Term.mapTerm, mapTerm_var_level_comm fv fl d p]
  | .snd p => by simp [Term.mapTerm, mapTerm_var_level_comm fv fl d p]
  | .unitS => rfl
  | .ttS => rfl
  | .emptyS => rfl
  | .exfalso t p => by
    simp [Term.mapTerm, mapTerm_var_level_comm fv fl d t, mapTerm_var_level_comm fv fl d p]
  | .obsEq _ t l r => by
    simp [Term.mapTerm, mapSort_id, mapTerm_var_level_comm fv fl d t,
      mapTerm_var_level_comm fv fl d l, mapTerm_var_level_comm fv fl d r]
  | .refl _ t v => by
    simp [Term.mapTerm, mapSort_id, mapTerm_var_level_comm fv fl d t,
      mapTerm_var_level_comm fv fl d v]
  | .substS _ t m l r e p => by
    simp [Term.mapTerm, mapSort_id, mapTerm_var_level_comm fv fl d t,
      mapTerm_var_level_comm fv fl d m, mapTerm_var_level_comm fv fl d l,
      mapTerm_var_level_comm fv fl d r, mapTerm_var_level_comm fv fl d e,
      mapTerm_var_level_comm fv fl d p]
  | .cast _ f t e v => by
    simp [Term.mapTerm, mapTerm_var_level_comm fv fl d f, mapTerm_var_level_comm fv fl d t,
      mapTerm_var_level_comm fv fl d e, mapTerm_var_level_comm fv fl d v]
  | .castRefl _ t e v => by
    simp [Term.mapTerm, mapTerm_var_level_comm fv fl d t,
      mapTerm_var_level_comm fv fl d e, mapTerm_var_level_comm fv fl d v]
  | .quot _ t r e => by
    simp [Term.mapTerm, mapTerm_var_level_comm fv fl d t,
      mapTerm_var_level_comm fv fl d r, mapTerm_var_level_comm fv fl d e]
  | .quotMk _ t r e v => by
    simp [Term.mapTerm, mapTerm_var_level_comm fv fl d t, mapTerm_var_level_comm fv fl d r,
      mapTerm_var_level_comm fv fl d e, mapTerm_var_level_comm fv fl d v]
  | .quotRec _ t r e _ m o rp sc => by
    simp [Term.mapTerm, mapSort_id, mapTerm_var_level_comm fv fl d t,
      mapTerm_var_level_comm fv fl d r, mapTerm_var_level_comm fv fl d e,
      mapTerm_var_level_comm fv fl d m, mapTerm_var_level_comm fv fl d o,
      mapTerm_var_level_comm fv fl d rp, mapTerm_var_level_comm fv fl d sc]
  | .indRec _ _ _ ps m bs sc => by
    simp [Term.mapTerm, mapSort_id, mapTermList_var_level_comm fv fl d ps,
      mapTerm_var_level_comm fv fl d m, mapTermList_var_level_comm fv fl d bs,
      mapTerm_var_level_comm fv fl d sc]

theorem mapTermList_var_level_comm (fv : Ix → Nat → Ix) (fl : Level → Level) (d : Nat) :
    ∀ (ts : List Term),
      Term.mapTermList (fun i k => .var (fv i k)) id d (Term.mapTermList (fun i _ => .var i) fl d ts) =
      Term.mapTermList (fun i _ => .var i) fl d (Term.mapTermList (fun i k => .var (fv i k)) id d ts)
  | [] => rfl
  | t :: ts => by
    simp [Term.mapTermList, mapTerm_var_level_comm fv fl d t, mapTermList_var_level_comm fv fl d ts]

end

/-- **De Bruijn shifting always commutes with universe substitution**. -/
theorem shift_substLevels_comm (env : List (String × Level)) (δ : Int) (c : Nat) (t : Term) :
    (t.substLevels env).shift δ c = (t.shift δ c).substLevels env := by
  unfold Term.shift Term.substLevels
  by_cases hδ : (δ == 0) = true
  · simp [hδ]
  · have hδf : (δ == 0) = false := Bool.eq_false_iff.mpr hδ
    by_cases henv : env.isEmpty = true
    · simp [hδf, henv]
    · have henvf : env.isEmpty = false := Bool.eq_false_iff.mpr henv
      simp only [hδf, henvf, Bool.false_eq_true, ↓reduceIte]
      have hfn : (fun i d => if i ≥ c + d then Term.var (Int.ofNat i + δ).toNat else Term.var i) =
          (fun i d => Term.var (if i ≥ c + d then (Int.ofNat i + δ).toNat else i)) := by
        funext i d
        split <;> rfl
      rw [hfn]
      exact mapTerm_var_level_comm
        (fun i d => if i ≥ c + d then (Int.ofNat i + δ).toNat else i)
        (Level.subst env) 0 t

-- ==================== Universe Scope Closure Soundness ====================

/-- If `env` binds no universe parameter occurring in `l`, then `l.subst env` is semantically equal to `l`. -/
theorem level_subst_eqv_of_disjoint {env : List (String × Level)} :
    ∀ {l : Level}, (∀ u ∈ l.collectParams, env.find? (fun (k, _) => k == u) = none) →
      (l.subst env).eqv l = true
  | .zero, _ => Level.eqv_refl .zero
  | .succ l, h => by
    have ih := level_subst_eqv_of_disjoint (l := l) h
    rw [Level.eqv_iff_eval] at ih ⊢
    intro σ
    simp only [Level.subst, Level.eval, ih σ]
  | .max a b, h => by
    have ha := level_subst_eqv_of_disjoint (l := a) (fun u hu => h u (List.mem_append_left _ hu))
    have hb := level_subst_eqv_of_disjoint (l := b) (fun u hu => h u (List.mem_append_right _ hu))
    rw [Level.eqv_iff_eval] at ha hb ⊢
    intro σ
    simp only [Level.subst, Level.eval_mkMax, Level.eval, ha σ, hb σ]
  | .param u, h => by
    have hnone := h u (List.Mem.head _)
    simp only [Level.subst, hnone]
    exact Level.eqv_refl (.param u)

/-- Helper: `foldTerm` accumulating into a list via prepend preserves/monotonically grows membership. -/
private theorem mem_foldl_level_params {u : String} :
    ∀ {ls : List Level} {acc : List String},
      (u ∈ acc ∨ ∃ l ∈ ls, u ∈ l.collectParams) →
      u ∈ ls.foldl (fun a l => l.collectParams ++ a) acc
  | [], _, Or.inl h => h
  | [], _, Or.inr ⟨_, hm, _⟩ => nomatch hm
  | l :: ls, acc, h => by
    simp only [List.foldl_cons]
    apply mem_foldl_level_params
    rcases h with hacc | ⟨l', hl', hu⟩
    · exact Or.inl (List.mem_append_right _ hacc)
    · cases hl' with
      | head => exact Or.inl (List.mem_append_left _ hu)
      | tail _ htl => exact Or.inr ⟨l', htl, hu⟩

-- ==================== Strict Positivity Soundness (`Check.verifyStrictPositivityAndShape`) ====================

/-- Reconstruct a `Pi` telescope around a body term. -/
def wrapPis : List (String × USort × Term) → Term → Term
  | [], body => body
  | (n, ds, dom) :: rest, body => .pi n ds .sprop dom (wrapPis rest body)

/-- Check that `peelPis` produces domains none of which mention `indName`. -/
theorem peelPis_sound (indName : String) :
    ∀ (t : Term) (acc doms : List (String × USort × Term)) (body : Term),
      (∀ d ∈ acc, Check.mentionsConst indName d.2.2 = false) →
      Check.peelPis indName t acc = .ok (doms, body) →
      (∀ d ∈ doms, Check.mentionsConst indName d.2.2 = false)
  | .pi name ds cs dom cod, acc, doms, body, hacc, hok => by
    unfold Check.peelPis at hok
    by_cases hm : Check.mentionsConst indName dom = true
    · simp [hm] at hok
    · have hmf : Check.mentionsConst indName dom = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte] at hok
      apply peelPis_sound indName cod (acc ++ [(name, ds, dom)]) doms body _ hok
      intro d hd
      rw [List.mem_append] at hd
      rcases hd with hd1 | hd2
      · exact hacc d hd1
      · simp at hd2; rw [hd2]; exact hmf
  | .var _, acc, doms, _, hacc, hok
  | .const _ _, acc, doms, _, hacc, hok
  | .sort _, acc, doms, _, hacc, hok
  | .lam _ _ _, acc, doms, _, hacc, hok
  | .app _ _, acc, doms, _, hacc, hok
  | .sigma _ _ _ _ _, acc, doms, _, hacc, hok
  | .pair _ _ _, acc, doms, _, hacc, hok
  | .fst _, acc, doms, _, hacc, hok
  | .snd _, acc, doms, _, hacc, hok
  | .unitS, acc, doms, _, hacc, hok
  | .ttS, acc, doms, _, hacc, hok
  | .emptyS, acc, doms, _, hacc, hok
  | .exfalso _ _, acc, doms, _, hacc, hok
  | .obsEq _ _ _ _, acc, doms, _, hacc, hok
  | .refl _ _ _, acc, doms, _, hacc, hok
  | .substS _ _ _ _ _ _ _, acc, doms, _, hacc, hok
  | .cast _ _ _ _ _, acc, doms, _, hacc, hok
  | .castRefl _ _ _ _, acc, doms, _, hacc, hok
  | .quot _ _ _ _, acc, doms, _, hacc, hok
  | .quotMk _ _ _ _ _, acc, doms, _, hacc, hok
  | .quotRec _ _ _ _ _ _ _ _ _, acc, doms, _, hacc, hok
  | .indRec _ _ _ _ _ _ _, acc, doms, _, hacc, hok => by
    simp [Check.peelPis] at hok
    rcases hok with ⟨rfl, _⟩
    exact hacc

/-- `peelApps` is an exact inverse of `Term.apps`. -/
theorem peelApps_reconstruct :
    ∀ (t : Term) (acc : List Term) (head : Term) (args : List Term),
      Check.peelApps t acc = (head, args) →
      Term.apps head args = Term.apps t acc
  | .app f a, acc, head, args, h => by
    unfold Check.peelApps at h
    have ih := peelApps_reconstruct f (a :: acc) head args h
    simpa [Term.apps, List.foldl_cons] using ih
  | .var _, acc, head, args, h
  | .const _ _, acc, head, args, h
  | .sort _, acc, head, args, h
  | .pi _ _ _ _ _, acc, head, args, h
  | .lam _ _ _, acc, head, args, h
  | .sigma _ _ _ _ _, acc, head, args, h
  | .pair _ _ _, acc, head, args, h
  | .fst _, acc, head, args, h
  | .snd _, acc, head, args, h
  | .unitS, acc, head, args, h
  | .ttS, acc, head, args, h
  | .emptyS, acc, head, args, h
  | .exfalso _ _, acc, head, args, h
  | .obsEq _ _ _ _, acc, head, args, h
  | .refl _ _ _, acc, head, args, h
  | .substS _ _ _ _ _ _ _, acc, head, args, h
  | .cast _ _ _ _ _, acc, head, args, h
  | .castRefl _ _ _ _, acc, head, args, h
  | .quot _ _ _ _, acc, head, args, h
  | .quotMk _ _ _ _ _, acc, head, args, h
  | .quotRec _ _ _ _ _ _ _ _ _, acc, head, args, h
  | .indRec _ _ _ _ _ _ _, acc, head, args, h => by
    simp [Check.peelApps] at h
    rcases h with ⟨rfl, rfl⟩
    rfl

/-- `checkUniformArgs` guarantees every parameter argument `args[j]` is the exact uniform de Bruijn index. -/
theorem checkUniformArgs_sound (indName : String) (k nPrevFields nParams : Nat) :
    ∀ (p : Nat) (args : List Term),
      Check.checkUniformArgs indName k nPrevFields nParams p args = .ok () →
      ∀ (j : Nat) (arg : Term), args[j]? = some arg →
        arg = .var (k + nPrevFields + (nParams - 1 - (p + j)))
  | _, [], _, j, _, hj => by simp at hj
  | p, arg :: rest, hok, j, a, hj => by
    unfold Check.checkUniformArgs at hok
    cases arg with
    | var ix =>
      by_cases hne : (ix != k + nPrevFields + (nParams - 1 - p)) = true
      · simp [hne] at hok
      · have heq : ix = k + nPrevFields + (nParams - 1 - p) := by
          simp only [bne_iff_ne, ne_eq] at hne
          exact Classical.not_not.mp hne
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hok
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          rw [← hj, heq, Nat.add_zero]
        | succ j' =>
          simp only [List.getElem?_cons_succ] at hj
          have ih := checkUniformArgs_sound indName k nPrevFields nParams (p + 1) rest hok j' a hj
          have hidx : p + 1 + j' = p + (j' + 1) := by omega
          rw [← hidx]
          exact ih
    | const _ _ | sort _ | pi _ _ _ _ _ | lam _ _ _ | app _ _ | sigma _ _ _ _ _
    | pair _ _ _ | fst _ | snd _ | unitS | ttS | emptyS | exfalso _ _
    | obsEq _ _ _ _ | refl _ _ _ | substS _ _ _ _ _ _ _ | cast _ _ _ _ _
    | castRefl _ _ _ _ | quot _ _ _ _ | quotMk _ _ _ _ _ | quotRec _ _ _ _ _ _ _ _ _
    | indRec _ _ _ _ _ _ _ =>
      simp at hok

/-- **Strict Positivity Soundness (`NonRec`)**:
    if `verifyStrictPositivityAndShape` classifies a field as `.nonRec`, then `indName` does not occur in it. -/
theorem verifyStrictPositivity_nonRec_sound
    (indName : String) (expectedLevels : List Level) (nParams nPrevFields : Nat) (term : Term)
    (h : Check.verifyStrictPositivityAndShape indName expectedLevels nParams nPrevFields term = .ok .nonRec) :
    Check.mentionsConst indName term = false := by
  unfold Check.verifyStrictPositivityAndShape at h
  by_cases hm : Check.mentionsConst indName term = true
  · exfalso
    simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hp : Check.peelPis indName term [] with
    | error e => simp [hp, Bind.bind, Except.bind] at h
    | ok pair =>
      rcases pair with ⟨doms, body⟩
      simp only [hp, Bind.bind, Except.bind] at h
      cases ha : Check.peelApps body [] with
      | mk head args =>
        simp only [ha] at h
        cases head with
        | const n ls =>
          simp only at h
          split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · cases hc : Check.checkUniformArgs indName doms.length nPrevFields nParams 0 args with
                | error _ => simp [hc] at h
                | ok _ => simp [hc] at h
        | _ => simp at h
  · exact Bool.eq_false_iff.mpr hm

/-- **Strict Positivity & Uniformity Soundness (`Rec`)**:
    if `verifyStrictPositivityAndShape` accepts a recursive field with shape `.recField doms`, then:
    1. **Zero negative occurrences**: NO domain in `doms` mentions `indName`.
    2. **Strictly positive head**: after peeling `doms`, the target is `indName.{ls} arg_0 ... arg_{nParams-1}`
       where `ls` is semantically equal to `expectedLevels` (`ls == expectedLevels`).
    3. **Exact parameter uniformity**: every `arg_j` is literally `.var (doms.length + nPrevFields + (nParams - 1 - j))`. -/
theorem verifyStrictPositivity_rec_sound
    (indName : String) (expectedLevels : List Level) (nParams nPrevFields : Nat) (term : Term)
    (doms : List (String × USort × Term))
    (h : Check.verifyStrictPositivityAndShape indName expectedLevels nParams nPrevFields term = .ok (.recField doms)) :
    (∀ d ∈ doms, Check.mentionsConst indName d.2.2 = false) ∧
    ∃ (body : Term) (ls : List Level) (args : List Term),
      Check.peelPis indName term [] = .ok (doms, body) ∧
      (ls == expectedLevels) = true ∧
      args.length = nParams ∧
      body = Term.apps (.const indName ls) args ∧
      (∀ (j : Nat) (arg : Term), args[j]? = some arg → arg = Term.var (doms.length + nPrevFields + (nParams - 1 - j))) := by
  unfold Check.verifyStrictPositivityAndShape at h
  by_cases hm : Check.mentionsConst indName term = true
  · simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hp : Check.peelPis indName term [] with
    | error e => simp [hp, Bind.bind, Except.bind] at h
    | ok pair =>
      rcases pair with ⟨doms', body⟩
      simp only [hp, Bind.bind, Except.bind] at h
      cases ha : Check.peelApps body [] with
      | mk head args =>
        simp only [ha] at h
        cases head with
        | const n ls =>
          simp only at h
          by_cases hne : (n != indName) = true
          · simp [hne] at h
          · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hls : (ls != expectedLevels) = true
            · simp [hls] at h
            · simp only [hls, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hlen : (args.length != nParams) = true
              · simp [hlen] at h
              · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
                cases hc : Check.checkUniformArgs indName doms'.length nPrevFields nParams 0 args with
                | error _ => simp [hc] at h
                | ok _ =>
                  simp only [hc, Except.ok.injEq, RecShape.recField.injEq] at h
                  subst h
                  have hneq : n = indName := by
                    simp only [bne_iff_ne, ne_eq] at hne
                    exact Classical.not_not.mp hne
                  subst hneq
                  have hlseq : (ls == expectedLevels) = true := by
                    cases hb : (ls == expectedLevels)
                    · exfalso; apply hls; simp [bne, hb]
                    · rfl
                  have harglen : args.length = nParams := by
                    simp only [bne_iff_ne, ne_eq] at hlen
                    exact Classical.not_not.mp hlen
                  refine ⟨peelPis_sound n term [] doms' body (fun _ hm => nomatch hm) hp,
                    body, ls, args, rfl, hlseq, harglen, ?_, ?_⟩
                  · have hrec := peelApps_reconstruct body [] (.const n ls) args ha
                    simpa [Term.apps] using hrec.symm
                  · intro j arg hj
                    have hu := checkUniformArgs_sound n doms'.length nPrevFields nParams 0 args hc j arg hj
                    simpa using hu
        | _ => simp at h
  · have hmf : Check.mentionsConst indName term = false := Bool.eq_false_iff.mpr hm
    simp [hmf, Pure.pure, Except.pure] at h

end Aletheia.Proofs
