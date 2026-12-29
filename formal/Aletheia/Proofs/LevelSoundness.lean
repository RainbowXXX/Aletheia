import Aletheia.Level

namespace Aletheia.Proofs

open Aletheia

/-!
# Formal Soundness & Completeness of Aletheia's Universe Algebra (`Aletheia.Level`, `Aletheia.USort`)

Every theorem in this module is proved **directly** over the actual executable functions
in `Aletheia/Level.lean` with **zero `sorry`** and **zero extra axioms**.

Main verified theorems:
1. `Level.leq_iff_eval`: `a.leq b = true ↔ ∀ σ, a.eval σ ≤ b.eval σ` (exact soundness & completeness)
2. `Level.eqv_iff_eval`: `a.eqv b = true ↔ ∀ σ, a.eval σ = b.eval σ` (exact equivalence)
3. `Level.decideEq_equal_sound` / `Level.decideEq_disjoint_sound`: three-valued decision soundness
4. `Level.leq_subst` / `Level.eqv_subst` / `Level.decideEq_equal_subst` / `Level.decideEq_disjoint_subst`:
   universe substitution stability (proves P0 #1/#2 structurally impossible)
5. `Level.canonicalDecompose_eq_iff`: `a.canonicalDecompose = b.canonicalDecompose ↔ a.eqv b = true`
   (proves canonical `Hash` agrees with semantic `Eq`)
6. `Level.eval_normalize` / `Level.eval_mkMax`: normalization & `mkMax` preserve exact semantics
7. `USort.leq_*`, `USort.decideEq_*`, `USort.piSort_*`, `USort.sigmaSort_*`, `USort.join_*`:
   full sort algebra laws.
-/

private theorem nat_max_eq (a b : Nat) : Nat.max a b = max a b := rfl

-- ==================== Helper Lemmas on String Order & Sorted Assoc Lists ====================

section AssocList

private theorem string_lt_irrefl (a : String) : ¬ (a < a) := Std.lt_irrefl

private theorem string_lt_trans {a b c : String} (h1 : a < b) (h2 : b < c) : a < c :=
  Std.lt_trans h1 h2

private theorem string_trichotomy (a b : String) : a = b ∨ a < b ∨ b < a := by
  by_cases h1 : a < b
  · exact Or.inr (Or.inl h1)
  · by_cases h2 : b < a
    · exact Or.inr (Or.inr h2)
    · exact Or.inl (Std.le_antisymm (Std.not_lt.mp h2) (Std.not_lt.mp h1))

/-- Strictly ascending key order invariant for decomposition association lists. -/
def Sorted : List (String × Nat) → Prop
  | [] => True
  | (k, _) :: rest => (∀ p ∈ rest, k < p.1) ∧ Sorted rest

theorem sorted_insertMax (k : String) (v : Nat) :
    ∀ {ps : List (String × Nat)}, Sorted ps → Sorted (Level.insertMax k v ps)
  | [], _ => by simp [Level.insertMax, Sorted]
  | (k', v') :: rest, ⟨hall, hrest⟩ => by
    unfold Level.insertMax
    by_cases heq : k == k'
    · simp only [heq, ↓reduceIte]
      exact ⟨hall, hrest⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : k < k'
      · simp only [hlt, ↓reduceIte]
        refine ⟨?_, ⟨hall, hrest⟩⟩
        intro p hp
        cases hp with
        | head => exact hlt
        | tail _ hm => exact string_lt_trans hlt (hall p hm)
      · simp only [hlt, ↓reduceIte]
        have hk'_lt_k : k' < k := by
          rcases string_trichotomy k k' with rfl | h1 | h2
          · simp at heq
          · exact absurd h1 hlt
          · exact h2
        refine ⟨?_, sorted_insertMax k v hrest⟩
        intro p hp
        have hmem : ∀ {xs : List (String × Nat)} {q : String × Nat},
            q ∈ Level.insertMax k v xs → q.1 = k ∨ ∃ w, (q.1, w) ∈ xs := by
          intro xs
          induction xs with
          | nil =>
            intro q hq
            simp [Level.insertMax] at hq
            subst hq
            exact Or.inl rfl
          | cons hd tl ih =>
            intro q hq
            unfold Level.insertMax at hq
            split at hq
            · simp at hq
              rcases hq with rfl | htl
              · exact Or.inr ⟨hd.2, List.Mem.head _⟩
              · exact Or.inr ⟨q.2, List.Mem.tail _ htl⟩
            · split at hq
              · simp at hq
                rcases hq with rfl | rfl | htl
                · exact Or.inl rfl
                · exact Or.inr ⟨hd.2, List.Mem.head _⟩
                · exact Or.inr ⟨q.2, List.Mem.tail _ htl⟩
              · simp at hq
                rcases hq with rfl | htl
                · exact Or.inr ⟨hd.2, List.Mem.head _⟩
                · rcases ih htl with hkey | ⟨w, hw⟩
                  · exact Or.inl hkey
                  · exact Or.inr ⟨w, List.Mem.tail _ hw⟩
        rcases hmem hp with hkey | ⟨w, hw⟩
        · rw [hkey]; exact hk'_lt_k
        · exact hall (p.1, w) hw

theorem sorted_collect (off : Nat) :
    ∀ (l : Level) {acc : Nat × List (String × Nat)},
      Sorted acc.2 → Sorted (Level.collect off acc l).2
  | .zero, _, hs => hs
  | .succ l, _, hs => sorted_collect (off + 1) l hs
  | .max a b, _, hs => sorted_collect off b (sorted_collect off a hs)
  | .param u, _, hs => sorted_insertMax u off hs

theorem sorted_decompose (l : Level) : Sorted l.decompose.2 :=
  sorted_collect 0 l trivial

theorem lookupOpt_none_of_lt {k : String} :
    ∀ {ps : List (String × Nat)}, (∀ p ∈ ps, k < p.1) → Level.lookupOpt k ps = none
  | [], _ => rfl
  | (k', v') :: rest, hall => by
    unfold Level.lookupOpt
    have hk : k < k' := hall (k', v') (List.Mem.head _)
    have hne : (k == k') = false := by
      cases h : (k == k')
      · rfl
      · exfalso
        have heq : k = k' := by simpa using h
        subst heq
        exact string_lt_irrefl k hk
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact lookupOpt_none_of_lt (fun p hp => hall p (List.Mem.tail _ hp))

theorem lookupOpt_mem_of_sorted {ps : List (String × Nat)} (hs : Sorted ps)
    {k : String} {v : Nat} (hmem : (k, v) ∈ ps) : Level.lookupOpt k ps = some v := by
  induction ps with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hs with ⟨hall, htl⟩
    unfold Level.lookupOpt
    cases hmem with
    | head =>
      simp
    | tail _ hmem' =>
      have hlt : hd.1 < k := hall (k, v) hmem'
      have hne : (k == hd.1) = false := by
        cases h : (k == hd.1)
        · rfl
        · exfalso
          have heq : k = hd.1 := by simpa using h
          rw [heq] at hlt
          exact string_lt_irrefl hd.1 hlt
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih htl hmem'

theorem mem_of_lookupOpt {k : String} {v : Nat} :
    ∀ {ps : List (String × Nat)}, Level.lookupOpt k ps = some v → (k, v) ∈ ps
  | [], h => by cases h
  | (k', v') :: rest, h => by
    unfold Level.lookupOpt at h
    by_cases heq : k == k'
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      have hkeq : k = k' := by simpa using heq
      subst hkeq; subst h
      exact List.Mem.head _
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      exact List.Mem.tail _ (mem_of_lookupOpt h)

theorem sorted_eq_of_lookupOpt_eq :
    ∀ {p1 p2 : List (String × Nat)},
      Sorted p1 → Sorted p2 →
      (∀ k, Level.lookupOpt k p1 = Level.lookupOpt k p2) →
      p1 = p2
  | [], [], _, _, _ => rfl
  | [], (k, _) :: _, _, _, h => by
    have hk := h k
    simp [Level.lookupOpt] at hk
  | (k, _) :: _, [], _, _, h => by
    have hk := h k
    simp [Level.lookupOpt] at hk
  | (k1, v1) :: r1, (k2, v2) :: r2, ⟨hall1, hr1⟩, ⟨hall2, hr2⟩, h => by
    have h1 := h k1
    have h2 := h k2
    have hkeq : k1 = k2 := by
      rcases string_trichotomy k1 k2 with rfl | hlt | hgt
      · rfl
      · exfalso
        have hnone : Level.lookupOpt k1 ((k2, v2) :: r2) = none := by
          apply lookupOpt_none_of_lt
          intro p hp
          cases hp with
          | head => exact hlt
          | tail _ hm => exact string_lt_trans hlt (hall2 p hm)
        rw [hnone] at h1
        simp [Level.lookupOpt] at h1
      · exfalso
        have hnone : Level.lookupOpt k2 ((k1, v1) :: r1) = none := by
          apply lookupOpt_none_of_lt
          intro p hp
          cases hp with
          | head => exact hgt
          | tail _ hm => exact string_lt_trans hgt (hall1 p hm)
        rw [hnone] at h2
        simp [Level.lookupOpt] at h2
    subst hkeq
    have hveq : v1 = v2 := by
      simp [Level.lookupOpt] at h1
      exact h1
    subst hveq
    congr 1
    apply sorted_eq_of_lookupOpt_eq hr1 hr2
    intro k
    by_cases hk : k = k1
    · subst hk
      rw [lookupOpt_none_of_lt hall1, lookupOpt_none_of_lt hall2]
    · have hne : (k == k1) = false := by
        cases hc : (k == k1)
        · rfl
        · exact absurd (by simpa using hc) hk
      have := h k
      simp only [Level.lookupOpt, hne, Bool.false_eq_true, ↓reduceIte] at this
      exact this

end AssocList

-- ==================== Semantic Evaluation of Decompositions ====================

section DecompEval

/-- Semantic value of a decomposed level `(c, ps)` under assignment `σ`. -/
def evalDecomp (σ : String → Nat) (c : Nat) (ps : List (String × Nat)) : Nat :=
  ps.foldl (fun acc p => max acc (σ p.1 + p.2)) c

theorem evalDecomp_nil (σ : String → Nat) (c : Nat) : evalDecomp σ c [] = c := rfl

theorem evalDecomp_cons (σ : String → Nat) (c : Nat) (p : String × Nat) (ps : List (String × Nat)) :
    evalDecomp σ c (p :: ps) = evalDecomp σ (max c (σ p.1 + p.2)) ps := rfl

theorem evalDecomp_max_init (σ : String → Nat) (c1 c2 : Nat) :
    ∀ (ps : List (String × Nat)),
      evalDecomp σ (max c1 c2) ps = max c1 (evalDecomp σ c2 ps)
  | [] => rfl
  | p :: ps => by
    simp only [evalDecomp_cons]
    rw [Nat.max_assoc, evalDecomp_max_init]

theorem evalDecomp_cons' (σ : String → Nat) (c : Nat) (p : String × Nat) (ps : List (String × Nat)) :
    evalDecomp σ c (p :: ps) = max (evalDecomp σ c ps) (σ p.1 + p.2) := by
  rw [evalDecomp_cons, Nat.max_comm c (σ p.1 + p.2), evalDecomp_max_init, Nat.max_comm]

theorem evalDecomp_insertMax (σ : String → Nat) (c : Nat) (k : String) (v : Nat) :
    ∀ (ps : List (String × Nat)),
      evalDecomp σ c (Level.insertMax k v ps) = max (evalDecomp σ c ps) (σ k + v)
  | [] => by simp [Level.insertMax, evalDecomp]
  | (k', v') :: rest => by
    unfold Level.insertMax
    by_cases heq : k == k'
    · have hkeq : k = k' := by simpa using heq
      subst hkeq
      simp only [beq_self_eq_true, ↓reduceIte, evalDecomp_cons', nat_max_eq]
      omega
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : k < k'
      · simp only [hlt, ↓reduceIte, evalDecomp_cons']
      · simp only [hlt, ↓reduceIte, evalDecomp_cons', evalDecomp_insertMax]
        omega

theorem evalDecomp_collect (σ : String → Nat) (off : Nat) :
    ∀ (l : Level) (acc : Nat × List (String × Nat)),
      evalDecomp σ (Level.collect off acc l).1 (Level.collect off acc l).2 =
      max (evalDecomp σ acc.1 acc.2) (l.eval σ + off)
  | .zero, (c, ps) => by
    simp only [Level.collect, Level.eval, Nat.zero_add, nat_max_eq]
    rw [Nat.max_comm c off, evalDecomp_max_init, Nat.max_comm]
  | .succ l, acc => by
    simp only [Level.collect, Level.eval]
    rw [evalDecomp_collect σ (off + 1) l acc]
    have h : l.eval σ + (off + 1) = l.eval σ + 1 + off := by omega
    rw [h]
  | .max a b, acc => by
    simp only [Level.collect, Level.eval, nat_max_eq]
    rw [evalDecomp_collect σ off b (Level.collect off acc a)]
    rw [evalDecomp_collect σ off a acc]
    have h : max (a.eval σ) (b.eval σ) + off = max (a.eval σ + off) (b.eval σ + off) := by omega
    rw [h, Nat.max_assoc]
  | .param u, (c, ps) => by
    simp only [Level.collect, Level.eval]
    exact evalDecomp_insertMax σ c u off ps

/-- Exact semantic faithfulness of `Level.decompose`. -/
theorem evalDecomp_decompose (σ : String → Nat) (l : Level) :
    evalDecomp σ l.decompose.1 l.decompose.2 = l.eval σ := by
  unfold Level.decompose
  rw [evalDecomp_collect]
  simp [evalDecomp]

theorem le_evalDecomp_init (σ : String → Nat) (c : Nat) :
    ∀ (ps : List (String × Nat)), c ≤ evalDecomp σ c ps
  | [] => Nat.le_refl _
  | p :: ps => by
    rw [evalDecomp_cons']
    exact Nat.le_trans (le_evalDecomp_init σ c ps) (Nat.le_max_left _ _)

theorem mem_le_evalDecomp (σ : String → Nat) (c : Nat) :
    ∀ {ps : List (String × Nat)} {p : String × Nat}, p ∈ ps → σ p.1 + p.2 ≤ evalDecomp σ c ps
  | [], _, h => nomatch h
  | _ :: ps, p, h => by
    rw [evalDecomp_cons']
    cases h with
    | head => exact Nat.le_max_right _ _
    | tail _ hm => exact Nat.le_trans (mem_le_evalDecomp σ c hm) (Nat.le_max_left _ _)

theorem evalDecomp_le_iff (σ : String → Nat) (c m : Nat) :
    ∀ (ps : List (String × Nat)),
      evalDecomp σ c ps ≤ m ↔ c ≤ m ∧ ∀ p ∈ ps, σ p.1 + p.2 ≤ m
  | [] => by simp [evalDecomp]
  | p :: ps => by
    rw [evalDecomp_cons', Nat.max_le, evalDecomp_le_iff]
    constructor
    · rintro ⟨⟨hc, hps⟩, hp⟩
      refine ⟨hc, fun q hq => ?_⟩
      cases hq with
      | head => exact hp
      | tail _ hm => exact hps q hm
    · rintro ⟨hc, hall⟩
      exact ⟨⟨hc, fun q hq => hall q (List.Mem.tail _ hq)⟩, hall p (List.Mem.head _)⟩

/-- `evalDecomp (fun _ => 0) c ps` equals the foldl `minOther` used in `Level.leq`. -/
theorem evalDecomp_zero_eq_foldl (c : Nat) :
    ∀ (ps : List (String × Nat)),
      evalDecomp (fun _ => 0) c ps = ps.foldl (fun acc (_, off) => Nat.max acc off) c
  | [] => rfl
  | (_, off) :: rest => by
    simp only [evalDecomp_cons, List.foldl_cons, Nat.zero_add, nat_max_eq]
    exact evalDecomp_zero_eq_foldl (max c off) rest

theorem evalDecomp_zero_le (σ : String → Nat) (c : Nat) (ps : List (String × Nat)) :
    evalDecomp (fun _ => 0) c ps ≤ evalDecomp σ c ps := by
  rw [evalDecomp_le_iff]
  refine ⟨le_evalDecomp_init σ c ps, fun p hp => ?_⟩
  have h1 := mem_le_evalDecomp σ c hp
  omega

end DecompEval

-- ==================== Main Universe Algebra Theorems ====================

namespace Level

/-- **Soundness of `Level.leq`**: syntactic `a.leq b = true` implies `a.eval σ ≤ b.eval σ` for EVERY `σ`. -/
theorem leq_sound {a b : Level} (h : a.leq b = true) (σ : String → Nat) :
    a.eval σ ≤ b.eval σ := by
  rw [← evalDecomp_decompose σ a, ← evalDecomp_decompose σ b]
  unfold Level.leq at h
  simp only at h
  let c1 := a.decompose.1
  let p1 := a.decompose.2
  let c2 := b.decompose.1
  let p2 := b.decompose.2
  have hc1 : c1 ≤ p2.foldl (fun acc (_, off) => Nat.max acc off) c2 := by
    by_cases hgt : c1 > p2.foldl (fun acc (_, off) => Nat.max acc off) c2
    · exfalso
      simp only [c1, c2, p2] at hgt
      simp [hgt] at h
    · exact Nat.le_of_not_lt hgt
  have hall : ∀ p ∈ p1, match Level.lookupOpt p.1 p2 with
      | some off2 => p.2 ≤ off2
      | none => False := by
    have hnotgt : ¬ (c1 > p2.foldl (fun acc (_, off) => Nat.max acc off) c2) := Nat.not_lt.mpr hc1
    simp only [c1, c2, p2] at hnotgt
    simp only [hnotgt, ↓reduceIte, List.all_eq_true] at h
    intro p hp
    have hp' := h p hp
    cases hlook : Level.lookupOpt p.1 p2 with
    | none => simp [p2] at hlook; simp [hlook] at hp'
    | some off2 =>
      simp only [p2] at hlook
      simp only [hlook, decide_eq_true_eq] at hp'
      exact hp'
  rw [evalDecomp_le_iff]
  refine ⟨?_, ?_⟩
  · rw [← evalDecomp_zero_eq_foldl] at hc1
    exact Nat.le_trans hc1 (evalDecomp_zero_le σ c2 p2)
  · intro p hp
    have hmatch := hall p hp
    cases hlook : Level.lookupOpt p.1 p2 with
    | none => rw [hlook] at hmatch; exact False.elim hmatch
    | some off2 =>
      rw [hlook] at hmatch
      have hmem2 : (p.1, off2) ∈ p2 := mem_of_lookupOpt hlook
      have hle2 := mem_le_evalDecomp σ c2 hmem2
      dsimp only [c2, p2] at hle2
      omega

/-- **Completeness of `Level.leq`**: if `a.eval σ ≤ b.eval σ` for all `σ`, then `a.leq b = true`. -/
theorem leq_complete {a b : Level} (h : ∀ σ, a.eval σ ≤ b.eval σ) :
    a.leq b = true := by
  unfold Level.leq
  simp only
  let c1 := a.decompose.1
  let p1 := a.decompose.2
  let c2 := b.decompose.1
  let p2 := b.decompose.2
  let minOther := p2.foldl (fun acc (_, off) => Nat.max acc off) c2
  have hc1 : c1 ≤ minOther := by
    have h0 := h (fun _ => 0)
    rw [← evalDecomp_decompose _ a, ← evalDecomp_decompose _ b] at h0
    rw [evalDecomp_zero_eq_foldl c2 p2] at h0
    exact Nat.le_trans (le_evalDecomp_init (fun _ => 0) c1 p1) h0
  have hnotgt : ¬ (c1 > minOther) := Nat.not_lt.mpr hc1
  change (if c1 > minOther then false else p1.all fun p => match Level.lookupOpt p.1 p2 with | some off2 => decide (p.2 ≤ off2) | none => false) = true
  simp only [hnotgt, ↓reduceIte, List.all_eq_true]
  intro p hp
  let M := minOther + 1
  let σ : String → Nat := fun x => if x == p.1 then M else 0
  have hσ := h σ
  rw [← evalDecomp_decompose σ a, ← evalDecomp_decompose σ b] at hσ
  have hleft : M + p.2 ≤ evalDecomp σ c1 p1 := by
    have := mem_le_evalDecomp σ c1 hp
    simpa [σ] using this
  have hle_b : M + p.2 ≤ evalDecomp σ c2 p2 := Nat.le_trans hleft hσ
  cases hlook : Level.lookupOpt p.1 p2 with
  | none =>
    exfalso
    have hb_le : evalDecomp σ c2 p2 ≤ minOther := by
      rw [evalDecomp_le_iff]
      have h0eq : evalDecomp (fun _ => 0) c2 p2 = minOther := evalDecomp_zero_eq_foldl c2 p2
      have h0le : evalDecomp (fun _ => 0) c2 p2 ≤ minOther := by omega
      rw [evalDecomp_le_iff] at h0le
      refine ⟨h0le.1, fun q hq => ?_⟩
      have hqne : q.1 ≠ p.1 := by
        intro heq
        have hmem : (p.1, q.2) ∈ p2 := by rw [← heq]; exact hq
        have hsome := lookupOpt_mem_of_sorted (sorted_decompose b) hmem
        rw [hlook] at hsome
        cases hsome
      have hbeq : (q.1 == p.1) = false := by
        cases hc : (q.1 == p.1)
        · rfl
        · exact absurd (by simpa using hc) hqne
      have hqle := h0le.2 q hq
      simpa [σ, hqne] using hqle
    omega
  | some off2 =>
    simp only [decide_eq_true_eq]
    have hb_le : evalDecomp σ c2 p2 ≤ M + off2 := by
      rw [evalDecomp_le_iff]
      have h0le : evalDecomp (fun _ => 0) c2 p2 ≤ minOther := by
        rw [evalDecomp_zero_eq_foldl]
        exact Nat.le_refl _
      rw [evalDecomp_le_iff] at h0le
      refine ⟨by omega, fun q hq => ?_⟩
      by_cases hqkey : q.1 = p.1
      · have hmem : (p.1, q.2) ∈ p2 := by rw [← hqkey]; exact hq
        have hsome := lookupOpt_mem_of_sorted (sorted_decompose b) hmem
        rw [hlook] at hsome
        injection hsome with hqoff
        simp [σ, hqkey, hqoff]
      · have hbeq : (q.1 == p.1) = false := by
          cases hc : (q.1 == p.1)
          · rfl
          · exact absurd (by simpa using hc) hqkey
        have hqle := h0le.2 q hq
        have hq2 : q.2 ≤ minOther := by simpa using hqle
        simp only [σ, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        omega
    omega

/-- **Exact Characterization of `Level.leq`**: soundness AND completeness combined. -/
theorem leq_iff_eval (a b : Level) : a.leq b = true ↔ ∀ σ, a.eval σ ≤ b.eval σ :=
  ⟨leq_sound, leq_complete⟩

/-- **Exact Characterization of `Level.eqv`**. -/
theorem eqv_iff_eval (a b : Level) : a.eqv b = true ↔ ∀ σ, a.eval σ = b.eval σ := by
  unfold Level.eqv
  rw [Bool.and_eq_true, leq_iff_eval, leq_iff_eval]
  constructor
  · intro ⟨h1, h2⟩ σ; exact Nat.le_antisymm (h1 σ) (h2 σ)
  · intro h; exact ⟨fun σ => Nat.le_of_eq (h σ), fun σ => Nat.le_of_eq (h σ).symm⟩

theorem leq_refl (a : Level) : a.leq a = true :=
  leq_complete (fun _ => Nat.le_refl _)

theorem leq_trans {a b c : Level} (h1 : a.leq b = true) (h2 : b.leq c = true) :
    a.leq c = true :=
  leq_complete (fun σ => Nat.le_trans (leq_sound h1 σ) (leq_sound h2 σ))

theorem eqv_refl (a : Level) : a.eqv a = true :=
  (eqv_iff_eval a a).mpr (fun _ => rfl)

theorem eqv_symm {a b : Level} (h : a.eqv b = true) : b.eqv a = true :=
  (eqv_iff_eval b a).mpr (fun σ => ((eqv_iff_eval a b).mp h σ).symm)

theorem eqv_trans {a b c : Level} (h1 : a.eqv b = true) (h2 : b.eqv c = true) :
    a.eqv c = true :=
  (eqv_iff_eval a c).mpr (fun σ => ((eqv_iff_eval a b).mp h1 σ).trans ((eqv_iff_eval b c).mp h2 σ))

/-- **Three-Valued `Level.decideEq` Soundness (`Equal`)**. -/
theorem decideEq_equal_sound {a b : Level} (h : Level.decideEq a b = .equal) :
    ∀ σ, a.eval σ = b.eval σ := by
  unfold Level.decideEq at h
  split at h
  · rename_i heq; exact (eqv_iff_eval a b).mp heq
  · split at h <;> cases h

/-- **Three-Valued `Level.decideEq` Soundness (`Disjoint`)**:
    guarantees `a` and `b` can NEVER be equal under any assignment `σ : String → Nat`! -/
theorem decideEq_disjoint_sound {a b : Level} (h : Level.decideEq a b = .disjoint) :
    ∀ σ, a.eval σ ≠ b.eval σ := by
  unfold Level.decideEq at h
  split at h
  · cases h
  · split at h
    · rename_i hdisj
      intro σ
      rw [Bool.or_eq_true] at hdisj
      rcases hdisj with h1 | h2
      · have := leq_sound h1 σ
        simp only [Level.eval] at this
        omega
      · have := leq_sound h2 σ
        simp only [Level.eval] at this
        omega
    · cases h

-- ==================== Normalization & mkMax Soundness ====================

private theorem eval_fromNat (σ : String → Nat) : ∀ n, (Level.fromNat n).eval σ = n
  | 0 => rfl
  | n + 1 => by simp [Level.fromNat, Level.eval, eval_fromNat σ n]

private theorem eval_addSucc (σ : String → Nat) (t : Level) :
    ∀ k, (Level.normalize.addSucc k t).eval σ = t.eval σ + k
  | 0 => by simp [Level.normalize.addSucc]
  | k + 1 => by
    simp only [Level.normalize.addSucc, Level.eval, eval_addSucc σ t k]
    omega

private theorem eval_foldl_max (σ : String → Nat) :
    ∀ (init : Level) (ts : List Level),
      (ts.foldl Level.max init).eval σ = ts.foldl (fun acc t => max acc (t.eval σ)) (init.eval σ)
  | _, [] => rfl
  | init, t :: ts => by
    simp only [List.foldl_cons, eval_foldl_max, Level.eval, nat_max_eq]

private theorem foldl_max_map_eval (σ : String → Nat) (init : Nat) :
    ∀ (ps : List (String × Nat)),
      (ps.map fun (p, off) => Level.normalize.addSucc off (.param p)).foldl
        (fun acc t => max acc (t.eval σ)) init =
      evalDecomp σ init ps
  | [] => rfl
  | (p, off) :: rest => by
    simp only [List.map_cons, List.foldl_cons, eval_addSucc, Level.eval, evalDecomp_cons]
    exact foldl_max_map_eval σ (max init (σ p + off)) rest

/-- **`Level.normalize` preserves exact semantics for every `σ`**. -/
theorem eval_normalize (σ : String → Nat) (l : Level) : (l.normalize).eval σ = l.eval σ := by
  rw [← evalDecomp_decompose σ l]
  unfold Level.normalize
  simp only
  let c := l.decompose.1
  let ps := l.decompose.2
  let maxOff := ps.foldl (fun acc (_, off) => Nat.max acc off) 0
  change (match (if (decide (c > maxOff) || ps.isEmpty) = true then [Level.fromNat c] else []) ++
      (ps.map fun (p, off) => Level.normalize.addSucc off (.param p)) with
    | [] => Level.zero
    | t :: ts => ts.foldl Level.max t).eval σ = evalDecomp σ c ps
  by_cases hcond : (decide (c > maxOff) || ps.isEmpty) = true
  · simp only [hcond, ↓reduceIte, List.cons_append, List.nil_append]
    rw [eval_foldl_max, eval_fromNat, foldl_max_map_eval]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    have hnotgt : c ≤ maxOff := by
      have : ¬ (c > maxOff) := by
        intro hgt
        apply hcond
        simp [hgt]
      omega
    have hnonempty : ps ≠ [] := by
      intro hemp
      apply hcond
      simp [hemp]
    cases hps : ps with
    | nil => exact absurd hps hnonempty
    | cons hd tl =>
      simp only [List.map_cons]
      rw [eval_foldl_max, eval_addSucc, Level.eval, foldl_max_map_eval]
      have hmax0 : maxOff ≤ evalDecomp σ (σ hd.1 + hd.2) tl := by
        have h1 : evalDecomp (fun _ => 0) 0 (hd :: tl) = maxOff := by
          rw [← hps]
          exact evalDecomp_zero_eq_foldl 0 ps
        rw [← h1]
        have h2 := evalDecomp_zero_le σ 0 (hd :: tl)
        have h3 : evalDecomp σ 0 (hd :: tl) = evalDecomp σ (σ hd.1 + hd.2) tl := by
          simp [evalDecomp_cons]
        omega
      rw [evalDecomp_cons, evalDecomp_max_init]
      have hc_le : c ≤ evalDecomp σ (σ hd.1 + hd.2) tl := Nat.le_trans hnotgt hmax0
      omega

/-- **`Level.mkMax` computes exact semantic maximum for every `σ`**. -/
theorem eval_mkMax (σ : String → Nat) (a b : Level) :
    (Level.mkMax a b).eval σ = max (a.eval σ) (b.eval σ) := by
  unfold Level.mkMax
  by_cases h1 : a.leq b = true
  · simp only [h1, ↓reduceIte]
    have := leq_sound h1 σ
    omega
  · have h1f : a.leq b = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : b.leq a = true
    · simp only [h2, ↓reduceIte]
      have := leq_sound h2 σ
      omega
    · have h2f : b.leq a = false := Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte, eval_normalize, Level.eval, nat_max_eq]

-- ==================== Universe Substitution Stability ====================

/-- Semantic assignment induced by a syntactic universe substitution `env`. -/
def substAssignment (σ : String → Nat) (env : List (String × Level)) (u : String) : Nat :=
  match env.find? (fun (k, _) => k == u) with
  | some (_, l) => l.eval σ
  | none => σ u

/-- **Semantic Substitution Lemma for `Level.subst`**. -/
theorem eval_subst (σ : String → Nat) (env : List (String × Level)) :
    ∀ (l : Level), (l.subst env).eval σ = l.eval (substAssignment σ env)
  | .zero => rfl
  | .succ l => by simp [Level.subst, Level.eval, eval_subst σ env l]
  | .max a b => by
    simp only [Level.subst, eval_mkMax, Level.eval, nat_max_eq, eval_subst σ env a, eval_subst σ env b]
  | .param u => by
    simp only [Level.subst, substAssignment, Level.eval]
    cases env.find? (fun (k, _) => k == u) with
    | none => rfl
    | some kv => rfl

/-- **`Level.leq` is stable under arbitrary universe substitutions**. -/
theorem leq_subst {a b : Level} (env : List (String × Level)) (h : a.leq b = true) :
    (a.subst env).leq (b.subst env) = true := by
  rw [leq_iff_eval]
  intro σ
  rw [eval_subst, eval_subst]
  exact leq_sound h (substAssignment σ env)

/-- **`Level.eqv` is stable under arbitrary universe substitutions**. -/
theorem eqv_subst {a b : Level} (env : List (String × Level)) (h : a.eqv b = true) :
    (a.subst env).eqv (b.subst env) = true := by
  rw [eqv_iff_eval]
  intro σ
  rw [eval_subst, eval_subst]
  exact (eqv_iff_eval a b).mp h (substAssignment σ env)

/-- **`Level.decideEq = .equal` is preserved under arbitrary universe substitutions**. -/
theorem decideEq_equal_subst {a b : Level} (env : List (String × Level))
    (h : Level.decideEq a b = .equal) :
    Level.decideEq (a.subst env) (b.subst env) = .equal := by
  have heq : a.eqv b = true := (eqv_iff_eval a b).mpr (decideEq_equal_sound h)
  have hsub := eqv_subst env heq
  simp [Level.decideEq, hsub]

/-- **`Level.decideEq = .disjoint` is preserved under arbitrary universe substitutions**
    (no universe instantiation can ever collapse a `.disjoint` pair!). -/
theorem decideEq_disjoint_subst {a b : Level} (env : List (String × Level))
    (h : Level.decideEq a b = .disjoint) :
    Level.decideEq (a.subst env) (b.subst env) = .disjoint := by
  unfold Level.decideEq at h
  split at h
  · cases h
  · split at h
    · rename_i hdisj
      have hsub_disj :
          ((Level.succ (a.subst env)).leq (b.subst env) ||
           (Level.succ (b.subst env)).leq (a.subst env)) = true := by
        rw [Bool.or_eq_true] at hdisj ⊢
        rcases hdisj with h1 | h2
        · exact Or.inl (leq_subst env h1)
        · exact Or.inr (leq_subst env h2)
      have hnot_eqv : ((a.subst env).eqv (b.subst env)) = false := by
        cases hc : (a.subst env).eqv (b.subst env)
        · rfl
        · exfalso
          have hσ := (eqv_iff_eval _ _).mp hc (fun _ => 0)
          rw [Bool.or_eq_true] at hsub_disj
          rcases hsub_disj with h1 | h2
          · have := leq_sound h1 (fun _ => 0); simp [Level.eval] at this; omega
          · have := leq_sound h2 (fun _ => 0); simp [Level.eval] at this; omega
      simp [Level.decideEq, hnot_eqv, hsub_disj]
    · cases h

-- ==================== Canonical Decomposition Uniqueness ====================

private theorem lookupOpt_eq_of_eqv {a b : Level} (h : a.eqv b = true) (k : String) :
    Level.lookupOpt k a.decompose.2 = Level.lookupOpt k b.decompose.2 := by
  have h1 : a.leq b = true := (Bool.and_eq_true _ _ |>.mp h).1
  have h2 : b.leq a = true := (Bool.and_eq_true _ _ |>.mp h).2
  have step : ∀ {x y : Level}, x.leq y = true → ∀ {off1},
      Level.lookupOpt k x.decompose.2 = some off1 →
      ∃ off2, Level.lookupOpt k y.decompose.2 = some off2 ∧ off1 ≤ off2 := by
    intro x y hxy off1 hx
    unfold Level.leq at hxy
    simp only at hxy
    split at hxy
    · cases hxy
    · rw [List.all_eq_true] at hxy
      have hmem := mem_of_lookupOpt hx
      have hp := hxy (k, off1) hmem
      cases hy : Level.lookupOpt k y.decompose.2 with
      | none => simp [hy] at hp
      | some off2 =>
        simp only [hy, decide_eq_true_eq] at hp
        exact ⟨off2, rfl, hp⟩
  cases ha : Level.lookupOpt k a.decompose.2 with
  | none =>
    cases hb : Level.lookupOpt k b.decompose.2 with
    | none => rfl
    | some off2 =>
      rcases step h2 hb with ⟨off1, hsome, _⟩
      rw [ha] at hsome; cases hsome
  | some off1 =>
    rcases step h1 ha with ⟨off2, hb, hle1⟩
    rcases step h2 hb with ⟨off1', ha', hle2⟩
    rw [ha] at ha'
    injection ha' with heq1
    have : off1 = off2 := by omega
    rw [hb, this]

/-- **Canonical Decomposition Uniqueness** (guarantees canonical `Hash` agrees with semantic `Eq`):
    `a.canonicalDecompose = b.canonicalDecompose ↔ a.eqv b = true`. -/
theorem canonicalDecompose_eq_iff (a b : Level) :
    a.canonicalDecompose = b.canonicalDecompose ↔ a.eqv b = true := by
  constructor
  · intro heq
    rw [eqv_iff_eval]
    intro σ
    rw [← evalDecomp_decompose σ a, ← evalDecomp_decompose σ b]
    unfold Level.canonicalDecompose at heq
    simp only at heq
    injection heq with hc hp
    rw [hp] at hc ⊢
    let c1 := a.decompose.1
    let c2 := b.decompose.1
    let ps := b.decompose.2
    let maxOff := ps.foldl (fun acc (_, off) => Nat.max acc off) 0
    have hmax_le : ∀ c, maxOff ≤ evalDecomp σ c ps := by
      intro c
      have h0 : evalDecomp (fun _ => 0) 0 ps = maxOff := evalDecomp_zero_eq_foldl 0 ps
      rw [← h0]
      have h1 := evalDecomp_zero_le σ 0 ps
      have h2 : evalDecomp σ 0 ps ≤ evalDecomp σ c ps := by
        rw [evalDecomp_le_iff]
        exact ⟨Nat.zero_le _, fun p hmem => mem_le_evalDecomp σ c hmem⟩
      omega
    change (if (ps.isEmpty || decide (c1 > maxOff)) = true then c1 else 0) =
           (if (ps.isEmpty || decide (c2 > maxOff)) = true then c2 else 0) at hc
    change evalDecomp σ c1 ps = evalDecomp σ c2 ps
    by_cases hemp : ps.isEmpty = true
    · have hnil : ps = [] := List.isEmpty_iff.mp hemp
      simp only [hemp, Bool.true_or, ↓reduceIte] at hc
      rw [hnil, hc]
    · have hne : ps.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hne, Bool.false_or] at hc
      by_cases h1 : c1 > maxOff
      · by_cases h2 : c2 > maxOff
        · simp only [h1, h2, decide_true, ↓reduceIte] at hc
          rw [hc]
        · simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hc
          omega
      · by_cases h2 : c2 > maxOff
        · simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hc
          omega
        · have heq0 : ∀ c, c ≤ maxOff → evalDecomp σ c ps = evalDecomp σ 0 ps := by
            intro c hcle
            apply Nat.le_antisymm
            · rw [evalDecomp_le_iff]
              exact ⟨Nat.le_trans hcle (hmax_le 0), fun p hmem => mem_le_evalDecomp σ 0 hmem⟩
            · rw [evalDecomp_le_iff]
              exact ⟨Nat.zero_le _, fun p hmem => mem_le_evalDecomp σ c hmem⟩
          rw [heq0 c1 (Nat.not_lt.mp h1), heq0 c2 (Nat.not_lt.mp h2)]
  · intro heqv
    have hp : a.decompose.2 = b.decompose.2 :=
      sorted_eq_of_lookupOpt_eq (sorted_decompose a) (sorted_decompose b) (lookupOpt_eq_of_eqv heqv)
    unfold Level.canonicalDecompose
    simp only [hp]
    congr 1
    let c1 := a.decompose.1
    let c2 := b.decompose.1
    let ps := b.decompose.2
    let maxOff := ps.foldl (fun acc (_, off) => Nat.max acc off) 0
    have h0 : max c1 maxOff = max c2 maxOff := by
      have ha0 := (eqv_iff_eval a b).mp heqv (fun _ => 0)
      rw [← evalDecomp_decompose _ a, ← evalDecomp_decompose _ b, hp] at ha0
      have hfold : ∀ c, evalDecomp (fun _ => 0) c ps = max c maxOff := by
        intro c
        have := evalDecomp_max_init (fun _ => 0) c 0 ps
        simp only [Nat.max_zero] at this
        rw [this, evalDecomp_zero_eq_foldl]
      rw [hfold c1, hfold c2] at ha0
      exact ha0
    change (if (ps.isEmpty || decide (c1 > maxOff)) = true then c1 else 0) =
           (if (ps.isEmpty || decide (c2 > maxOff)) = true then c2 else 0)
    by_cases hemp : ps.isEmpty = true
    · have hnil : ps = [] := List.isEmpty_iff.mp hemp
      have hm0 : maxOff = 0 := by simp [maxOff, hnil]
      simp only [hemp, Bool.true_or, ↓reduceIte]
      omega
    · have hne : ps.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hne, Bool.false_or]
      by_cases h1 : c1 > maxOff
      · have h2 : c2 > maxOff := by omega
        simp only [h1, h2, decide_true, ↓reduceIte]
        omega
      · have h2 : ¬ (c2 > maxOff) := by omega
        simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]

end Level

-- ==================== Sort Algebra Soundness (`Aletheia.USort`) ====================

namespace USort

/-- Semantic denotation of a sort under an assignment `σ : String → Nat`. -/
def evalSort (σ : String → Nat) : USort → Option Nat
  | .sprop => none
  | .type l => some (l.eval σ)

theorem leq_refl (s : USort) : s.leq s = true := by
  cases s with
  | sprop => rfl
  | type l => exact Level.leq_refl l

theorem leq_trans {s1 s2 s3 : USort} (h1 : s1.leq s2 = true) (h2 : s2.leq s3 = true) :
    s1.leq s3 = true := by
  cases s1 <;> cases s2 <;> cases s3 <;> simp [USort.leq] at h1 h2 ⊢
  exact Level.leq_trans h1 h2

theorem leq_antisymm_iff (s1 s2 : USort) :
    (s1.leq s2 && s2.leq s1) = true ↔ s1.eqv s2 = true := by
  cases s1 <;> cases s2 <;> simp [USort.leq, USort.eqv, Level.eqv]

/-- `SProp` and `Type u` are strictly isolated under cumulativity. -/
theorem sprop_type_isolated (u : Level) :
    (USort.sprop.leq (.type u) = false) ∧ ((USort.type u).leq .sprop = false) :=
  ⟨rfl, rfl⟩

theorem decideEq_equal_sound {s1 s2 : USort} (h : USort.decideEq s1 s2 = .equal) :
    ∀ σ, evalSort σ s1 = evalSort σ s2 := by
  cases s1 <;> cases s2 <;> simp [USort.decideEq, evalSort] at h ⊢
  intro σ
  exact Level.decideEq_equal_sound h σ

theorem decideEq_disjoint_sound {s1 s2 : USort} (h : USort.decideEq s1 s2 = .disjoint) :
    ∀ σ, evalSort σ s1 ≠ evalSort σ s2 := by
  cases s1 <;> cases s2 <;> simp [USort.decideEq, evalSort] at h ⊢
  intro σ
  exact Level.decideEq_disjoint_sound h σ

theorem leq_subst {s1 s2 : USort} (env : List (String × Level)) (h : s1.leq s2 = true) :
    (s1.subst env).leq (s2.subst env) = true := by
  cases s1 <;> cases s2 <;> simp [USort.leq, USort.subst] at h ⊢
  exact Level.leq_subst env h

theorem decideEq_equal_subst {s1 s2 : USort} (env : List (String × Level))
    (h : USort.decideEq s1 s2 = .equal) :
    USort.decideEq (s1.subst env) (s2.subst env) = .equal := by
  cases s1 <;> cases s2 <;> simp [USort.decideEq, USort.subst] at h ⊢
  exact Level.decideEq_equal_subst env h

theorem decideEq_disjoint_subst {s1 s2 : USort} (env : List (String × Level))
    (h : USort.decideEq s1 s2 = .disjoint) :
    USort.decideEq (s1.subst env) (s2.subst env) = .disjoint := by
  cases s1 <;> cases s2 <;> simp [USort.decideEq, USort.subst] at h ⊢
  exact Level.decideEq_disjoint_subst env h

/-- `Pi` impredicativity into `SProp`, and predicative upper bound for `Type`. -/
theorem piSort_sprop (dom : USort) : USort.piSort dom .sprop = .sprop := by
  cases dom <;> rfl

theorem piSort_type_mono {d1 d2 c1 c2 : USort}
    (hd : d1.leq d2 = true) (hc : c1.leq c2 = true) :
    (USort.piSort d1 c1).leq (USort.piSort d2 c2) = true := by
  cases d1 <;> cases d2 <;> cases c1 <;> cases c2 <;> simp [USort.leq, USort.piSort] at hd hc ⊢
  · exact hc
  · rw [Level.leq_iff_eval]
    intro σ
    rw [Level.eval_mkMax, Level.eval_mkMax]
    have h1 := Level.leq_sound hd σ
    have h2 := Level.leq_sound hc σ
    omega

theorem sigmaSort_mono {f1 f2 s1 s2 : USort}
    (hf : f1.leq f2 = true) (hs : s1.leq s2 = true) :
    (USort.sigmaSort f1 s1).leq (USort.sigmaSort f2 s2) = true := by
  cases f1 <;> cases f2 <;> cases s1 <;> cases s2 <;> simp [USort.leq, USort.sigmaSort] at hf hs ⊢
  · exact hs
  · exact hf
  · rw [Level.leq_iff_eval]
    intro σ
    rw [Level.eval_mkMax, Level.eval_mkMax]
    have h1 := Level.leq_sound hf σ
    have h2 := Level.leq_sound hs σ
    omega

/-- `USort.join` returns the exact least upper bound when sorts are in the same universe family. -/
theorem join_upper_bounds {s1 s2 sj : USort} (h : USort.join s1 s2 = some sj) :
    s1.leq sj = true ∧ s2.leq sj = true := by
  cases s1 <;> cases s2 <;> simp [USort.join] at h
  · subst h; exact ⟨rfl, rfl⟩
  · subst h
    constructor
    · rw [USort.leq, Level.leq_iff_eval]; intro σ; rw [Level.eval_mkMax]; omega
    · rw [USort.leq, Level.leq_iff_eval]; intro σ; rw [Level.eval_mkMax]; omega

end USort

end Aletheia.Proofs
