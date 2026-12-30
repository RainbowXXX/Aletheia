import Aletheia.Proofs.MetaTheory

namespace Aletheia.Proofs.OTTModel

/-!
# Tagged Dybjer–Setzer Tarski-OTT Consistency Model (`OTTConsistency.lean`)

Constructs a tagged Tarski-OTT semantic model directly for **real `Aletheia.Term`**
and **real `ParRed Env.empty` / `HasType Env.empty` / `DefEq Env.empty`** over the
universe-bounded fragment `{SProp, Type 0}` + `Type 0 : Type 1` (covering ALL 37
constructors of `Aletheia.Term`, including `SProp` proof irrelevance & `PropExt`,
`ULift 0 0` & `ULift 0 1`, dependent `Π`/`Σ` + type families `A → Type 0`,
`Unit`/`Empty`/`Bool`, `W`-types, effective `Quot`, and full value-level & type-level
structural OTT `ObsEq`/`Refl`/`SubstS`/`Cast`/`CastRefl`).

Uses ONLY Lean 4's standard axioms (`propext`, `Quot.sound`).
-/

-- ==================== 1. W-Types, Effective Quotients, and Tagged Tarski Universe `U0` ====================

/-- Standard Martin-Löf well-founded trees `W A B` in `Type u`. -/
inductive WType.{u} (A : Type u) (B : A → Type u) : Type u where
  | sup (a : A) (f : B a → WType A B) : WType A B

/-- Effectiveness of `Quot R` for any equivalence relation `R`:
    `(Quot.mk R a = Quot.mk R b) = R a b` as an exact equality in `Prop` (via `propext` & `Quot.sound`). -/
theorem quot_effective.{u} {A : Type u} {R : A → A → Prop} (hE : Equivalence R) {a b : A} :
    (Quot.mk R a = Quot.mk R b) = R a b := by
  apply propext
  constructor
  · intro h
    let P : Quot R → Prop :=
      Quot.lift (fun x => R a x) fun _ _ hxy =>
        propext ⟨fun hax => hE.trans hax hxy, fun hay => hE.trans hay (hE.symm hxy)⟩
    have h1 : P (Quot.mk R a) := hE.refl a
    rw [h] at h1
    exact h1
  · exact Quot.sound

/-- Tagged inductive codes `Code0 : Type 0 → Type 1` for every `Type 0` type former of Aletheia-Reset.
    Because `A : Type 0` is an ordinary index (no inductive-recursion!), `Code0` is a strictly positive
    inductive type in Lean 4, and distinct type formers carry distinct constructor tags so
    `⟨Bool, .bool⟩ ≠ ⟨PUnit, .unit⟩` holds as an exact theorem in `U0 := Σ T : Type 0, Code0 T`! -/
inductive Code0 : Type 0 → Type 1 where
  | sortSProp : Code0 Prop
  | unit      : Code0 PUnit
  | empty     : Code0 PEmpty
  | bool      : Code0 Bool
  | ulift00   {A : Type 0} : Code0 A → Code0 (ULift.{0, 0} A)
  | piST0     (P : Prop) {B : P → Type 0} : (∀ p : P, Code0 (B p)) → Code0 (∀ p : P, B p)
  | piT0T0    {A : Type 0} : Code0 A → {B : A → Type 0} → (∀ a : A, Code0 (B a)) → Code0 (∀ a : A, B a)
  | sigT0S    {A : Type 0} : Code0 A → (B : A → Prop) → Code0 (PSigma B)
  | sigST0    (P : Prop) {B : P → Type 0} : (∀ p : P, Code0 (B p)) → Code0 (PSigma B)
  | sigT0T0   {A : Type 0} : Code0 A → {B : A → Type 0} → (∀ a : A, Code0 (B a)) → Code0 (PSigma B)
  | w0        {A : Type 0} : Code0 A → {B : A → Type 0} → (∀ a : A, Code0 (B a)) → Code0 (WType A B)
  | quot0     {A : Type 0} : Code0 A → (R : A → A → Prop) → Equivalence R → Code0 (Quot R)

/-- The tagged Tarski universe `U0 : Type 1` interpreting `Type 0`. -/
abbrev U0 : Type 1 := Σ T : Type 0, Code0 T

/-- Canonical constructor tag of a `Code0` code (proves all constructor-disjointness axioms at once). -/
def Code0.tag : ∀ {T : Type 0}, Code0 T → Nat
  | _, .sortSProp   => 0
  | _, .unit        => 1
  | _, .empty       => 2
  | _, .bool        => 3
  | _, .ulift00 _   => 4
  | _, .piST0 _ _   => 5
  | _, .piT0T0 _ _  => 6
  | _, .sigT0S _ _  => 7
  | _, .sigST0 _ _  => 8
  | _, .sigT0T0 _ _ => 9
  | _, .w0 _ _      => 10
  | _, .quot0 _ _ _ => 11

theorem u0_ne_of_tag {c1 c2 : U0} (h : c1.2.tag ≠ c2.2.tag) : c1 ≠ c2 := by
  intro heq; subst heq; exact h rfl

theorem sigma_snd_eq.{u, v} {α : Type u} {β : α → Type v} {a : α} {b1 b2 : β a}
    (h : (⟨a, b1⟩ : Σ x, β x) = ⟨a, b2⟩) : b1 = b2 := by
  cases h; rfl

theorem psigma_snd_eq.{u} {P : Prop} {β : P → Type u} {p : P} {b1 b2 : β p}
    (h : (⟨p, b1⟩ : PSigma β) = ⟨p, b2⟩) : b1 = b2 := by
  cases h; rfl

theorem psigma_prop_snd_eq.{u} {β : Prop → Type u} {P : Prop} {b1 b2 : β P}
    (h : (⟨P, b1⟩ : PSigma β) = ⟨P, b2⟩) : b1 = b2 := by
  cases h; rfl

theorem u0_snd_eq {T : Type 0} {c1 c2 : Code0 T} (h : (⟨T, c1⟩ : U0) = ⟨T, c2⟩) : c1 = c2 :=
  sigma_snd_eq h

/-- Helper cast along an equality in `U0`. -/
def u0Cast {c1 c2 : U0} (e : c1 = c2) (x : c1.1) : c2.1 :=
  Eq.mp (congrArg Sigma.fst e) x

@[simp] theorem u0Cast_rfl {c : U0} (e : c = c) (x : c.1) : u0Cast e x = x := rfl

-- ==================== 2. Exact Structural OTT Equalities on `Prop` & `U0` ====================

theorem prop_ext_eq (P Q : Prop) : (P = Q) = ((P → Q) ∧ (Q → P)) :=
  propext ⟨fun h => by subst h; exact ⟨id, id⟩, fun ⟨h1, h2⟩ => propext ⟨h1, h2⟩⟩

theorem val_ulift_eq {A : Type 0} (x y : ULift.{0, 0} A) : (x = y) = (x.down = y.down) :=
  propext ⟨congrArg ULift.down, fun h => by cases x; cases y; cases h; rfl⟩

theorem val_pi_eq {A : Type 0} {B : A → Type 0} (f g : ∀ x : A, B x) :
    (f = g) = (∀ x : A, f x = g x) :=
  propext ⟨congrFun, funext⟩

theorem val_pi_prop_eq {P : Prop} {B : P → Type 0} (f g : ∀ p : P, B p) :
    (f = g) = (∀ p : P, f p = g p) :=
  propext ⟨congrFun, funext⟩

theorem val_sig_prop_eq {A : Type 0} {B : A → Prop} (p q : PSigma B) :
    (p = q) = (p.1 = q.1) := by
  apply propext; constructor
  · intro h; subst h; rfl
  · cases p with | mk a1 b1 => cases q with | mk a2 b2 =>
    intro h; dsimp only at h; subst h; rfl

theorem val_sig_st0_eq {P : Prop} {B : P → Type 0} (p q : PSigma B) :
    (p = q) = (∃ _ : True, Eq.mp (congrArg B (Subsingleton.elim p.1 q.1)) p.2 = q.2) := by
  apply propext; constructor
  · intro h; subst h; exact ⟨trivial, rfl⟩
  · cases p with | mk p1 b1 => cases q with | mk p2 b2 =>
    rintro ⟨_, h2⟩; dsimp only at h2
    have hp : p1 = p2 := Subsingleton.elim p1 p2
    subst hp; exact congrArg (PSigma.mk p1) h2

theorem val_sig_t0t0_eq {A : Type 0} {B : A → Type 0} (p q : PSigma B) :
    (p = q) = (∃ e : p.1 = q.1, Eq.mp (congrArg B e) p.2 = q.2) := by
  apply propext; constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · cases p with | mk a1 b1 => cases q with | mk a2 b2 =>
    rintro ⟨h1, h2⟩; dsimp only at h1 h2; subst h1; exact congrArg (PSigma.mk a1) h2

theorem val_unit_eq (x y : PUnit) : (x = y) = True :=
  propext ⟨fun _ => trivial, fun _ => Subsingleton.elim x y⟩

theorem val_empty_eq (x y : PEmpty) : (x = y) = True :=
  nomatch x

theorem val_w_eq {A : Type 0} {B : A → Type 0} (a1 a2 : A) (f1 : B a1 → WType A B) (f2 : B a2 → WType A B) :
    (WType.sup a1 f1 = WType.sup a2 f2) =
      (∃ e : a1 = a2, ∀ b1 : B a1, f1 b1 = f2 (Eq.mp (congrArg B e) b1)) := by
  apply propext; constructor
  · intro h; cases h; exact ⟨rfl, fun _ => rfl⟩
  · rintro ⟨e, hf⟩; subst e; congr 1; exact funext hf

-- Structural projectors on `U0` (clean non-dependent inversion of `U0` equalities):

private def U0.uliftInner : U0 → Option U0
  | ⟨_, .ulift00 c⟩ => some ⟨_, c⟩
  | _ => none

private def U0.piST0Parts : U0 → Option (PSigma fun P : Prop => P → U0)
  | ⟨_, .piST0 P cB⟩ => some ⟨P, fun p => ⟨_, cB p⟩⟩
  | _ => none

private def U0.piT0Parts : U0 → Option (Σ A : U0, A.1 → U0)
  | ⟨_, .piT0T0 cA cB⟩ => some ⟨⟨_, cA⟩, fun a => ⟨_, cB a⟩⟩
  | _ => none

private def U0.sigT0SParts : U0 → Option (Σ A : U0, A.1 → Prop)
  | ⟨_, .sigT0S cA B⟩ => some ⟨⟨_, cA⟩, B⟩
  | _ => none

private def U0.sigST0Parts : U0 → Option (PSigma fun P : Prop => P → U0)
  | ⟨_, .sigST0 P cB⟩ => some ⟨P, fun p => ⟨_, cB p⟩⟩
  | _ => none

private def U0.sigT0Parts : U0 → Option (Σ A : U0, A.1 → U0)
  | ⟨_, .sigT0T0 cA cB⟩ => some ⟨⟨_, cA⟩, fun a => ⟨_, cB a⟩⟩
  | _ => none

private def U0.w0Parts : U0 → Option (Σ A : U0, A.1 → U0)
  | ⟨_, .w0 cA cB⟩ => some ⟨⟨_, cA⟩, fun a => ⟨_, cB a⟩⟩
  | _ => none

private def U0.quot0Parts : U0 → Option (Σ A : U0, A.1 → A.1 → Prop)
  | ⟨_, .quot0 cA R _⟩ => some ⟨⟨_, cA⟩, R⟩
  | _ => none

-- Type-level structural equalities in `U0` (matching `Spec.lean`'s exact orientations!):

theorem u0_ulift00_eq {A1 A2 : Type 0} (c1 : Code0 A1) (c2 : Code0 A2) :
    ((⟨ULift.{0, 0} A1, .ulift00 c1⟩ : U0) = ⟨ULift.{0, 0} A2, .ulift00 c2⟩) =
      ((⟨A1, c1⟩ : U0) = ⟨A2, c2⟩) := by
  apply propext; constructor
  · intro h; exact Option.some.inj (congrArg U0.uliftInner h)
  · intro h
    have hA : A1 = A2 := congrArg Sigma.fst h
    subst hA
    have hc : c1 = c2 := u0_snd_eq h
    subst hc; rfl

theorem u0_piST0_eq (P1 P2 : Prop) {B1 : P1 → Type 0} {B2 : P2 → Type 0}
    (cB1 : ∀ p, Code0 (B1 p)) (cB2 : ∀ p, Code0 (B2 p)) :
    ((⟨∀ p : P1, B1 p, .piST0 P1 cB1⟩ : U0) = ⟨∀ p : P2, B2 p, .piST0 P2 cB2⟩) =
      (∃ eP : P2 = P1, ∀ p2 : P2, (⟨B1 (eP ▸ p2), cB1 (eP ▸ p2)⟩ : U0) = ⟨B2 p2, cB2 p2⟩) := by
  apply propext; constructor
  · intro h
    have hp := Option.some.inj (congrArg U0.piST0Parts h)
    have hP : P1 = P2 := congrArg PSigma.fst hp
    subst hP
    have hfn : (fun p => (⟨B1 p, cB1 p⟩ : U0)) = (fun p => ⟨B2 p, cB2 p⟩) := psigma_prop_snd_eq hp
    exact ⟨rfl, fun p => congrFun hfn p⟩
  · rintro ⟨eP, hB⟩; subst eP
    have hBty : B1 = B2 := funext fun p => congrArg Sigma.fst (hB p)
    subst hBty
    have hcB : cB1 = cB2 := funext fun p => u0_snd_eq (hB p)
    subst hcB; rfl

theorem u0_piT0T0_eq {A1 A2 : Type 0} (cA1 : Code0 A1) (cA2 : Code0 A2)
    {B1 : A1 → Type 0} {B2 : A2 → Type 0}
    (cB1 : ∀ a, Code0 (B1 a)) (cB2 : ∀ a, Code0 (B2 a)) :
    ((⟨∀ a : A1, B1 a, .piT0T0 cA1 cB1⟩ : U0) = ⟨∀ a : A2, B2 a, .piT0T0 cA2 cB2⟩) =
      (∃ eA : (⟨A2, cA2⟩ : U0) = ⟨A1, cA1⟩,
        ∀ x2 : A2, (⟨B1 (u0Cast eA x2), cB1 (u0Cast eA x2)⟩ : U0) = ⟨B2 x2, cB2 x2⟩) := by
  apply propext; constructor
  · intro h
    have hp := Option.some.inj (congrArg U0.piT0Parts h)
    have hA : (⟨A1, cA1⟩ : U0) = ⟨A2, cA2⟩ := congrArg Sigma.fst hp
    have hATy : A1 = A2 := congrArg Sigma.fst hA
    subst hATy
    have hcA : cA1 = cA2 := u0_snd_eq hA
    subst hcA
    have hfn : (fun a => (⟨B1 a, cB1 a⟩ : U0)) = (fun a => ⟨B2 a, cB2 a⟩) := sigma_snd_eq hp
    exact ⟨rfl, fun x => congrFun hfn x⟩
  · rintro ⟨eA, hB⟩
    have hA : A2 = A1 := congrArg Sigma.fst eA
    subst hA
    have hcA : cA2 = cA1 := u0_snd_eq eA
    subst hcA
    have hBty : B1 = B2 := funext fun x => congrArg Sigma.fst (hB x)
    subst hBty
    have hcB : cB1 = cB2 := funext fun x => u0_snd_eq (hB x)
    subst hcB; rfl

theorem u0_sigT0S_eq {A1 A2 : Type 0} (cA1 : Code0 A1) (cA2 : Code0 A2)
    (B1 : A1 → Prop) (B2 : A2 → Prop) :
    ((⟨PSigma B1, .sigT0S cA1 B1⟩ : U0) = ⟨PSigma B2, .sigT0S cA2 B2⟩) =
      (∃ eA : (⟨A1, cA1⟩ : U0) = ⟨A2, cA2⟩, ∀ x1 : A1, B1 x1 = B2 (u0Cast eA x1)) := by
  apply propext; constructor
  · intro h
    have hp := Option.some.inj (congrArg U0.sigT0SParts h)
    have hA : (⟨A1, cA1⟩ : U0) = ⟨A2, cA2⟩ := congrArg Sigma.fst hp
    have hATy : A1 = A2 := congrArg Sigma.fst hA
    subst hATy
    have hcA : cA1 = cA2 := u0_snd_eq hA
    subst hcA
    have hfn : B1 = B2 := by cases hp; rfl
    exact ⟨rfl, fun x => congrFun hfn x⟩
  · rintro ⟨eA, hB⟩
    have hA : A1 = A2 := congrArg Sigma.fst eA
    subst hA
    have hcA : cA1 = cA2 := u0_snd_eq eA
    subst hcA
    have hBty : B1 = B2 := funext fun x => hB x
    subst hBty; rfl

theorem u0_sigST0_eq (P1 P2 : Prop) {B1 : P1 → Type 0} {B2 : P2 → Type 0}
    (cB1 : ∀ p, Code0 (B1 p)) (cB2 : ∀ p, Code0 (B2 p)) :
    ((⟨PSigma B1, .sigST0 P1 cB1⟩ : U0) = ⟨PSigma B2, .sigST0 P2 cB2⟩) =
      (∃ eP : P1 = P2, ∀ p1 : P1, (⟨B1 p1, cB1 p1⟩ : U0) = ⟨B2 (eP ▸ p1), cB2 (eP ▸ p1)⟩) := by
  apply propext; constructor
  · intro h
    have hp := Option.some.inj (congrArg U0.sigST0Parts h)
    have hP : P1 = P2 := congrArg PSigma.fst hp
    subst hP
    have hfn : (fun p => (⟨B1 p, cB1 p⟩ : U0)) = (fun p => ⟨B2 p, cB2 p⟩) := psigma_prop_snd_eq hp
    exact ⟨rfl, fun p => congrFun hfn p⟩
  · rintro ⟨eP, hB⟩; subst eP
    have hBty : B1 = B2 := funext fun p => congrArg Sigma.fst (hB p)
    subst hBty
    have hcB : cB1 = cB2 := funext fun p => u0_snd_eq (hB p)
    subst hcB; rfl

theorem u0_sigT0T0_eq {A1 A2 : Type 0} (cA1 : Code0 A1) (cA2 : Code0 A2)
    {B1 : A1 → Type 0} {B2 : A2 → Type 0}
    (cB1 : ∀ a, Code0 (B1 a)) (cB2 : ∀ a, Code0 (B2 a)) :
    ((⟨PSigma B1, .sigT0T0 cA1 cB1⟩ : U0) = ⟨PSigma B2, .sigT0T0 cA2 cB2⟩) =
      (∃ eA : (⟨A1, cA1⟩ : U0) = ⟨A2, cA2⟩,
        ∀ x1 : A1, (⟨B1 x1, cB1 x1⟩ : U0) = ⟨B2 (u0Cast eA x1), cB2 (u0Cast eA x1)⟩) := by
  apply propext; constructor
  · intro h
    have hp := Option.some.inj (congrArg U0.sigT0Parts h)
    have hA : (⟨A1, cA1⟩ : U0) = ⟨A2, cA2⟩ := congrArg Sigma.fst hp
    have hATy : A1 = A2 := congrArg Sigma.fst hA
    subst hATy
    have hcA : cA1 = cA2 := u0_snd_eq hA
    subst hcA
    have hfn : (fun a => (⟨B1 a, cB1 a⟩ : U0)) = (fun a => ⟨B2 a, cB2 a⟩) := sigma_snd_eq hp
    exact ⟨rfl, fun x => congrFun hfn x⟩
  · rintro ⟨eA, hB⟩
    have hA : A1 = A2 := congrArg Sigma.fst eA
    subst hA
    have hcA : cA1 = cA2 := u0_snd_eq eA
    subst hcA
    have hBty : B1 = B2 := funext fun x => congrArg Sigma.fst (hB x)
    subst hBty
    have hcB : cB1 = cB2 := funext fun x => u0_snd_eq (hB x)
    subst hcB; rfl

theorem u0_w0_eq {A1 A2 : Type 0} (cA1 : Code0 A1) (cA2 : Code0 A2)
    {B1 : A1 → Type 0} {B2 : A2 → Type 0}
    (cB1 : ∀ a, Code0 (B1 a)) (cB2 : ∀ a, Code0 (B2 a)) :
    ((⟨WType A1 B1, .w0 cA1 cB1⟩ : U0) = ⟨WType A2 B2, .w0 cA2 cB2⟩) =
      (∃ eA : (⟨A1, cA1⟩ : U0) = ⟨A2, cA2⟩,
        ∀ a1 : A1, (⟨B2 (u0Cast eA a1), cB2 (u0Cast eA a1)⟩ : U0) = ⟨B1 a1, cB1 a1⟩) := by
  apply propext; constructor
  · intro h
    have hp := Option.some.inj (congrArg U0.w0Parts h)
    have hA : (⟨A1, cA1⟩ : U0) = ⟨A2, cA2⟩ := congrArg Sigma.fst hp
    have hATy : A1 = A2 := congrArg Sigma.fst hA
    subst hATy
    have hcA : cA1 = cA2 := u0_snd_eq hA
    subst hcA
    have hfn : (fun a => (⟨B1 a, cB1 a⟩ : U0)) = (fun a => ⟨B2 a, cB2 a⟩) := sigma_snd_eq hp
    exact ⟨rfl, fun a => (congrFun hfn a).symm⟩
  · rintro ⟨eA, hB⟩
    have hA : A1 = A2 := congrArg Sigma.fst eA
    subst hA
    have hcA : cA1 = cA2 := u0_snd_eq eA
    subst hcA
    have hBty : B1 = B2 := funext fun a => (congrArg Sigma.fst (hB a)).symm
    subst hBty
    have hcB : cB1 = cB2 := funext fun a => (u0_snd_eq (hB a)).symm
    subst hcB; rfl

theorem u0_quot0_eq {A1 A2 : Type 0} (cA1 : Code0 A1) (cA2 : Code0 A2)
    (R1 : A1 → A1 → Prop) (R2 : A2 → A2 → Prop) (hE1 : Equivalence R1) (hE2 : Equivalence R2) :
    ((⟨Quot R1, .quot0 cA1 R1 hE1⟩ : U0) = ⟨Quot R2, .quot0 cA2 R2 hE2⟩) =
      (∃ eA : (⟨A1, cA1⟩ : U0) = ⟨A2, cA2⟩,
        ∀ x1 y1 : A1, R1 x1 y1 = R2 (u0Cast eA x1) (u0Cast eA y1)) := by
  apply propext; constructor
  · intro h
    have hp := Option.some.inj (congrArg U0.quot0Parts h)
    have hA : (⟨A1, cA1⟩ : U0) = ⟨A2, cA2⟩ := congrArg Sigma.fst hp
    have hATy : A1 = A2 := congrArg Sigma.fst hA
    subst hATy
    have hcA : cA1 = cA2 := u0_snd_eq hA
    subst hcA
    have hfn : R1 = R2 := by cases hp; rfl
    exact ⟨rfl, fun x y => congrFun (congrFun hfn x) y⟩
  · rintro ⟨eA, hR⟩
    have hA : A1 = A2 := congrArg Sigma.fst eA
    subst hA
    have hcA : cA1 = cA2 := u0_snd_eq eA
    subst hcA
    have hReq : R1 = R2 := funext fun x => funext fun y => hR x y
    subst hReq; rfl

-- ==================== 3. Semantic Universe `{SProp, Type 0}` + `Type 0 : Type 1` ====================

/-- Semantic types in our `{SProp, Type 0}` + `Type 0 : Type 1` model. -/
inductive SemTy : Type 1 where
  | sprop      (P : Prop) : SemTy
  | ty0        (c : U0) : SemTy
  | sort0      : SemTy
  | ulift01    (c : U0) : SemTy
  | famST0     (P : Prop) (B : P → SemTy) : SemTy
  | famT0      (c : U0) (B : c.1 → SemTy) : SemTy
  | famSort0   (B : U0 → SemTy) : SemTy
  | famULift01 (c : U0) (B : c.1 → SemTy) : SemTy

/-- Carrier type `SemEl S : Type 1` of each semantic type `S`. -/
def SemEl : SemTy → Type 1
  | .sprop P        => ULift.{1, 0} (PLift P)
  | .ty0 c          => ULift.{1, 0} c.1
  | .sort0          => U0
  | .ulift01 c      => ULift.{1, 0} c.1
  | .famST0 P B     => ∀ p : P, SemEl (B p)
  | .famT0 c B      => ∀ x : c.1, SemEl (B x)
  | .famSort0 B     => ∀ c : U0, SemEl (B c)
  | .famULift01 c B => ∀ x : c.1, SemEl (B x)

abbrev SemVal : Type 1 := Σ S : SemTy, SemEl S

-- ==================== 3b. Canonical Π, Σ, Sort, Motive, and `ValEq` Combinators ====================

/-- Ground level evaluation at the zero assignment `σ₀ := fun _ => 0`. -/
def level0 (l : Level) : Nat := l.eval (fun _ => 0)

theorem level0_eq_of_eqv {a b : Level} (h : a.eqv b = true) : level0 a = level0 b :=
  (Level.eqv_iff_eval a b).mp h (fun _ => 0)

theorem level0_eq_of_decideEq {a b : Level} (h : a.decideEq b = .equal) : level0 a = level0 b :=
  Level.decideEq_equal_sound h (fun _ => 0)

theorem level0_ne_of_decideEq {a b : Level} (h : a.decideEq b = .disjoint) : level0 a ≠ level0 b :=
  Level.decideEq_disjoint_sound h (fun _ => 0)

theorem level0_mkMax (a b : Level) : level0 (Level.mkMax a b) = Nat.max (level0 a) (level0 b) :=
  Level.eval_mkMax (fun _ => 0) a b

/-- Agreement between a syntactic sort `s : USort` and a semantic type `S : SemTy`. -/
def SortMatches : USort → SemTy → Prop
  | .sprop, .sprop _ => True
  | .type l, .ty0 _ => level0 l = 0
  | .type l, .sort0 => level0 l = 1
  | .type l, .ulift01 _ => level0 l = 1
  | .type l, .famST0 _ _ => level0 l = 1
  | .type l, .famT0 _ _ => level0 l = 1
  | .type l, .famSort0 _ => level0 l = 1
  | .type l, .famULift01 _ _ => level0 l = 1
  | _, _ => False

theorem sortMatches_eqv {s1 s2 : USort} {S : SemTy}
    (heq : s1.eqv s2 = true) (h : SortMatches s1 S) : SortMatches s2 S := by
  cases s1 with
  | sprop =>
    cases s2 with
    | sprop => exact h
    | type _ => simp [USort.eqv] at heq
  | type l1 =>
    cases s2 with
    | sprop => simp [USort.eqv] at heq
    | type l2 =>
      have hl : level0 l1 = level0 l2 := level0_eq_of_eqv (by simpa [USort.eqv] using heq)
      cases S <;> simp only [SortMatches] at h ⊢ <;> omega

/-- Semantic observational equality in `Prop` at any `SemTy`:
    - `SProp` values are always equal (`True`, strict proof irrelevance).
    - All other semantic types use exact Lean equality `v1 = v2`. -/
def semObsEq : (S : SemTy) → SemEl S → SemEl S → Prop
  | .sprop _, _, _ => True
  | _, v1, v2 => v1 = v2

theorem semObsEq_refl (S : SemTy) (v : SemEl S) : semObsEq S v v := by
  cases S <;> simp [semObsEq]

theorem semObsEq_eq {S : SemTy} {v1 v2 : SemEl S} (h : semObsEq S v1 v2) : v1 = v2 := by
  cases S with
  | sprop P => cases v1 with | up p1 => cases v2 with | up p2 => cases p1; cases p2; rfl
  | _ => exact h

/-- Canonical Π-type formation across all valid `(Sdom, Scod)` combinations in `{SProp, Type 0, Type 1}`. -/
inductive PiForm : (Spi : SemTy) → (Sdom : SemTy) → (Scod : SemEl Sdom → SemTy) → Type 1 where
  | propS (P : Prop) (Q : P → Prop) :
      PiForm (.sprop (∀ p : P, Q p)) (.sprop P) (fun p => .sprop (Q p.down.down))
  | propT0 (cA : U0) (Q : cA.1 → Prop) :
      PiForm (.sprop (∀ a : cA.1, Q a)) (.ty0 cA) (fun a => .sprop (Q a.down))
  | propSort0 (Q : U0 → Prop) :
      PiForm (.sprop (∀ c : U0, Q c)) .sort0 (fun c => .sprop (Q c))
  | propULift01 (cA : U0) (Q : cA.1 → Prop) :
      PiForm (.sprop (∀ a : cA.1, Q a)) (.ulift01 cA) (fun a => .sprop (Q a.down))
  | ty0S (P : Prop) (cB : P → U0) :
      PiForm (.ty0 ⟨∀ p : P, (cB p).1, .piST0 P (fun p => (cB p).2)⟩) (.sprop P) (fun p => .ty0 (cB p.down.down))
  | ty0T0 (cA : U0) (cB : cA.1 → U0) :
      PiForm (.ty0 ⟨∀ a : cA.1, (cB a).1, .piT0T0 cA.2 (fun a => (cB a).2)⟩) (.ty0 cA) (fun a => .ty0 (cB a.down))
  | famS (P : Prop) (B : P → SemTy) :
      PiForm (.famST0 P B) (.sprop P) (fun p => B p.down.down)
  | famT0 (cA : U0) (B : cA.1 → SemTy) :
      PiForm (.famT0 cA B) (.ty0 cA) (fun a => B a.down)
  | famSort0 (B : U0 → SemTy) :
      PiForm (.famSort0 B) .sort0 B
  | famULift01 (cA : U0) (B : cA.1 → SemTy) :
      PiForm (.famULift01 cA B) (.ulift01 cA) (fun a => B a.down)

def PiForm.mkLam : ∀ {Spi Sdom Scod}, PiForm Spi Sdom Scod →
    (∀ x : SemEl Sdom, SemEl (Scod x)) → SemEl Spi
  | _, _, _, .propS _ _, f      => ⟨⟨fun p => (f ⟨⟨p⟩⟩).down.down⟩⟩
  | _, _, _, .propT0 _ _, f     => ⟨⟨fun a => (f ⟨a⟩).down.down⟩⟩
  | _, _, _, .propSort0 _, f    => ⟨⟨fun c => (f c).down.down⟩⟩
  | _, _, _, .propULift01 _ _, f => ⟨⟨fun a => (f ⟨a⟩).down.down⟩⟩
  | _, _, _, .ty0S _ _, f       => ⟨fun p => (f ⟨⟨p⟩⟩).down⟩
  | _, _, _, .ty0T0 _ _, f      => ⟨fun a => (f ⟨a⟩).down⟩
  | _, _, _, .famS _ _, f       => fun p => f ⟨⟨p⟩⟩
  | _, _, _, .famT0 _ _, f      => fun a => f ⟨a⟩
  | _, _, _, .famSort0 _, f     => fun c => f c
  | _, _, _, .famULift01 _ _, f => fun a => f ⟨a⟩

def PiForm.mkApp : ∀ {Spi Sdom Scod}, PiForm Spi Sdom Scod →
    SemEl Spi → ∀ x : SemEl Sdom, SemEl (Scod x)
  | _, _, _, .propS _ _, fn, x      => ⟨⟨fn.down.down x.down.down⟩⟩
  | _, _, _, .propT0 _ _, fn, x     => ⟨⟨fn.down.down x.down⟩⟩
  | _, _, _, .propSort0 _, fn, x    => ⟨⟨fn.down.down x⟩⟩
  | _, _, _, .propULift01 _ _, fn, x => ⟨⟨fn.down.down x.down⟩⟩
  | _, _, _, .ty0S _ _, fn, x       => ⟨fn.down x.down.down⟩
  | _, _, _, .ty0T0 _ _, fn, x      => ⟨fn.down x.down⟩
  | _, _, _, .famS _ _, fn, x       => fn x.down.down
  | _, _, _, .famT0 _ _, fn, x      => fn x.down
  | _, _, _, .famSort0 _, fn, x     => fn x
  | _, _, _, .famULift01 _ _, fn, x => fn x.down

theorem PiForm.beta {Spi Sdom Scod} (pf : PiForm Spi Sdom Scod)
    (f : ∀ x : SemEl Sdom, SemEl (Scod x)) (x : SemEl Sdom) :
    pf.mkApp (pf.mkLam f) x = f x := by
  cases pf <;> rfl

theorem PiForm.eta {Spi Sdom Scod} (pf : PiForm Spi Sdom Scod) (fn : SemEl Spi) :
    pf.mkLam (pf.mkApp fn) = fn := by
  cases pf <;> rfl

theorem PiForm.sprop_cod {P Sdom Scod} (pf : PiForm (.sprop P) Sdom Scod) (x : SemEl Sdom) :
    ∃ Q : Prop, Scod x = .sprop Q := by
  generalize h : SemTy.sprop P = Spi at pf
  cases pf <;> cases h <;> exact ⟨_, rfl⟩

/-- Uniqueness of non-SProp `PiForm` decomposition for equal `Spi1 = Spi2`. -/
theorem PiForm.non_sprop_unique {Spi1 Spi2 Sdom1 Scod1 Sdom2 Scod2}
    (pf1 : PiForm Spi1 Sdom1 Scod1) (pf2 : PiForm Spi2 Sdom2 Scod2)
    (heq : Spi1 = Spi2) (hns : ∀ P, Spi1 ≠ .sprop P) :
    ∃ (_hd : Sdom1 = Sdom2), HEq Scod1 Scod2 ∧ HEq pf1 pf2 := by
  cases pf1 <;> cases pf2
  all_goals first
    | exact absurd rfl (hns _)
    | (cases heq; try exact ⟨rfl, HEq.rfl, HEq.rfl⟩)
    | skip
  · -- ty0S / ty0S
    rename_i P1 cB1 P2 cB2
    have hp := Option.some.inj (congrArg U0.piST0Parts (SemTy.ty0.inj heq))
    have hP : P1 = P2 := congrArg PSigma.fst hp; subst hP
    have hB : cB1 = cB2 := psigma_prop_snd_eq hp; subst hB
    exact ⟨rfl, HEq.rfl, HEq.rfl⟩
  · exact absurd (SemTy.ty0.inj heq) (u0_ne_of_tag (by simp [Code0.tag]))
  · exact absurd (SemTy.ty0.inj heq) (u0_ne_of_tag (by simp [Code0.tag]))
  · -- ty0T0 / ty0T0
    rename_i cA1 cB1 cA2 cB2
    have hp := Option.some.inj (congrArg U0.piT0Parts (SemTy.ty0.inj heq))
    have hA : cA1 = cA2 := congrArg Sigma.fst hp; subst hA
    have hB : cB1 = cB2 := sigma_snd_eq hp; subst hB
    exact ⟨rfl, HEq.rfl, HEq.rfl⟩

theorem PiForm.obsEq_eq {Spi Sdom Scod} (pf : PiForm Spi Sdom Scod)
    (fn1 fn2 : SemEl Spi) :
    (semObsEq Spi fn1 fn2) = (∀ x : SemEl Sdom, semObsEq (Scod x) (pf.mkApp fn1 x) (pf.mkApp fn2 x)) := by
  apply propext
  constructor
  · intro h x
    have heq : fn1 = fn2 := semObsEq_eq h
    subst heq
    exact semObsEq_refl _ _
  · intro hall
    have hfun : fn1 = fn2 := by
      rw [← pf.eta fn1, ← pf.eta fn2]
      exact congrArg pf.mkLam (funext fun x => semObsEq_eq (hall x))
    subst hfun
    exact semObsEq_refl _ _

/-- Canonical Σ-type formation across all 4 valid `(S1, S2)` combinations in `{SProp, Type 0}`. -/
inductive SigForm : (Ssig : SemTy) → (S1 : SemTy) → (S2 : SemEl S1 → SemTy) → Type 1 where
  | propSS (P : Prop) (Q : P → Prop) :
      SigForm (.sprop (∃ p : P, Q p)) (.sprop P) (fun p => .sprop (Q p.down.down))
  | ty0T0S (cA : U0) (B : cA.1 → Prop) :
      SigForm (.ty0 ⟨PSigma B, .sigT0S cA.2 B⟩) (.ty0 cA) (fun a => .sprop (B a.down))
  | ty0ST0 (P : Prop) (cB : P → U0) :
      SigForm (.ty0 ⟨PSigma (fun p => (cB p).1), .sigST0 P (fun p => (cB p).2)⟩) (.sprop P) (fun p => .ty0 (cB p.down.down))
  | ty0T0T0 (cA : U0) (cB : cA.1 → U0) :
      SigForm (.ty0 ⟨PSigma (fun a => (cB a).1), .sigT0T0 cA.2 (fun a => (cB a).2)⟩) (.ty0 cA) (fun a => .ty0 (cB a.down))

def SigForm.mkPair : ∀ {Ssig S1 S2}, SigForm Ssig S1 S2 →
    (a : SemEl S1) → SemEl (S2 a) → SemEl Ssig
  | _, _, _, .propSS _ _, a, b  => ⟨⟨⟨a.down.down, b.down.down⟩⟩⟩
  | _, _, _, .ty0T0S _ _, a, b  => ⟨⟨a.down, b.down.down⟩⟩
  | _, _, _, .ty0ST0 _ _, a, b  => ⟨⟨a.down.down, b.down⟩⟩
  | _, _, _, .ty0T0T0 _ _, a, b => ⟨⟨a.down, b.down⟩⟩

def SigForm.mkFst : ∀ {Ssig S1 S2}, SigForm Ssig S1 S2 → SemEl Ssig → SemEl S1
  | _, _, _, .propSS _ _, p  => ⟨⟨p.down.down.1⟩⟩
  | _, _, _, .ty0T0S _ _, p  => ⟨p.down.1⟩
  | _, _, _, .ty0ST0 _ _, p  => ⟨⟨p.down.1⟩⟩
  | _, _, _, .ty0T0T0 _ _, p => ⟨p.down.1⟩

def SigForm.mkSnd : ∀ {Ssig S1 S2} (sf : SigForm Ssig S1 S2) (p : SemEl Ssig), SemEl (S2 (sf.mkFst p))
  | _, _, _, .propSS _ _, p  => ⟨⟨p.down.down.2⟩⟩
  | _, _, _, .ty0T0S _ _, p  => ⟨⟨p.down.2⟩⟩
  | _, _, _, .ty0ST0 _ _, p  => ⟨p.down.2⟩
  | _, _, _, .ty0T0T0 _ _, p => ⟨p.down.2⟩

theorem SigForm.betaFst {Ssig S1 S2} (sf : SigForm Ssig S1 S2) (a : SemEl S1) (b : SemEl (S2 a)) :
    sf.mkFst (sf.mkPair a b) = a := by
  cases sf <;> rfl

theorem SigForm.betaSnd {Ssig S1 S2} (sf : SigForm Ssig S1 S2) (a : SemEl S1) (b : SemEl (S2 a)) :
    HEq (sf.mkSnd (sf.mkPair a b)) b := by
  cases sf <;> exact HEq.rfl

theorem SigForm.eta {Ssig S1 S2} (sf : SigForm Ssig S1 S2) (p : SemEl Ssig) :
    sf.mkPair (sf.mkFst p) (sf.mkSnd p) = p := by
  cases sf with
  | propSS _ _ => cases p with | up p => cases p with | up h => rfl
  | ty0T0S _ _ => cases p with | up p => cases p; rfl
  | ty0ST0 _ _ => cases p with | up p => cases p; rfl
  | ty0T0T0 _ _ => cases p with | up p => cases p; rfl

theorem SigForm.non_sprop_unique {Ssig1 Ssig2 S1a S2a S1b S2b}
    (sf1 : SigForm Ssig1 S1a S2a) (sf2 : SigForm Ssig2 S1b S2b)
    (heq : Ssig1 = Ssig2) (hns : ∀ P, Ssig1 ≠ .sprop P) :
    ∃ (_h1 : S1a = S1b), HEq S2a S2b ∧ HEq sf1 sf2 := by
  cases sf1 <;> cases sf2
  all_goals first
    | exact absurd rfl (hns _)
    | exact absurd heq (by intro h; cases h)
    | skip
  · -- ty0T0S / ty0T0S
    rename_i cA1 B1 cA2 B2
    have hp := Option.some.inj (congrArg U0.sigT0SParts (SemTy.ty0.inj heq))
    have hA : cA1 = cA2 := congrArg Sigma.fst hp; subst hA
    have hB : B1 = B2 := sigma_snd_eq hp; subst hB
    exact ⟨rfl, HEq.rfl, HEq.rfl⟩
  · exact absurd (SemTy.ty0.inj heq) (u0_ne_of_tag (by simp [Code0.tag]))
  · exact absurd (SemTy.ty0.inj heq) (u0_ne_of_tag (by simp [Code0.tag]))
  · exact absurd (SemTy.ty0.inj heq) (u0_ne_of_tag (by simp [Code0.tag]))
  · -- ty0ST0 / ty0ST0
    rename_i P1 cB1 P2 cB2
    have hp := Option.some.inj (congrArg U0.sigST0Parts (SemTy.ty0.inj heq))
    have hP : P1 = P2 := congrArg PSigma.fst hp; subst hP
    have hB : cB1 = cB2 := psigma_prop_snd_eq hp; subst hB
    exact ⟨rfl, HEq.rfl, HEq.rfl⟩
  · exact absurd (SemTy.ty0.inj heq) (u0_ne_of_tag (by simp [Code0.tag]))
  · exact absurd (SemTy.ty0.inj heq) (u0_ne_of_tag (by simp [Code0.tag]))
  · exact absurd (SemTy.ty0.inj heq) (u0_ne_of_tag (by simp [Code0.tag]))
  · -- ty0T0T0 / ty0T0T0
    rename_i cA1 cB1 cA2 cB2
    have hp := Option.some.inj (congrArg U0.sigT0Parts (SemTy.ty0.inj heq))
    have hA : cA1 = cA2 := congrArg Sigma.fst hp; subst hA
    have hB : cB1 = cB2 := sigma_snd_eq hp; subst hB
    exact ⟨rfl, HEq.rfl, HEq.rfl⟩

-- ==================== 3c. Pointwise Value Compatibility (`ValEq`) ====================

/-- Inductive extensional compatibility between two semantic values `(S1, v1)` and `(S2, v2)`.
    Strict proof irrelevance makes any `.sprop` value compatible with any value on the other side,
    while guaranteeing exact equality `v1 = v2` whenever `S1 = S2` (`valEq_same_ty`) and exact
    equality `(S1, v1) = (S2, v2)` on all non-`SProp`, non-`Pi` types (`valEq_non_sprop_non_pi`). -/
inductive ValEq : (S1 S2 : SemTy) → SemEl S1 → SemEl S2 → Prop where
  | eq {S : SemTy} (v : SemEl S) : ValEq S S v v
  | spropL {P1 : Prop} {S2 : SemTy} (v1 : SemEl (.sprop P1)) (v2 : SemEl S2) :
      ValEq (.sprop P1) S2 v1 v2
  | spropR {S1 : SemTy} {P2 : Prop} (v1 : SemEl S1) (v2 : SemEl (.sprop P2)) :
      ValEq S1 (.sprop P2) v1 v2
  | pi {Spi1 Spi2 Sdom Scod1 Scod2}
      (pf1 : PiForm Spi1 Sdom Scod1) (pf2 : PiForm Spi2 Sdom Scod2)
      (fn1 : SemEl Spi1) (fn2 : SemEl Spi2) :
      (∀ x : SemEl Sdom, ValEq (Scod1 x) (Scod2 x) (pf1.mkApp fn1 x) (pf2.mkApp fn2 x)) →
      ValEq Spi1 Spi2 fn1 fn2

theorem ValEq.symm {S1 S2 v1 v2} (h : ValEq S1 S2 v1 v2) : ValEq S2 S1 v2 v1 := by
  induction h with
  | eq v => exact .eq v
  | spropL v1 v2 => exact .spropR v2 v1
  | spropR v1 v2 => exact .spropL v2 v1
  | pi pf1 pf2 fn1 fn2 _ ih => exact .pi pf2 pf1 fn2 fn1 ih

private theorem semTy_sprop_dec (S : SemTy) : (∃ P, S = .sprop P) ∨ (∀ P, S ≠ .sprop P) := by
  cases S with
  | sprop P => exact Or.inl ⟨P, rfl⟩
  | _ => exact Or.inr (fun _ h => by cases h)

private theorem valEq_heq_of_eq {S1 S2 v1 v2} (h : ValEq S1 S2 v1 v2) :
    ∀ (heq : S1 = S2), heq ▸ v1 = v2 := by
  induction h with
  | eq _ => intro heq; rfl
  | spropL v1 v2 =>
    intro heq; cases heq
    cases v1 with | up p1 => cases v2 with | up p2 => cases p1; cases p2; rfl
  | spropR v1 v2 =>
    intro heq; cases heq
    cases v1 with | up p1 => cases v2 with | up p2 => cases p1; cases p2; rfl
  | @pi Spi1 _ _ _ _ pf1 pf2 fn1 fn2 _ ih =>
    intro heq
    cases heq
    rcases semTy_sprop_dec Spi1 with ⟨P, hP⟩ | hns
    · subst hP
      cases fn1 with | up p1 => cases fn2 with | up p2 => cases p1; cases p2; rfl
    · obtain ⟨_, hScod, hpf⟩ := PiForm.non_sprop_unique pf1 pf2 rfl hns
      cases hScod; cases hpf
      rw [← pf1.eta fn1, ← pf1.eta fn2]
      exact congrArg pf1.mkLam (funext fun x => ih x rfl)

theorem valEq_same_ty {S : SemTy} {v1 v2 : SemEl S} (h : ValEq S S v1 v2) : v1 = v2 :=
  valEq_heq_of_eq h rfl

theorem valEq_non_sprop_non_pi {S1 S2 v1 v2} (h : ValEq S1 S2 v1 v2)
    (hns1 : ∀ P, S1 ≠ .sprop P) (hns2 : ∀ P, S2 ≠ .sprop P)
    (hnp : ∀ {Sdom Scod}, PiForm S1 Sdom Scod → False) :
    ∃ (heq : S1 = S2), heq ▸ v1 = v2 := by
  cases h with
  | eq _ => exact ⟨rfl, rfl⟩
  | spropL _ _ => exact absurd rfl (hns1 _)
  | spropR _ _ => exact absurd rfl (hns2 _)
  | pi pf1 _ _ _ _ => exact False.elim (hnp pf1)

private theorem valEq_sprop_l {S1 S2 : SemTy} {v1 : SemEl S1} {v2 : SemEl S2}
    {P1 : Prop} (h1 : S1 = .sprop P1) : ValEq S1 S2 v1 v2 := by
  subst h1; exact .spropL v1 v2

private theorem valEq_sprop_r {S1 S2 : SemTy} {v1 : SemEl S1} {v2 : SemEl S2}
    {P2 : Prop} (h2 : S2 = .sprop P2) : ValEq S1 S2 v1 v2 := by
  subst h2; exact .spropR v1 v2

theorem valEq_app {Spi1 Spi2 Sdom1 Scod1 Sdom2 Scod2}
    {fn1 : SemEl Spi1} {fn2 : SemEl Spi2}
    {x1 : SemEl Sdom1} {x2 : SemEl Sdom2}
    (pf1 : PiForm Spi1 Sdom1 Scod1) (pf2 : PiForm Spi2 Sdom2 Scod2)
    (hfn : ValEq Spi1 Spi2 fn1 fn2) (hx : ValEq Sdom1 Sdom2 x1 x2) :
    ValEq (Scod1 x1) (Scod2 x2) (pf1.mkApp fn1 x1) (pf2.mkApp fn2 x2) := by
  cases hfn with
  | eq fn =>
    rcases semTy_sprop_dec Spi1 with ⟨P, hP⟩ | hns
    · subst hP; obtain ⟨_, hQ1⟩ := pf1.sprop_cod x1; exact valEq_sprop_l hQ1
    · obtain ⟨hd, hScod, hpf⟩ := PiForm.non_sprop_unique pf1 pf2 rfl hns
      cases hd; cases hScod; cases hpf
      have hxeq : x1 = x2 := valEq_same_ty hx
      subst hxeq; exact .eq _
  | spropL _ _ => obtain ⟨_, hQ1⟩ := pf1.sprop_cod x1; exact valEq_sprop_l hQ1
  | spropR _ _ => obtain ⟨_, hQ2⟩ := pf2.sprop_cod x2; exact valEq_sprop_r hQ2
  | pi pf1' pf2' _ _ hbody =>
    rcases semTy_sprop_dec Spi1 with ⟨P1, hP1⟩ | hns1
    · subst hP1; obtain ⟨_, hQ1⟩ := pf1.sprop_cod x1; exact valEq_sprop_l hQ1
    · rcases semTy_sprop_dec Spi2 with ⟨P2, hP2⟩ | hns2
      · subst hP2; obtain ⟨_, hQ2⟩ := pf2.sprop_cod x2; exact valEq_sprop_r hQ2
      · obtain ⟨hd1, hScod1, hpf1⟩ := PiForm.non_sprop_unique pf1' pf1 rfl hns1
        cases hd1; cases hScod1; cases hpf1
        obtain ⟨hd2, hScod2, hpf2⟩ := PiForm.non_sprop_unique pf2' pf2 rfl hns2
        cases hd2; cases hScod2; cases hpf2
        have hxeq : x1 = x2 := valEq_same_ty hx
        subst hxeq; exact hbody x1

private theorem sigForm_not_piForm {Ssig S1 S2 Sdom Scod}
    (sf : SigForm Ssig S1 S2) (pf : PiForm Ssig Sdom Scod)
    (hns : ∀ P, Ssig ≠ .sprop P) : False := by
  generalize h : Ssig = S at pf
  cases sf <;> cases pf
  all_goals first
    | exact hns _ rfl
    | cases h
    | exact absurd (SemTy.ty0.inj h) (u0_ne_of_tag (by simp [Code0.tag]))

theorem SigForm.sprop_parts {P S1 S2} (sf : SigForm (.sprop P) S1 S2) :
    (∃ Q1, S1 = .sprop Q1) ∧ (∀ a, ∃ Q2, S2 a = .sprop Q2) := by
  generalize h : SemTy.sprop P = Ssig at sf
  cases sf <;> cases h
  exact ⟨⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩

theorem valEq_fst {Ssig1 Ssig2 S1a S2a S1b S2b}
    {p1 : SemEl Ssig1} {p2 : SemEl Ssig2}
    (sf1 : SigForm Ssig1 S1a S2a) (sf2 : SigForm Ssig2 S1b S2b)
    (hp : ValEq Ssig1 Ssig2 p1 p2) :
    ValEq S1a S1b (sf1.mkFst p1) (sf2.mkFst p2) := by
  rcases semTy_sprop_dec Ssig1 with ⟨P1, hP1⟩ | hns1
  · subst hP1; obtain ⟨⟨_, hQ1⟩, _⟩ := sf1.sprop_parts; exact valEq_sprop_l hQ1
  · rcases semTy_sprop_dec Ssig2 with ⟨P2, hP2⟩ | hns2
    · subst hP2; obtain ⟨⟨_, hQ2⟩, _⟩ := sf2.sprop_parts; exact valEq_sprop_r hQ2
    · obtain ⟨heq, hveq⟩ := valEq_non_sprop_non_pi hp hns1 hns2 (fun pf => sigForm_not_piForm sf1 pf hns1)
      cases heq; cases hveq
      obtain ⟨h1, h2, hsf⟩ := SigForm.non_sprop_unique sf1 sf2 rfl hns1
      cases h1; cases h2; cases hsf; exact .eq _

theorem valEq_snd {Ssig1 Ssig2 S1a S2a S1b S2b}
    {p1 : SemEl Ssig1} {p2 : SemEl Ssig2}
    (sf1 : SigForm Ssig1 S1a S2a) (sf2 : SigForm Ssig2 S1b S2b)
    (hp : ValEq Ssig1 Ssig2 p1 p2) :
    ValEq (S2a (sf1.mkFst p1)) (S2b (sf2.mkFst p2)) (sf1.mkSnd p1) (sf2.mkSnd p2) := by
  rcases semTy_sprop_dec Ssig1 with ⟨P1, hP1⟩ | hns1
  · subst hP1; obtain ⟨_, h2a⟩ := sf1.sprop_parts; obtain ⟨_, hQ1⟩ := h2a (sf1.mkFst p1); exact valEq_sprop_l hQ1
  · rcases semTy_sprop_dec Ssig2 with ⟨P2, hP2⟩ | hns2
    · subst hP2; obtain ⟨_, h2b⟩ := sf2.sprop_parts; obtain ⟨_, hQ2⟩ := h2b (sf2.mkFst p2); exact valEq_sprop_r hQ2
    · obtain ⟨heq, hveq⟩ := valEq_non_sprop_non_pi hp hns1 hns2 (fun pf => sigForm_not_piForm sf1 pf hns1)
      cases heq; cases hveq
      obtain ⟨h1, h2, hsf⟩ := SigForm.non_sprop_unique sf1 sf2 rfl hns1
      cases h1; cases h2; cases hsf; exact .eq _

-- ==================== 3d. Semantic Eliminator & Quotient Helpers ====================

/-- Exact syntactic-denotation mirror of `Term.isEquivType u A R`. -/
def EquivProp {A : Type 0} (R : A → A → Prop) : Prop :=
  ∃ _ : (∀ x : A, R x x),
    ∃ _ : (∀ x y : A, R x y → R y x),
      ∀ x y z : A, R x y → R y z → R x z

theorem EquivProp.toEquivalence {A : Type 0} {R : A → A → Prop} (h : EquivProp R) : Equivalence R :=
  ⟨h.1, fun r => h.2.1 _ _ r, fun r1 r2 => h.2.2 _ _ _ r1 r2⟩

/-- Canonical motive shape for `unitRec`, `emptyRec`, `boolRec`, `wRec`, and `quotRec`
    with motive sort `ms ∈ {SProp, Type 0}`. -/
inductive MotiveForm : USort → U0 → SemTy → Type 1 where
  | sprop (cX : U0) :
      MotiveForm .sprop cX (.ty0 ⟨cX.1 → Prop, .piT0T0 cX.2 (fun _ => .sortSProp)⟩)
  | ty0 (l : Level) (hl : level0 l = 0) (cX : U0) :
      MotiveForm (.type l) cX (.famT0 cX (fun _ => .sort0))

def MotiveForm.eval : ∀ {ms cX Sm}, MotiveForm ms cX Sm → SemEl Sm → cX.1 → SemTy
  | _, _, _, .sprop _, vm, x => .sprop (vm.down x)
  | _, _, _, .ty0 _ _ _, vm, x => .ty0 (vm x)

theorem MotiveForm.unique {ms cX Sm1 Sm2}
    (mf1 : MotiveForm ms cX Sm1) (mf2 : MotiveForm ms cX Sm2) :
    ∃ (_ : Sm1 = Sm2), HEq mf1 mf2 := by
  cases mf1 <;> cases mf2 <;> exact ⟨rfl, HEq.rfl⟩

/-- Semantic `W`-type eliminator returning `SemEl (M w)` directly. -/
def semWRec {A : Type 0} {B : A → Type 0} {M : WType A B → SemTy}
    (step : ∀ (a : A) (f : B a → WType A B), (∀ b : B a, SemEl (M (f b))) → SemEl (M (.sup a f))) :
    ∀ w : WType A B, SemEl (M w)
  | .sup a f => step a f (fun b => semWRec step (f b))

/-- Canonical semantic type of `step` in `wRec` for `mf : MotiveForm ms cW Sm`. -/
def MotiveForm.wStepTy {ms : USort} {cA : U0} {cB : cA.1 → U0} {Sm : SemTy}
    (mf : MotiveForm ms ⟨WType cA.1 (fun a => (cB a).1), .w0 cA.2 (fun a => (cB a).2)⟩ Sm)
    (vm : SemEl Sm) : SemTy :=
  match mf, vm with
  | .sprop _, vm =>
    .sprop (∀ (a : cA.1) (f : (cB a).1 → WType cA.1 (fun x => (cB x).1)),
      (∀ b : (cB a).1, vm.down (f b)) → vm.down (.sup a f))
  | .ty0 _ _ _, vm =>
    let cW : U0 := ⟨WType cA.1 (fun x => (cB x).1), .w0 cA.2 (fun x => (cB x).2)⟩
    .ty0 ⟨∀ (a : cA.1) (f : (cB a).1 → cW.1),
        (∀ b : (cB a).1, (vm (f b)).1) → (vm (.sup a f)).1,
      .piT0T0 cA.2 (fun a =>
        .piT0T0 (.piT0T0 (cB a).2 (fun _ => cW.2)) (fun f =>
          .piT0T0 (.piT0T0 (cB a).2 (fun b => (vm (f b)).2)) (fun _ => (vm (.sup a f)).2)))⟩

def MotiveForm.wStepApply {ms : USort} {cA : U0} {cB : cA.1 → U0} {Sm : SemTy}
    (mf : MotiveForm ms ⟨WType cA.1 (fun a => (cB a).1), .w0 cA.2 (fun a => (cB a).2)⟩ Sm)
    (vm : SemEl Sm) (vstep : SemEl (mf.wStepTy vm)) :
    ∀ (a : cA.1) (f : (cB a).1 → WType cA.1 (fun x => (cB x).1)),
      (∀ b : (cB a).1, SemEl (mf.eval vm (f b))) → SemEl (mf.eval vm (.sup a f)) :=
  match mf, vm, vstep with
  | .sprop _, _, vstep => fun a f ih => ⟨⟨vstep.down.down a f (fun b => (ih b).down.down)⟩⟩
  | .ty0 _ _ _, _, vstep => fun a f ih => ⟨vstep.down a f (fun b => (ih b).down)⟩

/-- Canonical semantic type of `onMk` in `quotRec`. -/
def MotiveForm.quotOnMkTy {ms : USort} {cA : U0} {R : cA.1 → cA.1 → Prop} {hE : Equivalence R} {Sm : SemTy}
    (mf : MotiveForm ms ⟨Quot R, .quot0 cA.2 R hE⟩ Sm) (vm : SemEl Sm) : SemTy :=
  match mf, vm with
  | .sprop _, vm => .sprop (∀ a : cA.1, vm.down (Quot.mk R a))
  | .ty0 _ _ _, vm =>
    .ty0 ⟨∀ a : cA.1, (vm (Quot.mk R a)).1, .piT0T0 cA.2 (fun a => (vm (Quot.mk R a)).2)⟩

def MotiveForm.quotOnMkApply {ms : USort} {cA : U0} {R : cA.1 → cA.1 → Prop} {hE : Equivalence R} {Sm : SemTy}
    (mf : MotiveForm ms ⟨Quot R, .quot0 cA.2 R hE⟩ Sm) (vm : SemEl Sm) (vonMk : SemEl (mf.quotOnMkTy vm)) :
    ∀ a : cA.1, SemEl (mf.eval vm (Quot.mk R a)) :=
  match mf, vm, vonMk with
  | .sprop _, _, vonMk => fun a => ⟨⟨vonMk.down.down a⟩⟩
  | .ty0 _ _ _, _, vonMk => fun a => ⟨vonMk.down a⟩

/-- Canonical semantic type of `resp` in `quotRec`. -/
def MotiveForm.quotRespProp {ms : USort} {cA : U0} {R : cA.1 → cA.1 → Prop} {hE : Equivalence R} {Sm : SemTy}
    (mf : MotiveForm ms ⟨Quot R, .quot0 cA.2 R hE⟩ Sm) (vm : SemEl Sm) (vonMk : SemEl (mf.quotOnMkTy vm)) : Prop :=
  match mf, vm, vonMk with
  | .sprop _, _, _ => True
  | .ty0 _ _ _, vm, vonMk =>
    ∀ (x y : cA.1) (hr : R x y),
      (⟨u0Cast (congrArg vm (Quot.sound hr)) (vonMk.down x)⟩ : ULift.{1, 0} (vm (Quot.mk R y)).1) = ⟨vonMk.down y⟩

private theorem sprop_heq {P Q : Prop} (h : P = Q) (x : SemEl (.sprop P)) (y : SemEl (.sprop Q)) :
    HEq x y := by
  subst h
  cases x with | up p1 => cases y with | up p2 => cases p1; cases p2; exact HEq.rfl

private theorem u0Cast_ulift_heq {c1 c2 : U0} (h : c1 = c2) (x : c1.1) (y : c2.1)
    (heq : u0Cast h x = y) :
    HEq (ULift.up x : SemEl (.ty0 c1)) (ULift.up y : SemEl (.ty0 c2)) := by
  subst h
  dsimp [u0Cast] at heq
  rw [heq]

/-- Dependent quotient eliminator into `SemEl (mf.eval vm q)` computing definitionally on `Quot.mk R a`. -/
def MotiveForm.semQuotRec {ms : USort} {cA : U0} {R : cA.1 → cA.1 → Prop} {hE : Equivalence R} {Sm : SemTy}
    (mf : MotiveForm ms ⟨Quot R, .quot0 cA.2 R hE⟩ Sm) (vm : SemEl Sm)
    (vonMk : SemEl (mf.quotOnMkTy vm)) (hresp : mf.quotRespProp vm vonMk)
    (q : Quot R) : SemEl (mf.eval vm q) :=
  @Quot.hrecOn cA.1 R (fun q => SemEl (mf.eval vm q)) q (mf.quotOnMkApply vm vonMk) (fun a b hr => by
    have hq : Quot.mk R a = Quot.mk R b := Quot.sound hr
    cases mf with
    | sprop _ =>
      exact sprop_heq (congrArg vm.down hq) _ _
    | ty0 _ _ _ =>
      exact u0Cast_ulift_heq (congrArg vm hq) (vonMk.down a) (vonMk.down b)
        (congrArg ULift.down (hresp a b hr)))

theorem MotiveForm.semQuotRec_mk {ms : USort} {cA : U0} {R : cA.1 → cA.1 → Prop} {hE : Equivalence R} {Sm : SemTy}
    (mf : MotiveForm ms ⟨Quot R, .quot0 cA.2 R hE⟩ Sm) (vm : SemEl Sm)
    (vonMk : SemEl (mf.quotOnMkTy vm)) (hresp : mf.quotRespProp vm vonMk) (a : cA.1) :
    mf.semQuotRec vm vonMk hresp (Quot.mk R a) = mf.quotOnMkApply vm vonMk a := rfl

-- ==================== 4. Direct Denotational Semantics on Real `Aletheia.Term` ====================

/-- Semantic valuation environment mapping De Bruijn indices to `(SemTy, SemEl)` pairs. -/
abbrev SemEnv : Type 1 := Nat → SemVal

def extEnv (ρ : SemEnv) (S : SemTy) (v : SemEl S) : SemEnv
  | 0 => ⟨S, v⟩
  | n + 1 => ρ n

/-- Canonical `Type 1` family Π-formation (`cs = Type lc` with `level0 lc = 1` or `level0 ld = 1`). -/
inductive FamPiForm : USort → USort → (Spi : SemTy) → (Sdom : SemTy) → (Scod : SemEl Sdom → SemTy) → Type 1 where
  | famS (lc : Level) (hlc : level0 lc = 1) (P : Prop) (B : P → SemTy) :
      FamPiForm .sprop (.type lc) (.famST0 P B) (.sprop P) (fun p => B p.down.down)
  | famT0 (ld lc : Level) (hld : level0 ld = 0) (hlc : level0 lc = 1) (cA : U0) (B : cA.1 → SemTy) :
      FamPiForm (.type ld) (.type lc) (.famT0 cA B) (.ty0 cA) (fun a => B a.down)
  | famSort0 (ld lc : Level) (hld : level0 ld = 1) (hlc : level0 lc ≤ 1) (B : U0 → SemTy) :
      FamPiForm (.type ld) (.type lc) (.famSort0 B) .sort0 B
  | famULift01 (ld lc : Level) (hld : level0 ld = 1) (hlc : level0 lc ≤ 1) (cA : U0) (B : cA.1 → SemTy) :
      FamPiForm (.type ld) (.type lc) (.famULift01 cA B) (.ulift01 cA) (fun a => B a.down)

def FamPiForm.toPiForm : ∀ {ds cs Spi Sdom Scod}, FamPiForm ds cs Spi Sdom Scod → PiForm Spi Sdom Scod
  | _, _, _, _, _, .famS _ _ P B => .famS P B
  | _, _, _, _, _, .famT0 _ _ _ _ cA B => .famT0 cA B
  | _, _, _, _, _, .famSort0 _ _ _ _ B => .famSort0 B
  | _, _, _, _, _, .famULift01 _ _ _ _ cA B => .famULift01 cA B

theorem FamPiForm.cod_sort_ne_sprop {ds cs Spi Sdom Scod} (fp : FamPiForm ds cs Spi Sdom Scod) :
    cs.isSProp = false := by
  cases fp <;> rfl

/-- Canonical `SProp` Π-formation (`cs = .sprop`), parameterized by domain sort `ds`. -/
inductive PropPiForm : USort → (P : Prop) → (Sdom : SemTy) → (Q : SemEl Sdom → Prop) → Type 1 where
  | propS (P : Prop) (Q : P → Prop) :
      PropPiForm .sprop (∀ p : P, Q p) (.sprop P) (fun p => Q p.down.down)
  | propT0 (ld : Level) (hld : level0 ld = 0) (cA : U0) (Q : cA.1 → Prop) :
      PropPiForm (.type ld) (∀ a : cA.1, Q a) (.ty0 cA) (fun a => Q a.down)
  | propSort0 (ld : Level) (hld : level0 ld = 1) (Q : U0 → Prop) :
      PropPiForm (.type ld) (∀ c : U0, Q c) .sort0 Q
  | propULift01 (ld : Level) (hld : level0 ld = 1) (cA : U0) (Q : cA.1 → Prop) :
      PropPiForm (.type ld) (∀ a : cA.1, Q a) (.ulift01 cA) (fun a => Q a.down)

def PropPiForm.toPiForm : ∀ {ds P Sdom Q}, PropPiForm ds P Sdom Q →
    PiForm (.sprop P) Sdom (fun x => .sprop (Q x))
  | _, _, _, _, .propS P Q => .propS P Q
  | _, _, _, _, .propT0 _ _ cA Q => .propT0 cA Q
  | _, _, _, _, .propSort0 _ _ Q => .propSort0 Q
  | _, _, _, _, .propULift01 _ _ cA Q => .propULift01 cA Q

theorem PropPiForm.unique {ds P1 P2 Sdom Q1 Q2}
    (pp1 : PropPiForm ds P1 Sdom Q1) (pp2 : PropPiForm ds P2 Sdom Q2)
    (hQ : ∀ x, Q1 x = Q2 x) : P1 = P2 := by
  cases pp1 <;> cases pp2
  · exact propext ⟨fun h p => Eq.mp (hQ ⟨⟨p⟩⟩) (h p), fun h p => Eq.mpr (hQ ⟨⟨p⟩⟩) (h p)⟩
  · exact propext ⟨fun h a => Eq.mp (hQ ⟨a⟩) (h a), fun h a => Eq.mpr (hQ ⟨a⟩) (h a)⟩
  · exact propext ⟨fun h c => Eq.mp (hQ c) (h c), fun h c => Eq.mpr (hQ c) (h c)⟩
  · exact propext ⟨fun h a => Eq.mp (hQ ⟨a⟩) (h a), fun h a => Eq.mpr (hQ ⟨a⟩) (h a)⟩

mutual

/-- Semantic type denotation `DenotesTy ρ A S` directly on **real `Aletheia.Term`**.
    Covers `SProp` propositions (`sprop`), `Type 0` codes (`ty0`), `Type 0` itself (`sort0`),
    `ULift 0 1 A` (`ulift01`), and `Type 1` families (`piFam`). -/
inductive DenotesTy : SemEnv → Term → SemTy → Prop where
  | sprop {ρ A} {P : Prop} :
      Denotes ρ A ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨P⟩⟩ →
      DenotesTy ρ A (.sprop P)
  | ty0 {ρ A} {c : U0} :
      Denotes ρ A ⟨.sort0, c⟩ →
      DenotesTy ρ A (.ty0 c)
  | sort0 {ρ l} :
      level0 l = 0 →
      DenotesTy ρ (.sort (.type l)) .sort0
  | ulift01 {ρ u v A} {cA : U0} :
      level0 u = 0 → level0 v = 1 →
      Denotes ρ A ⟨.sort0, cA⟩ →
      DenotesTy ρ (.ulift u v A) (.ulift01 cA)
  | piFam {ρ nm ds cs A B Spi Sdom Scod} (fp : FamPiForm ds cs Spi Sdom Scod) :
      DenotesTy ρ A Sdom →
      (∀ x : SemEl Sdom, DenotesTy (extEnv ρ Sdom x) B (Scod x)) →
      (∀ x : SemEl Sdom, SortMatches cs (Scod x)) →
      DenotesTy ρ (.pi nm ds cs A B) Spi

/-- Semantic value denotation `Denotes ρ t sv` directly on **real `Aletheia.Term`**,
    covering all 36 non-`const` constructors of `Aletheia.Term`.
    Strict proof irrelevance (`spropTrue`) allows any term to denote a true proposition `P : Prop`
    at `⟨.sprop P, ⟨⟨hp⟩⟩⟩`, while never inhabiting `False` (since `hp : P` is required). -/
inductive Denotes : SemEnv → Term → SemVal → Prop where
  | spropTrue {ρ t} {P : Prop} (hp : P) :
      Denotes ρ t ⟨.sprop P, ⟨⟨hp⟩⟩⟩
  | var {ρ i} :
      Denotes ρ (.var i) (ρ i)
  | sortSProp {ρ} :
      Denotes ρ (.sort .sprop) ⟨.sort0, ⟨Prop, .sortSProp⟩⟩
  -- Explicit `ULift`
  | ulift00 {ρ u v A} {cA : U0} :
      level0 u = 0 → level0 v = 0 →
      Denotes ρ A ⟨.sort0, cA⟩ →
      Denotes ρ (.ulift u v A) ⟨.sort0, ⟨ULift.{0, 0} cA.1, .ulift00 cA.2⟩⟩
  | uliftMk00 {ρ u v A x} {cA : U0} {vx : cA.1} :
      level0 u = 0 → level0 v = 0 →
      Denotes ρ A ⟨.sort0, cA⟩ →
      Denotes ρ x ⟨.ty0 cA, ⟨vx⟩⟩ →
      Denotes ρ (.uliftMk u v A x) ⟨.ty0 ⟨ULift.{0, 0} cA.1, .ulift00 cA.2⟩, ⟨⟨vx⟩⟩⟩
  | uliftMk01 {ρ u v A x} {cA : U0} {vx : cA.1} :
      level0 u = 0 → level0 v = 1 →
      Denotes ρ A ⟨.sort0, cA⟩ →
      Denotes ρ x ⟨.ty0 cA, ⟨vx⟩⟩ →
      Denotes ρ (.uliftMk u v A x) ⟨.ulift01 cA, ⟨vx⟩⟩
  | uliftDown00 {ρ u v A x} {cA : U0} {vx : cA.1} :
      level0 u = 0 → level0 v = 0 →
      Denotes ρ A ⟨.sort0, cA⟩ →
      Denotes ρ x ⟨.ty0 ⟨ULift.{0, 0} cA.1, .ulift00 cA.2⟩, ⟨⟨vx⟩⟩⟩ →
      Denotes ρ (.uliftDown u v A x) ⟨.ty0 cA, ⟨vx⟩⟩
  | uliftDown01 {ρ u v A x} {cA : U0} {vx : cA.1} :
      level0 u = 0 → level0 v = 1 →
      Denotes ρ A ⟨.sort0, cA⟩ →
      Denotes ρ x ⟨.ulift01 cA, ⟨vx⟩⟩ →
      Denotes ρ (.uliftDown u v A x) ⟨.ty0 cA, ⟨vx⟩⟩
  -- Dependent functions (`Π`)
  | piProp {ρ nm ds A B} {P : Prop} {Sdom : SemTy} {Q : SemEl Sdom → Prop}
      (pp : PropPiForm ds P Sdom Q) :
      DenotesTy ρ A Sdom →
      (∀ x : SemEl Sdom, Denotes (extEnv ρ Sdom x) B ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨Q x⟩⟩) →
      Denotes ρ (.pi nm ds .sprop A B) ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨P⟩⟩
  | piTy0S {ρ nm lc A B} {P : Prop} {cB : P → U0} :
      level0 lc = 0 →
      Denotes ρ A ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨P⟩⟩ →
      (∀ p : P, Denotes (extEnv ρ (.sprop P) ⟨⟨p⟩⟩) B ⟨.sort0, cB p⟩) →
      Denotes ρ (.pi nm .sprop (.type lc) A B)
        ⟨.sort0, ⟨∀ p : P, (cB p).1, .piST0 P (fun p => (cB p).2)⟩⟩
  | piTy0T0 {ρ nm ld lc A B} {cA : U0} {cB : cA.1 → U0} :
      level0 ld = 0 → level0 lc = 0 →
      Denotes ρ A ⟨.sort0, cA⟩ →
      (∀ a : cA.1, Denotes (extEnv ρ (.ty0 cA) ⟨a⟩) B ⟨.sort0, cB a⟩) →
      Denotes ρ (.pi nm (.type ld) (.type lc) A B)
        ⟨.sort0, ⟨∀ a : cA.1, (cB a).1, .piT0T0 cA.2 (fun a => (cB a).2)⟩⟩
  | lam {ρ nm dom body Spi Sdom Scod} (pf : PiForm Spi Sdom Scod)
      (f : ∀ x : SemEl Sdom, SemEl (Scod x)) :
      DenotesTy ρ dom Sdom →
      (∀ x : SemEl Sdom, Denotes (extEnv ρ Sdom x) body ⟨Scod x, f x⟩) →
      Denotes ρ (.lam nm dom body) ⟨Spi, pf.mkLam f⟩
  | app {ρ f a Spi Sdom Scod} (pf : PiForm Spi Sdom Scod)
      {fn : SemEl Spi} {x : SemEl Sdom} :
      Denotes ρ f ⟨Spi, fn⟩ →
      Denotes ρ a ⟨Sdom, x⟩ →
      Denotes ρ (.app f a) ⟨Scod x, pf.mkApp fn x⟩
  -- Dependent pairs (`Σ`)
  | sigProp {ρ nm A B} {P : Prop} {Q : P → Prop} :
      Denotes ρ A ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨P⟩⟩ →
      (∀ p : P, Denotes (extEnv ρ (.sprop P) ⟨⟨p⟩⟩) B ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨Q p⟩⟩) →
      Denotes ρ (.sigma nm .sprop .sprop A B) ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨∃ p : P, Q p⟩⟩
  | sigT0S {ρ nm lf A B} {cA : U0} {Q : cA.1 → Prop} :
      level0 lf = 0 →
      Denotes ρ A ⟨.sort0, cA⟩ →
      (∀ a : cA.1, Denotes (extEnv ρ (.ty0 cA) ⟨a⟩) B ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨Q a⟩⟩) →
      Denotes ρ (.sigma nm (.type lf) .sprop A B) ⟨.sort0, ⟨PSigma Q, .sigT0S cA.2 Q⟩⟩
  | sigST0 {ρ nm ls A B} {P : Prop} {cB : P → U0} :
      level0 ls = 0 →
      Denotes ρ A ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨P⟩⟩ →
      (∀ p : P, Denotes (extEnv ρ (.sprop P) ⟨⟨p⟩⟩) B ⟨.sort0, cB p⟩) →
      Denotes ρ (.sigma nm .sprop (.type ls) A B)
        ⟨.sort0, ⟨PSigma (fun p => (cB p).1), .sigST0 P (fun p => (cB p).2)⟩⟩
  | sigT0T0 {ρ nm lf ls A B} {cA : U0} {cB : cA.1 → U0} :
      level0 lf = 0 → level0 ls = 0 →
      Denotes ρ A ⟨.sort0, cA⟩ →
      (∀ a : cA.1, Denotes (extEnv ρ (.ty0 cA) ⟨a⟩) B ⟨.sort0, cB a⟩) →
      Denotes ρ (.sigma nm (.type lf) (.type ls) A B)
        ⟨.sort0, ⟨PSigma (fun a => (cB a).1), .sigT0T0 cA.2 (fun a => (cB a).2)⟩⟩
  | pair {ρ a b sigTy Ssig S1 S2} (sf : SigForm Ssig S1 S2)
      {va : SemEl S1} {vb : SemEl (S2 va)} :
      DenotesTy ρ sigTy Ssig →
      Denotes ρ a ⟨S1, va⟩ →
      Denotes ρ b ⟨S2 va, vb⟩ →
      Denotes ρ (.pair a b sigTy) ⟨Ssig, sf.mkPair va vb⟩
  | fst {ρ p Ssig S1 S2} (sf : SigForm Ssig S1 S2) {vp : SemEl Ssig} :
      Denotes ρ p ⟨Ssig, vp⟩ →
      Denotes ρ (.fst p) ⟨S1, sf.mkFst vp⟩
  | snd {ρ p Ssig S1 S2} (sf : SigForm Ssig S1 S2) {vp : SemEl Ssig} :
      Denotes ρ p ⟨Ssig, vp⟩ →
      Denotes ρ (.snd p) ⟨S2 (sf.mkFst vp), sf.mkSnd vp⟩
  -- `SProp` primitives
  | unitS {ρ} : Denotes ρ .unitS ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨True⟩⟩
  | ttS {ρ} : Denotes ρ .ttS ⟨.sprop True, ⟨⟨trivial⟩⟩⟩
  | emptyS {ρ} : Denotes ρ .emptyS ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨False⟩⟩
  | exfalso {ρ A p S} {hFalse : False} :
      DenotesTy ρ A S →
      Denotes ρ p ⟨.sprop False, ⟨⟨hFalse⟩⟩⟩ →
      Denotes ρ (.exfalso A p) ⟨S, False.elim hFalse⟩
  -- Finite base types in `Type 0`
  | unit {ρ} : Denotes ρ .unit ⟨.sort0, ⟨PUnit, .unit⟩⟩
  | tt {ρ} : Denotes ρ .tt ⟨.ty0 ⟨PUnit, .unit⟩, ⟨PUnit.unit⟩⟩
  | unitRec {ρ ms m onTt sc Sm} (mf : MotiveForm ms ⟨PUnit, .unit⟩ Sm)
      {vm : SemEl Sm} {vo : SemEl (mf.eval vm PUnit.unit)} {u : PUnit} :
      Denotes ρ m ⟨Sm, vm⟩ →
      Denotes ρ onTt ⟨mf.eval vm PUnit.unit, vo⟩ →
      Denotes ρ sc ⟨.ty0 ⟨PUnit, .unit⟩, ⟨u⟩⟩ →
      Denotes ρ (.unitRec ms m onTt sc) ⟨mf.eval vm u, by cases u; exact vo⟩
  | empty {ρ} : Denotes ρ .empty ⟨.sort0, ⟨PEmpty, .empty⟩⟩
  | emptyRec {ρ ms m sc Sm} (mf : MotiveForm ms ⟨PEmpty, .empty⟩ Sm)
      {vm : SemEl Sm} {e : PEmpty} :
      Denotes ρ m ⟨Sm, vm⟩ →
      Denotes ρ sc ⟨.ty0 ⟨PEmpty, .empty⟩, ⟨e⟩⟩ →
      Denotes ρ (.emptyRec ms m sc) ⟨mf.eval vm e, PEmpty.elim e⟩
  | bool {ρ} : Denotes ρ .bool ⟨.sort0, ⟨Bool, .bool⟩⟩
  | btrue {ρ} : Denotes ρ .btrue ⟨.ty0 ⟨Bool, .bool⟩, ⟨true⟩⟩
  | bfalse {ρ} : Denotes ρ .bfalse ⟨.ty0 ⟨Bool, .bool⟩, ⟨false⟩⟩
  | boolRec {ρ ms m onT onF sc Sm} (mf : MotiveForm ms ⟨Bool, .bool⟩ Sm)
      {vm : SemEl Sm} {vt : SemEl (mf.eval vm true)} {vf : SemEl (mf.eval vm false)} {b : Bool} :
      Denotes ρ m ⟨Sm, vm⟩ →
      Denotes ρ onT ⟨mf.eval vm true, vt⟩ →
      Denotes ρ onF ⟨mf.eval vm false, vf⟩ →
      Denotes ρ sc ⟨.ty0 ⟨Bool, .bool⟩, ⟨b⟩⟩ →
      Denotes ρ (.boolRec ms m onT onF sc)
        ⟨mf.eval vm b, Bool.casesOn (motive := fun x => SemEl (mf.eval vm x)) b vf vt⟩
  | boolRecType0 {ρ l m onT onF sc} {cT cF : U0} {b : Bool} :
      level0 l = 1 →
      Denotes ρ onT ⟨.sort0, cT⟩ →
      Denotes ρ onF ⟨.sort0, cF⟩ →
      Denotes ρ sc ⟨.ty0 ⟨Bool, .bool⟩, ⟨b⟩⟩ →
      Denotes ρ (.boolRec (.type l) m onT onF sc) ⟨.sort0, Bool.casesOn b cF cT⟩
  -- Well-founded trees (`W`-types in `Type 0`)
  | wType {ρ u A B} {cA : U0} {cB : cA.1 → U0} :
      level0 u = 0 →
      Denotes ρ A ⟨.sort0, cA⟩ →
      Denotes ρ B ⟨.famT0 cA (fun _ => .sort0), cB⟩ →
      Denotes ρ (.wType u A B) ⟨.sort0, ⟨WType cA.1 (fun a => (cB a).1), .w0 cA.2 (fun a => (cB a).2)⟩⟩
  | sup {ρ u A B a f} {cA : U0} {cB : cA.1 → U0} {va : cA.1}
      {vf : (cB va).1 → WType cA.1 (fun x => (cB x).1)} :
      level0 u = 0 →
      Denotes ρ A ⟨.sort0, cA⟩ →
      Denotes ρ B ⟨.famT0 cA (fun _ => .sort0), cB⟩ →
      Denotes ρ a ⟨.ty0 cA, ⟨va⟩⟩ →
      Denotes ρ f ⟨.ty0 ⟨(cB va).1 → WType cA.1 (fun x => (cB x).1),
        .piT0T0 (cB va).2 (fun _ => .w0 cA.2 (fun x => (cB x).2))⟩, ⟨vf⟩⟩ →
      Denotes ρ (.sup u A B a f) ⟨.ty0 ⟨WType cA.1 (fun x => (cB x).1),
        .w0 cA.2 (fun x => (cB x).2)⟩, ⟨WType.sup va vf⟩⟩
  | wRec {ρ u A B ms m step sc} {cA : U0} {cB : cA.1 → U0} {Sm : SemTy}
      (mf : MotiveForm ms ⟨WType cA.1 (fun x => (cB x).1), .w0 cA.2 (fun x => (cB x).2)⟩ Sm)
      {vm : SemEl Sm} {vstep : SemEl (mf.wStepTy vm)} {w : WType cA.1 (fun x => (cB x).1)} :
      level0 u = 0 →
      Denotes ρ A ⟨.sort0, cA⟩ →
      Denotes ρ B ⟨.famT0 cA (fun _ => .sort0), cB⟩ →
      Denotes ρ m ⟨Sm, vm⟩ →
      Denotes ρ step ⟨mf.wStepTy vm, vstep⟩ →
      Denotes ρ sc ⟨.ty0 ⟨WType cA.1 (fun x => (cB x).1), .w0 cA.2 (fun x => (cB x).2)⟩, ⟨w⟩⟩ →
      Denotes ρ (.wRec u A B ms m step sc) ⟨mf.eval vm w, semWRec (mf.wStepApply vm vstep) w⟩
  -- Effective quotients (`Quot` in `Type 0`)
  | quot {ρ u A R E} {cA : U0} {vR : cA.1 → cA.1 → Prop} {hE : EquivProp vR} :
      level0 u = 0 →
      Denotes ρ A ⟨.sort0, cA⟩ →
      Denotes ρ R ⟨.ty0 ⟨cA.1 → cA.1 → Prop,
        .piT0T0 cA.2 (fun _ => .piT0T0 cA.2 (fun _ => .sortSProp))⟩, ⟨vR⟩⟩ →
      Denotes ρ E ⟨.sprop (EquivProp vR), ⟨⟨hE⟩⟩⟩ →
      Denotes ρ (.quot u A R E) ⟨.sort0, ⟨Quot vR, .quot0 cA.2 vR hE.toEquivalence⟩⟩
  | quotMk {ρ u A R E a} {cA : U0} {vR : cA.1 → cA.1 → Prop} {hE : EquivProp vR} {va : cA.1} :
      level0 u = 0 →
      Denotes ρ A ⟨.sort0, cA⟩ →
      Denotes ρ R ⟨.ty0 ⟨cA.1 → cA.1 → Prop,
        .piT0T0 cA.2 (fun _ => .piT0T0 cA.2 (fun _ => .sortSProp))⟩, ⟨vR⟩⟩ →
      Denotes ρ E ⟨.sprop (EquivProp vR), ⟨⟨hE⟩⟩⟩ →
      Denotes ρ a ⟨.ty0 cA, ⟨va⟩⟩ →
      Denotes ρ (.quotMk u A R E a)
        ⟨.ty0 ⟨Quot vR, .quot0 cA.2 vR hE.toEquivalence⟩, ⟨Quot.mk vR va⟩⟩
  | quotRec {ρ u A R E ms m onMk resp sc} {cA : U0} {vR : cA.1 → cA.1 → Prop} {hE : EquivProp vR} {Sm : SemTy}
      (mf : MotiveForm ms ⟨Quot vR, .quot0 cA.2 vR hE.toEquivalence⟩ Sm)
      {vm : SemEl Sm} {vonMk : SemEl (mf.quotOnMkTy vm)}
      {hresp : mf.quotRespProp vm vonMk} {q : Quot vR} :
      level0 u = 0 →
      Denotes ρ A ⟨.sort0, cA⟩ →
      Denotes ρ R ⟨.ty0 ⟨cA.1 → cA.1 → Prop,
        .piT0T0 cA.2 (fun _ => .piT0T0 cA.2 (fun _ => .sortSProp))⟩, ⟨vR⟩⟩ →
      Denotes ρ E ⟨.sprop (EquivProp vR), ⟨⟨hE⟩⟩⟩ →
      Denotes ρ m ⟨Sm, vm⟩ →
      Denotes ρ onMk ⟨mf.quotOnMkTy vm, vonMk⟩ →
      Denotes ρ resp ⟨.sprop (mf.quotRespProp vm vonMk), ⟨⟨hresp⟩⟩⟩ →
      Denotes ρ sc ⟨.ty0 ⟨Quot vR, .quot0 cA.2 vR hE.toEquivalence⟩, ⟨q⟩⟩ →
      Denotes ρ (.quotRec u A R E ms m onMk resp sc)
        ⟨mf.eval vm q, mf.semQuotRec vm vonMk hresp q⟩
  -- Full structural OTT (`ObsEq`, `Refl`, `SubstS`, `Cast`, `CastRefl`)
  | obsEq {ρ s A l r S} {vl vr : SemEl S} :
      SortMatches s S →
      DenotesTy ρ A S →
      Denotes ρ l ⟨S, vl⟩ →
      Denotes ρ r ⟨S, vr⟩ →
      Denotes ρ (.obsEq s A l r) ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨semObsEq S vl vr⟩⟩
  | refl {ρ s A a S} {va : SemEl S} :
      SortMatches s S →
      DenotesTy ρ A S →
      Denotes ρ a ⟨S, va⟩ →
      Denotes ρ (.refl s A a) ⟨.sprop (semObsEq S va va), ⟨⟨semObsEq_refl S va⟩⟩⟩
  | substS {ρ s A P a b e p S SP}
      (pf : PiForm SP S (fun _ => .ty0 ⟨Prop, .sortSProp⟩))
      {vP : SemEl SP} {va vb : SemEl S}
      {he : semObsEq S va vb} {hp : (pf.mkApp vP va).down} :
      SortMatches s S →
      DenotesTy ρ A S →
      Denotes ρ P ⟨SP, vP⟩ →
      Denotes ρ a ⟨S, va⟩ →
      Denotes ρ b ⟨S, vb⟩ →
      Denotes ρ e ⟨.sprop (semObsEq S va vb), ⟨⟨he⟩⟩⟩ →
      Denotes ρ p ⟨.sprop (pf.mkApp vP va).down, ⟨⟨hp⟩⟩⟩ →
      Denotes ρ (.substS s A P a b e p)
        ⟨.sprop (pf.mkApp vP vb).down,
         ⟨⟨Eq.mp (congrArg (fun x => (pf.mkApp vP x).down) (semObsEq_eq he)) hp⟩⟩⟩
  | cast {ρ u A B e v} {cA cB : U0} {he : cA = cB} {vv : cA.1} :
      level0 u = 0 →
      Denotes ρ A ⟨.sort0, cA⟩ →
      Denotes ρ B ⟨.sort0, cB⟩ →
      Denotes ρ e ⟨.sprop (cA = cB), ⟨⟨he⟩⟩⟩ →
      Denotes ρ v ⟨.ty0 cA, ⟨vv⟩⟩ →
      Denotes ρ (.cast u A B e v) ⟨.ty0 cB, ⟨u0Cast he vv⟩⟩
  | castRefl {ρ u A e v} {cA : U0} {he : cA = cA} {vv : cA.1} :
      level0 u = 0 →
      Denotes ρ A ⟨.sort0, cA⟩ →
      Denotes ρ e ⟨.sprop (cA = cA), ⟨⟨he⟩⟩⟩ →
      Denotes ρ v ⟨.ty0 cA, ⟨vv⟩⟩ →
      Denotes ρ (.castRefl u A e v)
        ⟨.sprop (semObsEq (.ty0 cA) ⟨u0Cast he vv⟩ ⟨vv⟩), ⟨⟨by cases he; rfl⟩⟩⟩

end

-- ==================== 4b. De Bruijn Renaming, Shifting, and Substitution for `Denotes` ====================

private theorem extEnv_ren_ok {ρ ρ' : SemEnv} {r : Nat → Nat} (hρ : ∀ i, ρ i = ρ' (r i))
    (S : SemTy) (x : SemEl S) :
    ∀ i, extEnv ρ S x i = extEnv ρ' S x (upRen r i)
  | 0 => rfl
  | i + 1 => hρ i

mutual

theorem denotesTy_ren {ρ ρ' : SemEnv} {r : Nat → Nat} {A : Term} {S : SemTy}
    (h : DenotesTy ρ A S) (hρ : ∀ i, ρ i = ρ' (r i)) :
    DenotesTy ρ' (renTerm r A) S :=
  match h with
  | .sprop hA => .sprop (denotes_ren hA hρ)
  | .ty0 hA => .ty0 (denotes_ren hA hρ)
  | .sort0 hl => (renTerm_sort r _).symm ▸ .sort0 hl
  | .ulift01 hu hv hA => (renTerm_ulift r _ _ _).symm ▸ .ulift01 hu hv (denotes_ren hA hρ)
  | .piFam fp hA hB hcs =>
    (renTerm_pi r _ _ _ _ _).symm ▸
      .piFam fp (denotesTy_ren hA hρ) (fun x => denotesTy_ren (hB x) (extEnv_ren_ok hρ _ x)) hcs

theorem denotes_ren {ρ ρ' : SemEnv} {r : Nat → Nat} {t : Term} {sv : SemVal}
    (h : Denotes ρ t sv) (hρ : ∀ i, ρ i = ρ' (r i)) :
    Denotes ρ' (renTerm r t) sv :=
  match h with
  | .spropTrue hp => .spropTrue hp
  | @Denotes.var _ i => (renTerm_var r i).symm ▸ (hρ i).symm ▸ .var
  | .sortSProp => (renTerm_sort r _).symm ▸ .sortSProp
  | .ulift00 hu hv hA => (renTerm_ulift r _ _ _).symm ▸ .ulift00 hu hv (denotes_ren hA hρ)
  | .uliftMk00 hu hv hA hx =>
    (renTerm_uliftMk r _ _ _ _).symm ▸ .uliftMk00 hu hv (denotes_ren hA hρ) (denotes_ren hx hρ)
  | .uliftMk01 hu hv hA hx =>
    (renTerm_uliftMk r _ _ _ _).symm ▸ .uliftMk01 hu hv (denotes_ren hA hρ) (denotes_ren hx hρ)
  | .uliftDown00 hu hv hA hx =>
    (renTerm_uliftDown r _ _ _ _).symm ▸ .uliftDown00 hu hv (denotes_ren hA hρ) (denotes_ren hx hρ)
  | .uliftDown01 hu hv hA hx =>
    (renTerm_uliftDown r _ _ _ _).symm ▸ .uliftDown01 hu hv (denotes_ren hA hρ) (denotes_ren hx hρ)
  | .piProp pp hA hB =>
    (renTerm_pi r _ _ _ _ _).symm ▸
      .piProp pp (denotesTy_ren hA hρ) (fun x => denotes_ren (hB x) (extEnv_ren_ok hρ _ x))
  | .piTy0S hlc hA hB =>
    (renTerm_pi r _ _ _ _ _).symm ▸
      .piTy0S hlc (denotes_ren hA hρ) (fun p => denotes_ren (hB p) (extEnv_ren_ok hρ (.sprop _) ⟨⟨p⟩⟩))
  | .piTy0T0 hld hlc hA hB =>
    (renTerm_pi r _ _ _ _ _).symm ▸
      .piTy0T0 hld hlc (denotes_ren hA hρ) (fun a => denotes_ren (hB a) (extEnv_ren_ok hρ (.ty0 _) ⟨a⟩))
  | .lam pf f hdom hbody =>
    (renTerm_lam r _ _ _).symm ▸
      .lam pf f (denotesTy_ren hdom hρ) (fun x => denotes_ren (hbody x) (extEnv_ren_ok hρ _ x))
  | .app pf hf ha =>
    (renTerm_app r _ _).symm ▸ .app pf (denotes_ren hf hρ) (denotes_ren ha hρ)
  | .sigProp hA hB =>
    (renTerm_sigma r _ _ _ _ _).symm ▸
      .sigProp (denotes_ren hA hρ) (fun p => denotes_ren (hB p) (extEnv_ren_ok hρ (.sprop _) ⟨⟨p⟩⟩))
  | .sigT0S hlf hA hB =>
    (renTerm_sigma r _ _ _ _ _).symm ▸
      .sigT0S hlf (denotes_ren hA hρ) (fun a => denotes_ren (hB a) (extEnv_ren_ok hρ (.ty0 _) ⟨a⟩))
  | .sigST0 hls hA hB =>
    (renTerm_sigma r _ _ _ _ _).symm ▸
      .sigST0 hls (denotes_ren hA hρ) (fun p => denotes_ren (hB p) (extEnv_ren_ok hρ (.sprop _) ⟨⟨p⟩⟩))
  | .sigT0T0 hlf hls hA hB =>
    (renTerm_sigma r _ _ _ _ _).symm ▸
      .sigT0T0 hlf hls (denotes_ren hA hρ) (fun a => denotes_ren (hB a) (extEnv_ren_ok hρ (.ty0 _) ⟨a⟩))
  | .pair sf hty ha hb =>
    (renTerm_pair r _ _ _).symm ▸ .pair sf (denotesTy_ren hty hρ) (denotes_ren ha hρ) (denotes_ren hb hρ)
  | .fst sf hp => (renTerm_fst r _).symm ▸ .fst sf (denotes_ren hp hρ)
  | .snd sf hp => (renTerm_snd r _).symm ▸ .snd sf (denotes_ren hp hρ)
  | .unitS => (renTerm_unitS r).symm ▸ .unitS
  | .ttS => (renTerm_ttS r).symm ▸ .ttS
  | .emptyS => (renTerm_emptyS r).symm ▸ .emptyS
  | .exfalso hA hp => (renTerm_exfalso r _ _).symm ▸ .exfalso (denotesTy_ren hA hρ) (denotes_ren hp hρ)
  | .unit => (renTerm_unit r).symm ▸ .unit
  | .tt => (renTerm_tt r).symm ▸ .tt
  | .unitRec mf hm ho hsc =>
    (renTerm_unitRec r _ _ _ _).symm ▸ .unitRec mf (denotes_ren hm hρ) (denotes_ren ho hρ) (denotes_ren hsc hρ)
  | .empty => (renTerm_empty r).symm ▸ .empty
  | .emptyRec mf hm hsc =>
    (renTerm_emptyRec r _ _ _).symm ▸ .emptyRec mf (denotes_ren hm hρ) (denotes_ren hsc hρ)
  | .bool => (renTerm_bool r).symm ▸ .bool
  | .btrue => (renTerm_btrue r).symm ▸ .btrue
  | .bfalse => (renTerm_bfalse r).symm ▸ .bfalse
  | .boolRec mf hm ht hf hsc =>
    (renTerm_boolRec r _ _ _ _ _).symm ▸
      .boolRec mf (denotes_ren hm hρ) (denotes_ren ht hρ) (denotes_ren hf hρ) (denotes_ren hsc hρ)
  | .boolRecType0 hl ht hf hsc =>
    (renTerm_boolRec r _ _ _ _ _).symm ▸
      .boolRecType0 hl (denotes_ren ht hρ) (denotes_ren hf hρ) (denotes_ren hsc hρ)
  | .wType hu hA hB =>
    (renTerm_wType r _ _ _).symm ▸ .wType hu (denotes_ren hA hρ) (denotes_ren hB hρ)
  | .sup hu hA hB ha hf =>
    (renTerm_sup r _ _ _ _ _).symm ▸
      .sup hu (denotes_ren hA hρ) (denotes_ren hB hρ) (denotes_ren ha hρ) (denotes_ren hf hρ)
  | .wRec mf hu hA hB hm hst hsc =>
    (renTerm_wRec r _ _ _ _ _ _ _).symm ▸
      .wRec mf hu (denotes_ren hA hρ) (denotes_ren hB hρ)
        (denotes_ren hm hρ) (denotes_ren hst hρ) (denotes_ren hsc hρ)
  | .quot hu hA hR hE =>
    (renTerm_quot r _ _ _ _).symm ▸ .quot hu (denotes_ren hA hρ) (denotes_ren hR hρ) (denotes_ren hE hρ)
  | .quotMk hu hA hR hE ha =>
    (renTerm_quotMk r _ _ _ _ _).symm ▸
      .quotMk hu (denotes_ren hA hρ) (denotes_ren hR hρ) (denotes_ren hE hρ) (denotes_ren ha hρ)
  | .quotRec mf hu hA hR hE hm ho hrp hsc =>
    (renTerm_quotRec r _ _ _ _ _ _ _ _ _).symm ▸
      .quotRec mf hu (denotes_ren hA hρ) (denotes_ren hR hρ) (denotes_ren hE hρ)
        (denotes_ren hm hρ) (denotes_ren ho hρ) (denotes_ren hrp hρ) (denotes_ren hsc hρ)
  | .obsEq hsm hA hl hr =>
    (renTerm_obsEq r _ _ _ _).symm ▸ .obsEq hsm (denotesTy_ren hA hρ) (denotes_ren hl hρ) (denotes_ren hr hρ)
  | .refl hsm hA ha =>
    (renTerm_refl r _ _ _).symm ▸ .refl hsm (denotesTy_ren hA hρ) (denotes_ren ha hρ)
  | .substS pf hsm hA hP ha hb he hp =>
    (renTerm_substS r _ _ _ _ _ _ _).symm ▸
      .substS pf hsm (denotesTy_ren hA hρ) (denotes_ren hP hρ)
        (denotes_ren ha hρ) (denotes_ren hb hρ) (denotes_ren he hρ) (denotes_ren hp hρ)
  | .cast hu hA hB he hv =>
    (renTerm_cast r _ _ _ _ _).symm ▸
      .cast hu (denotes_ren hA hρ) (denotes_ren hB hρ) (denotes_ren he hρ) (denotes_ren hv hρ)
  | .castRefl hu hA he hv =>
    (renTerm_castRefl r _ _ _ _).symm ▸
      .castRefl hu (denotes_ren hA hρ) (denotes_ren he hρ) (denotes_ren hv hρ)

end

theorem denotes_ext {ρ1 ρ2 : SemEnv} {t : Term} {sv : SemVal}
    (h : Denotes ρ1 t sv) (hρ : ∀ i, ρ1 i = ρ2 i) : Denotes ρ2 t sv := by
  have heq : ρ1 = ρ2 := funext hρ
  subst heq; exact h

theorem denotesTy_ext {ρ1 ρ2 : SemEnv} {A : Term} {S : SemTy}
    (h : DenotesTy ρ1 A S) (hρ : ∀ i, ρ1 i = ρ2 i) : DenotesTy ρ2 A S := by
  have heq : ρ1 = ρ2 := funext hρ
  subst heq; exact h

theorem denotes_shift1 {ρ : SemEnv} {S0 : SemTy} {x : SemEl S0} {t : Term} {sv : SemVal}
    (h : Denotes ρ t sv) : Denotes (extEnv ρ S0 x) (t.shift 1 0) sv := by
  rw [shift_eq_renTerm]
  exact denotes_ren h (fun i => by simp [shiftRen, extEnv])

theorem denotesTy_shift1 {ρ : SemEnv} {S0 : SemTy} {x : SemEl S0} {A : Term} {S : SemTy}
    (h : DenotesTy ρ A S) : DenotesTy (extEnv ρ S0 x) (A.shift 1 0) S := by
  rw [shift_eq_renTerm]
  exact denotesTy_ren h (fun i => by simp [shiftRen, extEnv])

private theorem extEnv_sub_ok {ρ ρ' : SemEnv} {σ : Nat → Term}
    (hσ : ∀ i, Denotes ρ' (σ i) (ρ i)) (S : SemTy) (x : SemEl S) :
    ∀ i, Denotes (extEnv ρ' S x) (upSub σ i) (extEnv ρ S x i)
  | 0 => .var
  | i + 1 => denotes_ren (hσ i) (fun _ => rfl)

mutual

theorem denotesTy_sub {ρ ρ' : SemEnv} {σ : Nat → Term} {A : Term} {S : SemTy}
    (h : DenotesTy ρ A S)
    (hσ : ∀ i, Denotes ρ' (σ i) (ρ i)) :
    DenotesTy ρ' (subTerm σ A) S :=
  match h with
  | .sprop hA => .sprop (denotes_sub hA hσ)
  | .ty0 hA => .ty0 (denotes_sub hA hσ)
  | .sort0 hl => (subTerm_sort σ _).symm ▸ .sort0 hl
  | .ulift01 hu hv hA => (subTerm_ulift σ _ _ _).symm ▸ .ulift01 hu hv (denotes_sub hA hσ)
  | .piFam fp hA hB hcs =>
    (subTerm_pi σ _ _ _ _ _).symm ▸
      .piFam fp (denotesTy_sub hA hσ) (fun x => denotesTy_sub (hB x) (extEnv_sub_ok hσ _ x)) hcs

theorem denotes_sub {ρ ρ' : SemEnv} {σ : Nat → Term} {t : Term} {sv : SemVal}
    (h : Denotes ρ t sv)
    (hσ : ∀ i, Denotes ρ' (σ i) (ρ i)) :
    Denotes ρ' (subTerm σ t) sv :=
  match h with
  | .spropTrue hp => .spropTrue hp
  | @Denotes.var _ i => (subTerm_var σ i).symm ▸ hσ i
  | .sortSProp => (subTerm_sort σ _).symm ▸ .sortSProp
  | .ulift00 hu hv hA => (subTerm_ulift σ _ _ _).symm ▸ .ulift00 hu hv (denotes_sub hA hσ)
  | .uliftMk00 hu hv hA hx =>
    (subTerm_uliftMk σ _ _ _ _).symm ▸ .uliftMk00 hu hv (denotes_sub hA hσ) (denotes_sub hx hσ)
  | .uliftMk01 hu hv hA hx =>
    (subTerm_uliftMk σ _ _ _ _).symm ▸ .uliftMk01 hu hv (denotes_sub hA hσ) (denotes_sub hx hσ)
  | .uliftDown00 hu hv hA hx =>
    (subTerm_uliftDown σ _ _ _ _).symm ▸ .uliftDown00 hu hv (denotes_sub hA hσ) (denotes_sub hx hσ)
  | .uliftDown01 hu hv hA hx =>
    (subTerm_uliftDown σ _ _ _ _).symm ▸ .uliftDown01 hu hv (denotes_sub hA hσ) (denotes_sub hx hσ)
  | .piProp pp hA hB =>
    (subTerm_pi σ _ _ _ _ _).symm ▸
      .piProp pp (denotesTy_sub hA hσ) (fun x => denotes_sub (hB x) (extEnv_sub_ok hσ _ x))
  | .piTy0S hlc hA hB =>
    (subTerm_pi σ _ _ _ _ _).symm ▸
      .piTy0S hlc (denotes_sub hA hσ) (fun p => denotes_sub (hB p) (extEnv_sub_ok hσ (.sprop _) ⟨⟨p⟩⟩))
  | .piTy0T0 hld hlc hA hB =>
    (subTerm_pi σ _ _ _ _ _).symm ▸
      .piTy0T0 hld hlc (denotes_sub hA hσ) (fun a => denotes_sub (hB a) (extEnv_sub_ok hσ (.ty0 _) ⟨a⟩))
  | .lam pf f hdom hbody =>
    (subTerm_lam σ _ _ _).symm ▸
      .lam pf f (denotesTy_sub hdom hσ) (fun x => denotes_sub (hbody x) (extEnv_sub_ok hσ _ x))
  | .app pf hf ha =>
    (subTerm_app σ _ _).symm ▸ .app pf (denotes_sub hf hσ) (denotes_sub ha hσ)
  | .sigProp hA hB =>
    (subTerm_sigma σ _ _ _ _ _).symm ▸
      .sigProp (denotes_sub hA hσ) (fun p => denotes_sub (hB p) (extEnv_sub_ok hσ (.sprop _) ⟨⟨p⟩⟩))
  | .sigT0S hlf hA hB =>
    (subTerm_sigma σ _ _ _ _ _).symm ▸
      .sigT0S hlf (denotes_sub hA hσ) (fun a => denotes_sub (hB a) (extEnv_sub_ok hσ (.ty0 _) ⟨a⟩))
  | .sigST0 hls hA hB =>
    (subTerm_sigma σ _ _ _ _ _).symm ▸
      .sigST0 hls (denotes_sub hA hσ) (fun p => denotes_sub (hB p) (extEnv_sub_ok hσ (.sprop _) ⟨⟨p⟩⟩))
  | .sigT0T0 hlf hls hA hB =>
    (subTerm_sigma σ _ _ _ _ _).symm ▸
      .sigT0T0 hlf hls (denotes_sub hA hσ) (fun a => denotes_sub (hB a) (extEnv_sub_ok hσ (.ty0 _) ⟨a⟩))
  | .pair sf hty ha hb =>
    (subTerm_pair σ _ _ _).symm ▸ .pair sf (denotesTy_sub hty hσ) (denotes_sub ha hσ) (denotes_sub hb hσ)
  | .fst sf hp => (subTerm_fst σ _).symm ▸ .fst sf (denotes_sub hp hσ)
  | .snd sf hp => (subTerm_snd σ _).symm ▸ .snd sf (denotes_sub hp hσ)
  | .unitS => (subTerm_unitS σ).symm ▸ .unitS
  | .ttS => (subTerm_ttS σ).symm ▸ .ttS
  | .emptyS => (subTerm_emptyS σ).symm ▸ .emptyS
  | .exfalso hA hp => (subTerm_exfalso σ _ _).symm ▸ .exfalso (denotesTy_sub hA hσ) (denotes_sub hp hσ)
  | .unit => (subTerm_unit σ).symm ▸ .unit
  | .tt => (subTerm_tt σ).symm ▸ .tt
  | .unitRec mf hm ho hsc =>
    (subTerm_unitRec σ _ _ _ _).symm ▸ .unitRec mf (denotes_sub hm hσ) (denotes_sub ho hσ) (denotes_sub hsc hσ)
  | .empty => (subTerm_empty σ).symm ▸ .empty
  | .emptyRec mf hm hsc =>
    (subTerm_emptyRec σ _ _ _).symm ▸ .emptyRec mf (denotes_sub hm hσ) (denotes_sub hsc hσ)
  | .bool => (subTerm_bool σ).symm ▸ .bool
  | .btrue => (subTerm_btrue σ).symm ▸ .btrue
  | .bfalse => (subTerm_bfalse σ).symm ▸ .bfalse
  | .boolRec mf hm ht hf hsc =>
    (subTerm_boolRec σ _ _ _ _ _).symm ▸
      .boolRec mf (denotes_sub hm hσ) (denotes_sub ht hσ) (denotes_sub hf hσ) (denotes_sub hsc hσ)
  | .boolRecType0 hl ht hf hsc =>
    (subTerm_boolRec σ _ _ _ _ _).symm ▸
      .boolRecType0 hl (denotes_sub ht hσ) (denotes_sub hf hσ) (denotes_sub hsc hσ)
  | .wType hu hA hB =>
    (subTerm_wType σ _ _ _).symm ▸ .wType hu (denotes_sub hA hσ) (denotes_sub hB hσ)
  | .sup hu hA hB ha hf =>
    (subTerm_sup σ _ _ _ _ _).symm ▸
      .sup hu (denotes_sub hA hσ) (denotes_sub hB hσ) (denotes_sub ha hσ) (denotes_sub hf hσ)
  | .wRec mf hu hA hB hm hst hsc =>
    (subTerm_wRec σ _ _ _ _ _ _ _).symm ▸
      .wRec mf hu (denotes_sub hA hσ) (denotes_sub hB hσ)
        (denotes_sub hm hσ) (denotes_sub hst hσ) (denotes_sub hsc hσ)
  | .quot hu hA hR hE =>
    (subTerm_quot σ _ _ _ _).symm ▸ .quot hu (denotes_sub hA hσ) (denotes_sub hR hσ) (denotes_sub hE hσ)
  | .quotMk hu hA hR hE ha =>
    (subTerm_quotMk σ _ _ _ _ _).symm ▸
      .quotMk hu (denotes_sub hA hσ) (denotes_sub hR hσ) (denotes_sub hE hσ) (denotes_sub ha hσ)
  | .quotRec mf hu hA hR hE hm ho hrp hsc =>
    (subTerm_quotRec σ _ _ _ _ _ _ _ _ _).symm ▸
      .quotRec mf hu (denotes_sub hA hσ) (denotes_sub hR hσ) (denotes_sub hE hσ)
        (denotes_sub hm hσ) (denotes_sub ho hσ) (denotes_sub hrp hσ) (denotes_sub hsc hσ)
  | .obsEq hsm hA hl hr =>
    (subTerm_obsEq σ _ _ _ _).symm ▸ .obsEq hsm (denotesTy_sub hA hσ) (denotes_sub hl hσ) (denotes_sub hr hσ)
  | .refl hsm hA ha =>
    (subTerm_refl σ _ _ _).symm ▸ .refl hsm (denotesTy_sub hA hσ) (denotes_sub ha hσ)
  | .substS pf hsm hA hP ha hb he hp =>
    (subTerm_substS σ _ _ _ _ _ _ _).symm ▸
      .substS pf hsm (denotesTy_sub hA hσ) (denotes_sub hP hσ)
        (denotes_sub ha hσ) (denotes_sub hb hσ) (denotes_sub he hσ) (denotes_sub hp hσ)
  | .cast hu hA hB he hv =>
    (subTerm_cast σ _ _ _ _ _).symm ▸
      .cast hu (denotes_sub hA hσ) (denotes_sub hB hσ) (denotes_sub he hσ) (denotes_sub hv hσ)
  | .castRefl hu hA he hv =>
    (subTerm_castRefl σ _ _ _ _).symm ▸
      .castRefl hu (denotes_sub hA hσ) (denotes_sub he hσ) (denotes_sub hv hσ)

end

theorem denotes_subst0 {ρ : SemEnv} {S0 : SemTy} {v0 : SemEl S0} {body arg : Term} {sv : SemVal}
    (hb : Denotes (extEnv ρ S0 v0) body sv)
    (ha : Denotes ρ arg ⟨S0, v0⟩) :
    Denotes ρ (body.subst 0 arg) sv := by
  rw [subst_eq_subTerm]
  exact denotes_sub hb (fun i => by
    cases i with
    | zero => simpa [substSub, extEnv] using ha
    | succ i => simpa [substSub, extEnv] using Denotes.var (ρ := ρ) (i := i))

theorem denotesTy_subst0 {ρ : SemEnv} {S0 : SemTy} {v0 : SemEl S0} {body arg : Term} {S : SemTy}
    (hb : DenotesTy (extEnv ρ S0 v0) body S)
    (ha : Denotes ρ arg ⟨S0, v0⟩) :
    DenotesTy ρ (body.subst 0 arg) S := by
  rw [subst_eq_subTerm]
  exact denotesTy_sub hb (fun i => by
    cases i with
    | zero => simpa [substSub, extEnv] using ha
    | succ i => simpa [substSub, extEnv] using Denotes.var (ρ := ρ) (i := i))

-- ==================== 4c. Semantic Determinism (`denotes_valEq`, `denotes_unique`, `denotesTy_unique`) ====================

private theorem sortSProp_not_piForm {Sdom Scod}
    (pf : PiForm (.ty0 ⟨Prop, .sortSProp⟩) Sdom Scod) : False := by
  generalize h : SemTy.ty0 ⟨Prop, .sortSProp⟩ = S at pf
  cases pf <;> try cases h
  · exact absurd (SemTy.ty0.inj h) (u0_ne_of_tag (by simp [Code0.tag]))
  · exact absurd (SemTy.ty0.inj h) (u0_ne_of_tag (by simp [Code0.tag]))

private theorem sort0_not_piForm {Sdom Scod} (pf : PiForm .sort0 Sdom Scod) : False := by
  generalize h : SemTy.sort0 = S at pf
  cases pf <;> cases h

private theorem ulift01_not_piForm {cA : U0} {Sdom Scod} (pf : PiForm (.ulift01 cA) Sdom Scod) : False := by
  generalize h : SemTy.ulift01 cA = S at pf
  cases pf <;> cases h

private theorem valEq_sortSProp_inv {S2 : SemTy} {P : Prop} {v2 : SemEl S2}
    (hns2 : ∀ Q, S2 ≠ .sprop Q)
    (h : ValEq (.ty0 ⟨Prop, .sortSProp⟩) S2 ⟨P⟩ v2) :
    ∃ (heq : SemTy.ty0 ⟨Prop, .sortSProp⟩ = S2), heq ▸ (ULift.up P : SemEl (.ty0 ⟨Prop, .sortSProp⟩)) = v2 :=
  valEq_non_sprop_non_pi h (fun _ hc => by cases hc) hns2 (fun pf => sortSProp_not_piForm pf)

private theorem valEq_sort0_inv {S2 : SemTy} {c : U0} {v2 : SemEl S2}
    (hns2 : ∀ Q, S2 ≠ .sprop Q)
    (h : ValEq .sort0 S2 c v2) :
    ∃ (heq : SemTy.sort0 = S2), heq ▸ c = v2 :=
  valEq_non_sprop_non_pi h (fun _ hc => by cases hc) hns2 (fun pf => sort0_not_piForm pf)

/-- Non-unifying wrapper around `ValEq` on `SemVal` pairs. -/
def ValEqV (sv1 sv2 : SemVal) : Prop := ValEq sv1.1 sv2.1 sv1.2 sv2.2

theorem valEqV_same {S : SemTy} {v1 v2 : SemEl S} (h : ValEqV ⟨S, v1⟩ ⟨S, v2⟩) : v1 = v2 :=
  valEq_same_ty h

private theorem denotes_sort_type_absurd {ρ l sv} (hns : ∀ P, sv.1 ≠ .sprop P)
    (h : Denotes ρ (.sort (.type l)) sv) : False := by
  cases h with | spropTrue _ => exact hns _ rfl

private theorem denotes_ulift01_absurd {ρ u v A sv} (hv : level0 v = 1) (hns : ∀ P, sv.1 ≠ .sprop P)
    (h : Denotes ρ (.ulift u v A) sv) : False := by
  cases h with
  | spropTrue _ => exact hns _ rfl
  | ulift00 _ hv0 _ => omega

private theorem denotes_piFam_absurd {ρ nm ds cs A B Spi Sdom Scod sv}
    (fp : FamPiForm ds cs Spi Sdom Scod) (hns : ∀ P, sv.1 ≠ .sprop P)
    (h : Denotes ρ (.pi nm ds cs A B) sv) : False := by
  cases fp <;> cases h <;> first | exact hns _ rfl | omega

private theorem famPiForm_unique {ds cs Spi1 Spi2 Sdom1 Sdom2 Scod1 Scod2}
    (fp1 : FamPiForm ds cs Spi1 Sdom1 Scod1) (fp2 : FamPiForm ds cs Spi2 Sdom2 Scod2)
    (hdom : Sdom1 = Sdom2)
    (hcod : ∀ x : SemEl Sdom1, Scod1 x = Scod2 (hdom ▸ x)) :
    Spi1 = Spi2 := by
  cases fp1 <;> cases fp2 <;> try omega
  · cases hdom; exact congrArg _ (funext fun p => hcod ⟨⟨p⟩⟩)
  · cases hdom; exact congrArg _ (funext fun a => hcod ⟨a⟩)
  · exact congrArg _ (funext fun c => hcod c)
  · cases hdom
  · cases hdom
  · cases hdom; exact congrArg _ (funext fun a => hcod ⟨a⟩)

-- Standalone inversion lemmas for non-`SProp` `Denotes` (avoids O(N²) nested `cases`).
private theorem inv_var {ρ i sv} (hns : ∀ P, sv.1 ≠ .sprop P) (h : Denotes ρ (.var i) sv) : sv = ρ i := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | var => rfl
private theorem inv_sortSProp {ρ sv} (hns : ∀ P, sv.1 ≠ .sprop P) (h : Denotes ρ (.sort .sprop) sv) :
    sv = ⟨.sort0, ⟨Prop, .sortSProp⟩⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | sortSProp => rfl
private theorem inv_ulift {ρ u v A sv} (hns : ∀ P, sv.1 ≠ .sprop P) (h : Denotes ρ (.ulift u v A) sv) :
    ∃ (cA : U0), level0 u = 0 ∧ level0 v = 0 ∧ Denotes ρ A ⟨.sort0, cA⟩ ∧
      sv = ⟨.sort0, ⟨ULift.{0, 0} cA.1, .ulift00 cA.2⟩⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | ulift00 hu hv hA => exact ⟨_, hu, hv, hA, rfl⟩
private theorem inv_uliftMk00 {ρ u v A x sv} (hv0 : level0 v = 0) (hns : ∀ P, sv.1 ≠ .sprop P)
    (h : Denotes ρ (.uliftMk u v A x) sv) :
    ∃ (cA : U0) (vx : cA.1), level0 u = 0 ∧ Denotes ρ A ⟨.sort0, cA⟩ ∧ Denotes ρ x ⟨.ty0 cA, ⟨vx⟩⟩ ∧
      sv = ⟨.ty0 ⟨ULift.{0, 0} cA.1, .ulift00 cA.2⟩, ⟨⟨vx⟩⟩⟩ := by
  cases h with
  | spropTrue _ => exact absurd rfl (hns _)
  | uliftMk00 hu _ hA hx => exact ⟨_, _, hu, hA, hx, rfl⟩
  | uliftMk01 _ hv1 _ _ => omega
private theorem inv_uliftMk01 {ρ u v A x sv} (hv1 : level0 v = 1) (hns : ∀ P, sv.1 ≠ .sprop P)
    (h : Denotes ρ (.uliftMk u v A x) sv) :
    ∃ (cA : U0) (vx : cA.1), level0 u = 0 ∧ Denotes ρ A ⟨.sort0, cA⟩ ∧ Denotes ρ x ⟨.ty0 cA, ⟨vx⟩⟩ ∧
      sv = ⟨.ulift01 cA, ⟨vx⟩⟩ := by
  cases h with
  | spropTrue _ => exact absurd rfl (hns _)
  | uliftMk00 _ hv0 _ _ => omega
  | uliftMk01 hu _ hA hx => exact ⟨_, _, hu, hA, hx, rfl⟩
private theorem inv_uliftDown00 {ρ u v A x sv} (hv0 : level0 v = 0) (hns : ∀ P, sv.1 ≠ .sprop P)
    (h : Denotes ρ (.uliftDown u v A x) sv) :
    ∃ (cA : U0) (vx : cA.1), level0 u = 0 ∧ Denotes ρ A ⟨.sort0, cA⟩ ∧
      Denotes ρ x ⟨.ty0 ⟨ULift.{0, 0} cA.1, .ulift00 cA.2⟩, ⟨⟨vx⟩⟩⟩ ∧ sv = ⟨.ty0 cA, ⟨vx⟩⟩ := by
  cases h with
  | spropTrue _ => exact absurd rfl (hns _)
  | uliftDown00 hu _ hA hx => exact ⟨_, _, hu, hA, hx, rfl⟩
  | uliftDown01 _ hv1 _ _ => omega
private theorem inv_uliftDown01 {ρ u v A x sv} (hv1 : level0 v = 1) (hns : ∀ P, sv.1 ≠ .sprop P)
    (h : Denotes ρ (.uliftDown u v A x) sv) :
    ∃ (cA : U0) (vx : cA.1), level0 u = 0 ∧ Denotes ρ A ⟨.sort0, cA⟩ ∧
      Denotes ρ x ⟨.ulift01 cA, ⟨vx⟩⟩ ∧ sv = ⟨.ty0 cA, ⟨vx⟩⟩ := by
  cases h with
  | spropTrue _ => exact absurd rfl (hns _)
  | uliftDown00 _ hv0 _ _ => omega
  | uliftDown01 hu _ hA hx => exact ⟨_, _, hu, hA, hx, rfl⟩
private theorem inv_piProp {ρ nm ds A B sv} (hns : ∀ P, sv.1 ≠ .sprop P)
    (h : Denotes ρ (.pi nm ds .sprop A B) sv) :
    ∃ (P : Prop) (Sdom : SemTy) (Q : SemEl Sdom → Prop) (_ : PropPiForm ds P Sdom Q),
      DenotesTy ρ A Sdom ∧ (∀ x, Denotes (extEnv ρ Sdom x) B ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨Q x⟩⟩) ∧
      sv = ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨P⟩⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | piProp pp hA hB => exact ⟨_, _, _, pp, hA, hB, rfl⟩
private theorem inv_piTy0S {ρ nm lc A B sv} (hns : ∀ P, sv.1 ≠ .sprop P)
    (h : Denotes ρ (.pi nm .sprop (.type lc) A B) sv) :
    ∃ (P : Prop) (cB : P → U0), level0 lc = 0 ∧ Denotes ρ A ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨P⟩⟩ ∧
      (∀ p : P, Denotes (extEnv ρ (.sprop P) ⟨⟨p⟩⟩) B ⟨.sort0, cB p⟩) ∧
      sv = ⟨.sort0, ⟨∀ p : P, (cB p).1, .piST0 P (fun p => (cB p).2)⟩⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | piTy0S hlc hA hB => exact ⟨_, _, hlc, hA, hB, rfl⟩
private theorem inv_piTy0T0 {ρ nm ld lc A B sv} (hns : ∀ P, sv.1 ≠ .sprop P)
    (h : Denotes ρ (.pi nm (.type ld) (.type lc) A B) sv) :
    ∃ (cA : U0) (cB : cA.1 → U0), level0 ld = 0 ∧ level0 lc = 0 ∧ Denotes ρ A ⟨.sort0, cA⟩ ∧
      (∀ a : cA.1, Denotes (extEnv ρ (.ty0 cA) ⟨a⟩) B ⟨.sort0, cB a⟩) ∧
      sv = ⟨.sort0, ⟨∀ a : cA.1, (cB a).1, .piT0T0 cA.2 (fun a => (cB a).2)⟩⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | piTy0T0 hld hlc hA hB => exact ⟨_, _, hld, hlc, hA, hB, rfl⟩
private theorem inv_lam {ρ nm dom body sv} (hns : ∀ P, sv.1 ≠ .sprop P)
    (h : Denotes ρ (.lam nm dom body) sv) :
    ∃ (Spi Sdom : SemTy) (Scod : SemEl Sdom → SemTy) (pf : PiForm Spi Sdom Scod)
      (f : ∀ x, SemEl (Scod x)),
      DenotesTy ρ dom Sdom ∧ (∀ x, Denotes (extEnv ρ Sdom x) body ⟨Scod x, f x⟩) ∧
      sv = ⟨Spi, pf.mkLam f⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | lam pf f hdom hbody => exact ⟨_, _, _, pf, f, hdom, hbody, rfl⟩
private theorem inv_app {ρ f a sv} (hns : ∀ P, sv.1 ≠ .sprop P) (h : Denotes ρ (.app f a) sv) :
    ∃ (Spi Sdom : SemTy) (Scod : SemEl Sdom → SemTy) (pf : PiForm Spi Sdom Scod)
      (fn : SemEl Spi) (x : SemEl Sdom),
      Denotes ρ f ⟨Spi, fn⟩ ∧ Denotes ρ a ⟨Sdom, x⟩ ∧ sv = ⟨Scod x, pf.mkApp fn x⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | app pf hf ha => exact ⟨_, _, _, pf, _, _, hf, ha, rfl⟩
private theorem inv_sigProp {ρ nm A B sv} (hns : ∀ P, sv.1 ≠ .sprop P)
    (h : Denotes ρ (.sigma nm .sprop .sprop A B) sv) :
    ∃ (P : Prop) (Q : P → Prop), Denotes ρ A ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨P⟩⟩ ∧
      (∀ p : P, Denotes (extEnv ρ (.sprop P) ⟨⟨p⟩⟩) B ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨Q p⟩⟩) ∧
      sv = ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨∃ p : P, Q p⟩⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | sigProp hA hB => exact ⟨_, _, hA, hB, rfl⟩
private theorem inv_sigT0S {ρ nm lf A B sv} (hns : ∀ P, sv.1 ≠ .sprop P)
    (h : Denotes ρ (.sigma nm (.type lf) .sprop A B) sv) :
    ∃ (cA : U0) (Q : cA.1 → Prop), level0 lf = 0 ∧ Denotes ρ A ⟨.sort0, cA⟩ ∧
      (∀ a : cA.1, Denotes (extEnv ρ (.ty0 cA) ⟨a⟩) B ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨Q a⟩⟩) ∧
      sv = ⟨.sort0, ⟨PSigma Q, .sigT0S cA.2 Q⟩⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | sigT0S hlf hA hB => exact ⟨_, _, hlf, hA, hB, rfl⟩
private theorem inv_sigST0 {ρ nm ls A B sv} (hns : ∀ P, sv.1 ≠ .sprop P)
    (h : Denotes ρ (.sigma nm .sprop (.type ls) A B) sv) :
    ∃ (P : Prop) (cB : P → U0), level0 ls = 0 ∧ Denotes ρ A ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨P⟩⟩ ∧
      (∀ p : P, Denotes (extEnv ρ (.sprop P) ⟨⟨p⟩⟩) B ⟨.sort0, cB p⟩) ∧
      sv = ⟨.sort0, ⟨PSigma (fun p => (cB p).1), .sigST0 P (fun p => (cB p).2)⟩⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | sigST0 hls hA hB => exact ⟨_, _, hls, hA, hB, rfl⟩
private theorem inv_sigT0T0 {ρ nm lf ls A B sv} (hns : ∀ P, sv.1 ≠ .sprop P)
    (h : Denotes ρ (.sigma nm (.type lf) (.type ls) A B) sv) :
    ∃ (cA : U0) (cB : cA.1 → U0), level0 lf = 0 ∧ level0 ls = 0 ∧ Denotes ρ A ⟨.sort0, cA⟩ ∧
      (∀ a : cA.1, Denotes (extEnv ρ (.ty0 cA) ⟨a⟩) B ⟨.sort0, cB a⟩) ∧
      sv = ⟨.sort0, ⟨PSigma (fun a => (cB a).1), .sigT0T0 cA.2 (fun a => (cB a).2)⟩⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | sigT0T0 hlf hls hA hB => exact ⟨_, _, hlf, hls, hA, hB, rfl⟩
private theorem inv_pair {ρ a b sigTy sv} (hns : ∀ P, sv.1 ≠ .sprop P)
    (h : Denotes ρ (.pair a b sigTy) sv) :
    ∃ (Ssig S1 : SemTy) (S2 : SemEl S1 → SemTy) (sf : SigForm Ssig S1 S2)
      (va : SemEl S1) (vb : SemEl (S2 va)),
      DenotesTy ρ sigTy Ssig ∧ Denotes ρ a ⟨S1, va⟩ ∧ Denotes ρ b ⟨S2 va, vb⟩ ∧
      sv = ⟨Ssig, sf.mkPair va vb⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | pair sf hty ha hb => exact ⟨_, _, _, sf, _, _, hty, ha, hb, rfl⟩
private theorem inv_fst {ρ p sv} (hns : ∀ P, sv.1 ≠ .sprop P) (h : Denotes ρ (.fst p) sv) :
    ∃ (Ssig S1 : SemTy) (S2 : SemEl S1 → SemTy) (sf : SigForm Ssig S1 S2) (vp : SemEl Ssig),
      Denotes ρ p ⟨Ssig, vp⟩ ∧ sv = ⟨S1, sf.mkFst vp⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | fst sf hp => exact ⟨_, _, _, sf, _, hp, rfl⟩
private theorem inv_snd {ρ p sv} (hns : ∀ P, sv.1 ≠ .sprop P) (h : Denotes ρ (.snd p) sv) :
    ∃ (Ssig S1 : SemTy) (S2 : SemEl S1 → SemTy) (sf : SigForm Ssig S1 S2) (vp : SemEl Ssig),
      Denotes ρ p ⟨Ssig, vp⟩ ∧ sv = ⟨S2 (sf.mkFst vp), sf.mkSnd vp⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | snd sf hp => exact ⟨_, _, _, sf, _, hp, rfl⟩
private theorem inv_unitS {ρ sv} (hns : ∀ P, sv.1 ≠ .sprop P) (h : Denotes ρ .unitS sv) :
    sv = ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨True⟩⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | unitS => rfl
private theorem inv_emptyS {ρ sv} (hns : ∀ P, sv.1 ≠ .sprop P) (h : Denotes ρ .emptyS sv) :
    sv = ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨False⟩⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | emptyS => rfl
private theorem inv_unit {ρ sv} (hns : ∀ P, sv.1 ≠ .sprop P) (h : Denotes ρ .unit sv) :
    sv = ⟨.sort0, ⟨PUnit, .unit⟩⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | unit => rfl
private theorem inv_tt {ρ sv} (hns : ∀ P, sv.1 ≠ .sprop P) (h : Denotes ρ .tt sv) :
    sv = ⟨.ty0 ⟨PUnit, .unit⟩, ⟨PUnit.unit⟩⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | tt => rfl
private theorem inv_unitRec {ρ ms m onTt sc sv} (hns : ∀ P, sv.1 ≠ .sprop P)
    (h : Denotes ρ (.unitRec ms m onTt sc) sv) :
    ∃ (Sm : SemTy) (mf : MotiveForm ms ⟨PUnit, .unit⟩ Sm) (vm : SemEl Sm)
      (vo : SemEl (mf.eval vm PUnit.unit)) (u : PUnit),
      Denotes ρ m ⟨Sm, vm⟩ ∧ Denotes ρ onTt ⟨mf.eval vm PUnit.unit, vo⟩ ∧
      Denotes ρ sc ⟨.ty0 ⟨PUnit, .unit⟩, ⟨u⟩⟩ ∧ sv = ⟨mf.eval vm u, by cases u; exact vo⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | unitRec mf hm ho hsc => exact ⟨_, mf, _, _, _, hm, ho, hsc, rfl⟩
private theorem inv_empty {ρ sv} (hns : ∀ P, sv.1 ≠ .sprop P) (h : Denotes ρ .empty sv) :
    sv = ⟨.sort0, ⟨PEmpty, .empty⟩⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | empty => rfl
private theorem inv_bool {ρ sv} (hns : ∀ P, sv.1 ≠ .sprop P) (h : Denotes ρ .bool sv) :
    sv = ⟨.sort0, ⟨Bool, .bool⟩⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | bool => rfl
private theorem inv_btrue {ρ sv} (hns : ∀ P, sv.1 ≠ .sprop P) (h : Denotes ρ .btrue sv) :
    sv = ⟨.ty0 ⟨Bool, .bool⟩, ⟨true⟩⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | btrue => rfl
private theorem inv_bfalse {ρ sv} (hns : ∀ P, sv.1 ≠ .sprop P) (h : Denotes ρ .bfalse sv) :
    sv = ⟨.ty0 ⟨Bool, .bool⟩, ⟨false⟩⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | bfalse => rfl
private theorem inv_boolRec {ρ ms m onT onF sc sv} (hns : ∀ P, sv.1 ≠ .sprop P)
    (hms : ms = .sprop ∨ ∃ l, ms = .type l ∧ level0 l = 0)
    (h : Denotes ρ (.boolRec ms m onT onF sc) sv) :
    ∃ (Sm : SemTy) (mf : MotiveForm ms ⟨Bool, .bool⟩ Sm) (vm : SemEl Sm)
      (vt : SemEl (mf.eval vm true)) (vf : SemEl (mf.eval vm false)) (b : Bool),
      Denotes ρ m ⟨Sm, vm⟩ ∧ Denotes ρ onT ⟨mf.eval vm true, vt⟩ ∧
      Denotes ρ onF ⟨mf.eval vm false, vf⟩ ∧ Denotes ρ sc ⟨.ty0 ⟨Bool, .bool⟩, ⟨b⟩⟩ ∧
      sv = ⟨mf.eval vm b, Bool.casesOn (motive := fun x => SemEl (mf.eval vm x)) b vf vt⟩ := by
  cases h with
  | spropTrue _ => exact absurd rfl (hns _)
  | boolRec mf hm ht hf hsc => exact ⟨_, mf, _, _, _, _, hm, ht, hf, hsc, rfl⟩
  | boolRecType0 hl _ _ _ =>
    rcases hms with hEq | ⟨_, hEq, h0⟩
    · cases hEq
    · cases hEq; omega
private theorem inv_boolRecType0 {ρ l m onT onF sc sv} (hns : ∀ P, sv.1 ≠ .sprop P)
    (hl : level0 l = 1) (h : Denotes ρ (.boolRec (.type l) m onT onF sc) sv) :
    ∃ (cT cF : U0) (b : Bool),
      Denotes ρ onT ⟨.sort0, cT⟩ ∧ Denotes ρ onF ⟨.sort0, cF⟩ ∧
      Denotes ρ sc ⟨.ty0 ⟨Bool, .bool⟩, ⟨b⟩⟩ ∧
      sv = ⟨.sort0, Bool.casesOn b cF cT⟩ := by
  cases h with
  | spropTrue _ => exact absurd rfl (hns _)
  | boolRec mf _ _ _ _ => cases mf with | ty0 _ h0 _ => omega
  | boolRecType0 _ ht hf hsc => exact ⟨_, _, _, ht, hf, hsc, rfl⟩
private theorem inv_wType {ρ u A B sv} (hns : ∀ P, sv.1 ≠ .sprop P) (h : Denotes ρ (.wType u A B) sv) :
    ∃ (cA : U0) (cB : cA.1 → U0), level0 u = 0 ∧ Denotes ρ A ⟨.sort0, cA⟩ ∧
      Denotes ρ B ⟨.famT0 cA (fun _ => .sort0), cB⟩ ∧
      sv = ⟨.sort0, ⟨WType cA.1 (fun a => (cB a).1), .w0 cA.2 (fun a => (cB a).2)⟩⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | wType hu hA hB => exact ⟨_, _, hu, hA, hB, rfl⟩
private theorem inv_sup {ρ u A B a f sv} (hns : ∀ P, sv.1 ≠ .sprop P) (h : Denotes ρ (.sup u A B a f) sv) :
    ∃ (cA : U0) (cB : cA.1 → U0) (va : cA.1) (vf : (cB va).1 → WType cA.1 (fun x => (cB x).1)),
      level0 u = 0 ∧ Denotes ρ A ⟨.sort0, cA⟩ ∧ Denotes ρ B ⟨.famT0 cA (fun _ => .sort0), cB⟩ ∧
      Denotes ρ a ⟨.ty0 cA, ⟨va⟩⟩ ∧
      Denotes ρ f ⟨.ty0 ⟨(cB va).1 → WType cA.1 (fun x => (cB x).1),
        .piT0T0 (cB va).2 (fun _ => .w0 cA.2 (fun x => (cB x).2))⟩, ⟨vf⟩⟩ ∧
      sv = ⟨.ty0 ⟨WType cA.1 (fun x => (cB x).1), .w0 cA.2 (fun x => (cB x).2)⟩, ⟨WType.sup va vf⟩⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | sup hu hA hB ha hf => exact ⟨_, _, _, _, hu, hA, hB, ha, hf, rfl⟩
private theorem inv_wRec {ρ u A B ms m step sc sv} (hns : ∀ P, sv.1 ≠ .sprop P)
    (h : Denotes ρ (.wRec u A B ms m step sc) sv) :
    ∃ (cA : U0) (cB : cA.1 → U0) (Sm : SemTy)
      (mf : MotiveForm ms ⟨WType cA.1 (fun x => (cB x).1), .w0 cA.2 (fun x => (cB x).2)⟩ Sm)
      (vm : SemEl Sm) (vstep : SemEl (mf.wStepTy vm)) (w : WType cA.1 (fun x => (cB x).1)),
      level0 u = 0 ∧ Denotes ρ A ⟨.sort0, cA⟩ ∧ Denotes ρ B ⟨.famT0 cA (fun _ => .sort0), cB⟩ ∧
      Denotes ρ m ⟨Sm, vm⟩ ∧ Denotes ρ step ⟨mf.wStepTy vm, vstep⟩ ∧
      Denotes ρ sc ⟨.ty0 ⟨WType cA.1 (fun x => (cB x).1), .w0 cA.2 (fun x => (cB x).2)⟩, ⟨w⟩⟩ ∧
      sv = ⟨mf.eval vm w, semWRec (mf.wStepApply vm vstep) w⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | wRec mf hu hA hB hm hst hsc =>
    exact ⟨_, _, _, mf, _, _, _, hu, hA, hB, hm, hst, hsc, rfl⟩
private theorem inv_quot {ρ u A R E sv} (hns : ∀ P, sv.1 ≠ .sprop P) (h : Denotes ρ (.quot u A R E) sv) :
    ∃ (cA : U0) (vR : cA.1 → cA.1 → Prop) (hE : EquivProp vR),
      level0 u = 0 ∧ Denotes ρ A ⟨.sort0, cA⟩ ∧
      Denotes ρ R ⟨.ty0 ⟨cA.1 → cA.1 → Prop,
        .piT0T0 cA.2 (fun _ => .piT0T0 cA.2 (fun _ => .sortSProp))⟩, ⟨vR⟩⟩ ∧
      Denotes ρ E ⟨.sprop (EquivProp vR), ⟨⟨hE⟩⟩⟩ ∧
      sv = ⟨.sort0, ⟨Quot vR, .quot0 cA.2 vR hE.toEquivalence⟩⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | quot hu hA hR hE => exact ⟨_, _, _, hu, hA, hR, hE, rfl⟩
private theorem inv_quotMk {ρ u A R E a sv} (hns : ∀ P, sv.1 ≠ .sprop P)
    (h : Denotes ρ (.quotMk u A R E a) sv) :
    ∃ (cA : U0) (vR : cA.1 → cA.1 → Prop) (hE : EquivProp vR) (va : cA.1),
      level0 u = 0 ∧ Denotes ρ A ⟨.sort0, cA⟩ ∧
      Denotes ρ R ⟨.ty0 ⟨cA.1 → cA.1 → Prop,
        .piT0T0 cA.2 (fun _ => .piT0T0 cA.2 (fun _ => .sortSProp))⟩, ⟨vR⟩⟩ ∧
      Denotes ρ E ⟨.sprop (EquivProp vR), ⟨⟨hE⟩⟩⟩ ∧ Denotes ρ a ⟨.ty0 cA, ⟨va⟩⟩ ∧
      sv = ⟨.ty0 ⟨Quot vR, .quot0 cA.2 vR hE.toEquivalence⟩, ⟨Quot.mk vR va⟩⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | quotMk hu hA hR hE ha => exact ⟨_, _, _, _, hu, hA, hR, hE, ha, rfl⟩
private theorem inv_quotRec {ρ u A R E ms m onMk resp sc sv} (hns : ∀ P, sv.1 ≠ .sprop P)
    (h : Denotes ρ (.quotRec u A R E ms m onMk resp sc) sv) :
    ∃ (cA : U0) (vR : cA.1 → cA.1 → Prop) (hE : EquivProp vR) (Sm : SemTy)
      (mf : MotiveForm ms ⟨Quot vR, .quot0 cA.2 vR hE.toEquivalence⟩ Sm)
      (vm : SemEl Sm) (vonMk : SemEl (mf.quotOnMkTy vm))
      (hresp : mf.quotRespProp vm vonMk) (q : Quot vR),
      level0 u = 0 ∧ Denotes ρ A ⟨.sort0, cA⟩ ∧
      Denotes ρ R ⟨.ty0 ⟨cA.1 → cA.1 → Prop,
        .piT0T0 cA.2 (fun _ => .piT0T0 cA.2 (fun _ => .sortSProp))⟩, ⟨vR⟩⟩ ∧
      Denotes ρ E ⟨.sprop (EquivProp vR), ⟨⟨hE⟩⟩⟩ ∧
      Denotes ρ m ⟨Sm, vm⟩ ∧ Denotes ρ onMk ⟨mf.quotOnMkTy vm, vonMk⟩ ∧
      Denotes ρ resp ⟨.sprop (mf.quotRespProp vm vonMk), ⟨⟨hresp⟩⟩⟩ ∧
      Denotes ρ sc ⟨.ty0 ⟨Quot vR, .quot0 cA.2 vR hE.toEquivalence⟩, ⟨q⟩⟩ ∧
      sv = ⟨mf.eval vm q, mf.semQuotRec vm vonMk hresp q⟩ := by
  cases h with
  | spropTrue _ => exact absurd rfl (hns _)
  | quotRec mf hu hA hR hE hm ho hrp hsc =>
    exact ⟨_, _, _, _, mf, _, _, _, _, hu, hA, hR, hE, hm, ho, hrp, hsc, rfl⟩
private theorem inv_obsEq {ρ s A l r sv} (hns : ∀ P, sv.1 ≠ .sprop P)
    (h : Denotes ρ (.obsEq s A l r) sv) :
    ∃ (S : SemTy) (vl vr : SemEl S), SortMatches s S ∧ DenotesTy ρ A S ∧
      Denotes ρ l ⟨S, vl⟩ ∧ Denotes ρ r ⟨S, vr⟩ ∧
      sv = ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨semObsEq S vl vr⟩⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | obsEq hsm hA hl hr => exact ⟨_, _, _, hsm, hA, hl, hr, rfl⟩
private theorem inv_cast {ρ u A B e v sv} (hns : ∀ P, sv.1 ≠ .sprop P)
    (h : Denotes ρ (.cast u A B e v) sv) :
    ∃ (cA cB : U0) (he : cA = cB) (vv : cA.1),
      level0 u = 0 ∧ Denotes ρ A ⟨.sort0, cA⟩ ∧ Denotes ρ B ⟨.sort0, cB⟩ ∧
      Denotes ρ e ⟨.sprop (cA = cB), ⟨⟨he⟩⟩⟩ ∧ Denotes ρ v ⟨.ty0 cA, ⟨vv⟩⟩ ∧
      sv = ⟨.ty0 cB, ⟨u0Cast he vv⟩⟩ := by
  cases h with | spropTrue _ => exact absurd rfl (hns _) | cast hu hA hB he hv => exact ⟨_, _, _, _, hu, hA, hB, he, hv, rfl⟩

mutual

theorem denotesTy_unique {ρ : SemEnv} {A : Term} {S1 S2 : SemTy}
    (h1 : DenotesTy ρ A S1) (h2 : DenotesTy ρ A S2) : S1 = S2 :=
  match h1 with
  | .sprop hA1 => by
    have hns : ∀ P, SemTy.ty0 ⟨Prop, .sortSProp⟩ ≠ .sprop P := fun _ hc => by cases hc
    cases h2 with
    | sprop hA2 => exact congrArg SemTy.sprop (congrArg ULift.down (valEqV_same (denotes_valEq hA1 hA2)))
    | ty0 hA2 => obtain ⟨heq, _⟩ := valEq_sortSProp_inv (fun _ hc => by cases hc) (denotes_valEq hA1 hA2); cases heq
    | sort0 => exact False.elim (denotes_sort_type_absurd hns hA1)
    | ulift01 _ hv _ => exact False.elim (denotes_ulift01_absurd hv hns hA1)
    | piFam fp _ _ _ => exact False.elim (denotes_piFam_absurd fp hns hA1)
  | .ty0 hA1 => by
    have hns : ∀ P, SemTy.sort0 ≠ .sprop P := fun _ hc => by cases hc
    cases h2 with
    | sprop hA2 => obtain ⟨heq, _⟩ := valEq_sort0_inv (fun _ hc => by cases hc) (denotes_valEq hA1 hA2); cases heq
    | ty0 hA2 => exact congrArg SemTy.ty0 (valEqV_same (denotes_valEq hA1 hA2))
    | sort0 => exact False.elim (denotes_sort_type_absurd hns hA1)
    | ulift01 _ hv _ => exact False.elim (denotes_ulift01_absurd hv hns hA1)
    | piFam fp _ _ _ => exact False.elim (denotes_piFam_absurd fp hns hA1)
  | .sort0 _ => by
    cases h2 with
    | sprop hA2 => exact False.elim (denotes_sort_type_absurd (fun _ hc => by cases hc) hA2)
    | ty0 hA2 => exact False.elim (denotes_sort_type_absurd (fun _ hc => by cases hc) hA2)
    | sort0 => rfl
  | .ulift01 _ hv1 hA1 => by
    cases h2 with
    | sprop hA2 => exact False.elim (denotes_ulift01_absurd hv1 (fun _ hc => by cases hc) hA2)
    | ty0 hA2 => exact False.elim (denotes_ulift01_absurd hv1 (fun _ hc => by cases hc) hA2)
    | ulift01 _ _ hA2 => exact congrArg SemTy.ulift01 (valEqV_same (denotes_valEq hA1 hA2))
  | .piFam fp1 hA1 hB1 _ => by
    cases h2 with
    | sprop hA2 => exact False.elim (denotes_piFam_absurd fp1 (fun _ hc => by cases hc) hA2)
    | ty0 hA2 => exact False.elim (denotes_piFam_absurd fp1 (fun _ hc => by cases hc) hA2)
    | piFam fp2 hA2 hB2 _ =>
      have hdom := denotesTy_unique hA1 hA2
      refine famPiForm_unique fp1 fp2 hdom (fun x => ?_)
      cases hdom
      exact denotesTy_unique (hB1 x) (hB2 x)

theorem denotes_valEq {ρ : SemEnv} {t : Term} {sv1 sv2 : SemVal}
    (h1 : Denotes ρ t sv1) (h2 : Denotes ρ t sv2) : ValEqV sv1 sv2 :=
  match h1 with
  | .spropTrue _ => .spropL _ _
  | .var => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · rw [inv_var hns2 h2]; exact .eq _
  | .sortSProp => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · rw [inv_sortSProp hns2 h2]; exact .eq _
  | .ulift00 _ _ hA1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, hA2, rfl⟩ := inv_ulift hns2 h2
      have hc := valEqV_same (denotes_valEq hA1 hA2); cases hc; exact .eq _
  | .uliftMk00 _ hv1 hA1 hx1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, hA2, hx2, rfl⟩ := inv_uliftMk00 hv1 hns2 h2
      have hc := valEqV_same (denotes_valEq hA1 hA2); cases hc
      have hx := valEqV_same (denotes_valEq hx1 hx2); cases hx; exact .eq _
  | .uliftMk01 _ hv1 hA1 hx1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, hA2, hx2, rfl⟩ := inv_uliftMk01 hv1 hns2 h2
      have hc := valEqV_same (denotes_valEq hA1 hA2); cases hc
      have hx := valEqV_same (denotes_valEq hx1 hx2); cases hx; exact .eq _
  | .uliftDown00 _ hv1 hA1 hx1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, hA2, hx2, rfl⟩ := inv_uliftDown00 hv1 hns2 h2
      have hc := valEqV_same (denotes_valEq hA1 hA2); cases hc
      have hx := valEqV_same (denotes_valEq hx1 hx2); cases hx; exact .eq _
  | .uliftDown01 _ hv1 hA1 hx1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, hA2, hx2, rfl⟩ := inv_uliftDown01 hv1 hns2 h2
      have hc := valEqV_same (denotes_valEq hA1 hA2); cases hc
      have hx := valEqV_same (denotes_valEq hx1 hx2); cases hx; exact .eq _
  | .piProp pp1 hA1 hB1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, pp2, hA2, hB2, rfl⟩ := inv_piProp hns2 h2
      have hdom := denotesTy_unique hA1 hA2; cases hdom
      have hP := PropPiForm.unique pp1 pp2 (fun x =>
        congrArg ULift.down (valEqV_same (denotes_valEq (hB1 x) (hB2 x))))
      cases hP; exact .eq _
  | .piTy0S _ hA1 hB1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, hA2, hB2, rfl⟩ := inv_piTy0S hns2 h2
      have hP := congrArg ULift.down (valEqV_same (denotes_valEq hA1 hA2)); cases hP
      have hB : _ = _ := funext fun p => valEqV_same (denotes_valEq (hB1 p) (hB2 p))
      cases hB; exact .eq _
  | .piTy0T0 _ _ hA1 hB1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, _, hA2, hB2, rfl⟩ := inv_piTy0T0 hns2 h2
      have hA := valEqV_same (denotes_valEq hA1 hA2); cases hA
      have hB : _ = _ := funext fun a => valEqV_same (denotes_valEq (hB1 a) (hB2 a))
      cases hB; exact .eq _
  | .lam pf1 f1 hdom1 hbody1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, pf2, f2, hdom2, hbody2, rfl⟩ := inv_lam hns2 h2
      have hdom := denotesTy_unique hdom1 hdom2; cases hdom
      refine .pi pf1 pf2 (pf1.mkLam f1) (pf2.mkLam f2) (fun x => ?_)
      rw [pf1.beta, pf2.beta]
      exact denotes_valEq (hbody1 x) (hbody2 x)
  | .app pf1 hf1 ha1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, pf2, _, _, hf2, ha2, rfl⟩ := inv_app hns2 h2
      exact valEq_app pf1 pf2 (denotes_valEq hf1 hf2) (denotes_valEq ha1 ha2)
  | @Denotes.sigProp _ _ _ _ P1 Q1 hA1 hB1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨P2, Q2, hA2, hB2, rfl⟩ := inv_sigProp hns2 h2
      have hP : P1 = P2 := congrArg ULift.down (valEqV_same (denotes_valEq hA1 hA2)); subst hP
      have hQ : Q1 = Q2 := funext fun p => congrArg ULift.down (valEqV_same (denotes_valEq (hB1 p) (hB2 p)))
      subst hQ; exact .eq _
  | @Denotes.sigT0S _ _ _ _ _ cA1 Q1 _ hA1 hB1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨cA2, Q2, _, hA2, hB2, rfl⟩ := inv_sigT0S hns2 h2
      have hA : cA1 = cA2 := valEqV_same (denotes_valEq hA1 hA2); subst hA
      have hQ : Q1 = Q2 := funext fun a => congrArg ULift.down (valEqV_same (denotes_valEq (hB1 a) (hB2 a)))
      subst hQ; exact .eq _
  | .sigST0 _ hA1 hB1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, hA2, hB2, rfl⟩ := inv_sigST0 hns2 h2
      have hP := congrArg ULift.down (valEqV_same (denotes_valEq hA1 hA2)); cases hP
      have hB : _ = _ := funext fun p => valEqV_same (denotes_valEq (hB1 p) (hB2 p))
      cases hB; exact .eq _
  | .sigT0T0 _ _ hA1 hB1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, _, hA2, hB2, rfl⟩ := inv_sigT0T0 hns2 h2
      have hA := valEqV_same (denotes_valEq hA1 hA2); cases hA
      have hB : _ = _ := funext fun a => valEqV_same (denotes_valEq (hB1 a) (hB2 a))
      cases hB; exact .eq _
  | @Denotes.pair _ _ _ _ Ssig1 _ _ sf1 _ _ hty1 ha1 hb1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, sf2, _, _, hty2, ha2, hb2, rfl⟩ := inv_pair hns2 h2
      have hty := denotesTy_unique hty1 hty2; cases hty
      rcases semTy_sprop_dec Ssig1 with ⟨P, hP⟩ | hns
      · subst hP; exact .spropL _ _
      · obtain ⟨h1, h2, hsf⟩ := SigForm.non_sprop_unique sf1 sf2 rfl hns
        cases h1; cases h2; cases hsf
        have ha := valEqV_same (denotes_valEq ha1 ha2); cases ha
        have hb := valEqV_same (denotes_valEq hb1 hb2); cases hb; exact .eq _
  | .fst sf1 hp1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, sf2, _, hp2, rfl⟩ := inv_fst hns2 h2
      exact valEq_fst sf1 sf2 (denotes_valEq hp1 hp2)
  | .snd sf1 hp1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, sf2, _, hp2, rfl⟩ := inv_snd hns2 h2
      exact valEq_snd sf1 sf2 (denotes_valEq hp1 hp2)
  | .unitS => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · rw [inv_unitS hns2 h2]; exact .eq _
  | .ttS => .spropL _ _
  | .emptyS => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · rw [inv_emptyS hns2 h2]; exact .eq _
  | @Denotes.exfalso _ _ _ _ hFalse _ _ => False.elim hFalse
  | .unit => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · rw [inv_unit hns2 h2]; exact .eq _
  | .tt => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · rw [inv_tt hns2 h2]; exact .eq _
  | .unitRec mf1 hm1 ho1 hsc1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, mf2, _, _, _, hm2, ho2, hsc2, rfl⟩ := inv_unitRec hns2 h2
      obtain ⟨hSm, hmf⟩ := MotiveForm.unique mf1 mf2; cases hSm; cases hmf
      have hm := valEqV_same (denotes_valEq hm1 hm2); cases hm
      have ho := valEqV_same (denotes_valEq ho1 ho2); cases ho
      have hsc := valEqV_same (denotes_valEq hsc1 hsc2); cases hsc; exact .eq _
  | .empty => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · rw [inv_empty hns2 h2]; exact .eq _
  | @Denotes.emptyRec _ _ _ _ _ _ _ e _ _ => PEmpty.elim e
  | .bool => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · rw [inv_bool hns2 h2]; exact .eq _
  | .btrue => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · rw [inv_btrue hns2 h2]; exact .eq _
  | .bfalse => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · rw [inv_bfalse hns2 h2]; exact .eq _
  | .boolRec (ms := ms) mf1 hm1 ht1 hf1 hsc1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · have hms1 : ms = USort.sprop ∨ ∃ l, ms = USort.type l ∧ level0 l = 0 := by
        cases mf1 with
        | sprop _ => exact Or.inl rfl
        | ty0 l hl _ => exact Or.inr ⟨l, rfl, hl⟩
      obtain ⟨_, mf2, _, _, _, _, hm2, ht2, hf2, hsc2, rfl⟩ := inv_boolRec hns2 hms1 h2
      obtain ⟨hSm, hmf⟩ := MotiveForm.unique mf1 mf2; cases hSm; cases hmf
      have hm := valEqV_same (denotes_valEq hm1 hm2); cases hm
      have ht := valEqV_same (denotes_valEq ht1 ht2); cases ht
      have hf := valEqV_same (denotes_valEq hf1 hf2); cases hf
      have hsc := valEqV_same (denotes_valEq hsc1 hsc2); cases hsc; exact .eq _
  | .boolRecType0 hl1 ht1 hf1 hsc1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, ht2, hf2, hsc2, rfl⟩ := inv_boolRecType0 hns2 hl1 h2
      have ht := valEqV_same (denotes_valEq ht1 ht2); cases ht
      have hf := valEqV_same (denotes_valEq hf1 hf2); cases hf
      have hsc := valEqV_same (denotes_valEq hsc1 hsc2); cases hsc; exact .eq _
  | .wType _ hA1 hB1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, hA2, hB2, rfl⟩ := inv_wType hns2 h2
      have hA := valEqV_same (denotes_valEq hA1 hA2); cases hA
      have hB := valEqV_same (denotes_valEq hB1 hB2); cases hB; exact .eq _
  | .sup _ hA1 hB1 ha1 hf1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, _, _, hA2, hB2, ha2, hf2, rfl⟩ := inv_sup hns2 h2
      have hA := valEqV_same (denotes_valEq hA1 hA2); cases hA
      have hB := valEqV_same (denotes_valEq hB1 hB2); cases hB
      have ha := valEqV_same (denotes_valEq ha1 ha2); cases ha
      have hf := valEqV_same (denotes_valEq hf1 hf2); cases hf; exact .eq _
  | .wRec mf1 _ hA1 hB1 hm1 hst1 hsc1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, mf2, _, _, _, _, hA2, hB2, hm2, hst2, hsc2, rfl⟩ := inv_wRec hns2 h2
      have hA := valEqV_same (denotes_valEq hA1 hA2); cases hA
      have hB := valEqV_same (denotes_valEq hB1 hB2); cases hB
      obtain ⟨hSm, hmf⟩ := MotiveForm.unique mf1 mf2; cases hSm; cases hmf
      have hm := valEqV_same (denotes_valEq hm1 hm2); cases hm
      have hst := valEqV_same (denotes_valEq hst1 hst2); cases hst
      have hsc := valEqV_same (denotes_valEq hsc1 hsc2); cases hsc; exact .eq _
  | .quot _ hA1 hR1 _ => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, _, hA2, hR2, _, rfl⟩ := inv_quot hns2 h2
      have hA := valEqV_same (denotes_valEq hA1 hA2); cases hA
      have hR := valEqV_same (denotes_valEq hR1 hR2); cases hR; exact .eq _
  | .quotMk _ hA1 hR1 _ ha1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, _, _, hA2, hR2, _, ha2, rfl⟩ := inv_quotMk hns2 h2
      have hA := valEqV_same (denotes_valEq hA1 hA2); cases hA
      have hR := valEqV_same (denotes_valEq hR1 hR2); cases hR
      have ha := valEqV_same (denotes_valEq ha1 ha2); cases ha; exact .eq _
  | .quotRec mf1 _ hA1 hR1 _ hm1 ho1 _ hsc1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, _, mf2, _, _, _, _, _, hA2, hR2, _, hm2, ho2, _, hsc2, rfl⟩ := inv_quotRec hns2 h2
      have hA := valEqV_same (denotes_valEq hA1 hA2); cases hA
      have hR := valEqV_same (denotes_valEq hR1 hR2); cases hR
      obtain ⟨hSm, hmf⟩ := MotiveForm.unique mf1 mf2; cases hSm; cases hmf
      have hm := valEqV_same (denotes_valEq hm1 hm2); cases hm
      have ho := valEqV_same (denotes_valEq ho1 ho2); cases ho
      have hsc := valEqV_same (denotes_valEq hsc1 hsc2); cases hsc; exact .eq _
  | .obsEq _ hA1 hl1 hr1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, _, hA2, hl2, hr2, rfl⟩ := inv_obsEq hns2 h2
      have hA := denotesTy_unique hA1 hA2; cases hA
      have hl := valEqV_same (denotes_valEq hl1 hl2); cases hl
      have hr := valEqV_same (denotes_valEq hr1 hr2); cases hr; exact .eq _
  | .refl _ _ _ => .spropL _ _
  | .substS _ _ _ _ _ _ _ _ => .spropL _ _
  | .cast _ hA1 hB1 _ hv1 => by
    rcases semTy_sprop_dec sv2.1 with ⟨P2, hP2⟩ | hns2
    · exact valEq_sprop_r hP2
    · obtain ⟨_, _, _, _, _, hA2, hB2, _, hv2, rfl⟩ := inv_cast hns2 h2
      have hA := valEqV_same (denotes_valEq hA1 hA2); cases hA
      have hB := valEqV_same (denotes_valEq hB1 hB2); cases hB
      have hv := valEqV_same (denotes_valEq hv1 hv2); cases hv; exact .eq _
  | .castRefl _ _ _ _ => .spropL _ _

end

theorem denotes_unique {ρ : SemEnv} {t : Term} {S : SemTy} {v1 v2 : SemEl S}
    (h1 : Denotes ρ t ⟨S, v1⟩) (h2 : Denotes ρ t ⟨S, v2⟩) : v1 = v2 :=
  valEqV_same (denotes_valEq h1 h2)

-- ==================== 4d. Forward Preservation of `Denotes` under `ParRed Env.empty` ====================

private theorem prop_ext_sig_eq (P Q : Prop) :
    (P = Q) = (∃ _ : (P → Q), (Q → P)) :=
  propext ⟨fun h => ⟨fun p => h ▸ p, fun q => h ▸ q⟩, fun ⟨h1, h2⟩ => propext ⟨h1, h2⟩⟩

private theorem denotes_andS {ρ P Q} {p q : Prop}
    (hp : Denotes ρ P ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨p⟩⟩)
    (hq : Denotes ρ Q ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨q⟩⟩) :
    Denotes ρ (Term.andS P Q) ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨∃ _ : p, q⟩⟩ :=
  .sigProp hp (fun _ => denotes_shift1 hq)

private theorem denotes_impS {ρ P Q} {p q : Prop}
    (hp : Denotes ρ P ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨p⟩⟩)
    (hq : Denotes ρ Q ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨q⟩⟩) :
    Denotes ρ (Term.impS P Q) ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨p → q⟩⟩ :=
  .piProp (.propS p (fun _ => q)) (.sprop hp) (fun _ => denotes_shift1 hq)

private theorem denotes_transportSort_sprop {ρ A1 A2 eq val} {P1 P2 : Prop} {he : P1 = P2} {v1 : P1}
    (heq : Denotes ρ eq ⟨.sprop (P1 = P2), ⟨⟨he⟩⟩⟩)
    (hval : Denotes ρ val ⟨.sprop P1, ⟨⟨v1⟩⟩⟩) :
    Denotes ρ (Term.transportSort .sprop A1 A2 eq val) ⟨.sprop P2, ⟨⟨he ▸ v1⟩⟩⟩ := by
  dsimp only [Term.transportSort]
  have hpe : (P1 = P2) = (∃ _ : (P1 → P2), (P2 → P1)) := prop_ext_sig_eq P1 P2
  have heq' : Denotes ρ eq ⟨.sprop (∃ _ : (P1 → P2), (P2 → P1)), ⟨⟨⟨fun x => he ▸ x, fun y => he ▸ y⟩⟩⟩⟩ := by
    have h1 : (⟨.sprop (P1 = P2), ⟨⟨he⟩⟩⟩ : SemVal) =
        ⟨.sprop (∃ _ : (P1 → P2), (P2 → P1)), ⟨⟨⟨fun x => he ▸ x, fun y => he ▸ y⟩⟩⟩⟩ := by
      cases he
      have ht : (P1 = P1) = (∃ _ : (P1 → P1), (P1 → P1)) := prop_ext_sig_eq P1 P1
      exact Sigma.ext (congrArg SemTy.sprop ht) (sprop_heq ht _ _)
    rw [← h1]; exact heq
  exact .app (.propS P1 (fun _ => P2)) (.fst (.propSS (P1 → P2) (fun _ => P2 → P1)) heq') hval

private theorem denotes_shiftN {ρ : SemEnv} {t : Term} {sv : SemVal} (k : Nat)
    (h : Denotes ρ t sv) {ρ' : SemEnv} (hρ : ∀ i, ρ i = ρ' (i + k)) :
    Denotes ρ' (t.shift k 0) sv := by
  rw [shift_eq_renTerm]
  exact denotes_ren h (fun i => by simp [shiftRen, hρ])

private theorem denotesTy_shiftN {ρ : SemEnv} {A : Term} {S : SemTy} (k : Nat)
    (h : DenotesTy ρ A S) {ρ' : SemEnv} (hρ : ∀ i, ρ i = ρ' (i + k)) :
    DenotesTy ρ' (A.shift k 0) S := by
  rw [shift_eq_renTerm]
  exact denotesTy_ren h (fun i => by simp [shiftRen, hρ])

private theorem denotes_shift1_cutoff1 {ρ : SemEnv} {S0 S1 : SemTy} {x0 : SemEl S0} {x1 : SemEl S1}
    {t : Term} {sv : SemVal}
    (h : Denotes (extEnv ρ S0 x0) t sv) :
    Denotes (extEnv (extEnv ρ S1 x1) S0 x0) (t.shift 1 1) sv := by
  rw [shift_eq_renTerm]
  exact denotes_ren h (fun i => by
    cases i with
    | zero => simp [shiftRen, extEnv]
    | succ i => simp [shiftRen, extEnv])

private theorem denotes_shift2_cutoff1 {ρ : SemEnv} {S0 S1 S2 : SemTy}
    {x0 : SemEl S0} {x1 : SemEl S1} {x2 : SemEl S2} {t : Term} {sv : SemVal}
    (h : Denotes (extEnv ρ S0 x0) t sv) :
    Denotes (extEnv (extEnv (extEnv ρ S2 x2) S1 x1) S0 x0) (t.shift 2 1) sv := by
  rw [shift_eq_renTerm]
  exact denotes_ren h (fun i => by
    cases i with
    | zero => simp [shiftRen, extEnv]
    | succ i => simp [shiftRen, extEnv])

private theorem denotes_eq_prop_val {ρ t} {P Q : Prop}
    (h : Denotes ρ t ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨P⟩⟩) (heq : P = Q) :
    Denotes ρ t ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨Q⟩⟩ := by
  subst heq; exact h

private theorem denotes_eq_sprop_val {ρ t} {P Q : Prop} {p : P} {q : Q}
    (h : Denotes ρ t ⟨.sprop P, ⟨⟨p⟩⟩⟩) (heq : P = Q) :
    Denotes ρ t ⟨.sprop Q, ⟨⟨q⟩⟩⟩ := by
  subst heq; exact h

/-- Helper: `Denotes` for `Term.obsCongFam ds (.type su) A B a1 a2 e` when `B` is open in var 0 and
    denotes a `Type 0` code family `cB : SemEl S → U0`. -/
private theorem denotes_obsCongFam_ty0 {ρ ds su A B a1 a2 e S SP}
    (pf : PiForm SP S (fun _ => .ty0 ⟨Prop, .sortSProp⟩))
    {cB : SemEl S → U0} {v1 v2 : SemEl S} {he : semObsEq S v1 v2}
    (hsm : SortMatches ds S) (hsu : level0 su = 0)
    (hA : DenotesTy ρ A S)
    (hB : ∀ x : SemEl S, Denotes (extEnv ρ S x) B ⟨.sort0, cB x⟩)
    (ha1 : Denotes ρ a1 ⟨S, v1⟩) (ha2 : Denotes ρ a2 ⟨S, v2⟩)
    (heD : Denotes ρ e ⟨.sprop (semObsEq S v1 v2), ⟨⟨he⟩⟩⟩) :
    Denotes ρ (Term.obsCongFam ds (.type su) A B a1 a2 e)
      ⟨.sprop (cB v1 = cB v2), ⟨⟨congrArg cB (semObsEq_eq he)⟩⟩⟩ := by
  dsimp only [Term.obsCongFam, USort.sortOf]
  have hb1 : Denotes ρ (B.subst 0 a1) ⟨.sort0, cB v1⟩ := denotes_subst0 (hB v1) ha1
  have hsu1 : level0 (.succ su) = 1 := by change level0 su + 1 = 1; omega
  let fM : ∀ _ : SemEl S, SemEl (.ty0 ⟨Prop, .sortSProp⟩) := fun x => ⟨semObsEq .sort0 (cB v1) (cB x)⟩
  have hm : Denotes ρ (.lam "z" A (.obsEq (.type (.succ su)) (.sort (.type su)) ((B.subst 0 a1).shift 1 0) B))
      ⟨SP, pf.mkLam fM⟩ :=
    .lam pf fM hA (fun x => .obsEq (s := .type (.succ su)) hsu1 (.sort0 hsu) (denotes_shift1 hb1) (hB x))
  have hbeta1 : (pf.mkApp (pf.mkLam fM) v1).down = semObsEq .sort0 (cB v1) (cB v1) :=
    congrArg ULift.down (pf.beta fM v1)
  have hbeta2 : (pf.mkApp (pf.mkLam fM) v2).down = (cB v1 = cB v2) :=
    congrArg ULift.down (pf.beta fM v2)
  have hrefl : Denotes ρ (.refl (.type (.succ su)) (.sort (.type su)) (B.subst 0 a1))
      ⟨.sprop (pf.mkApp (pf.mkLam fM) v1).down,
       ⟨⟨Eq.mpr hbeta1 (semObsEq_refl .sort0 (cB v1))⟩⟩⟩ :=
    denotes_eq_sprop_val (.refl (s := .type (.succ su)) (S := .sort0) hsu1 (.sort0 hsu) hb1) hbeta1.symm
  have hsub := Denotes.substS pf hsm hA hm ha1 ha2 heD hrefl
  exact denotes_eq_sprop_val hsub hbeta2

private theorem parRed_betaWRec_aux {ρ u A' B' ms m' st' x' f' cA cB Sm}
    (mf : MotiveForm ms ⟨WType cA.1 (fun a => (cB a).1), .w0 cA.2 (fun a => (cB a).2)⟩ Sm)
    {vm : SemEl Sm} {vstep : SemEl (mf.wStepTy vm)} {va : cA.1}
    {vf : (cB va).1 → WType cA.1 (fun a => (cB a).1)}
    (hu : level0 u = 0)
    (hA : Denotes ρ A' ⟨.sort0, cA⟩)
    (hB : Denotes ρ B' ⟨.famT0 cA (fun _ => .sort0), cB⟩)
    (hm : Denotes ρ m' ⟨Sm, vm⟩)
    (hst : Denotes ρ st' ⟨mf.wStepTy vm, vstep⟩)
    (hx : Denotes ρ x' ⟨.ty0 cA, ⟨va⟩⟩)
    (hf : Denotes ρ f' ⟨.ty0 ⟨(cB va).1 → WType cA.1 (fun a => (cB a).1),
      .piT0T0 (cB va).2 (fun _ => .w0 cA.2 (fun a => (cB a).2))⟩, ⟨vf⟩⟩) :
    Denotes ρ (Term.wRecSupRHS u A' B' ms m' st' x' f')
      ⟨mf.eval vm (.sup va vf), semWRec (mf.wStepApply vm vstep) (.sup va vf)⟩ := by
  dsimp only [Term.wRecSupRHS, semWRec]
  have hBa : DenotesTy ρ (.app B' x') (.ty0 (cB va)) :=
    .ty0 (.app (.famT0 cA (fun _ => .sort0)) hB hx)
  cases mf with
  | sprop _ =>
    let pfIH : PiForm (.sprop (∀ b : (cB va).1, vm.down (vf b))) (.ty0 (cB va))
        (fun b => .sprop (vm.down (vf b.down))) :=
      .propT0 (cB va) (fun b => vm.down (vf b))
    have hih : Denotes ρ (.lam "b" (.app B' x')
        (.wRec u (A'.shift 1 0) (B'.shift 1 0) .sprop (m'.shift 1 0) (st'.shift 1 0)
          (.app (f'.shift 1 0) (.var 0))))
        ⟨.sprop (∀ b : (cB va).1, vm.down (vf b)),
         pfIH.mkLam (fun b => semWRec (MotiveForm.wStepApply (.sprop _) vm vstep) (vf b.down))⟩ :=
      .lam pfIH _ hBa (fun b =>
        .wRec (.sprop _) hu (denotes_shift1 hA) (denotes_shift1 hB) (denotes_shift1 hm)
          (denotes_shift1 hst)
          (.app (.ty0T0 (cB va) (fun _ => ⟨WType cA.1 (fun a => (cB a).1), .w0 cA.2 (fun a => (cB a).2)⟩))
            (denotes_shift1 hf) .var))
    let pf1 := PiForm.propT0 cA (fun a =>
      ∀ (f : (cB a).1 → WType cA.1 (fun x => (cB x).1)),
        (∀ b : (cB a).1, vm.down (f b)) → vm.down (.sup a f))
    let pf2 := PiForm.propT0 ⟨(cB va).1 → WType cA.1 (fun x => (cB x).1),
        .piT0T0 (cB va).2 (fun _ => .w0 cA.2 (fun x => (cB x).2))⟩
      (fun f => (∀ b : (cB va).1, vm.down (f b)) → vm.down (.sup va f))
    let pf3 := PiForm.propS (∀ b : (cB va).1, vm.down (vf b)) (fun _ => vm.down (.sup va vf))
    exact .app pf3 (.app pf2 (.app pf1 hst hx) hf) hih
  | ty0 ml hml _ =>
    let cW : U0 := ⟨WType cA.1 (fun a => (cB a).1), .w0 cA.2 (fun a => (cB a).2)⟩
    let cF : cA.1 → U0 := fun a => ⟨(cB a).1 → cW.1, .piT0T0 (cB a).2 (fun _ => cW.2)⟩
    let cIH : ∀ (a : cA.1), (cF a).1 → U0 := fun a f =>
      ⟨∀ b : (cB a).1, (vm (f b)).1, .piT0T0 (cB a).2 (fun b => (vm (f b)).2)⟩
    let pfIH := PiForm.ty0T0 (cB va) (fun b => vm (vf b))
    have hih : Denotes ρ (.lam "b" (.app B' x')
        (.wRec u (A'.shift 1 0) (B'.shift 1 0) (.type ml) (m'.shift 1 0) (st'.shift 1 0)
          (.app (f'.shift 1 0) (.var 0))))
        ⟨.ty0 (cIH va vf),
         pfIH.mkLam (fun b => semWRec (MotiveForm.wStepApply (.ty0 ml hml _) vm vstep) (vf b.down))⟩ :=
      .lam pfIH _ hBa (fun b =>
        .wRec (.ty0 ml hml _) hu (denotes_shift1 hA) (denotes_shift1 hB) (denotes_shift1 hm)
          (denotes_shift1 hst) (.app (.ty0T0 (cB va) (fun _ => cW)) (denotes_shift1 hf) .var))
    let pf1 := PiForm.ty0T0 cA (fun a => ⟨∀ (f : (cF a).1), (cIH a f).1 → (vm (.sup a f)).1,
      .piT0T0 (cF a).2 (fun f => .piT0T0 (cIH a f).2 (fun _ => (vm (.sup a f)).2))⟩)
    let pf2 := PiForm.ty0T0 (cF va) (fun f => ⟨(cIH va f).1 → (vm (.sup va f)).1,
      .piT0T0 (cIH va f).2 (fun _ => (vm (.sup va f)).2)⟩)
    let pf3 := PiForm.ty0T0 (cIH va vf) (fun _ => vm (.sup va vf))
    exact .app pf3 (.app pf2 (.app pf1 hst hx) hf) hih

private theorem parRed_obsEqPiVal_aux {ρ lu nm ds cs A' B' f' g' Spi}
    {vf vg : SemEl Spi}
    (hcs : cs.isSProp = false)
    (hsm : SortMatches (.type lu) Spi)
    (hPi : DenotesTy ρ (.pi nm ds cs A' B') Spi)
    (hf : Denotes ρ f' ⟨Spi, vf⟩) (hg : Denotes ρ g' ⟨Spi, vg⟩) :
    Denotes ρ (Term.obsEqPiValRHS nm ds cs A' B' f' g')
      ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨semObsEq Spi vf vg⟩⟩ := by
  let _ := hsm
  dsimp only [Term.obsEqPiValRHS]
  cases hPi with
  | sprop hP =>
    cases hP with
    | piProp _ _ _ => simp [USort.isSProp] at hcs
  | ty0 hT =>
    cases hT with
    | @piTy0S _ _ lc _ _ P cB hlc hA hB =>
      let pf := PiForm.ty0S P cB
      have hbody : ∀ x : SemEl (.sprop P),
          Denotes (extEnv ρ (.sprop P) x)
            (.obsEq (.type lc) B' (.app (f'.shift 1 0) (.var 0)) (.app (g'.shift 1 0) (.var 0)))
            ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨semObsEq (.ty0 (cB x.down.down)) (pf.mkApp vf x) (pf.mkApp vg x)⟩⟩ :=
        fun x => .obsEq (s := .type lc) hlc (.ty0 (hB x.down.down))
          (.app pf (denotes_shift1 hf) .var) (.app pf (denotes_shift1 hg) .var)
      have hres := Denotes.piProp (nm := nm) (.propS P (fun p => semObsEq (.ty0 (cB p)) (pf.mkApp vf ⟨⟨p⟩⟩) (pf.mkApp vg ⟨⟨p⟩⟩)))
        (.sprop hA) hbody
      have heq : (∀ p : P, semObsEq (.ty0 (cB p)) (pf.mkApp vf ⟨⟨p⟩⟩) (pf.mkApp vg ⟨⟨p⟩⟩)) =
          semObsEq (.ty0 ⟨∀ p : P, (cB p).1, .piST0 P (fun p => (cB p).2)⟩) vf vg := by
        rw [pf.obsEq_eq vf vg]
        exact propext ⟨fun h x => h x.down.down, fun h p => h ⟨⟨p⟩⟩⟩
      exact denotes_eq_prop_val hres heq
    | @piTy0T0 _ _ ld lc _ _ cA cB hld hlc hA hB =>
      let pf := PiForm.ty0T0 cA cB
      have hbody : ∀ x : SemEl (.ty0 cA),
          Denotes (extEnv ρ (.ty0 cA) x)
            (.obsEq (.type lc) B' (.app (f'.shift 1 0) (.var 0)) (.app (g'.shift 1 0) (.var 0)))
            ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨semObsEq (.ty0 (cB x.down)) (pf.mkApp vf x) (pf.mkApp vg x)⟩⟩ :=
        fun x => .obsEq (s := .type lc) hlc (.ty0 (hB x.down))
          (.app pf (denotes_shift1 hf) .var) (.app pf (denotes_shift1 hg) .var)
      have hres := Denotes.piProp (nm := nm) (.propT0 ld hld cA (fun a => semObsEq (.ty0 (cB a)) (pf.mkApp vf ⟨a⟩) (pf.mkApp vg ⟨a⟩)))
        (.ty0 hA) hbody
      have heq : (∀ a : cA.1, semObsEq (.ty0 (cB a)) (pf.mkApp vf ⟨a⟩) (pf.mkApp vg ⟨a⟩)) =
          semObsEq (.ty0 ⟨∀ a : cA.1, (cB a).1, .piT0T0 cA.2 (fun a => (cB a).2)⟩) vf vg := by
        rw [pf.obsEq_eq vf vg]
        exact propext ⟨fun h x => h x.down, fun h a => h ⟨a⟩⟩
      exact denotes_eq_prop_val hres heq
  | piFam fp hA hB hcsM =>
    let pf := fp.toPiForm
    have hbody : ∀ x : SemEl _,
        Denotes (extEnv ρ _ x)
          (.obsEq cs B' (.app (f'.shift 1 0) (.var 0)) (.app (g'.shift 1 0) (.var 0)))
          ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨semObsEq _ (pf.mkApp vf x) (pf.mkApp vg x)⟩⟩ :=
      fun x => .obsEq (hcsM x) (hB x)
        (.app pf (denotes_shift1 hf) .var) (.app pf (denotes_shift1 hg) .var)
    cases fp with
    | famS _ _ P B =>
      have hres := Denotes.piProp (nm := nm) (.propS P (fun p => semObsEq (B p) (pf.mkApp vf ⟨⟨p⟩⟩) (pf.mkApp vg ⟨⟨p⟩⟩))) hA hbody
      have heq : (∀ p : P, semObsEq (B p) (pf.mkApp vf ⟨⟨p⟩⟩) (pf.mkApp vg ⟨⟨p⟩⟩)) = semObsEq (.famST0 P B) vf vg := by
        rw [pf.obsEq_eq vf vg]; exact propext ⟨fun h x => h x.down.down, fun h p => h ⟨⟨p⟩⟩⟩
      exact denotes_eq_prop_val hres heq
    | famT0 ld _ hld _ cA B =>
      have hres := Denotes.piProp (nm := nm) (.propT0 ld hld cA (fun a => semObsEq (B a) (pf.mkApp vf ⟨a⟩) (pf.mkApp vg ⟨a⟩))) hA hbody
      have heq : (∀ a : cA.1, semObsEq (B a) (pf.mkApp vf ⟨a⟩) (pf.mkApp vg ⟨a⟩)) = semObsEq (.famT0 cA B) vf vg := by
        rw [pf.obsEq_eq vf vg]; exact propext ⟨fun h x => h x.down, fun h a => h ⟨a⟩⟩
      exact denotes_eq_prop_val hres heq
    | famSort0 ld _ hld _ B =>
      have hres := Denotes.piProp (nm := nm) (.propSort0 ld hld (fun c => semObsEq (B c) (pf.mkApp vf c) (pf.mkApp vg c))) hA hbody
      have heq : (∀ c : U0, semObsEq (B c) (pf.mkApp vf c) (pf.mkApp vg c)) = semObsEq (.famSort0 B) vf vg :=
        (pf.obsEq_eq vf vg).symm
      exact denotes_eq_prop_val hres heq
    | famULift01 ld _ hld _ cA B =>
      have hres := Denotes.piProp (nm := nm) (.propULift01 ld hld cA (fun a => semObsEq (B a) (pf.mkApp vf ⟨a⟩) (pf.mkApp vg ⟨a⟩))) hA hbody
      have heq : (∀ a : cA.1, semObsEq (B a) (pf.mkApp vf ⟨a⟩) (pf.mkApp vg ⟨a⟩)) = semObsEq (.famULift01 cA B) vf vg := by
        rw [pf.obsEq_eq vf vg]; exact propext ⟨fun h x => h x.down, fun h a => h ⟨a⟩⟩
      exact denotes_eq_prop_val hres heq

private theorem parRed_obsEqSigmaVal_aux {ρ nm fs ss A' B' p' q' Ssig}
    {vp vq : SemEl Ssig}
    (hns : (fs.isSProp && ss.isSProp) = false)
    (hSig : DenotesTy ρ (.sigma nm fs ss A' B') Ssig)
    (hp : Denotes ρ p' ⟨Ssig, vp⟩) (hq : Denotes ρ q' ⟨Ssig, vq⟩) :
    Denotes ρ (Term.obsEqSigmaValRHS fs ss A' B' p' q')
      ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨semObsEq Ssig vp vq⟩⟩ := by
  dsimp only [Term.obsEqSigmaValRHS]
  cases hSig with
  | sprop hP =>
    cases hP with
    | sigProp _ _ => simp [USort.isSProp] at hns
  | ty0 hT =>
    cases hT with
    | @sigT0S _ _ lf _ _ cA Q hlf hA hB =>
      cases vp with | up p0 => cases vq with | up q0 =>
      let sf := SigForm.ty0T0S cA Q
      have hres := Denotes.obsEq (s := .type lf) (S := .ty0 cA) hlf (.ty0 hA) (.fst sf hp) (.fst sf hq)
      have heq : semObsEq (.ty0 cA) ⟨p0.1⟩ ⟨q0.1⟩ =
          semObsEq (.ty0 ⟨PSigma Q, .sigT0S cA.2 Q⟩) ⟨p0⟩ ⟨q0⟩ :=
        propext
          ⟨fun h => congrArg ULift.up (Eq.mpr (val_sig_prop_eq p0 q0) (congrArg ULift.down h)),
           fun h => congrArg ULift.up (Eq.mp (val_sig_prop_eq p0 q0) (congrArg ULift.down h))⟩
      exact denotes_eq_prop_val hres heq
    | @sigST0 _ _ ls _ _ P cB hls hA hB =>
      cases vp with | up p0 => cases vq with | up q0 =>
      let sf := SigForm.ty0ST0 P cB
      have he1 : Denotes ρ (.obsEq .sprop A' (.fst p') (.fst q'))
          ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨semObsEq (.sprop P) ⟨⟨p0.1⟩⟩ ⟨⟨q0.1⟩⟩⟩⟩ :=
        .obsEq (s := .sprop) trivial (.sprop hA) (.fst sf hp) (.fst sf hq)
      have he2 : ∀ he : semObsEq (.sprop P) ⟨⟨p0.1⟩⟩ ⟨⟨q0.1⟩⟩,
          Denotes (extEnv ρ (.sprop (semObsEq (.sprop P) ⟨⟨p0.1⟩⟩ ⟨⟨q0.1⟩⟩)) ⟨⟨he⟩⟩)
            (.obsEq (.type ls) ((B'.subst 0 (.fst q')).shift 1 0)
              (.cast ls ((B'.subst 0 (.fst p')).shift 1 0) ((B'.subst 0 (.fst q')).shift 1 0)
                (Term.obsCongFam .sprop (.type ls) (A'.shift 1 0) (B'.shift 1 1)
                  ((Term.fst p').shift 1 0) ((Term.fst q').shift 1 0) (.var 0))
                ((Term.snd p').shift 1 0))
              ((Term.snd q').shift 1 0))
            ⟨.ty0 ⟨Prop, .sortSProp⟩,
             ⟨semObsEq (.ty0 (cB q0.1)) ⟨u0Cast (congrArg cB (show p0.1 = q0.1 from rfl)) p0.2⟩ ⟨q0.2⟩⟩⟩ := by
        intro he
        have htyEq := denotes_obsCongFam_ty0 (ρ := extEnv ρ (.sprop _) ⟨⟨he⟩⟩) (ds := .sprop)
          (.ty0S P (fun _ => ⟨Prop, .sortSProp⟩))
          (cB := fun x => cB x.down.down) (he := he) trivial hls
          (denotesTy_shift1 (.sprop hA))
          (fun x => denotes_shift1_cutoff1 (hB x.down.down))
          (denotes_shift1 (.fst sf hp)) (denotes_shift1 (.fst sf hq)) (Denotes.var (i := 0))
        have hb1 := denotes_shift1 (S0 := .sprop _) (x := ⟨⟨he⟩⟩) (denotes_subst0 (hB p0.1) (.fst sf hp))
        have hb2 := denotes_shift1 (S0 := .sprop _) (x := ⟨⟨he⟩⟩) (denotes_subst0 (hB q0.1) (.fst sf hq))
        have hc := Denotes.cast hls hb1 hb2 htyEq (denotes_shift1 (.snd sf hp))
        exact .obsEq (s := .type ls) (S := .ty0 (cB q0.1)) hls (.ty0 hb2) hc (denotes_shift1 (.snd sf hq))
      have hres := Denotes.sigProp (nm := "e") he1 he2
      have heq : (∃ _ : semObsEq (.sprop P) ⟨⟨p0.1⟩⟩ ⟨⟨q0.1⟩⟩,
          semObsEq (.ty0 (cB q0.1)) ⟨u0Cast (congrArg cB (show p0.1 = q0.1 from rfl)) p0.2⟩ ⟨q0.2⟩) =
          semObsEq (.ty0 ⟨PSigma (fun p => (cB p).1), .sigST0 P (fun p => (cB p).2)⟩) ⟨p0⟩ ⟨q0⟩ := by
        cases p0; cases q0
        exact propext
          ⟨fun ⟨_, h⟩ => by dsimp [semObsEq, u0Cast] at h ⊢; cases h; rfl,
           fun h => by dsimp [semObsEq, u0Cast] at h ⊢; cases h; exact ⟨trivial, rfl⟩⟩
      exact denotes_eq_prop_val hres heq
    | @sigT0T0 _ _ lf ls _ _ cA cB hlf hls hA hB =>
      cases vp with | up p0 => cases vq with | up q0 =>
      let sf := SigForm.ty0T0T0 cA cB
      have he1 : Denotes ρ (.obsEq (.type lf) A' (.fst p') (.fst q'))
          ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨semObsEq (.ty0 cA) ⟨p0.1⟩ ⟨q0.1⟩⟩⟩ :=
        .obsEq (s := .type lf) hlf (.ty0 hA) (.fst sf hp) (.fst sf hq)
      have he2 : ∀ he : semObsEq (.ty0 cA) ⟨p0.1⟩ ⟨q0.1⟩,
          Denotes (extEnv ρ (.sprop (semObsEq (.ty0 cA) ⟨p0.1⟩ ⟨q0.1⟩)) ⟨⟨he⟩⟩)
            (.obsEq (.type ls) ((B'.subst 0 (.fst q')).shift 1 0)
              (.cast ls ((B'.subst 0 (.fst p')).shift 1 0) ((B'.subst 0 (.fst q')).shift 1 0)
                (Term.obsCongFam (.type lf) (.type ls) (A'.shift 1 0) (B'.shift 1 1)
                  ((Term.fst p').shift 1 0) ((Term.fst q').shift 1 0) (.var 0))
                ((Term.snd p').shift 1 0))
              ((Term.snd q').shift 1 0))
            ⟨.ty0 ⟨Prop, .sortSProp⟩,
             ⟨semObsEq (.ty0 (cB q0.1)) ⟨u0Cast (congrArg cB (congrArg ULift.down he)) p0.2⟩ ⟨q0.2⟩⟩⟩ := by
        intro he
        have htyEq := denotes_obsCongFam_ty0 (ρ := extEnv ρ (.sprop _) ⟨⟨he⟩⟩) (ds := .type lf)
          (.ty0T0 cA (fun _ => ⟨Prop, .sortSProp⟩))
          (cB := fun x => cB x.down) (he := he) hlf hls
          (denotesTy_shift1 (.ty0 hA))
          (fun x => denotes_shift1_cutoff1 (hB x.down))
          (denotes_shift1 (.fst sf hp)) (denotes_shift1 (.fst sf hq)) (Denotes.var (i := 0))
        have hb1 := denotes_shift1 (S0 := .sprop _) (x := ⟨⟨he⟩⟩) (denotes_subst0 (hB p0.1) (.fst sf hp))
        have hb2 := denotes_shift1 (S0 := .sprop _) (x := ⟨⟨he⟩⟩) (denotes_subst0 (hB q0.1) (.fst sf hq))
        have hc := Denotes.cast hls hb1 hb2 htyEq (denotes_shift1 (.snd sf hp))
        exact .obsEq (s := .type ls) (S := .ty0 (cB q0.1)) hls (.ty0 hb2) hc (denotes_shift1 (.snd sf hq))
      have hres := Denotes.sigProp (nm := "e") he1 he2
      have heq : (∃ he : semObsEq (.ty0 cA) ⟨p0.1⟩ ⟨q0.1⟩,
          semObsEq (.ty0 (cB q0.1)) ⟨u0Cast (congrArg cB (congrArg ULift.down he)) p0.2⟩ ⟨q0.2⟩) =
          semObsEq (.ty0 ⟨PSigma (fun a => (cB a).1), .sigT0T0 cA.2 (fun a => (cB a).2)⟩) ⟨p0⟩ ⟨q0⟩ :=
        propext
          ⟨fun ⟨he, h2⟩ => congrArg ULift.up (Eq.mpr (val_sig_t0t0_eq p0 q0) ⟨congrArg ULift.down he, congrArg ULift.down h2⟩),
           fun h => by
             obtain ⟨he, h2⟩ := Eq.mp (val_sig_t0t0_eq p0 q0) (congrArg ULift.down h)
             exact ⟨congrArg ULift.up he, congrArg ULift.up h2⟩⟩
      exact denotes_eq_prop_val hres heq

private theorem parRed_obsEqWVal_aux {ρ u A' B' a1' f1' a2' f2' cA cB}
    {va1 va2 : cA.1}
    {vf1 : (cB va1).1 → WType cA.1 (fun x => (cB x).1)}
    {vf2 : (cB va2).1 → WType cA.1 (fun x => (cB x).1)}
    (hu : level0 u = 0)
    (hA : Denotes ρ A' ⟨.sort0, cA⟩)
    (hB : Denotes ρ B' ⟨.famT0 cA (fun _ => .sort0), cB⟩)
    (ha1 : Denotes ρ a1' ⟨.ty0 cA, ⟨va1⟩⟩)
    (hf1 : Denotes ρ f1' ⟨.ty0 ⟨(cB va1).1 → WType cA.1 (fun x => (cB x).1),
      .piT0T0 (cB va1).2 (fun _ => .w0 cA.2 (fun x => (cB x).2))⟩, ⟨vf1⟩⟩)
    (ha2 : Denotes ρ a2' ⟨.ty0 cA, ⟨va2⟩⟩)
    (hf2 : Denotes ρ f2' ⟨.ty0 ⟨(cB va2).1 → WType cA.1 (fun x => (cB x).1),
      .piT0T0 (cB va2).2 (fun _ => .w0 cA.2 (fun x => (cB x).2))⟩, ⟨vf2⟩⟩) :
    Denotes ρ (Term.obsEqWValRHS u A' B' a1' f1' a2' f2')
      ⟨.ty0 ⟨Prop, .sortSProp⟩,
       ⟨semObsEq (.ty0 ⟨WType cA.1 (fun x => (cB x).1), .w0 cA.2 (fun x => (cB x).2)⟩)
         ⟨WType.sup va1 vf1⟩ ⟨WType.sup va2 vf2⟩⟩⟩ := by
  dsimp only [Term.obsEqWValRHS]
  let cW : U0 := ⟨WType cA.1 (fun x => (cB x).1), .w0 cA.2 (fun x => (cB x).2)⟩
  have heA : Denotes ρ (.obsEq (.type u) A' a1' a2')
      ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨semObsEq (.ty0 cA) ⟨va1⟩ ⟨va2⟩⟩⟩ :=
    .obsEq hu (.ty0 hA) ha1 ha2
  have hfEq : ∀ he : semObsEq (.ty0 cA) ⟨va1⟩ ⟨va2⟩,
      Denotes (extEnv ρ (.sprop (semObsEq (.ty0 cA) ⟨va1⟩ ⟨va2⟩)) ⟨⟨he⟩⟩)
        (.pi "b1" (.type u) .sprop (.app (B'.shift 1 0) (a1'.shift 1 0))
          (.obsEq (.type u) ((Term.wType u A' B').shift 2 0)
            (.app (f1'.shift 2 0) (.var 0))
            (.app (f2'.shift 2 0)
              (.cast u (.app (B'.shift 2 0) (a1'.shift 2 0)) (.app (B'.shift 2 0) (a2'.shift 2 0))
                ((Term.obsCongFam (.type u) (.type u) (A'.shift 1 0)
                    (.app (B'.shift 2 0) (.var 0)) (a1'.shift 1 0) (a2'.shift 1 0) (.var 0)).shift 1 0)
                (.var 0)))))
        ⟨.ty0 ⟨Prop, .sortSProp⟩,
         ⟨∀ b1 : (cB va1).1,
            semObsEq (.ty0 cW) ⟨vf1 b1⟩ ⟨vf2 (u0Cast (congrArg cB (congrArg ULift.down he)) b1)⟩⟩⟩ := by
    intro he
    have htyEq := denotes_obsCongFam_ty0 (ρ := extEnv ρ (.sprop _) ⟨⟨he⟩⟩) (ds := .type u)
      (.ty0T0 cA (fun _ => ⟨Prop, .sortSProp⟩))
      (cB := fun x => cB x.down) (he := he) hu hu
      (denotesTy_shift1 (.ty0 hA))
      (fun x => .app (.famT0 cA (fun _ => .sort0)) (denotes_shiftN 2 hB (fun _ => rfl)) (Denotes.var (i := 0)))
      (denotes_shift1 ha1) (denotes_shift1 ha2) (Denotes.var (i := 0))
    have hBa1 : DenotesTy (extEnv ρ (.sprop _) ⟨⟨he⟩⟩) (.app (B'.shift 1 0) (a1'.shift 1 0)) (.ty0 (cB va1)) :=
      .ty0 (.app (.famT0 cA (fun _ => .sort0)) (denotes_shift1 hB) (denotes_shift1 ha1))
    refine .piProp (.propT0 u hu (cB va1) _) hBa1 (fun b1 => ?_)
    have hW2 : DenotesTy (extEnv (extEnv ρ (.sprop _) ⟨⟨he⟩⟩) (.ty0 (cB va1)) b1)
        ((Term.wType u A' B').shift 2 0) (.ty0 cW) :=
      .ty0 (denotes_shiftN 2 (.wType hu hA hB) (fun _ => rfl))
    have hB2 := denotes_shiftN 2 hB (ρ' := extEnv (extEnv ρ (.sprop _) ⟨⟨he⟩⟩) (.ty0 (cB va1)) b1) (fun _ => rfl)
    have ha12 := denotes_shiftN 2 ha1 (ρ' := extEnv (extEnv ρ (.sprop _) ⟨⟨he⟩⟩) (.ty0 (cB va1)) b1) (fun _ => rfl)
    have ha22 := denotes_shiftN 2 ha2 (ρ' := extEnv (extEnv ρ (.sprop _) ⟨⟨he⟩⟩) (.ty0 (cB va1)) b1) (fun _ => rfl)
    have hcast : Denotes (extEnv (extEnv ρ (.sprop _) ⟨⟨he⟩⟩) (.ty0 (cB va1)) b1)
        (.cast u (.app (B'.shift 2 0) (a1'.shift 2 0)) (.app (B'.shift 2 0) (a2'.shift 2 0))
          ((Term.obsCongFam (.type u) (.type u) (A'.shift 1 0)
              (.app (B'.shift 2 0) (.var 0)) (a1'.shift 1 0) (a2'.shift 1 0) (.var 0)).shift 1 0)
          (.var 0))
        ⟨.ty0 (cB va2), ⟨u0Cast (congrArg cB (congrArg ULift.down he)) b1.down⟩⟩ :=
      .cast hu (.app (.famT0 cA (fun _ => .sort0)) hB2 ha12)
        (.app (.famT0 cA (fun _ => .sort0)) hB2 ha22) (denotes_shift1 htyEq) (Denotes.var (i := 0))
    exact .obsEq (s := .type u) hu hW2
      (.app (.ty0T0 (cB va1) (fun _ => cW)) (denotes_shiftN 2 hf1 (fun _ => rfl)) (Denotes.var (i := 0)))
      (.app (.ty0T0 (cB va2) (fun _ => cW)) (denotes_shiftN 2 hf2 (fun _ => rfl)) hcast)
  have hres := Denotes.sigProp (nm := "e") heA hfEq
  have heq : (∃ he : semObsEq (.ty0 cA) ⟨va1⟩ ⟨va2⟩,
      ∀ b1 : (cB va1).1,
        semObsEq (.ty0 cW) ⟨vf1 b1⟩ ⟨vf2 (u0Cast (congrArg cB (congrArg ULift.down he)) b1)⟩) =
      semObsEq (.ty0 cW) ⟨WType.sup va1 vf1⟩ ⟨WType.sup va2 vf2⟩ := by
    apply propext; constructor
    · rintro ⟨he, hf⟩
      have ha : va1 = va2 := congrArg ULift.down he
      subst ha
      have hfeq : vf1 = vf2 := funext fun b1 => congrArg ULift.down (hf b1)
      subst hfeq; rfl
    · intro h
      dsimp only [semObsEq] at h
      cases h
      exact ⟨rfl, fun _ => rfl⟩
  exact denotes_eq_prop_val hres heq

private theorem parRed_obsEqPiTyEq_aux {ρ n1 n2 ds1 cs1 ds2 cs2 A1' B1' A2' B2' c1 c2}
    (hd : ds1.decideEq ds2 = .equal) (hc : cs1.decideEq cs2 = .equal)
    (h1 : Denotes ρ (.pi n1 ds1 cs1 A1' B1') ⟨.sort0, c1⟩)
    (h2 : Denotes ρ (.pi n2 ds2 cs2 A2' B2') ⟨.sort0, c2⟩) :
    Denotes ρ (Term.obsEqPiTyRHS ds1 cs1 A1' B1' A2' B2')
      ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨c1 = c2⟩⟩ := by
  dsimp only [Term.obsEqPiTyRHS]
  cases h1 with
  | @piTy0S _ _ lc1 _ _ P1 cB1 hlc1 hA1 hB1 =>
    cases h2 with
    | @piTy0S _ _ lc2 _ _ P2 cB2 hlc2 hA2 hB2 =>
      have hlc1' : level0 (.succ lc1) = 1 := by change level0 lc1 + 1 = 1; omega
      have heA : Denotes ρ (.obsEq (.type .zero) (.sort .sprop) A2' A1')
          ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨semObsEq (.ty0 ⟨Prop, .sortSProp⟩) ⟨P2⟩ ⟨P1⟩⟩⟩ :=
        .obsEq (s := .type .zero) (S := .ty0 ⟨Prop, .sortSProp⟩) rfl (.ty0 .sortSProp) hA2 hA1
      have heB : ∀ he : semObsEq (.ty0 ⟨Prop, .sortSProp⟩) ⟨P2⟩ ⟨P1⟩,
          Denotes (extEnv ρ (.sprop (semObsEq (.ty0 ⟨Prop, .sortSProp⟩) ⟨P2⟩ ⟨P1⟩)) ⟨⟨he⟩⟩)
            (.pi "x2" .sprop .sprop (A2'.shift 1 0)
              (.obsEq (.type (.succ lc1)) (.sort (.type lc1))
                ((B1'.shift 2 1).subst 0 (Term.transportSort .sprop (A2'.shift 2 0) (A1'.shift 2 0) (.var 1) (.var 0)))
                (B2'.shift 1 1)))
            ⟨.ty0 ⟨Prop, .sortSProp⟩,
             ⟨∀ x2 : P2, cB1 (Eq.mp (congrArg ULift.down he) x2) = cB2 x2⟩⟩ := by
        intro he
        refine .piProp (nm := "x2") (.propS P2 _) (.sprop (denotes_shift1 hA2)) (fun x2 => ?_)
        have hPeq : P2 = P1 := congrArg ULift.down he
        have hx1 : Denotes (extEnv (extEnv ρ (.sprop _) ⟨⟨he⟩⟩) (.sprop P2) x2)
            (Term.transportSort .sprop (A2'.shift 2 0) (A1'.shift 2 0) (.var 1) (.var 0))
            ⟨.sprop P1, ⟨⟨hPeq ▸ x2.down.down⟩⟩⟩ :=
          denotes_transportSort_sprop (he := hPeq)
            (denotes_eq_sprop_val (Denotes.var (i := 1))
              (propext ⟨fun h => congrArg ULift.down h, fun h => congrArg ULift.up h⟩))
            (Denotes.var (i := 0))
        have hB1s : Denotes (extEnv (extEnv ρ (.sprop _) ⟨⟨he⟩⟩) (.sprop P2) x2)
            ((B1'.shift 2 1).subst 0 (Term.transportSort .sprop (A2'.shift 2 0) (A1'.shift 2 0) (.var 1) (.var 0)))
            ⟨.sort0, cB1 (hPeq ▸ x2.down.down)⟩ :=
          denotes_subst0 (denotes_shift2_cutoff1 (hB1 (hPeq ▸ x2.down.down))) hx1
        have hB2s : Denotes (extEnv (extEnv ρ (.sprop _) ⟨⟨he⟩⟩) (.sprop P2) x2)
            (B2'.shift 1 1) ⟨.sort0, cB2 x2.down.down⟩ :=
          denotes_shift1_cutoff1 (hB2 x2.down.down)
        exact .obsEq (s := .type (.succ lc1)) (S := .sort0) hlc1' (.sort0 hlc1) hB1s hB2s
      have hres := Denotes.sigProp (nm := "e") heA heB
      have heq : (∃ he : semObsEq (.ty0 ⟨Prop, .sortSProp⟩) ⟨P2⟩ ⟨P1⟩,
          ∀ x2 : P2, cB1 (Eq.mp (congrArg ULift.down he) x2) = cB2 x2) =
          ((⟨∀ p : P1, (cB1 p).1, .piST0 P1 (fun p => (cB1 p).2)⟩ : U0) =
           ⟨∀ p : P2, (cB2 p).1, .piST0 P2 (fun p => (cB2 p).2)⟩) := by
        rw [u0_piST0_eq]
        exact propext
          ⟨fun ⟨he, hb⟩ => ⟨congrArg ULift.down he, hb⟩,
           fun ⟨he, hb⟩ => ⟨congrArg ULift.up he, hb⟩⟩
      exact denotes_eq_prop_val hres heq
    | piTy0T0 _ _ _ _ => simp [USort.decideEq] at hd
  | @piTy0T0 _ _ ld1 lc1 _ _ cA1 cB1 hld1 hlc1 hA1 hB1 =>
    cases h2 with
    | piTy0S _ _ _ => simp [USort.decideEq] at hd
    | @piTy0T0 _ _ ld2 lc2 _ _ cA2 cB2 hld2 hlc2 hA2 hB2 =>
      let _ := hc
      have hld1' : level0 (.succ ld1) = 1 := by change level0 ld1 + 1 = 1; omega
      have hlc1' : level0 (.succ lc1) = 1 := by change level0 lc1 + 1 = 1; omega
      have heA : Denotes ρ (.obsEq (.type (.succ ld1)) (.sort (.type ld1)) A2' A1')
          ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨cA2 = cA1⟩⟩ :=
        .obsEq (s := .type (.succ ld1)) (S := .sort0) hld1' (.sort0 hld1) hA2 hA1
      have heB : ∀ he : cA2 = cA1,
          Denotes (extEnv ρ (.sprop (cA2 = cA1)) ⟨⟨he⟩⟩)
            (.pi "x2" (.type ld1) .sprop (A2'.shift 1 0)
              (.obsEq (.type (.succ lc1)) (.sort (.type lc1))
                ((B1'.shift 2 1).subst 0 (.cast ld1 (A2'.shift 2 0) (A1'.shift 2 0) (.var 1) (.var 0)))
                (B2'.shift 1 1)))
            ⟨.ty0 ⟨Prop, .sortSProp⟩,
             ⟨∀ x2 : cA2.1, cB1 (u0Cast he x2) = cB2 x2⟩⟩ := by
        intro he
        refine .piProp (nm := "x2") (.propT0 ld1 hld1 cA2 _) (.ty0 (denotes_shift1 hA2)) (fun x2 => ?_)
        have hx1 : Denotes (extEnv (extEnv ρ (.sprop _) ⟨⟨he⟩⟩) (.ty0 cA2) x2)
            (.cast ld1 (A2'.shift 2 0) (A1'.shift 2 0) (.var 1) (.var 0))
            ⟨.ty0 cA1, ⟨u0Cast he x2.down⟩⟩ :=
          .cast hld1 (denotes_shiftN 2 hA2 (fun _ => rfl)) (denotes_shiftN 2 hA1 (fun _ => rfl))
            (Denotes.var (i := 1)) (Denotes.var (i := 0))
        have hB1s : Denotes (extEnv (extEnv ρ (.sprop _) ⟨⟨he⟩⟩) (.ty0 cA2) x2)
            ((B1'.shift 2 1).subst 0 (.cast ld1 (A2'.shift 2 0) (A1'.shift 2 0) (.var 1) (.var 0)))
            ⟨.sort0, cB1 (u0Cast he x2.down)⟩ :=
          denotes_subst0 (denotes_shift2_cutoff1 (hB1 (u0Cast he x2.down))) hx1
        have hB2s : Denotes (extEnv (extEnv ρ (.sprop _) ⟨⟨he⟩⟩) (.ty0 cA2) x2)
            (B2'.shift 1 1) ⟨.sort0, cB2 x2.down⟩ :=
          denotes_shift1_cutoff1 (hB2 x2.down)
        exact .obsEq (s := .type (.succ lc1)) (S := .sort0) hlc1' (.sort0 hlc1) hB1s hB2s
      have hres := Denotes.sigProp (nm := "e") heA heB
      exact denotes_eq_prop_val hres (u0_piT0T0_eq cA1.2 cA2.2 (fun a => (cB1 a).2) (fun a => (cB2 a).2)).symm

private theorem parRed_obsEqSigmaTyEq_aux {ρ n1 n2 fs1 ss1 fs2 ss2 A1' B1' A2' B2' c1 c2}
    (hf : fs1.decideEq fs2 = .equal) (hs : ss1.decideEq ss2 = .equal)
    (h1 : Denotes ρ (.sigma n1 fs1 ss1 A1' B1') ⟨.sort0, c1⟩)
    (h2 : Denotes ρ (.sigma n2 fs2 ss2 A2' B2') ⟨.sort0, c2⟩) :
    Denotes ρ (Term.obsEqSigmaTyRHS fs1 ss1 A1' B1' A2' B2')
      ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨c1 = c2⟩⟩ := by
  dsimp only [Term.obsEqSigmaTyRHS]
  cases h1 with
  | @sigT0S _ _ lf1 _ _ cA1 Q1 hlf1 hA1 hB1 =>
    cases h2 with
    | @sigT0S _ _ lf2 _ _ cA2 Q2 hlf2 hA2 hB2 =>
      let _ := hs
      have hlf1' : level0 (.succ lf1) = 1 := by change level0 lf1 + 1 = 1; omega
      have heA : Denotes ρ (.obsEq (.type (.succ lf1)) (.sort (.type lf1)) A1' A2')
          ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨cA1 = cA2⟩⟩ :=
        .obsEq (s := .type (.succ lf1)) (S := .sort0) hlf1' (.sort0 hlf1) hA1 hA2
      have heB : ∀ he : cA1 = cA2,
          Denotes (extEnv ρ (.sprop (cA1 = cA2)) ⟨⟨he⟩⟩)
            (.pi "x1" (.type lf1) .sprop (A1'.shift 1 0)
              (.obsEq (.type .zero) (.sort .sprop)
                (B1'.shift 1 1)
                ((B2'.shift 2 1).subst 0 (.cast lf1 (A1'.shift 2 0) (A2'.shift 2 0) (.var 1) (.var 0)))))
            ⟨.ty0 ⟨Prop, .sortSProp⟩,
             ⟨∀ x1 : cA1.1, semObsEq (.ty0 ⟨Prop, .sortSProp⟩) ⟨Q1 x1⟩ ⟨Q2 (u0Cast he x1)⟩⟩⟩ := by
        intro he
        refine .piProp (nm := "x1") (.propT0 lf1 hlf1 cA1 _) (.ty0 (denotes_shift1 hA1)) (fun x1 => ?_)
        have hx2 : Denotes (extEnv (extEnv ρ (.sprop _) ⟨⟨he⟩⟩) (.ty0 cA1) x1)
            (.cast lf1 (A1'.shift 2 0) (A2'.shift 2 0) (.var 1) (.var 0))
            ⟨.ty0 cA2, ⟨u0Cast he x1.down⟩⟩ :=
          .cast hlf1 (denotes_shiftN 2 hA1 (fun _ => rfl)) (denotes_shiftN 2 hA2 (fun _ => rfl))
            (Denotes.var (i := 1)) (Denotes.var (i := 0))
        exact .obsEq (s := .type .zero) (S := .ty0 ⟨Prop, .sortSProp⟩) rfl (.ty0 .sortSProp)
          (denotes_shift1_cutoff1 (hB1 x1.down))
          (denotes_subst0 (denotes_shift2_cutoff1 (hB2 (u0Cast he x1.down))) hx2)
      have hres := Denotes.sigProp (nm := "e") heA heB
      have heq : (∃ he : cA1 = cA2, ∀ x1 : cA1.1,
          semObsEq (.ty0 ⟨Prop, .sortSProp⟩) ⟨Q1 x1⟩ ⟨Q2 (u0Cast he x1)⟩) =
          ((⟨PSigma Q1, .sigT0S cA1.2 Q1⟩ : U0) = ⟨PSigma Q2, .sigT0S cA2.2 Q2⟩) := by
        rw [u0_sigT0S_eq]
        exact propext
          ⟨fun ⟨he, hb⟩ => ⟨he, fun x1 => congrArg ULift.down (hb x1)⟩,
           fun ⟨he, hb⟩ => ⟨he, fun x1 => congrArg ULift.up (hb x1)⟩⟩
      exact denotes_eq_prop_val hres heq
    | sigST0 _ _ _ => simp [USort.decideEq] at hf
    | sigT0T0 _ _ _ _ => simp [USort.decideEq] at hs
  | @sigST0 _ _ ls1 _ _ P1 cB1 hls1 hA1 hB1 =>
    cases h2 with
    | sigT0S _ _ _ => simp [USort.decideEq] at hf
    | @sigST0 _ _ ls2 _ _ P2 cB2 hls2 hA2 hB2 =>
      let _ := hs
      have hls1' : level0 (.succ ls1) = 1 := by change level0 ls1 + 1 = 1; omega
      have heA : Denotes ρ (.obsEq (.type .zero) (.sort .sprop) A1' A2')
          ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨semObsEq (.ty0 ⟨Prop, .sortSProp⟩) ⟨P1⟩ ⟨P2⟩⟩⟩ :=
        .obsEq (s := .type .zero) (S := .ty0 ⟨Prop, .sortSProp⟩) rfl (.ty0 .sortSProp) hA1 hA2
      have heB : ∀ he : semObsEq (.ty0 ⟨Prop, .sortSProp⟩) ⟨P1⟩ ⟨P2⟩,
          Denotes (extEnv ρ (.sprop (semObsEq (.ty0 ⟨Prop, .sortSProp⟩) ⟨P1⟩ ⟨P2⟩)) ⟨⟨he⟩⟩)
            (.pi "x1" .sprop .sprop (A1'.shift 1 0)
              (.obsEq (.type (.succ ls1)) (.sort (.type ls1))
                (B1'.shift 1 1)
                ((B2'.shift 2 1).subst 0 (Term.transportSort .sprop (A1'.shift 2 0) (A2'.shift 2 0) (.var 1) (.var 0)))))
            ⟨.ty0 ⟨Prop, .sortSProp⟩,
             ⟨∀ x1 : P1, cB1 x1 = cB2 (Eq.mp (congrArg ULift.down he) x1)⟩⟩ := by
        intro he
        refine .piProp (nm := "x1") (.propS P1 _) (.sprop (denotes_shift1 hA1)) (fun x1 => ?_)
        have hPeq : P1 = P2 := congrArg ULift.down he
        have hx2 : Denotes (extEnv (extEnv ρ (.sprop _) ⟨⟨he⟩⟩) (.sprop P1) x1)
            (Term.transportSort .sprop (A1'.shift 2 0) (A2'.shift 2 0) (.var 1) (.var 0))
            ⟨.sprop P2, ⟨⟨hPeq ▸ x1.down.down⟩⟩⟩ :=
          denotes_transportSort_sprop (he := hPeq)
            (denotes_eq_sprop_val (Denotes.var (i := 1))
              (propext ⟨fun h => congrArg ULift.down h, fun h => congrArg ULift.up h⟩))
            (Denotes.var (i := 0))
        exact .obsEq (s := .type (.succ ls1)) (S := .sort0) hls1' (.sort0 hls1)
          (denotes_shift1_cutoff1 (hB1 x1.down.down))
          (denotes_subst0 (denotes_shift2_cutoff1 (hB2 (hPeq ▸ x1.down.down))) hx2)
      have hres := Denotes.sigProp (nm := "e") heA heB
      have heq : (∃ he : semObsEq (.ty0 ⟨Prop, .sortSProp⟩) ⟨P1⟩ ⟨P2⟩,
          ∀ x1 : P1, cB1 x1 = cB2 (Eq.mp (congrArg ULift.down he) x1)) =
          ((⟨PSigma (fun p => (cB1 p).1), .sigST0 P1 (fun p => (cB1 p).2)⟩ : U0) =
           ⟨PSigma (fun p => (cB2 p).1), .sigST0 P2 (fun p => (cB2 p).2)⟩) := by
        rw [u0_sigST0_eq]
        exact propext
          ⟨fun ⟨he, hb⟩ => ⟨congrArg ULift.down he, hb⟩,
           fun ⟨he, hb⟩ => ⟨congrArg ULift.up he, hb⟩⟩
      exact denotes_eq_prop_val hres heq
    | sigT0T0 _ _ _ _ => simp [USort.decideEq] at hf
  | @sigT0T0 _ _ lf1 ls1 _ _ cA1 cB1 hlf1 hls1 hA1 hB1 =>
    cases h2 with
    | sigT0S _ _ _ => simp [USort.decideEq] at hs
    | sigST0 _ _ _ => simp [USort.decideEq] at hf
    | @sigT0T0 _ _ lf2 ls2 _ _ cA2 cB2 hlf2 hls2 hA2 hB2 =>
      let _ := hf; let _ := hs
      have hlf1' : level0 (.succ lf1) = 1 := by change level0 lf1 + 1 = 1; omega
      have hls1' : level0 (.succ ls1) = 1 := by change level0 ls1 + 1 = 1; omega
      have heA : Denotes ρ (.obsEq (.type (.succ lf1)) (.sort (.type lf1)) A1' A2')
          ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨cA1 = cA2⟩⟩ :=
        .obsEq (s := .type (.succ lf1)) (S := .sort0) hlf1' (.sort0 hlf1) hA1 hA2
      have heB : ∀ he : cA1 = cA2,
          Denotes (extEnv ρ (.sprop (cA1 = cA2)) ⟨⟨he⟩⟩)
            (.pi "x1" (.type lf1) .sprop (A1'.shift 1 0)
              (.obsEq (.type (.succ ls1)) (.sort (.type ls1))
                (B1'.shift 1 1)
                ((B2'.shift 2 1).subst 0 (.cast lf1 (A1'.shift 2 0) (A2'.shift 2 0) (.var 1) (.var 0)))))
            ⟨.ty0 ⟨Prop, .sortSProp⟩,
             ⟨∀ x1 : cA1.1, cB1 x1 = cB2 (u0Cast he x1)⟩⟩ := by
        intro he
        refine .piProp (nm := "x1") (.propT0 lf1 hlf1 cA1 _) (.ty0 (denotes_shift1 hA1)) (fun x1 => ?_)
        have hx2 : Denotes (extEnv (extEnv ρ (.sprop _) ⟨⟨he⟩⟩) (.ty0 cA1) x1)
            (.cast lf1 (A1'.shift 2 0) (A2'.shift 2 0) (.var 1) (.var 0))
            ⟨.ty0 cA2, ⟨u0Cast he x1.down⟩⟩ :=
          .cast hlf1 (denotes_shiftN 2 hA1 (fun _ => rfl)) (denotes_shiftN 2 hA2 (fun _ => rfl))
            (Denotes.var (i := 1)) (Denotes.var (i := 0))
        exact .obsEq (s := .type (.succ ls1)) (S := .sort0) hls1' (.sort0 hls1)
          (denotes_shift1_cutoff1 (hB1 x1.down))
          (denotes_subst0 (denotes_shift2_cutoff1 (hB2 (u0Cast he x1.down))) hx2)
      have hres := Denotes.sigProp (nm := "e") heA heB
      exact denotes_eq_prop_val hres (u0_sigT0T0_eq cA1.2 cA2.2 (fun a => (cB1 a).2) (fun a => (cB2 a).2)).symm

private theorem parRed_obsEqWTyEq_aux {ρ u1 A1' B1' A2' B2' cA1 cB1 cA2 cB2}
    (hu1 : level0 u1 = 0)
    (hA1 : Denotes ρ A1' ⟨.sort0, cA1⟩) (hB1 : Denotes ρ B1' ⟨.famT0 cA1 (fun _ => .sort0), cB1⟩)
    (hA2 : Denotes ρ A2' ⟨.sort0, cA2⟩) (hB2 : Denotes ρ B2' ⟨.famT0 cA2 (fun _ => .sort0), cB2⟩) :
    Denotes ρ (Term.obsEqWTyRHS u1 A1' B1' A2' B2')
      ⟨.ty0 ⟨Prop, .sortSProp⟩,
       ⟨(⟨WType cA1.1 (fun a => (cB1 a).1), .w0 cA1.2 (fun a => (cB1 a).2)⟩ : U0) =
        ⟨WType cA2.1 (fun a => (cB2 a).1), .w0 cA2.2 (fun a => (cB2 a).2)⟩⟩⟩ := by
  dsimp only [Term.obsEqWTyRHS]
  have hu1' : level0 (.succ u1) = 1 := by change level0 u1 + 1 = 1; omega
  have heA : Denotes ρ (.obsEq (.type (.succ u1)) (.sort (.type u1)) A1' A2')
      ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨cA1 = cA2⟩⟩ :=
    .obsEq (s := .type (.succ u1)) (S := .sort0) hu1' (.sort0 hu1) hA1 hA2
  have heB : ∀ he : cA1 = cA2,
      Denotes (extEnv ρ (.sprop (cA1 = cA2)) ⟨⟨he⟩⟩)
        (.pi "a1" (.type u1) .sprop (A1'.shift 1 0)
          (.obsEq (.type (.succ u1)) (.sort (.type u1))
            (.app (B2'.shift 2 0) (.cast u1 (A1'.shift 2 0) (A2'.shift 2 0) (.var 1) (.var 0)))
            (.app (B1'.shift 2 0) (.var 0))))
        ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨∀ a1 : cA1.1, cB2 (u0Cast he a1) = cB1 a1⟩⟩ := by
    intro he
    refine .piProp (nm := "a1") (.propT0 u1 hu1 cA1 _) (.ty0 (denotes_shift1 hA1)) (fun a1 => ?_)
    have ha2 : Denotes (extEnv (extEnv ρ (.sprop _) ⟨⟨he⟩⟩) (.ty0 cA1) a1)
        (.cast u1 (A1'.shift 2 0) (A2'.shift 2 0) (.var 1) (.var 0))
        ⟨.ty0 cA2, ⟨u0Cast he a1.down⟩⟩ :=
      .cast hu1 (denotes_shiftN 2 hA1 (fun _ => rfl)) (denotes_shiftN 2 hA2 (fun _ => rfl))
        (Denotes.var (i := 1)) (Denotes.var (i := 0))
    exact .obsEq (s := .type (.succ u1)) (S := .sort0) hu1' (.sort0 hu1)
      (.app (.famT0 cA2 (fun _ => .sort0)) (denotes_shiftN 2 hB2 (fun _ => rfl)) ha2)
      (.app (.famT0 cA1 (fun _ => .sort0)) (denotes_shiftN 2 hB1 (fun _ => rfl)) (Denotes.var (i := 0)))
  have hres := Denotes.sigProp (nm := "e") heA heB
  exact denotes_eq_prop_val hres (u0_w0_eq cA1.2 cA2.2 (fun a => (cB1 a).2) (fun a => (cB2 a).2)).symm

private theorem parRed_obsEqQuotTyEq_aux {ρ u1 A1' R1' A2' R2' cA1 cA2}
    {vR1 : cA1.1 → cA1.1 → Prop} {vR2 : cA2.1 → cA2.1 → Prop}
    {hE1 : Equivalence vR1} {hE2 : Equivalence vR2}
    (hu1 : level0 u1 = 0)
    (hA1 : Denotes ρ A1' ⟨.sort0, cA1⟩)
    (hR1 : Denotes ρ R1' ⟨.ty0 ⟨cA1.1 → cA1.1 → Prop,
      .piT0T0 cA1.2 (fun _ => .piT0T0 cA1.2 (fun _ => .sortSProp))⟩, ⟨vR1⟩⟩)
    (hA2 : Denotes ρ A2' ⟨.sort0, cA2⟩)
    (hR2 : Denotes ρ R2' ⟨.ty0 ⟨cA2.1 → cA2.1 → Prop,
      .piT0T0 cA2.2 (fun _ => .piT0T0 cA2.2 (fun _ => .sortSProp))⟩, ⟨vR2⟩⟩) :
    Denotes ρ (Term.obsEqQuotTyRHS u1 A1' R1' A2' R2')
      ⟨.ty0 ⟨Prop, .sortSProp⟩,
       ⟨(⟨Quot vR1, .quot0 cA1.2 vR1 hE1⟩ : U0) = ⟨Quot vR2, .quot0 cA2.2 vR2 hE2⟩⟩⟩ := by
  dsimp only [Term.obsEqQuotTyRHS]
  have hu1' : level0 (.succ u1) = 1 := by change level0 u1 + 1 = 1; omega
  have heA : Denotes ρ (.obsEq (.type (.succ u1)) (.sort (.type u1)) A1' A2')
      ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨cA1 = cA2⟩⟩ :=
    .obsEq (s := .type (.succ u1)) (S := .sort0) hu1' (.sort0 hu1) hA1 hA2
  have heR : ∀ he : cA1 = cA2,
      Denotes (extEnv ρ (.sprop (cA1 = cA2)) ⟨⟨he⟩⟩)
        (.pi "x1" (.type u1) .sprop (A1'.shift 1 0)
          (.pi "y1" (.type u1) .sprop (A1'.shift 2 0)
            (.obsEq (.type .zero) (.sort .sprop)
              (.app (.app (R1'.shift 3 0) (.var 1)) (.var 0))
              (.app (.app (R2'.shift 3 0)
                (.cast u1 (A1'.shift 3 0) (A2'.shift 3 0) (.var 2) (.var 1)))
                (.cast u1 (A1'.shift 3 0) (A2'.shift 3 0) (.var 2) (.var 0))))))
        ⟨.ty0 ⟨Prop, .sortSProp⟩,
         ⟨∀ x1 y1 : cA1.1, semObsEq (.ty0 ⟨Prop, .sortSProp⟩) ⟨vR1 x1 y1⟩ ⟨vR2 (u0Cast he x1) (u0Cast he y1)⟩⟩⟩ := by
    intro he
    refine .piProp (nm := "x1") (.propT0 u1 hu1 cA1 _) (.ty0 (denotes_shift1 hA1)) (fun x1 => ?_)
    refine .piProp (nm := "y1") (.propT0 u1 hu1 cA1 _)
      (.ty0 (denotes_shiftN 2 hA1 (fun _ => rfl))) (fun y1 => ?_)
    have hx2 : Denotes (extEnv (extEnv (extEnv ρ (.sprop _) ⟨⟨he⟩⟩) (.ty0 cA1) x1) (.ty0 cA1) y1)
        (.cast u1 (A1'.shift 3 0) (A2'.shift 3 0) (.var 2) (.var 1))
        ⟨.ty0 cA2, ⟨u0Cast he x1.down⟩⟩ :=
      .cast hu1 (denotes_shiftN 3 hA1 (fun _ => rfl)) (denotes_shiftN 3 hA2 (fun _ => rfl))
        (Denotes.var (i := 2)) (Denotes.var (i := 1))
    have hy2 : Denotes (extEnv (extEnv (extEnv ρ (.sprop _) ⟨⟨he⟩⟩) (.ty0 cA1) x1) (.ty0 cA1) y1)
        (.cast u1 (A1'.shift 3 0) (A2'.shift 3 0) (.var 2) (.var 0))
        ⟨.ty0 cA2, ⟨u0Cast he y1.down⟩⟩ :=
      .cast hu1 (denotes_shiftN 3 hA1 (fun _ => rfl)) (denotes_shiftN 3 hA2 (fun _ => rfl))
        (Denotes.var (i := 2)) (Denotes.var (i := 0))
    let pfR1a := PiForm.ty0T0 cA1 (fun _ => ⟨cA1.1 → Prop, .piT0T0 cA1.2 (fun _ => .sortSProp)⟩)
    let pfR1b := PiForm.ty0T0 cA1 (fun _ => ⟨Prop, .sortSProp⟩)
    let pfR2a := PiForm.ty0T0 cA2 (fun _ => ⟨cA2.1 → Prop, .piT0T0 cA2.2 (fun _ => .sortSProp)⟩)
    let pfR2b := PiForm.ty0T0 cA2 (fun _ => ⟨Prop, .sortSProp⟩)
    exact .obsEq (s := .type .zero) (S := .ty0 ⟨Prop, .sortSProp⟩) rfl (.ty0 .sortSProp)
      (.app pfR1b (.app pfR1a (denotes_shiftN 3 hR1 (fun _ => rfl)) (Denotes.var (i := 1))) (Denotes.var (i := 0)))
      (.app pfR2b (.app pfR2a (denotes_shiftN 3 hR2 (fun _ => rfl)) hx2) hy2)
  have hres := Denotes.sigProp (nm := "e") heA heR
  have heq : (∃ he : cA1 = cA2, ∀ x1 y1 : cA1.1,
      semObsEq (.ty0 ⟨Prop, .sortSProp⟩) ⟨vR1 x1 y1⟩ ⟨vR2 (u0Cast he x1) (u0Cast he y1)⟩) =
      ((⟨Quot vR1, .quot0 cA1.2 vR1 hE1⟩ : U0) = ⟨Quot vR2, .quot0 cA2.2 vR2 hE2⟩) := by
    rw [u0_quot0_eq]
    exact propext
      ⟨fun ⟨he, hr⟩ => ⟨he, fun x y => congrArg ULift.down (hr x y)⟩,
       fun ⟨he, hr⟩ => ⟨he, fun x y => congrArg ULift.up (hr x y)⟩⟩
  exact denotes_eq_prop_val hres heq

private theorem code0_tag_of_typeHeadTag {ρ A t cA}
    (ht : Term.typeHeadTag? A = some t) (hA : Denotes ρ A ⟨.sort0, cA⟩) :
    match t with
    | .sort  => cA.2.tag = 0
    | .unit  => cA.2.tag = 1
    | .empty => cA.2.tag = 2
    | .bool  => cA.2.tag = 3
    | .ulift => cA.2.tag = 4
    | .pi    => cA.2.tag = 5 ∨ cA.2.tag = 6
    | .sigma => cA.2.tag = 7 ∨ cA.2.tag = 8 ∨ cA.2.tag = 9
    | .wType => cA.2.tag = 10
    | .quot  => cA.2.tag = 11 := by
  cases A <;> simp [Term.typeHeadTag?] at ht <;> subst ht
  · cases hA; rfl
  · cases hA; rfl
  · cases hA with | piTy0S _ _ _ => exact Or.inl rfl | piTy0T0 _ _ _ _ => exact Or.inr rfl
  · cases hA with
    | sigT0S _ _ _ => exact Or.inl rfl
    | sigST0 _ _ _ => exact Or.inr (Or.inl rfl)
    | sigT0T0 _ _ _ _ => exact Or.inr (Or.inr rfl)
  · cases hA; rfl
  · cases hA; rfl
  · cases hA; rfl
  · cases hA; rfl
  · cases hA; rfl

private theorem u0_ne_of_typeHeadTag {ρ A B t1 t2 cA cB}
    (h1 : Term.typeHeadTag? A = some t1) (h2 : Term.typeHeadTag? B = some t2) (hne : t1 ≠ t2)
    (hA : Denotes ρ A ⟨.sort0, cA⟩) (hB : Denotes ρ B ⟨.sort0, cB⟩) : cA ≠ cB := by
  have ht1 := code0_tag_of_typeHeadTag h1 hA
  have ht2 := code0_tag_of_typeHeadTag h2 hB
  apply u0_ne_of_tag
  cases t1 <;> cases t2 <;> simp at hne ht1 ht2 ⊢ <;> omega

private theorem parRed_castPi_aux {ρ n1 n2 ds1 cs1 ds2 cs2 A1' B1' A2' B2' e' f' c1 c2}
    {he : c1 = c2} {vf : c1.1}
    (hd : ds1.eqv ds2 = true) (hc : cs1.eqv cs2 = true)
    (h1 : Denotes ρ (.pi n1 ds1 cs1 A1' B1') ⟨.sort0, c1⟩)
    (h2 : Denotes ρ (.pi n2 ds2 cs2 A2' B2') ⟨.sort0, c2⟩)
    (heD : Denotes ρ e' ⟨.sprop (c1 = c2), ⟨⟨he⟩⟩⟩)
    (hf : Denotes ρ f' ⟨.ty0 c1, ⟨vf⟩⟩) :
    Denotes ρ (Term.castPiRHS n1 ds1 cs1 A1' B1' A2' B2' e' f') ⟨.ty0 c2, ⟨u0Cast he vf⟩⟩ := by
  dsimp only [Term.castPiRHS]
  cases h1 with
  | @piTy0S _ _ lc1 _ _ P1 cB1 hlc1 hA1 hB1 =>
    cases h2 with
    | @piTy0S _ _ lc2 _ _ P2 cB2 hlc2 hA2 hB2 =>
      let _ := hc
      have hp := Option.some.inj (congrArg U0.piST0Parts he)
      have hP : P1 = P2 := congrArg PSigma.fst hp; subst hP
      have hB : cB1 = cB2 := psigma_prop_snd_eq (show (⟨P1, cB1⟩ : PSigma (fun P : Prop => P → U0)) = ⟨P1, cB2⟩ from hp); subst hB
      dsimp only [u0Cast]
      have heSig : Denotes ρ e'
          ⟨.sprop (∃ h : P1 = P1, ∀ x2 : P1, cB1 (h ▸ x2) = cB1 x2), ⟨⟨⟨rfl, fun _ => rfl⟩⟩⟩⟩ :=
        denotes_eq_sprop_val heD (u0_piST0_eq P1 P1 (fun p => (cB1 p).2) (fun p => (cB1 p).2))
      let pf := PiForm.ty0S P1 cB1
      refine .lam pf (fun x => ⟨vf x.down.down⟩) (.sprop hA2) (fun x2 => ?_)
      have heFst : Denotes (extEnv ρ (.sprop P1) x2) (.fst (e'.shift 1 0)) ⟨.sprop (P1 = P1), ⟨⟨rfl⟩⟩⟩ :=
        .fst (.propSS (P1 = P1) (fun h => ∀ x : P1, cB1 (h ▸ x) = cB1 x)) (denotes_shift1 heSig)
      have hx1 : Denotes (extEnv ρ (.sprop P1) x2)
          (Term.transportSort .sprop (A2'.shift 1 0) (A1'.shift 1 0) (.fst (e'.shift 1 0)) (.var 0))
          ⟨.sprop P1, x2⟩ :=
        denotes_transportSort_sprop heFst (Denotes.var (i := 0))
      have hB1x := denotes_subst0 (denotes_shift1_cutoff1 (hB1 x2.down.down)) hx1
      have heSnd : Denotes (extEnv ρ (.sprop P1) x2) (.snd (e'.shift 1 0))
          ⟨.sprop (∀ x : P1, cB1 x = cB1 x), ⟨⟨fun _ => rfl⟩⟩⟩ :=
        .snd (.propSS (P1 = P1) (fun h => ∀ x : P1, cB1 (h ▸ x) = cB1 x)) (denotes_shift1 heSig)
      have heBx : Denotes (extEnv ρ (.sprop P1) x2) (.app (.snd (e'.shift 1 0)) (.var 0))
          ⟨.sprop (cB1 x2.down.down = cB1 x2.down.down), ⟨⟨rfl⟩⟩⟩ :=
        .app (.propS P1 (fun x => cB1 x = cB1 x)) heSnd (Denotes.var (i := 0))
      exact .cast hlc1 hB1x (hB2 x2.down.down) heBx
        (.app pf (denotes_shift1 hf) hx1)
    | piTy0T0 _ _ _ _ => simp [USort.eqv] at hd
  | @piTy0T0 _ _ ld1 lc1 _ _ cA1 cB1 hld1 hlc1 hA1 hB1 =>
    cases h2 with
    | piTy0S _ _ _ => simp [USort.eqv] at hd
    | @piTy0T0 _ _ ld2 lc2 _ _ cA2 cB2 hld2 hlc2 hA2 hB2 =>
      let _ := hc
      have hp := Option.some.inj (congrArg U0.piT0Parts he)
      have hA : cA1 = cA2 := congrArg Sigma.fst hp; subst hA
      have hB : cB1 = cB2 := sigma_snd_eq (show (⟨cA1, cB1⟩ : Σ c : U0, c.1 → U0) = ⟨cA1, cB2⟩ from hp); subst hB
      dsimp only [u0Cast]
      have heSig : Denotes ρ e'
          ⟨.sprop (∃ h : cA1 = cA1, ∀ x2 : cA1.1, cB1 (u0Cast h x2) = cB1 x2), ⟨⟨⟨rfl, fun _ => rfl⟩⟩⟩⟩ :=
        denotes_eq_sprop_val heD (u0_piT0T0_eq cA1.2 cA1.2 (fun a => (cB1 a).2) (fun a => (cB1 a).2))
      let pf := PiForm.ty0T0 cA1 cB1
      refine .lam pf (fun x => ⟨vf x.down⟩) (.ty0 hA2) (fun x2 => ?_)
      have heFst : Denotes (extEnv ρ (.ty0 cA1) x2) (.fst (e'.shift 1 0)) ⟨.sprop (cA1 = cA1), ⟨⟨rfl⟩⟩⟩ :=
        .fst (.propSS (cA1 = cA1) (fun h => ∀ x : cA1.1, cB1 (u0Cast h x) = cB1 x)) (denotes_shift1 heSig)
      have hx1 : Denotes (extEnv ρ (.ty0 cA1) x2)
          (.cast ld1 (A2'.shift 1 0) (A1'.shift 1 0) (.fst (e'.shift 1 0)) (.var 0))
          ⟨.ty0 cA1, x2⟩ :=
        .cast hld1 (denotes_shift1 hA2) (denotes_shift1 hA1) heFst (Denotes.var (i := 0))
      have hB1x := denotes_subst0 (denotes_shift1_cutoff1 (hB1 x2.down)) hx1
      have heSnd : Denotes (extEnv ρ (.ty0 cA1) x2) (.snd (e'.shift 1 0))
          ⟨.sprop (∀ x : cA1.1, cB1 x = cB1 x), ⟨⟨fun _ => rfl⟩⟩⟩ :=
        .snd (.propSS (cA1 = cA1) (fun h => ∀ x : cA1.1, cB1 (u0Cast h x) = cB1 x)) (denotes_shift1 heSig)
      have heBx : Denotes (extEnv ρ (.ty0 cA1) x2) (.app (.snd (e'.shift 1 0)) (.var 0))
          ⟨.sprop (cB1 x2.down = cB1 x2.down), ⟨⟨rfl⟩⟩⟩ :=
        .app (.propT0 cA1 (fun x => cB1 x = cB1 x)) heSnd (Denotes.var (i := 0))
      exact .cast hlc1 hB1x (hB2 x2.down) heBx (.app pf (denotes_shift1 hf) hx1)

private theorem parRed_castSigma_aux {ρ n1 n2 fs1 ss1 fs2 ss2 A1' B1' A2' B2' e' p' c1 c2}
    {he : c1 = c2} {vp : c1.1}
    (hf : fs1.eqv fs2 = true) (hs : ss1.eqv ss2 = true)
    (h1 : Denotes ρ (.sigma n1 fs1 ss1 A1' B1') ⟨.sort0, c1⟩)
    (h2 : Denotes ρ (.sigma n2 fs2 ss2 A2' B2') ⟨.sort0, c2⟩)
    (heD : Denotes ρ e' ⟨.sprop (c1 = c2), ⟨⟨he⟩⟩⟩)
    (hp : Denotes ρ p' ⟨.ty0 c1, ⟨vp⟩⟩) :
    Denotes ρ (Term.castSigmaRHS n1 fs1 ss1 A1' B1' A2' B2' e' p') ⟨.ty0 c2, ⟨u0Cast he vp⟩⟩ := by
  dsimp only [Term.castSigmaRHS]
  cases h1 with
  | @sigT0S _ _ lf1 _ _ cA1 Q1 hlf1 hA1 hB1 =>
    cases h2 with
    | @sigT0S _ _ lf2 _ _ cA2 Q2 hlf2 hA2 hB2 =>
      let _ := hs
      have hparts := Option.some.inj (congrArg U0.sigT0SParts he)
      have hA : cA1 = cA2 := congrArg Sigma.fst hparts; subst hA
      have hQ : Q1 = Q2 := sigma_snd_eq (show (⟨cA1, Q1⟩ : Σ c : U0, c.1 → Prop) = ⟨cA1, Q2⟩ from hparts); subst hQ
      dsimp only [u0Cast]
      have heSig : Denotes ρ e'
          ⟨.sprop (∃ h : cA1 = cA1, ∀ x : cA1.1, Q1 x = Q1 (u0Cast h x)), ⟨⟨⟨rfl, fun _ => rfl⟩⟩⟩⟩ :=
        denotes_eq_sprop_val heD (u0_sigT0S_eq cA1.2 cA1.2 Q1 Q1)
      let sf := SigForm.ty0T0S cA1 Q1
      have ha2 : Denotes ρ (.cast lf1 A1' A2' (.fst e') (.fst p')) ⟨.ty0 cA1, ⟨vp.1⟩⟩ :=
        .cast hlf1 hA1 hA2 (.fst (.propSS _ _) heSig) (.fst sf hp)
      have heBa : Denotes ρ (.app (.snd e') (.fst p')) ⟨.sprop (Q1 vp.1 = Q1 vp.1), ⟨⟨rfl⟩⟩⟩ :=
        .app (.propT0 cA1 (fun x => Q1 x = Q1 x)) (.snd (.propSS _ _) heSig) (.fst sf hp)
      have hb2 : Denotes ρ (Term.transportSort .sprop (B1'.subst 0 (.fst p'))
            (B2'.subst 0 (.cast lf1 A1' A2' (.fst e') (.fst p'))) (.app (.snd e') (.fst p')) (.snd p'))
          ⟨.sprop (Q1 vp.1), ⟨⟨vp.2⟩⟩⟩ :=
        denotes_transportSort_sprop (he := rfl) heBa (.snd sf hp)
      have hty : DenotesTy ρ (.sigma n1 (.type lf1) .sprop A2' B2') (.ty0 ⟨PSigma Q1, .sigT0S cA1.2 Q1⟩) :=
        .ty0 (.sigT0S hlf1 hA2 hB2)
      have hres := Denotes.pair sf hty ha2 hb2
      cases vp; exact hres
    | sigST0 _ _ _ => simp [USort.eqv] at hf
    | sigT0T0 _ _ _ _ => simp [USort.eqv] at hs
  | @sigST0 _ _ ls1 _ _ P1 cB1 hls1 hA1 hB1 =>
    cases h2 with
    | sigT0S _ _ _ => simp [USort.eqv] at hf
    | @sigST0 _ _ ls2 _ _ P2 cB2 hls2 hA2 hB2 =>
      let _ := hs
      have hparts := Option.some.inj (congrArg U0.sigST0Parts he)
      have hP : P1 = P2 := congrArg PSigma.fst hparts; subst hP
      have hB : cB1 = cB2 := psigma_prop_snd_eq (show (⟨P1, cB1⟩ : PSigma (fun P : Prop => P → U0)) = ⟨P1, cB2⟩ from hparts); subst hB
      dsimp only [u0Cast]
      have heSig : Denotes ρ e'
          ⟨.sprop (∃ h : P1 = P1, ∀ x : P1, cB1 x = cB1 (h ▸ x)), ⟨⟨⟨rfl, fun _ => rfl⟩⟩⟩⟩ :=
        denotes_eq_sprop_val heD (u0_sigST0_eq P1 P1 (fun p => (cB1 p).2) (fun p => (cB1 p).2))
      let sf := SigForm.ty0ST0 P1 cB1
      have ha2 : Denotes ρ (Term.transportSort .sprop A1' A2' (.fst e') (.fst p')) ⟨.sprop P1, ⟨⟨vp.1⟩⟩⟩ :=
        denotes_transportSort_sprop (.fst (.propSS _ _) heSig) (.fst sf hp)
      have heBa : Denotes ρ (.app (.snd e') (.fst p')) ⟨.sprop (cB1 vp.1 = cB1 vp.1), ⟨⟨rfl⟩⟩⟩ :=
        .app (.propS P1 (fun x => cB1 x = cB1 x)) (.snd (.propSS _ _) heSig) (.fst sf hp)
      have hb2 : Denotes ρ (.cast ls1 (B1'.subst 0 (.fst p')) (B2'.subst 0 _) (.app (.snd e') (.fst p')) (.snd p'))
          ⟨.ty0 (cB1 vp.1), ⟨vp.2⟩⟩ :=
        .cast hls1 (denotes_subst0 (hB1 vp.1) (.fst sf hp)) (denotes_subst0 (hB2 vp.1) ha2) heBa (.snd sf hp)
      have hty : DenotesTy ρ (.sigma n1 .sprop (.type ls1) A2' B2')
          (.ty0 ⟨PSigma (fun p => (cB1 p).1), .sigST0 P1 (fun p => (cB1 p).2)⟩) :=
        .ty0 (.sigST0 hls1 hA2 hB2)
      have hres := Denotes.pair sf hty ha2 hb2
      cases vp; exact hres
    | sigT0T0 _ _ _ _ => simp [USort.eqv] at hf
  | @sigT0T0 _ _ lf1 ls1 _ _ cA1 cB1 hlf1 hls1 hA1 hB1 =>
    cases h2 with
    | sigT0S _ _ _ => simp [USort.eqv] at hs
    | sigST0 _ _ _ => simp [USort.eqv] at hf
    | @sigT0T0 _ _ lf2 ls2 _ _ cA2 cB2 hlf2 hls2 hA2 hB2 =>
      let _ := hf; let _ := hs
      have hparts := Option.some.inj (congrArg U0.sigT0Parts he)
      have hA : cA1 = cA2 := congrArg Sigma.fst hparts; subst hA
      have hB : cB1 = cB2 := sigma_snd_eq (show (⟨cA1, cB1⟩ : Σ c : U0, c.1 → U0) = ⟨cA1, cB2⟩ from hparts); subst hB
      dsimp only [u0Cast]
      have heSig : Denotes ρ e'
          ⟨.sprop (∃ h : cA1 = cA1, ∀ x : cA1.1, cB1 x = cB1 (u0Cast h x)), ⟨⟨⟨rfl, fun _ => rfl⟩⟩⟩⟩ :=
        denotes_eq_sprop_val heD (u0_sigT0T0_eq cA1.2 cA1.2 (fun a => (cB1 a).2) (fun a => (cB1 a).2))
      let sf := SigForm.ty0T0T0 cA1 cB1
      have ha2 : Denotes ρ (.cast lf1 A1' A2' (.fst e') (.fst p')) ⟨.ty0 cA1, ⟨vp.1⟩⟩ :=
        .cast hlf1 hA1 hA2 (.fst (.propSS _ _) heSig) (.fst sf hp)
      have heBa : Denotes ρ (.app (.snd e') (.fst p')) ⟨.sprop (cB1 vp.1 = cB1 vp.1), ⟨⟨rfl⟩⟩⟩ :=
        .app (.propT0 cA1 (fun x => cB1 x = cB1 x)) (.snd (.propSS _ _) heSig) (.fst sf hp)
      have hb2 : Denotes ρ (.cast ls1 (B1'.subst 0 (.fst p')) (B2'.subst 0 _) (.app (.snd e') (.fst p')) (.snd p'))
          ⟨.ty0 (cB1 vp.1), ⟨vp.2⟩⟩ :=
        .cast hls1 (denotes_subst0 (hB1 vp.1) (.fst sf hp)) (denotes_subst0 (hB2 vp.1) ha2) heBa (.snd sf hp)
      have hty : DenotesTy ρ (.sigma n1 (.type lf1) (.type ls1) A2' B2')
          (.ty0 ⟨PSigma (fun a => (cB1 a).1), .sigT0T0 cA1.2 (fun a => (cB1 a).2)⟩) :=
        .ty0 (.sigT0T0 hlf1 hls1 hA2 hB2)
      have hres := Denotes.pair sf hty ha2 hb2
      cases vp; exact hres

private theorem parRed_castW_aux {ρ u u1 u2 A1' B1' A2' B2' e' a' f' cA1 cB1 cA2 cB2}
    {he : (⟨WType cA1.1 (fun a => (cB1 a).1), .w0 cA1.2 (fun a => (cB1 a).2)⟩ : U0) =
          ⟨WType cA2.1 (fun a => (cB2 a).1), .w0 cA2.2 (fun a => (cB2 a).2)⟩}
    {va : cA1.1} {vf : (cB1 va).1 → WType cA1.1 (fun a => (cB1 a).1)}
    (hu : level0 u = 0) (hu1 : level0 u1 = 0) (hu2 : level0 u2 = 0)
    (hA1 : Denotes ρ A1' ⟨.sort0, cA1⟩) (hB1 : Denotes ρ B1' ⟨.famT0 cA1 (fun _ => .sort0), cB1⟩)
    (hA2 : Denotes ρ A2' ⟨.sort0, cA2⟩) (hB2 : Denotes ρ B2' ⟨.famT0 cA2 (fun _ => .sort0), cB2⟩)
    (heD : Denotes ρ e' ⟨.sprop ((⟨WType cA1.1 (fun a => (cB1 a).1), .w0 cA1.2 (fun a => (cB1 a).2)⟩ : U0) =
      ⟨WType cA2.1 (fun a => (cB2 a).1), .w0 cA2.2 (fun a => (cB2 a).2)⟩), ⟨⟨he⟩⟩⟩)
    (ha : Denotes ρ a' ⟨.ty0 cA1, ⟨va⟩⟩)
    (hf : Denotes ρ f' ⟨.ty0 ⟨(cB1 va).1 → WType cA1.1 (fun a => (cB1 a).1),
      .piT0T0 (cB1 va).2 (fun _ => .w0 cA1.2 (fun a => (cB1 a).2))⟩, ⟨vf⟩⟩) :
    Denotes ρ (Term.castWRHS u u1 u2 A1' B1' A2' B2' e' a' f')
      ⟨.ty0 ⟨WType cA2.1 (fun a => (cB2 a).1), .w0 cA2.2 (fun a => (cB2 a).2)⟩, ⟨u0Cast he (WType.sup va vf)⟩⟩ := by
  have hp := Option.some.inj (congrArg U0.w0Parts he)
  have hA : cA1 = cA2 := congrArg Sigma.fst hp; subst hA
  have hB : (cB1 : cA1.1 → U0) = cB2 := @sigma_snd_eq U0 (fun c => c.1 → U0) cA1 cB1 cB2 hp
  subst hB
  dsimp only [Term.castWRHS, u0Cast]
  let cW : U0 := ⟨WType cA1.1 (fun a => (cB1 a).1), .w0 cA1.2 (fun a => (cB1 a).2)⟩
  have heSig : Denotes ρ e'
      ⟨.sprop (∃ h : cA1 = cA1, ∀ a1 : cA1.1, cB1 (u0Cast h a1) = cB1 a1), ⟨⟨⟨rfl, fun _ => rfl⟩⟩⟩⟩ :=
    denotes_eq_sprop_val heD (u0_w0_eq cA1.2 cA1.2 (fun a => (cB1 a).2) (fun a => (cB1 a).2))
  have ha2 : Denotes ρ (.cast u1 A1' A2' (.fst e') a') ⟨.ty0 cA1, ⟨va⟩⟩ :=
    .cast hu1 hA1 hA2 (.fst (.propSS _ _) heSig) ha
  have hB2a2 : DenotesTy ρ (.app B2' (.cast u1 A1' A2' (.fst e') a')) (.ty0 (cB1 va)) :=
    .ty0 (.app (.famT0 cA1 (fun _ => .sort0)) hB2 ha2)
  have hlam : Denotes ρ (.lam "b2" (.app B2' (.cast u1 A1' A2' (.fst e') a'))
      (.cast u (.wType u1 (A1'.shift 1 0) (B1'.shift 1 0)) (.wType u2 (A2'.shift 1 0) (B2'.shift 1 0))
        (e'.shift 1 0)
        (.app (f'.shift 1 0)
          (.cast u1 (.app (B2'.shift 1 0) ((Term.cast u1 A1' A2' (.fst e') a').shift 1 0))
            (.app (B1'.shift 1 0) (a'.shift 1 0))
            (.app (.snd (e'.shift 1 0)) (a'.shift 1 0)) (.var 0)))))
      ⟨.ty0 ⟨(cB1 va).1 → cW.1, .piT0T0 (cB1 va).2 (fun _ => cW.2)⟩, ⟨vf⟩⟩ := by
    refine .lam (.ty0T0 (cB1 va) (fun _ => cW)) (fun b => ⟨vf b.down⟩) hB2a2 (fun b2 => ?_)
    have hb1 : Denotes (extEnv ρ (.ty0 (cB1 va)) b2)
        (.cast u1 (.app (B2'.shift 1 0) ((Term.cast u1 A1' A2' (.fst e') a').shift 1 0))
          (.app (B1'.shift 1 0) (a'.shift 1 0))
          (.app (.snd (e'.shift 1 0)) (a'.shift 1 0)) (.var 0))
        ⟨.ty0 (cB1 va), b2⟩ :=
      .cast hu1
        (.app (.famT0 cA1 (fun _ => .sort0)) (denotes_shift1 hB2) (denotes_shift1 ha2))
        (.app (.famT0 cA1 (fun _ => .sort0)) (denotes_shift1 hB1) (denotes_shift1 ha))
        (.app (.propT0 cA1 (fun a => cB1 a = cB1 a)) (.snd (.propSS _ _) (denotes_shift1 heSig)) (denotes_shift1 ha))
        (Denotes.var (i := 0))
    exact .cast hu (.wType hu1 (denotes_shift1 hA1) (denotes_shift1 hB1))
      (.wType hu2 (denotes_shift1 hA2) (denotes_shift1 hB2))
      (denotes_shift1 heD)
      (.app (.ty0T0 (cB1 va) (fun _ => cW)) (denotes_shift1 hf) hb1)
  exact .sup hu2 hA2 hB2 ha2 hlam

private theorem parRed_castQuot_aux {ρ u1 u2 A1' A2' R2' E2' e' a' cA1 cA2}
    {vR1 : cA1.1 → cA1.1 → Prop} {vR2 : cA2.1 → cA2.1 → Prop}
    {hE1 : EquivProp vR1} {hE2 : EquivProp vR2}
    {he : (⟨Quot vR1, .quot0 cA1.2 vR1 hE1.toEquivalence⟩ : U0) =
          ⟨Quot vR2, .quot0 cA2.2 vR2 hE2.toEquivalence⟩}
    {va : cA1.1}
    (hu1 : level0 u1 = 0) (hu2 : level0 u2 = 0)
    (hA1 : Denotes ρ A1' ⟨.sort0, cA1⟩)
    (hA2 : Denotes ρ A2' ⟨.sort0, cA2⟩)
    (hR2 : Denotes ρ R2' ⟨.ty0 ⟨cA2.1 → cA2.1 → Prop,
      .piT0T0 cA2.2 (fun _ => .piT0T0 cA2.2 (fun _ => .sortSProp))⟩, ⟨vR2⟩⟩)
    (hE2D : Denotes ρ E2' ⟨.sprop (EquivProp vR2), ⟨⟨hE2⟩⟩⟩)
    (heD : Denotes ρ e' ⟨.sprop ((⟨Quot vR1, .quot0 cA1.2 vR1 hE1.toEquivalence⟩ : U0) =
      ⟨Quot vR2, .quot0 cA2.2 vR2 hE2.toEquivalence⟩), ⟨⟨he⟩⟩⟩)
    (ha : Denotes ρ a' ⟨.ty0 cA1, ⟨va⟩⟩) :
    Denotes ρ (Term.castQuotRHS u1 u2 A1' A2' R2' E2' e' a')
      ⟨.ty0 ⟨Quot vR2, .quot0 cA2.2 vR2 hE2.toEquivalence⟩, ⟨u0Cast he (Quot.mk vR1 va)⟩⟩ := by
  have hp := Option.some.inj (congrArg U0.quot0Parts he)
  have hA : cA1 = cA2 := congrArg Sigma.fst hp; subst hA
  have hR : vR1 = vR2 := by cases hp; rfl
  subst hR
  dsimp only [Term.castQuotRHS, u0Cast]
  have heSig : Denotes ρ e'
      ⟨.sprop (∃ h : cA1 = cA1, ∀ x y : cA1.1, vR1 x y = vR1 (u0Cast h x) (u0Cast h y)), ⟨⟨⟨rfl, fun _ _ => rfl⟩⟩⟩⟩ :=
    denotes_eq_sprop_val heD (u0_quot0_eq cA1.2 cA1.2 vR1 vR1 hE1.toEquivalence hE2.toEquivalence)
  have ha2 : Denotes ρ (.cast u1 A1' A2' (.fst e') a') ⟨.ty0 cA1, ⟨va⟩⟩ :=
    .cast hu1 hA1 hA2 (.fst (.propSS _ _) heSig) ha
  exact .quotMk hu2 hA2 hR2 hE2D ha2

private def isSpecialTy1Head : Term → Bool
  | .sort (.type _) | .ulift _ _ _ | .pi _ _ _ _ _ => true
  | _ => false

private theorem mkBoth_nonTy {t t' : Term}
    (hnot : isSpecialTy1Head t = false)
    (h : ∀ ρ sv, (∀ P, sv.1 ≠ .sprop P) → Denotes ρ t sv → Denotes ρ t' sv) :
    (∀ ρ sv, Denotes ρ t sv → Denotes ρ t' sv) ∧
    (∀ ρ S, DenotesTy ρ t S → DenotesTy ρ t' S) := by
  have hd : ∀ ρ sv, Denotes ρ t sv → Denotes ρ t' sv := fun ρ sv hD => by
    rcases sv with ⟨S, v⟩
    rcases semTy_sprop_dec S with ⟨P, hP⟩ | hns
    · subst hP; exact .spropTrue v.down.down
    · exact h ρ ⟨S, v⟩ hns hD
  refine ⟨hd, fun ρ S hT => ?_⟩
  cases hT with
  | sprop hA => exact .sprop (hd _ _ hA)
  | ty0 hA => exact .ty0 (hd _ _ hA)
  | sort0 _ => simp [isSpecialTy1Head] at hnot
  | ulift01 _ _ _ => simp [isSpecialTy1Head] at hnot
  | piFam _ _ _ _ => simp [isSpecialTy1Head] at hnot

private theorem inv_uliftMk_any {ρ u v A x cA vx}
    (h : Denotes ρ (.uliftMk u v A x) ⟨.ty0 ⟨ULift cA.1, .ulift00 cA.2⟩, ⟨⟨vx⟩⟩⟩) :
    Denotes ρ x ⟨.ty0 cA, ⟨vx⟩⟩ := by
  generalize hsv : (⟨.ty0 ⟨ULift cA.1, .ulift00 cA.2⟩, ⟨⟨vx⟩⟩⟩ : SemVal) = sv0 at h
  cases h with
  | @uliftMk00 _ _ _ _ _ cA2 vx2 _ _ _ hx0 =>
    have hcEq : (⟨ULift cA.1, .ulift00 cA.2⟩ : U0) = ⟨ULift cA2.1, .ulift00 cA2.2⟩ :=
      SemTy.ty0.inj (congrArg Sigma.fst hsv)
    have hAeq : cA = cA2 := Option.some.inj (congrArg U0.uliftInner hcEq)
    subst hAeq
    have hvx : (⟨⟨vx⟩⟩ : ULift (ULift cA.1)) = ⟨⟨vx2⟩⟩ := @sigma_snd_eq SemTy SemEl _ _ _ hsv
    have hdown : vx = vx2 := congrArg (fun z : ULift (ULift cA.1) => z.down.down) hvx
    subst hdown; exact hx0
  | spropTrue _ => cases hsv
  | uliftMk01 _ _ _ _ => cases hsv

private theorem denotes_const_absurd {ρ n ls sv} (hns : ∀ P, sv.1 ≠ .sprop P)
    (h : Denotes ρ (.const n ls) sv) : False := by
  cases h with | spropTrue _ => exact hns _ rfl

/-- Forward preservation of `Denotes` and `DenotesTy` under a single parallel reduction step
    `ParRed Env.empty t t'`, covering β, ι, and ALL value-level & type-level structural OTT rules. -/
private theorem parRed_denotes_both {t t' : Term} (hred : ParRed Env.empty t t') :
    (∀ ρ sv, Denotes ρ t sv → Denotes ρ t' sv) ∧
    (∀ ρ S, DenotesTy ρ t S → DenotesTy ρ t' S) :=
  match hred with
  | .var _ => ⟨fun _ _ h => h, fun _ _ h => h⟩
  | .const _ _ => ⟨fun _ _ h => h, fun _ _ h => h⟩
  | .delta hlk _ => by simp [Env.empty, Env.lookup] at hlk
  | .sort _ => ⟨fun _ _ h => h, fun _ _ h => h⟩
  | .ulift hr => by
    have ih := parRed_denotes_both hr
    refine ⟨fun ρ sv hD => ?_, fun ρ S hT => ?_⟩
    · rcases sv with ⟨S, v⟩
      rcases semTy_sprop_dec S with ⟨P, hP⟩ | hns
      · subst hP; exact .spropTrue v.down.down
      · obtain ⟨_, hu, hv, hA, heq⟩ := inv_ulift hns hD; cases heq
        exact .ulift00 hu hv (ih.1 _ _ hA)
    · cases hT with
      | sprop hA => exact .sprop (by obtain ⟨_, _, _, _, heq⟩ := inv_ulift (fun _ h => by cases h) hA; cases heq)
      | ty0 hA =>
        obtain ⟨_, hu, hv, hA0, heq⟩ := inv_ulift (fun _ h => by cases h) hA; cases heq
        exact .ty0 (.ulift00 hu hv (ih.1 _ _ hA0))
      | ulift01 hu hv hA => exact .ulift01 hu hv (ih.1 _ _ hA)
  | .uliftMk hrA hrx => by
    have ihA := parRed_denotes_both hrA; have ihx := parRed_denotes_both hrx
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    cases hD with
    | spropTrue _ => exact absurd rfl (hns _)
    | uliftMk00 hu hv hA hx => exact .uliftMk00 hu hv (ihA.1 _ _ hA) (ihx.1 _ _ hx)
    | uliftMk01 hu hv hA hx => exact .uliftMk01 hu hv (ihA.1 _ _ hA) (ihx.1 _ _ hx)
  | .uliftDown hrA hrx => by
    have ihA := parRed_denotes_both hrA; have ihx := parRed_denotes_both hrx
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    cases hD with
    | spropTrue _ => exact absurd rfl (hns _)
    | uliftDown00 hu hv hA hx => exact .uliftDown00 hu hv (ihA.1 _ _ hA) (ihx.1 _ _ hx)
    | uliftDown01 hu hv hA hx => exact .uliftDown01 hu hv (ihA.1 _ _ hA) (ihx.1 _ _ hx)
  | .betaULift hrx => by
    have ihx := parRed_denotes_both hrx
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    cases hD with
    | spropTrue _ => exact absurd rfl (hns _)
    | uliftDown00 _ _ _ hx => exact ihx.1 _ _ (inv_uliftMk_any hx)
    | uliftDown01 _ _ _ hx =>
      cases hx with
      | uliftMk01 _ _ _ hx0 => exact ihx.1 _ _ hx0
  | .pi hrA hrB => by
    have ihA := parRed_denotes_both hrA; have ihB := parRed_denotes_both hrB
    refine ⟨fun ρ sv hD => ?_, fun ρ S hT => ?_⟩
    · rcases sv with ⟨S, v⟩
      rcases semTy_sprop_dec S with ⟨P, hP⟩ | hns
      · subst hP; exact .spropTrue v.down.down
      · cases hD with
        | spropTrue _ => exact absurd rfl (hns _)
        | piProp pp hA hB => exact .piProp pp (ihA.2 _ _ hA) (fun x => ihB.1 _ _ (hB x))
        | piTy0S hlc hA hB => exact .piTy0S hlc (ihA.1 _ _ hA) (fun p => ihB.1 _ _ (hB p))
        | piTy0T0 hld hlc hA hB => exact .piTy0T0 hld hlc (ihA.1 _ _ hA) (fun a => ihB.1 _ _ (hB a))
    · cases hT with
      | sprop hA =>
        cases hA with
        | piProp pp hA0 hB0 => exact .sprop (.piProp pp (ihA.2 _ _ hA0) (fun x => ihB.1 _ _ (hB0 x)))
      | ty0 hA =>
        cases hA with
        | piTy0S hlc hA0 hB0 => exact .ty0 (.piTy0S hlc (ihA.1 _ _ hA0) (fun p => ihB.1 _ _ (hB0 p)))
        | piTy0T0 hld hlc hA0 hB0 => exact .ty0 (.piTy0T0 hld hlc (ihA.1 _ _ hA0) (fun a => ihB.1 _ _ (hB0 a)))
      | piFam fp hA hB hcs => exact .piFam fp (ihA.2 _ _ hA) (fun x => ihB.2 _ _ (hB x)) hcs
  | .lam hrA hrB => by
    have ihA := parRed_denotes_both hrA; have ihB := parRed_denotes_both hrB
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨_, _, _, pf, f, hdom, hbody, rfl⟩ := inv_lam hns hD
    exact .lam pf f (ihA.2 _ _ hdom) (fun x => ihB.1 _ _ (hbody x))
  | .app hrf hra => by
    have ihf := parRed_denotes_both hrf; have iha := parRed_denotes_both hra
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨_, _, _, pf, _, _, hf, ha, rfl⟩ := inv_app hns hD
    exact .app pf (ihf.1 _ _ hf) (iha.1 _ _ ha)
  | .betaPi hrb hra => by
    have ihb := parRed_denotes_both hrb; have iha := parRed_denotes_both hra
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨Spi, Sdom, Scod, pf, fn, x, hf, ha, rfl⟩ := inv_app hns hD
    have hnsPi : ∀ P, Spi ≠ .sprop P := fun P hP => by
      subst hP; obtain ⟨Q, hQ⟩ := pf.sprop_cod x; exact hns Q hQ
    obtain ⟨Spi', _, _, pf', f', _, hbody', heq⟩ := inv_lam hnsPi hf
    have hSpi : Spi' = Spi := (congrArg Sigma.fst heq).symm; subst hSpi
    have hfn : fn = pf'.mkLam f' := @sigma_snd_eq SemTy SemEl _ _ _ heq
    obtain ⟨hdom, hcod, hpf⟩ := PiForm.non_sprop_unique pf' pf rfl hnsPi
    cases hdom; cases hcod; cases hpf
    rw [hfn, pf.beta]
    exact denotes_subst0 (ihb.1 _ _ (hbody' x)) (iha.1 _ _ ha)
  | .sigma hrA hrB => by
    have ihA := parRed_denotes_both hrA; have ihB := parRed_denotes_both hrB
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    cases hD with
    | spropTrue _ => exact absurd rfl (hns _)
    | sigProp hA hB => exact .sigProp (ihA.1 _ _ hA) (fun p => ihB.1 _ _ (hB p))
    | sigT0S hlf hA hB => exact .sigT0S hlf (ihA.1 _ _ hA) (fun a => ihB.1 _ _ (hB a))
    | sigST0 hls hA hB => exact .sigST0 hls (ihA.1 _ _ hA) (fun p => ihB.1 _ _ (hB p))
    | sigT0T0 hlf hls hA hB => exact .sigT0T0 hlf hls (ihA.1 _ _ hA) (fun a => ihB.1 _ _ (hB a))
  | .pair hra hrb hrs => by
    have iha := parRed_denotes_both hra; have ihb := parRed_denotes_both hrb; have ihs := parRed_denotes_both hrs
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨_, _, _, sf, _, _, hty, ha, hb, rfl⟩ := inv_pair hns hD
    exact .pair sf (ihs.2 _ _ hty) (iha.1 _ _ ha) (ihb.1 _ _ hb)
  | .fst hrp => by
    have ihp := parRed_denotes_both hrp
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨_, _, _, sf, _, hp, rfl⟩ := inv_fst hns hD
    exact .fst sf (ihp.1 _ _ hp)
  | .betaFst hra => by
    have iha := parRed_denotes_both hra
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨Ssig, S1, S2, sf, vp, hp, rfl⟩ := inv_fst hns hD
    have hnsSig : ∀ P, Ssig ≠ .sprop P := fun P hP => by
      subst hP; obtain ⟨⟨Q, hQ⟩, _⟩ := sf.sprop_parts; exact hns Q hQ
    obtain ⟨Ssig', _, _, sf', va, vb, _, ha, _, heq⟩ := inv_pair hnsSig hp
    have hSsig : Ssig' = Ssig := (congrArg Sigma.fst heq).symm; subst hSsig
    have hvp : vp = sf'.mkPair va vb := @sigma_snd_eq SemTy SemEl _ _ _ heq
    obtain ⟨h1, h2, hsf⟩ := SigForm.non_sprop_unique sf' sf rfl hnsSig
    cases h1; cases h2; cases hsf
    rw [hvp, sf.betaFst]
    exact iha.1 _ _ ha
  | .snd hrp => by
    have ihp := parRed_denotes_both hrp
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨_, _, _, sf, _, hp, rfl⟩ := inv_snd hns hD
    exact .snd sf (ihp.1 _ _ hp)
  | .betaSnd hrb => by
    have ihb := parRed_denotes_both hrb
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨Ssig, S1, S2, sf, vp, hp, rfl⟩ := inv_snd hns hD
    have hnsSig : ∀ P, Ssig ≠ .sprop P := fun P hP => by
      subst hP; obtain ⟨_, h2p⟩ := sf.sprop_parts; obtain ⟨Q, hQ⟩ := h2p (sf.mkFst vp); exact hns Q hQ
    obtain ⟨Ssig', _, _, sf', va, vb, _, _, hb, heq⟩ := inv_pair hnsSig hp
    have hSsig : Ssig' = Ssig := (congrArg Sigma.fst heq).symm; subst hSsig
    have hvp : vp = sf'.mkPair va vb := @sigma_snd_eq SemTy SemEl _ _ _ heq
    obtain ⟨h1, h2, hsf⟩ := SigForm.non_sprop_unique sf' sf rfl hnsSig
    cases h1; cases h2; cases hsf
    subst hvp
    have hbf := sf.betaFst va vb
    have hbs := sf.betaSnd va vb
    have hval : (⟨S2 (sf.mkFst (sf.mkPair va vb)), sf.mkSnd (sf.mkPair va vb)⟩ : SemVal) = ⟨S2 va, vb⟩ :=
      Sigma.ext (congrArg S2 hbf) hbs
    rw [hval]; exact ihb.1 _ _ hb
  | .unitS => ⟨fun _ _ h => h, fun _ _ h => h⟩
  | .ttS => ⟨fun _ _ h => h, fun _ _ h => h⟩
  | .emptyS => ⟨fun _ _ h => h, fun _ _ h => h⟩
  | .exfalso hrA hrp => by
    have ihA := parRed_denotes_both hrA; have ihp := parRed_denotes_both hrp
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    cases hD with
    | spropTrue _ => exact absurd rfl (hns _)
    | exfalso hA hp => exact .exfalso (ihA.2 _ _ hA) (ihp.1 _ _ hp)
  | .unit => ⟨fun _ _ h => h, fun _ _ h => h⟩
  | .tt => ⟨fun _ _ h => h, fun _ _ h => h⟩
  | .unitRec hrm hro hrsc => by
    have ihm := parRed_denotes_both hrm; have iho := parRed_denotes_both hro; have ihsc := parRed_denotes_both hrsc
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨_, mf, _, _, _, hm, ho, hsc, rfl⟩ := inv_unitRec hns hD
    exact .unitRec mf (ihm.1 _ _ hm) (iho.1 _ _ ho) (ihsc.1 _ _ hsc)
  | .betaUnitRec hro => by
    have iho := parRed_denotes_both hro
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨_, mf, _, _, u, _, ho, _, rfl⟩ := inv_unitRec hns hD
    cases u; exact iho.1 _ _ ho
  | .empty => ⟨fun _ _ h => h, fun _ _ h => h⟩
  | .emptyRec hrm hrsc => by
    have ihm := parRed_denotes_both hrm; have ihsc := parRed_denotes_both hrsc
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    cases hD with
    | spropTrue _ => exact absurd rfl (hns _)
    | emptyRec mf hm hsc => exact .emptyRec mf (ihm.1 _ _ hm) (ihsc.1 _ _ hsc)
  | .bool => ⟨fun _ _ h => h, fun _ _ h => h⟩
  | .btrue => ⟨fun _ _ h => h, fun _ _ h => h⟩
  | .bfalse => ⟨fun _ _ h => h, fun _ _ h => h⟩
  | .boolRec hrm hrt hrf hrsc => by
    have ihm := parRed_denotes_both hrm; have iht := parRed_denotes_both hrt
    have ihf := parRed_denotes_both hrf; have ihsc := parRed_denotes_both hrsc
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    cases hD with
    | spropTrue _ => exact absurd rfl (hns _)
    | boolRec mf hm ht hf hsc =>
      exact .boolRec mf (ihm.1 _ _ hm) (iht.1 _ _ ht) (ihf.1 _ _ hf) (ihsc.1 _ _ hsc)
    | boolRecType0 hl ht hf hsc =>
      exact .boolRecType0 hl (iht.1 _ _ ht) (ihf.1 _ _ hf) (ihsc.1 _ _ hsc)
  | .betaBoolTrue hrt => by
    have iht := parRed_denotes_both hrt
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    cases hD with
    | spropTrue _ => exact absurd rfl (hns _)
    | @boolRec _ _ _ _ _ _ _ _ _ _ _ b _ ht _ hsc =>
      have hb : b = true := congrArg ULift.down (denotes_unique hsc .btrue)
      subst hb; exact iht.1 _ _ ht
    | @boolRecType0 _ _ _ _ _ _ _ _ b _ ht _ hsc =>
      have hb : b = true := congrArg ULift.down (denotes_unique hsc .btrue)
      subst hb; exact iht.1 _ _ ht
  | .betaBoolFalse hrf => by
    have ihf := parRed_denotes_both hrf
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    cases hD with
    | spropTrue _ => exact absurd rfl (hns _)
    | @boolRec _ _ _ _ _ _ _ _ _ _ _ b _ _ hf hsc =>
      have hb : b = false := congrArg ULift.down (denotes_unique hsc .bfalse)
      subst hb; exact ihf.1 _ _ hf
    | @boolRecType0 _ _ _ _ _ _ _ _ b _ _ hf hsc =>
      have hb : b = false := congrArg ULift.down (denotes_unique hsc .bfalse)
      subst hb; exact ihf.1 _ _ hf
  | .wType hrA hrB => by
    have ihA := parRed_denotes_both hrA; have ihB := parRed_denotes_both hrB
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨_, _, hu, hA, hB, rfl⟩ := inv_wType hns hD
    exact .wType hu (ihA.1 _ _ hA) (ihB.1 _ _ hB)
  | .sup hrA hrB hrx hrf => by
    have ihA := parRed_denotes_both hrA; have ihB := parRed_denotes_both hrB
    have ihx := parRed_denotes_both hrx; have ihf := parRed_denotes_both hrf
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨_, _, _, _, hu, hA, hB, ha, hf, rfl⟩ := inv_sup hns hD
    exact .sup hu (ihA.1 _ _ hA) (ihB.1 _ _ hB) (ihx.1 _ _ ha) (ihf.1 _ _ hf)
  | .wRec hrA hrB hrm hrst hrsc => by
    have ihA := parRed_denotes_both hrA; have ihB := parRed_denotes_both hrB
    have ihm := parRed_denotes_both hrm; have ihst := parRed_denotes_both hrst; have ihsc := parRed_denotes_both hrsc
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨_, _, _, mf, _, _, _, hu, hA, hB, hm, hst, hsc, rfl⟩ := inv_wRec hns hD
    exact .wRec mf hu (ihA.1 _ _ hA) (ihB.1 _ _ hB) (ihm.1 _ _ hm) (ihst.1 _ _ hst) (ihsc.1 _ _ hsc)
  | .betaWRec hrA hrB hrm hrst hrx hrf => by
    have ihA := parRed_denotes_both hrA; have ihB := parRed_denotes_both hrB
    have ihm := parRed_denotes_both hrm; have ihst := parRed_denotes_both hrst
    have ihx := parRed_denotes_both hrx; have ihf := parRed_denotes_both hrf
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨cA, cB, Sm, mf, vm, vstep, w, hu, hA, hB, hm, hst, hsc, rfl⟩ := inv_wRec hns hD
    obtain ⟨cA2, cB2, va, vf, _, _, _, hx2, hf2, hscEq⟩ := inv_sup (fun _ h => by cases h) hsc
    have hcW : (⟨WType cA.1 (fun a => (cB a).1), .w0 cA.2 (fun a => (cB a).2)⟩ : U0) =
        ⟨WType cA2.1 (fun a => (cB2 a).1), .w0 cA2.2 (fun a => (cB2 a).2)⟩ :=
      SemTy.ty0.inj (congrArg Sigma.fst hscEq)
    have hp := Option.some.inj (congrArg U0.w0Parts hcW)
    have hAeq : cA = cA2 := congrArg Sigma.fst hp; subst hAeq
    have hBeq : (cB : cA.1 → U0) = cB2 := @sigma_snd_eq U0 (fun c => c.1 → U0) cA cB cB2 hp; subst hBeq
    have hw : w = WType.sup va vf := congrArg ULift.down (@sigma_snd_eq SemTy SemEl _ _ _ hscEq)
    subst hw
    exact parRed_betaWRec_aux mf hu (ihA.1 _ _ hA) (ihB.1 _ _ hB) (ihm.1 _ _ hm)
      (ihst.1 _ _ hst) (ihx.1 _ _ hx2) (ihf.1 _ _ hf2)
  | .quot hrA hrR hrE => by
    have ihA := parRed_denotes_both hrA; have ihR := parRed_denotes_both hrR; have ihE := parRed_denotes_both hrE
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨_, _, _, hu, hA, hR, hE, rfl⟩ := inv_quot hns hD
    exact .quot hu (ihA.1 _ _ hA) (ihR.1 _ _ hR) (ihE.1 _ _ hE)
  | .quotMk hrA hrR hrE hrv => by
    have ihA := parRed_denotes_both hrA; have ihR := parRed_denotes_both hrR
    have ihE := parRed_denotes_both hrE; have ihv := parRed_denotes_both hrv
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨_, _, _, _, hu, hA, hR, hE, ha, rfl⟩ := inv_quotMk hns hD
    exact .quotMk hu (ihA.1 _ _ hA) (ihR.1 _ _ hR) (ihE.1 _ _ hE) (ihv.1 _ _ ha)
  | .quotRec hrA hrR hrE hrm hro hrrp hrsc => by
    have ihA := parRed_denotes_both hrA; have ihR := parRed_denotes_both hrR; have ihE := parRed_denotes_both hrE
    have ihm := parRed_denotes_both hrm; have iho := parRed_denotes_both hro
    have ihrp := parRed_denotes_both hrrp; have ihsc := parRed_denotes_both hrsc
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨_, _, _, _, mf, _, _, _, _, hu, hA, hR, hE, hm, ho, hrp, hsc, rfl⟩ := inv_quotRec hns hD
    exact .quotRec mf hu (ihA.1 _ _ hA) (ihR.1 _ _ hR) (ihE.1 _ _ hE)
      (ihm.1 _ _ hm) (iho.1 _ _ ho) (ihrp.1 _ _ hrp) (ihsc.1 _ _ hsc)
  | .betaQuotRec hro hrx => by
    have iho := parRed_denotes_both hro; have ihx := parRed_denotes_both hrx
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨cA, vR, hE, Sm, mf, vm, vonMk, hresp, q, _, _, _, _, _, ho, _, hsc, rfl⟩ := inv_quotRec hns hD
    obtain ⟨cA2, vR2, hE2, va, _, _, _, _, hx2, hscEq⟩ := inv_quotMk (fun _ h => by cases h) hsc
    have hcQ : (⟨Quot vR, .quot0 cA.2 vR hE.toEquivalence⟩ : U0) =
        ⟨Quot vR2, .quot0 cA2.2 vR2 hE2.toEquivalence⟩ :=
      SemTy.ty0.inj (congrArg Sigma.fst hscEq)
    have hp := Option.some.inj (congrArg U0.quot0Parts hcQ)
    have hAeq : cA = cA2 := congrArg Sigma.fst hp; subst hAeq
    have hReq : vR = vR2 := by cases hp; rfl
    subst hReq
    have hq : q = Quot.mk vR va := congrArg ULift.down (@sigma_snd_eq SemTy SemEl _ _ _ hscEq)
    subst hq
    rw [mf.semQuotRec_mk]
    cases mf with
    | sprop _ => exact absurd rfl (hns _)
    | ty0 _ _ _ =>
      exact .app (.ty0T0 cA (fun a => vm (Quot.mk vR a))) (iho.1 _ _ ho) (ihx.1 _ _ hx2)
  -- OTT `obsEq` congruence & value-level reductions
  | .obsEq hrA hrl hrr => by
    have ihA := parRed_denotes_both hrA; have ihl := parRed_denotes_both hrl; have ihr := parRed_denotes_both hrr
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨_, _, _, hsm, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    exact .obsEq hsm (ihA.2 _ _ hA) (ihl.1 _ _ hl) (ihr.1 _ _ hr)
  | .obsEqSProp _ _ _ => by
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, _, _, hsm, _, _, _, rfl⟩ := inv_obsEq hns hD
    cases S with
    | sprop _ => exact .unitS
    | _ => exact False.elim hsm
  | .obsEqPropExt _ hrP hrQ => by
    have ihP := parRed_denotes_both hrP; have ihQ := parRed_denotes_both hrQ
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, vl, vr, _, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    have hS : S = .ty0 ⟨Prop, .sortSProp⟩ := denotesTy_unique hA (.ty0 .sortSProp)
    subst hS
    cases vl with | up P => cases vr with | up Q =>
    have hres := denotes_andS (denotes_impS (ihP.1 _ _ hl) (ihQ.1 _ _ hr))
      (denotes_impS (ihQ.1 _ _ hr) (ihP.1 _ _ hl))
    have heq : (∃ _ : (P → Q), (Q → P)) = semObsEq (.ty0 ⟨Prop, .sortSProp⟩) ⟨P⟩ ⟨Q⟩ := by
      rw [← prop_ext_sig_eq P Q]
      exact propext ⟨congrArg ULift.up, congrArg ULift.down⟩
    exact denotes_eq_prop_val hres heq
  | .obsEqULiftVal hrA hrx hry => by
    have ihA := parRed_denotes_both hrA; have ihx := parRed_denotes_both hrx; have ihy := parRed_denotes_both hry
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, vl, vr, _, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    cases hA with
    | sprop h0 =>
      obtain ⟨_, _, _, _, heq⟩ := inv_ulift (fun _ h => by cases h) h0; cases heq
    | ty0 h0 =>
      obtain ⟨cA, hu, hv, hA0, heq⟩ := inv_ulift (fun _ h => by cases h) h0; cases heq
      cases vl with | up x0 => cases vr with | up y0 =>
      cases x0 with | up vx => cases y0 with | up vy =>
      have hres := Denotes.obsEq (s := .type _) (S := .ty0 cA) hu (.ty0 (ihA.1 _ _ hA0))
        (.uliftDown00 hu hv (ihA.1 _ _ hA0) (ihx.1 _ _ hl))
        (.uliftDown00 hu hv (ihA.1 _ _ hA0) (ihy.1 _ _ hr))
      have heq : semObsEq (.ty0 cA) ⟨vx⟩ ⟨vy⟩ =
          semObsEq (.ty0 ⟨ULift.{0, 0} cA.1, .ulift00 cA.2⟩) ⟨⟨vx⟩⟩ ⟨⟨vy⟩⟩ :=
        propext
          ⟨fun h => congrArg ULift.up (congrArg ULift.up (congrArg ULift.down h)),
           fun h => congrArg ULift.up (congrArg ULift.down (congrArg ULift.down h))⟩
      exact denotes_eq_prop_val hres heq
    | ulift01 hu hv hA0 =>
      cases vl with | up vx => cases vr with | up vy =>
      exact .obsEq (s := .type _) (S := .ty0 _) hu (.ty0 (ihA.1 _ _ hA0))
        (.uliftDown01 hu hv (ihA.1 _ _ hA0) (ihx.1 _ _ hl))
        (.uliftDown01 hu hv (ihA.1 _ _ hA0) (ihy.1 _ _ hr))
  | .obsEqPiVal hcs hrA hrB hrf hrg => by
    have ihA := parRed_denotes_both hrA; have ihB := parRed_denotes_both hrB
    have ihf := parRed_denotes_both hrf; have ihg := parRed_denotes_both hrg
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, vl, vr, hsm, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    have hPi' : DenotesTy ρ (.pi _ _ _ _ _) S := (parRed_denotes_both (.pi hrA hrB)).2 _ _ hA
    exact parRed_obsEqPiVal_aux hcs hsm hPi' (ihf.1 _ _ hl) (ihg.1 _ _ hr)
  | .obsEqSigmaVal hnsS hrA hrB hrp hrq => by
    have ihp := parRed_denotes_both hrp; have ihq := parRed_denotes_both hrq
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, vl, vr, _, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    have hSig' : DenotesTy ρ (.sigma _ _ _ _ _) S := (parRed_denotes_both (.sigma hrA hrB)).2 _ _ hA
    exact parRed_obsEqSigmaVal_aux hnsS hSig' (ihp.1 _ _ hl) (ihq.1 _ _ hr)
  | .obsEqUnitVal _ _ => by
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, vl, vr, _, hA, _, _, rfl⟩ := inv_obsEq hns hD
    have hS : S = .ty0 ⟨PUnit, .unit⟩ := denotesTy_unique hA (.ty0 .unit)
    subst hS
    cases vl with | up x =>
    cases vr with | up y =>
    cases x; cases y
    exact denotes_eq_prop_val .unitS (propext ⟨fun _ => rfl, fun _ => trivial⟩)
  | .obsEqEmptyVal _ _ => by
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, vl, _, _, hA, _, _, rfl⟩ := inv_obsEq hns hD
    have hS : S = .ty0 ⟨PEmpty, .empty⟩ := denotesTy_unique hA (.ty0 .empty)
    subst hS; cases vl with | up x => exact PEmpty.elim x
  | .obsEqBoolTT => by
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, vl, vr, _, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    have hS : S = .ty0 ⟨Bool, .bool⟩ := denotesTy_unique hA (.ty0 .bool); subst hS
    have h1 := denotes_unique hl .btrue; have h2 := denotes_unique hr .btrue; subst h1; subst h2
    exact denotes_eq_prop_val .unitS (propext ⟨fun _ => rfl, fun _ => trivial⟩)
  | .obsEqBoolFF => by
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, vl, vr, _, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    have hS : S = .ty0 ⟨Bool, .bool⟩ := denotesTy_unique hA (.ty0 .bool); subst hS
    have h1 := denotes_unique hl .bfalse; have h2 := denotes_unique hr .bfalse; subst h1; subst h2
    exact denotes_eq_prop_val .unitS (propext ⟨fun _ => rfl, fun _ => trivial⟩)
  | .obsEqBoolTF => by
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, vl, vr, _, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    have hS : S = .ty0 ⟨Bool, .bool⟩ := denotesTy_unique hA (.ty0 .bool); subst hS
    have h1 := denotes_unique hl .btrue; have h2 := denotes_unique hr .bfalse; subst h1; subst h2
    exact denotes_eq_prop_val .emptyS (propext ⟨False.elim, fun h => by cases h⟩)
  | .obsEqBoolFT => by
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, vl, vr, _, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    have hS : S = .ty0 ⟨Bool, .bool⟩ := denotesTy_unique hA (.ty0 .bool); subst hS
    have h1 := denotes_unique hl .bfalse; have h2 := denotes_unique hr .btrue; subst h1; subst h2
    exact denotes_eq_prop_val .emptyS (propext ⟨False.elim, fun h => by cases h⟩)
  | .obsEqWVal hrA hrB hra1 hrf1 hra2 hrf2 => by
    have ihA := parRed_denotes_both hrA; have ihB := parRed_denotes_both hrB
    have iha1 := parRed_denotes_both hra1; have ihf1 := parRed_denotes_both hrf1
    have iha2 := parRed_denotes_both hra2; have ihf2 := parRed_denotes_both hrf2
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, vl, vr, _, hW, hl, hr, rfl⟩ := inv_obsEq hns hD
    cases hW with
    | sprop h0 => obtain ⟨_, _, _, _, _, heq⟩ := inv_wType (fun _ h => by cases h) h0; cases heq
    | ty0 h0 =>
      obtain ⟨cA, cB, hu, hA, hB, heqW⟩ := inv_wType (fun _ h => by cases h) h0; cases heqW
      obtain ⟨cA1, cB1, va1, vf1, _, _, _, ha1, hf1, heq1⟩ := inv_sup (fun _ h => by cases h) hl
      have hp1 := Option.some.inj (congrArg U0.w0Parts (SemTy.ty0.inj (congrArg Sigma.fst heq1)))
      have hA1 : cA = cA1 := congrArg Sigma.fst hp1; subst hA1
      have hB1 : (cB : cA.1 → U0) = cB1 := @sigma_snd_eq U0 (fun c => c.1 → U0) cA cB cB1 hp1; subst hB1
      have hvl : vl = ⟨WType.sup va1 vf1⟩ := sigma_snd_eq heq1; subst hvl
      obtain ⟨cA2, cB2, va2, vf2, _, _, _, ha2, hf2, heq2⟩ := inv_sup (fun _ h => by cases h) hr
      have hp2 := Option.some.inj (congrArg U0.w0Parts (SemTy.ty0.inj (congrArg Sigma.fst heq2)))
      have hA2 : cA = cA2 := congrArg Sigma.fst hp2; subst hA2
      have hB2 : (cB : cA.1 → U0) = cB2 := @sigma_snd_eq U0 (fun c => c.1 → U0) cA cB cB2 hp2; subst hB2
      have hvr : vr = ⟨WType.sup va2 vf2⟩ := sigma_snd_eq heq2; subst hvr
      exact parRed_obsEqWVal_aux hu (ihA.1 _ _ hA) (ihB.1 _ _ hB)
        (iha1.1 _ _ ha1) (ihf1.1 _ _ hf1) (iha2.1 _ _ ha2) (ihf2.1 _ _ hf2)
  | .obsEqQuotVal hrR hra hrb => by
    have ihR := parRed_denotes_both hrR; have iha := parRed_denotes_both hra; have ihb := parRed_denotes_both hrb
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, vl, vr, _, hQ, hl, hr, rfl⟩ := inv_obsEq hns hD
    cases hQ with
    | sprop h0 => obtain ⟨_, _, _, _, _, _, _, heq⟩ := inv_quot (fun _ h => by cases h) h0; cases heq
    | ty0 h0 =>
      obtain ⟨cA, vR, hE, _, _, hR, _, heqQ⟩ := inv_quot (fun _ h => by cases h) h0; cases heqQ
      obtain ⟨cA1, vR1, hE1, va, _, _, _, _, ha, heq1⟩ := inv_quotMk (fun _ h => by cases h) hl
      have hp1 := Option.some.inj (congrArg U0.quot0Parts (SemTy.ty0.inj (congrArg Sigma.fst heq1)))
      have hA1 : cA = cA1 := congrArg Sigma.fst hp1; subst hA1
      have hR1 : vR = vR1 := by cases hp1; rfl
      subst hR1
      have hvl : vl = ⟨Quot.mk vR va⟩ := @sigma_snd_eq SemTy SemEl _ _ _ heq1; subst hvl
      obtain ⟨cA2, vR2, hE2, vb, _, _, _, _, hb, heq2⟩ := inv_quotMk (fun _ h => by cases h) hr
      have hp2 := Option.some.inj (congrArg U0.quot0Parts (SemTy.ty0.inj (congrArg Sigma.fst heq2)))
      have hA2 : cA = cA2 := congrArg Sigma.fst hp2; subst hA2
      have hR2 : vR = vR2 := by cases hp2; rfl
      subst hR2
      have hvr : vr = ⟨Quot.mk vR vb⟩ := @sigma_snd_eq SemTy SemEl _ _ _ heq2; subst hvr
      let pfRa := PiForm.ty0T0 cA (fun _ => ⟨cA.1 → Prop, .piT0T0 cA.2 (fun _ => .sortSProp)⟩)
      let pfRb := PiForm.ty0T0 cA (fun _ => ⟨Prop, .sortSProp⟩)
      have hres := Denotes.app pfRb (.app pfRa (ihR.1 _ _ hR) (iha.1 _ _ ha)) (ihb.1 _ _ hb)
      have heq : vR va vb = semObsEq (.ty0 ⟨Quot vR, .quot0 cA.2 vR hE.toEquivalence⟩) ⟨Quot.mk vR va⟩ ⟨Quot.mk vR vb⟩ := by
        rw [← quot_effective hE.toEquivalence]
        exact propext ⟨congrArg ULift.up, congrArg ULift.down⟩
      exact denotes_eq_prop_val hres heq
  -- OTT `obsEq` type-level structural decomposition & discrimination in `Type 0`
  | .obsEqSortEq _ _ => by
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, vl, vr, _, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    cases hA with
    | sprop h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | ty0 h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | sort0 _ =>
      cases hl with
      | sortSProp =>
        cases hr with
        | sortSProp => exact denotes_eq_prop_val .unitS (propext ⟨fun _ => rfl, fun _ => trivial⟩)
  | .obsEqSortDisj _ hdisj => by
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, _, _, _, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    cases hA with
    | sprop h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | ty0 h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | sort0 _ =>
      cases hl with
      | sortSProp => cases hr with | sortSProp => simp [USort.decideEq] at hdisj
  | .obsEqUnitTy _ => by
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, vl, vr, _, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    cases hA with
    | sprop h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | ty0 h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | sort0 _ =>
      have h1 := denotes_unique hl .unit; have h2 := denotes_unique hr .unit; subst h1; subst h2
      exact denotes_eq_prop_val .unitS (propext ⟨fun _ => rfl, fun _ => trivial⟩)
  | .obsEqEmptyTy _ => by
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, vl, vr, _, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    cases hA with
    | sprop h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | ty0 h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | sort0 _ =>
      have h1 := denotes_unique hl .empty; have h2 := denotes_unique hr .empty; subst h1; subst h2
      exact denotes_eq_prop_val .unitS (propext ⟨fun _ => rfl, fun _ => trivial⟩)
  | .obsEqBoolTy _ => by
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, vl, vr, _, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    cases hA with
    | sprop h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | ty0 h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | sort0 _ =>
      have h1 := denotes_unique hl .bool; have h2 := denotes_unique hr .bool; subst h1; subst h2
      exact denotes_eq_prop_val .unitS (propext ⟨fun _ => rfl, fun _ => trivial⟩)
  | .obsEqULiftTyEq (u1 := u1) _ _ _ hr1 hr2 => by
    have ih1 := parRed_denotes_both hr1; have ih2 := parRed_denotes_both hr2
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, vl, vr, _, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    cases hA with
    | sprop h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | ty0 h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | sort0 _ =>
      obtain ⟨cA1, hu1, _, hA1, heq1⟩ := inv_ulift (fun _ h => by cases h) hl
      obtain ⟨cA2, _, _, hA2, heq2⟩ := inv_ulift (fun _ h => by cases h) hr
      have hvl : vl = ⟨ULift cA1.1, .ulift00 cA1.2⟩ := @sigma_snd_eq SemTy SemEl .sort0 _ _ heq1; subst hvl
      have hvr : vr = ⟨ULift cA2.1, .ulift00 cA2.2⟩ := @sigma_snd_eq SemTy SemEl .sort0 _ _ heq2; subst hvr
      have hu1' : level0 (.succ u1) = 1 := by change level0 u1 + 1 = 1; omega
      have hres := Denotes.obsEq (s := .type (.succ u1)) (S := .sort0) hu1' (.sort0 hu1) (ih1.1 _ _ hA1) (ih2.1 _ _ hA2)
      exact denotes_eq_prop_val hres (u0_ulift00_eq cA1.2 cA2.2).symm
  | .obsEqULiftTyDisj _ hdisj => by
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, _, _, _, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    cases hA with
    | sprop h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | ty0 h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | sort0 _ =>
      obtain ⟨_, hu1, hv1, _, _⟩ := inv_ulift (fun _ h => by cases h) hl
      obtain ⟨_, hu2, hv2, _, _⟩ := inv_ulift (fun _ h => by cases h) hr
      rcases hdisj with hu | hv
      · exact False.elim (level0_ne_of_decideEq hu (by omega))
      · exact False.elim (level0_ne_of_decideEq hv (by omega))
  | .obsEqPiTyEq _ hd hc hrA1 hrB1 hrA2 hrB2 => by
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, _, _, _, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    cases hA with
    | sprop h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | ty0 h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | sort0 _ =>
      have hl' := (parRed_denotes_both (.pi hrA1 hrB1)).1 _ _ hl
      have hr' := (parRed_denotes_both (.pi hrA2 hrB2)).1 _ _ hr
      exact parRed_obsEqPiTyEq_aux hd hc hl' hr'
  | .obsEqPiTyDisj _ hdisj => by
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, _, _, _, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    cases hA with
    | sprop h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | ty0 h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | sort0 _ =>
      cases hl with
      | piTy0S hlc1 _ _ =>
        cases hr with
        | piTy0S hlc2 _ _ =>
          rcases hdisj with hd | hc
          · simp [USort.decideEq] at hd
          · exact False.elim (level0_ne_of_decideEq hc (by omega))
        | piTy0T0 _ _ _ _ =>
          exact denotes_eq_prop_val .emptyS
            (propext ⟨False.elim, u0_ne_of_tag (by simp [Code0.tag])⟩)
      | piTy0T0 hld1 hlc1 _ _ =>
        cases hr with
        | piTy0S _ _ _ =>
          exact denotes_eq_prop_val .emptyS
            (propext ⟨False.elim, u0_ne_of_tag (by simp [Code0.tag])⟩)
        | piTy0T0 hld2 hlc2 _ _ =>
          rcases hdisj with hd | hc
          · exact False.elim (level0_ne_of_decideEq hd (by omega))
          · exact False.elim (level0_ne_of_decideEq hc (by omega))
  | .obsEqSigmaTyEq _ hf hs hrA1 hrB1 hrA2 hrB2 => by
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, _, _, _, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    cases hA with
    | sprop h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | ty0 h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | sort0 _ =>
      have hl' := (parRed_denotes_both (.sigma hrA1 hrB1)).1 _ _ hl
      have hr' := (parRed_denotes_both (.sigma hrA2 hrB2)).1 _ _ hr
      exact parRed_obsEqSigmaTyEq_aux hf hs hl' hr'
  | .obsEqSigmaTyDisj _ hdisj => by
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, _, _, _, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    cases hA with
    | sprop h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | ty0 h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | sort0 _ =>
      cases hl with
      | sigT0S hlf1 _ _ =>
        cases hr with
        | sigT0S hlf2 _ _ =>
          rcases hdisj with hf | hs
          · exact False.elim (level0_ne_of_decideEq hf (by omega))
          · simp [USort.decideEq] at hs
        | sigST0 _ _ _ => exact denotes_eq_prop_val .emptyS (propext ⟨False.elim, u0_ne_of_tag (by simp [Code0.tag])⟩)
        | sigT0T0 _ _ _ _ => exact denotes_eq_prop_val .emptyS (propext ⟨False.elim, u0_ne_of_tag (by simp [Code0.tag])⟩)
      | sigST0 hls1 _ _ =>
        cases hr with
        | sigT0S _ _ _ => exact denotes_eq_prop_val .emptyS (propext ⟨False.elim, u0_ne_of_tag (by simp [Code0.tag])⟩)
        | sigST0 hls2 _ _ =>
          rcases hdisj with hf | hs
          · simp [USort.decideEq] at hf
          · exact False.elim (level0_ne_of_decideEq hs (by omega))
        | sigT0T0 _ _ _ _ => exact denotes_eq_prop_val .emptyS (propext ⟨False.elim, u0_ne_of_tag (by simp [Code0.tag])⟩)
      | sigT0T0 hlf1 hls1 _ _ =>
        cases hr with
        | sigT0S _ _ _ => exact denotes_eq_prop_val .emptyS (propext ⟨False.elim, u0_ne_of_tag (by simp [Code0.tag])⟩)
        | sigST0 _ _ _ => exact denotes_eq_prop_val .emptyS (propext ⟨False.elim, u0_ne_of_tag (by simp [Code0.tag])⟩)
        | sigT0T0 hlf2 hls2 _ _ =>
          rcases hdisj with hf | hs
          · exact False.elim (level0_ne_of_decideEq hf (by omega))
          · exact False.elim (level0_ne_of_decideEq hs (by omega))
  | .obsEqWTyEq _ _ hrA1 hrB1 hrA2 hrB2 => by
    have ihA1 := parRed_denotes_both hrA1; have ihB1 := parRed_denotes_both hrB1
    have ihA2 := parRed_denotes_both hrA2; have ihB2 := parRed_denotes_both hrB2
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, vl, vr, _, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    cases hA with
    | sprop h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | ty0 h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | sort0 _ =>
      obtain ⟨cA1, cB1, hu1, hA1, hB1, heq1⟩ := inv_wType (fun _ h => by cases h) hl
      obtain ⟨cA2, cB2, _, hA2, hB2, heq2⟩ := inv_wType (fun _ h => by cases h) hr
      have hvl : vl = ⟨WType cA1.1 (fun a => (cB1 a).1), .w0 cA1.2 (fun a => (cB1 a).2)⟩ := sigma_snd_eq heq1; subst hvl
      have hvr : vr = ⟨WType cA2.1 (fun a => (cB2 a).1), .w0 cA2.2 (fun a => (cB2 a).2)⟩ := sigma_snd_eq heq2; subst hvr
      exact parRed_obsEqWTyEq_aux hu1 (ihA1.1 _ _ hA1) (ihB1.1 _ _ hB1) (ihA2.1 _ _ hA2) (ihB2.1 _ _ hB2)
  | .obsEqWTyDisj _ hdisj => by
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, _, _, _, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    cases hA with
    | sprop h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | ty0 h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | sort0 _ =>
      obtain ⟨_, _, hu1, _, _, _⟩ := inv_wType (fun _ h => by cases h) hl
      obtain ⟨_, _, hu2, _, _, _⟩ := inv_wType (fun _ h => by cases h) hr
      exact False.elim (level0_ne_of_decideEq hdisj (by omega))
  | .obsEqQuotTyEq _ _ hrA1 hrR1 hrA2 hrR2 => by
    have ihA1 := parRed_denotes_both hrA1; have ihR1 := parRed_denotes_both hrR1
    have ihA2 := parRed_denotes_both hrA2; have ihR2 := parRed_denotes_both hrR2
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, vl, vr, _, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    cases hA with
    | sprop h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | ty0 h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | sort0 _ =>
      obtain ⟨cA1, vR1, hE1, hu1, hA1, hR1, _, heq1⟩ := inv_quot (fun _ h => by cases h) hl
      obtain ⟨cA2, vR2, hE2, _, hA2, hR2, _, heq2⟩ := inv_quot (fun _ h => by cases h) hr
      have hvl : vl = ⟨Quot vR1, .quot0 cA1.2 vR1 hE1.toEquivalence⟩ := sigma_snd_eq heq1; subst hvl
      have hvr : vr = ⟨Quot vR2, .quot0 cA2.2 vR2 hE2.toEquivalence⟩ := sigma_snd_eq heq2; subst hvr
      exact parRed_obsEqQuotTyEq_aux hu1 (ihA1.1 _ _ hA1) (ihR1.1 _ _ hR1) (ihA2.1 _ _ hA2) (ihR2.1 _ _ hR2)
  | .obsEqQuotTyDisj _ hdisj => by
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, _, _, _, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    cases hA with
    | sprop h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | ty0 h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | sort0 _ =>
      obtain ⟨_, _, _, hu1, _, _, _, _⟩ := inv_quot (fun _ h => by cases h) hl
      obtain ⟨_, _, _, hu2, _, _, _, _⟩ := inv_quot (fun _ h => by cases h) hr
      exact False.elim (level0_ne_of_decideEq hdisj (by omega))
  | .obsEqTyDisj _ ht1 ht2 hne => by
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨S, _, _, _, hA, hl, hr, rfl⟩ := inv_obsEq hns hD
    cases hA with
    | sprop h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | ty0 h0 => exact False.elim (denotes_sort_type_absurd (fun _ h => by cases h) h0)
    | sort0 _ =>
      exact denotes_eq_prop_val .emptyS
        (propext ⟨False.elim, u0_ne_of_typeHeadTag ht1 ht2 hne hl hr⟩)
  -- OTT `refl`, `substS`, `cast`, `castRefl`
  | .refl _ _ => by
    refine mkBoth_nonTy rfl
      (fun _ _ hns hD => ?_)
    cases hD with | spropTrue _ => exact absurd rfl (hns _) | refl _ _ _ => exact absurd rfl (hns _)
  | .substS _ _ _ _ _ _ => by
    refine mkBoth_nonTy rfl
      (fun _ _ hns hD => ?_)
    cases hD with | spropTrue _ => exact absurd rfl (hns _) | substS _ _ _ _ _ _ _ _ => exact absurd rfl (hns _)
  | .cast hrA hrB hre hrv => by
    have ihA := parRed_denotes_both hrA; have ihB := parRed_denotes_both hrB
    have ihe := parRed_denotes_both hre; have ihv := parRed_denotes_both hrv
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨_, _, _, _, hu, hA, hB, he, hv, rfl⟩ := inv_cast hns hD
    exact .cast hu (ihA.1 _ _ hA) (ihB.1 _ _ hB) (ihe.1 _ _ he) (ihv.1 _ _ hv)
  | .castSort _ hrv => by
    have ihv := parRed_denotes_both hrv
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨_, _, he, _, _, hA, hB, _, hv, rfl⟩ := inv_cast hns hD
    cases hA with | sortSProp => cases hB with | sortSProp => cases he; exact ihv.1 _ _ hv
  | .castUnit hrv => by
    have ihv := parRed_denotes_both hrv
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨_, _, he, _, _, hA, hB, _, hv, rfl⟩ := inv_cast hns hD
    have h1 := denotes_unique hA .unit; have h2 := denotes_unique hB .unit; subst h1; subst h2; cases he
    exact ihv.1 _ _ hv
  | .castEmpty hrv => by
    have ihv := parRed_denotes_both hrv
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨_, _, he, _, _, hA, hB, _, hv, rfl⟩ := inv_cast hns hD
    have h1 := denotes_unique hA .empty; have h2 := denotes_unique hB .empty; subst h1; subst h2; cases he
    exact ihv.1 _ _ hv
  | .castBool hrv => by
    have ihv := parRed_denotes_both hrv
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨_, _, he, _, _, hA, hB, _, hv, rfl⟩ := inv_cast hns hD
    have h1 := denotes_unique hA .bool; have h2 := denotes_unique hB .bool; subst h1; subst h2; cases he
    exact ihv.1 _ _ hv
  | .castULift _ _ hrA1 hrA2 hre hrv => by
    have ihA1 := parRed_denotes_both hrA1; have ihA2 := parRed_denotes_both hrA2
    have ihe := parRed_denotes_both hre; have ihv := parRed_denotes_both hrv
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨c1, c2, he, vv, _, h1, h2, heD, hv, rfl⟩ := inv_cast hns hD
    obtain ⟨cA1, hu1, hv1, hA1, heq1⟩ := inv_ulift (fun _ h => by cases h) h1
    obtain ⟨cA2, hu2, hv2, hA2, heq2⟩ := inv_ulift (fun _ h => by cases h) h2
    have hc1 : c1 = ⟨ULift cA1.1, .ulift00 cA1.2⟩ := @sigma_snd_eq SemTy SemEl .sort0 _ _ heq1; subst hc1
    have hc2 : c2 = ⟨ULift cA2.1, .ulift00 cA2.2⟩ := @sigma_snd_eq SemTy SemEl .sort0 _ _ heq2; subst hc2
    have hcA : cA1 = cA2 := Option.some.inj (congrArg U0.uliftInner he); subst hcA
    cases vv with | up x0 =>
    have heA : Denotes ρ _ ⟨.sprop (cA1 = cA1), ⟨⟨rfl⟩⟩⟩ :=
      denotes_eq_sprop_val (ihe.1 _ _ heD) (u0_ulift00_eq cA1.2 cA1.2)
    exact .uliftMk00 hu2 hv2 (ihA2.1 _ _ hA2)
      (.cast hu1 (ihA1.1 _ _ hA1) (ihA2.1 _ _ hA2) heA
        (.uliftDown00 hu1 hv1 (ihA1.1 _ _ hA1) (ihv.1 _ _ hv)))
  | .castPi hd hc hrA1 hrB1 hrA2 hrB2 hre hrf => by
    have ihe := parRed_denotes_both hre; have ihf := parRed_denotes_both hrf
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨_, _, _, _, _, h1, h2, heD, hf, rfl⟩ := inv_cast hns hD
    have h1' := (parRed_denotes_both (.pi hrA1 hrB1)).1 _ _ h1
    have h2' := (parRed_denotes_both (.pi hrA2 hrB2)).1 _ _ h2
    exact parRed_castPi_aux hd hc h1' h2' (ihe.1 _ _ heD) (ihf.1 _ _ hf)
  | .castSigma hf hs hrA1 hrB1 hrA2 hrB2 hre hrp => by
    have ihe := parRed_denotes_both hre; have ihp := parRed_denotes_both hrp
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨_, _, _, _, _, h1, h2, heD, hp, rfl⟩ := inv_cast hns hD
    have h1' := (parRed_denotes_both (.sigma hrA1 hrB1)).1 _ _ h1
    have h2' := (parRed_denotes_both (.sigma hrA2 hrB2)).1 _ _ h2
    exact parRed_castSigma_aux hf hs h1' h2' (ihe.1 _ _ heD) (ihp.1 _ _ hp)
  | .castW _ hrA1 hrB1 hrA2 hrB2 hre hra hrf => by
    have ihA1 := parRed_denotes_both hrA1; have ihB1 := parRed_denotes_both hrB1
    have ihA2 := parRed_denotes_both hrA2; have ihB2 := parRed_denotes_both hrB2
    have ihe := parRed_denotes_both hre; have iha := parRed_denotes_both hra; have ihf := parRed_denotes_both hrf
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨c1, c2, he, vv, hu, h1, h2, heD, hv, rfl⟩ := inv_cast hns hD
    obtain ⟨cA1, cB1, hu1, hA1, hB1, heq1⟩ := inv_wType (fun _ h => by cases h) h1
    obtain ⟨cA2, cB2, hu2, hA2, hB2, heq2⟩ := inv_wType (fun _ h => by cases h) h2
    have hc1 : c1 = ⟨WType cA1.1 (fun a => (cB1 a).1), .w0 cA1.2 (fun a => (cB1 a).2)⟩ := @sigma_snd_eq SemTy SemEl .sort0 _ _ heq1; subst hc1
    have hc2 : c2 = ⟨WType cA2.1 (fun a => (cB2 a).1), .w0 cA2.2 (fun a => (cB2 a).2)⟩ := @sigma_snd_eq SemTy SemEl .sort0 _ _ heq2; subst hc2
    obtain ⟨cA3, cB3, va, vf, _, _, _, ha3, hf3, heq3⟩ := inv_sup (fun _ h => by cases h) hv
    have hp3 := Option.some.inj (congrArg U0.w0Parts (SemTy.ty0.inj (congrArg Sigma.fst heq3)))
    have hA3 : cA1 = cA3 := congrArg Sigma.fst hp3; subst hA3
    have hB3 : (cB1 : cA1.1 → U0) = cB3 := @sigma_snd_eq U0 (fun c => c.1 → U0) cA1 cB1 cB3 hp3; subst hB3
    have hvv : vv = WType.sup va vf := congrArg ULift.down (@sigma_snd_eq SemTy SemEl _ _ _ heq3); subst hvv
    exact parRed_castW_aux hu hu1 hu2 (ihA1.1 _ _ hA1) (ihB1.1 _ _ hB1) (ihA2.1 _ _ hA2) (ihB2.1 _ _ hB2)
      (ihe.1 _ _ heD) (iha.1 _ _ ha3) (ihf.1 _ _ hf3)
  | .castQuot _ hrA1 hrA2 hrR2 hrE2 hre hra => by
    have ihA1 := parRed_denotes_both hrA1; have ihA2 := parRed_denotes_both hrA2
    have ihR2 := parRed_denotes_both hrR2; have ihE2 := parRed_denotes_both hrE2
    have ihe := parRed_denotes_both hre; have iha := parRed_denotes_both hra
    refine mkBoth_nonTy rfl
      (fun ρ sv hns hD => ?_)
    obtain ⟨c1, c2, he, vv, _, h1, h2, heD, hv, rfl⟩ := inv_cast hns hD
    obtain ⟨cA1, vR1, hE1, hu1, hA1, _, _, heq1⟩ := inv_quot (fun _ h => by cases h) h1
    obtain ⟨cA2, vR2, hE2, hu2, hA2, hR2, hE2D, heq2⟩ := inv_quot (fun _ h => by cases h) h2
    have hc1 : c1 = ⟨Quot vR1, .quot0 cA1.2 vR1 hE1.toEquivalence⟩ := @sigma_snd_eq SemTy SemEl .sort0 _ _ heq1; subst hc1
    have hc2 : c2 = ⟨Quot vR2, .quot0 cA2.2 vR2 hE2.toEquivalence⟩ := @sigma_snd_eq SemTy SemEl .sort0 _ _ heq2; subst hc2
    obtain ⟨cA3, vR3, hE3, va, _, _, _, _, ha3, heq3⟩ := inv_quotMk (fun _ h => by cases h) hv
    have hp3 := Option.some.inj (congrArg U0.quot0Parts (SemTy.ty0.inj (congrArg Sigma.fst heq3)))
    have hA3 : cA1 = cA3 := congrArg Sigma.fst hp3; subst hA3
    have hR3 : vR1 = vR3 := @sigma_snd_eq U0 (fun c => c.1 → c.1 → Prop) cA1 vR1 vR3 hp3
    subst hR3
    have hvv : vv = Quot.mk vR1 va := congrArg ULift.down (@sigma_snd_eq SemTy SemEl _ _ _ heq3)
    subst hvv
    exact @parRed_castQuot_aux _ _ _ _ _ _ _ _ _ _ _ _ _ hE1 hE2 he va hu1 hu2
      (ihA1.1 _ _ hA1) (ihA2.1 _ _ hA2) (ihR2.1 _ _ hR2) (ihE2.1 _ _ hE2D)
      (ihe.1 _ _ heD) (iha.1 _ _ ha3)
  | .castRefl _ _ _ => by
    refine mkBoth_nonTy rfl
      (fun _ _ hns hD => ?_)
    cases hD with | spropTrue _ => exact absurd rfl (hns _) | castRefl _ _ _ _ => exact absurd rfl (hns _)

theorem parRed_denotes {ρ : SemEnv} {t t' : Term} {sv : SemVal}
    (hred : ParRed Env.empty t t') (h : Denotes ρ t sv) : Denotes ρ t' sv :=
  (parRed_denotes_both hred).1 ρ sv h

theorem parRed_denotesTy {ρ : SemEnv} {A A' : Term} {S : SemTy}
    (hred : ParRed Env.empty A A') (h : DenotesTy ρ A S) : DenotesTy ρ A' S :=
  (parRed_denotes_both hred).2 ρ S h

theorem parRedStar_denotes {ρ : SemEnv} {t t' : Term} {sv : SemVal}
    (hred : ParRedStar Env.empty t t') (h : Denotes ρ t sv) : Denotes ρ t' sv := by
  induction hred with
  | refl _ => exact h
  | step hab _ ih => exact ih (parRed_denotes hab h)

theorem parRedStar_denotesTy {ρ : SemEnv} {A A' : Term} {S : SemTy}
    (hred : ParRedStar Env.empty A A') (h : DenotesTy ρ A S) : DenotesTy ρ A' S := by
  induction hred with
  | refl _ => exact h
  | step hab _ ih => exact ih (parRed_denotesTy hab h)

-- ==================== 5. Universe-Bounded Fragment & Semantic Soundness ====================

/-- Sort in `{SProp, Type 0}` (under the ground level valuation `level0`). -/
def SmallSort0 (s : USort) : Prop :=
  s = .sprop ∨ ∃ l, s = .type l ∧ level0 l = 0

/-- Sort in `{SProp, Type 0, Type 1}` (under `level0`). -/
def SmallSort1 (s : USort) : Prop :=
  s = .sprop ∨ ∃ l, s = .type l ∧ level0 l ≤ 1

/-- Syntactic condition that a `Π`-domain `A : Sort ds` stays inside the `{SProp, Type 0}` +
    `Type 0 : Type 1` semantic fragment (any `SProp`, any `Type 0` type, `Type 0` itself,
    or `ULift 0 1 A₀`). -/
def SmallPiDom (ds : USort) (A : Term) : Prop :=
  SmallSort0 ds ∨
  (∃ l, ds = .type l ∧ level0 l = 1 ∧
    ((∃ l0, ParRedStar Env.empty A (.sort (.type l0)) ∧ level0 l0 = 0) ∨
     (∃ u v A0, ParRedStar Env.empty A (.ulift u v A0) ∧ level0 u = 0 ∧ level0 v = 1)))

-- Exact restriction of `Spec.HasType Env.empty`, `Spec.DefEq Env.empty`, and
-- `Spec.DefEqNeu Env.empty` to closed (no-`const`) derivations in the `{SProp, Type 0}` +
-- `Type 0 : Type 1` universe fragment (honest Gödel-II semantic consistency boundary).
-- Every constructor maps 1-to-1 to the corresponding constructor of `Spec.HasType` /
-- `Spec.DefEq` / `Spec.DefEqNeu` on **real `Aletheia.Term`** and **real `ParRedStar Env.empty`**.
mutual

/-- Universe-bounded typing fragment on real `Aletheia.Term` (`{SProp, Type 0}` + `Type 0 : Type 1`). -/
inductive HasTypeSmall : Ctx → Term → Term → Prop where
  | var {Γ : Ctx} {ix : Ix} {A : Term} :
      Γ[ix]? = some A →
      HasTypeSmall Γ (.var ix) (A.shift (ix + 1) 0)
  | sort (Γ : Ctx) {s : USort} :
      SmallSort0 s →
      HasTypeSmall Γ (.sort s) (.sort s.sortOf)
  | ulift {Γ : Ctx} {u v : Level} {A : Term} :
      level0 u = 0 → level0 v ≤ 1 →
      HasTypeSmall Γ A (.sort (.type u)) →
      HasTypeSmall Γ (.ulift u v A) (.sort (.type (Level.mkMax u v)))
  | uliftMk {Γ : Ctx} {u v : Level} {A x : Term} :
      level0 u = 0 → level0 v ≤ 1 →
      HasTypeSmall Γ A (.sort (.type u)) →
      HasTypeSmall Γ x A →
      HasTypeSmall Γ (.uliftMk u v A x) (.ulift u v A)
  | uliftDown {Γ : Ctx} {u v : Level} {A x : Term} :
      level0 u = 0 → level0 v ≤ 1 →
      HasTypeSmall Γ A (.sort (.type u)) →
      HasTypeSmall Γ x (.ulift u v A) →
      HasTypeSmall Γ (.uliftDown u v A x) A
  | pi {Γ : Ctx} {nm : String} {ds cs : USort} {A B : Term} :
      SmallPiDom ds A → SmallSort1 cs →
      HasTypeSmall Γ A (.sort ds) →
      HasTypeSmall (A :: Γ) B (.sort cs) →
      HasTypeSmall Γ (.pi nm ds cs A B) (.sort (USort.piSort ds cs))
  | lam {Γ : Ctx} {nm : String} {ds cs : USort} {A B body : Term} :
      SmallPiDom ds A → SmallSort1 cs →
      HasTypeSmall Γ A (.sort ds) →
      HasTypeSmall (A :: Γ) body B →
      HasTypeSmall (A :: Γ) B (.sort cs) →
      HasTypeSmall Γ (.lam nm A body) (.pi nm ds cs A B)
  | app {Γ : Ctx} {nm : String} {ds cs : USort} {A B f a : Term} :
      HasTypeSmall Γ f (.pi nm ds cs A B) →
      HasTypeSmall Γ a A →
      HasTypeSmall Γ (.app f a) (B.subst 0 a)
  | sigma {Γ : Ctx} {nm : String} {fs ss : USort} {A B : Term} :
      SmallSort0 fs → SmallSort0 ss →
      HasTypeSmall Γ A (.sort fs) →
      HasTypeSmall (A :: Γ) B (.sort ss) →
      HasTypeSmall Γ (.sigma nm fs ss A B) (.sort (USort.sigmaSort fs ss))
  | pair {Γ : Ctx} {nm : String} {fs ss : USort} {A B a b : Term} :
      SmallSort0 fs → SmallSort0 ss →
      HasTypeSmall Γ (.sigma nm fs ss A B) (.sort (USort.sigmaSort fs ss)) →
      HasTypeSmall Γ a A →
      HasTypeSmall Γ b (B.subst 0 a) →
      HasTypeSmall Γ (.pair a b (.sigma nm fs ss A B)) (.sigma nm fs ss A B)
  | fst {Γ : Ctx} {nm : String} {fs ss : USort} {A B p : Term} :
      HasTypeSmall Γ p (.sigma nm fs ss A B) →
      HasTypeSmall Γ (.fst p) A
  | snd {Γ : Ctx} {nm : String} {fs ss : USort} {A B p : Term} :
      HasTypeSmall Γ p (.sigma nm fs ss A B) →
      HasTypeSmall Γ (.snd p) (B.subst 0 (.fst p))
  | unitS (Γ : Ctx) : HasTypeSmall Γ .unitS (.sort .sprop)
  | ttS (Γ : Ctx) : HasTypeSmall Γ .ttS .unitS
  | emptyS (Γ : Ctx) : HasTypeSmall Γ .emptyS (.sort .sprop)
  | exfalso {Γ : Ctx} {s : USort} {A p : Term} :
      SmallSort1 s →
      HasTypeSmall Γ A (.sort s) →
      HasTypeSmall Γ p .emptyS →
      HasTypeSmall Γ (.exfalso A p) A
  | unit (Γ : Ctx) : HasTypeSmall Γ .unit (.sort .type0)
  | tt (Γ : Ctx) : HasTypeSmall Γ .tt .unit
  | unitRec {Γ : Ctx} {ms : USort} {m onTt sc : Term} :
      SmallSort0 ms →
      HasTypeSmall Γ m (.pi "_" .type0 ms.sortOf .unit (.sort ms)) →
      HasTypeSmall Γ onTt (.app m .tt) →
      HasTypeSmall Γ sc .unit →
      HasTypeSmall Γ (.unitRec ms m onTt sc) (.app m sc)
  | empty (Γ : Ctx) : HasTypeSmall Γ .empty (.sort .type0)
  | emptyRec {Γ : Ctx} {ms : USort} {m sc : Term} :
      SmallSort0 ms →
      HasTypeSmall Γ m (.pi "_" .type0 ms.sortOf .empty (.sort ms)) →
      HasTypeSmall Γ sc .empty →
      HasTypeSmall Γ (.emptyRec ms m sc) (.app m sc)
  | bool (Γ : Ctx) : HasTypeSmall Γ .bool (.sort .type0)
  | btrue (Γ : Ctx) : HasTypeSmall Γ .btrue .bool
  | bfalse (Γ : Ctx) : HasTypeSmall Γ .bfalse .bool
  | boolRec {Γ : Ctx} {ms : USort} {m onT onF sc : Term} :
      SmallSort0 ms →
      HasTypeSmall Γ m (.pi "_" .type0 ms.sortOf .bool (.sort ms)) →
      HasTypeSmall Γ onT (.app m .btrue) →
      HasTypeSmall Γ onF (.app m .bfalse) →
      HasTypeSmall Γ sc .bool →
      HasTypeSmall Γ (.boolRec ms m onT onF sc) (.app m sc)
  /-- Large elimination of `Bool` into small types (`Type 0`, with motive sort `ms = Type 1`). -/
  | boolRecType0 {Γ : Ctx} {l l0 : Level} {m onT onF sc : Term} :
      level0 l = 1 → level0 l0 = 0 →
      HasType Env.empty Γ m (.pi "_" .type0 (.type (.succ l)) .bool (.sort (.type l))) →
      ParRedStar Env.empty (.app m .btrue) (.sort (.type l0)) →
      ParRedStar Env.empty (.app m .bfalse) (.sort (.type l0)) →
      ParRedStar Env.empty (.app m sc) (.sort (.type l0)) →
      HasTypeSmall Γ onT (.sort (.type l0)) →
      HasTypeSmall Γ onF (.sort (.type l0)) →
      HasTypeSmall Γ sc .bool →
      HasTypeSmall Γ (.boolRec (.type l) m onT onF sc) (.sort (.type l0))
  | wType {Γ : Ctx} {u : Level} {A B : Term} :
      level0 u = 0 →
      HasTypeSmall Γ A (.sort (.type u)) →
      HasTypeSmall Γ B (.pi "_" (.type u) (.type (.succ u)) A (.sort (.type u))) →
      HasTypeSmall Γ (.wType u A B) (.sort (.type u))
  | sup {Γ : Ctx} {u : Level} {A B a f : Term} :
      level0 u = 0 →
      HasTypeSmall Γ (.wType u A B) (.sort (.type u)) →
      HasTypeSmall Γ a A →
      HasTypeSmall Γ f (.pi "_" (.type u) (.type u) (.app B a) ((Term.wType u A B).shift 1 0)) →
      HasTypeSmall Γ (.sup u A B a f) (.wType u A B)
  | wRec {Γ : Ctx} {u : Level} {A B : Term} {ms : USort} {m step sc : Term} :
      level0 u = 0 → SmallSort0 ms →
      HasTypeSmall Γ (.wType u A B) (.sort (.type u)) →
      HasTypeSmall Γ m (.pi "_" (.type u) ms.sortOf (.wType u A B) (.sort ms)) →
      HasTypeSmall Γ step (Term.wStepType u A B ms m) →
      HasTypeSmall Γ sc (.wType u A B) →
      HasTypeSmall Γ (.wRec u A B ms m step sc) (.app m sc)
  | quot {Γ : Ctx} {u : Level} {A R E : Term} :
      level0 u = 0 →
      HasTypeSmall Γ A (.sort (.type u)) →
      HasTypeSmall Γ R (.pi "_" (.type u) (.type u) A (.pi "_" (.type u) (.type .zero) (A.shift 1 0) (.sort .sprop))) →
      HasTypeSmall Γ E (Term.isEquivType u A R) →
      HasTypeSmall Γ (.quot u A R E) (.sort (.type u))
  | quotMk {Γ : Ctx} {u : Level} {A R E a : Term} :
      level0 u = 0 →
      HasTypeSmall Γ (.quot u A R E) (.sort (.type u)) →
      HasTypeSmall Γ a A →
      HasTypeSmall Γ (.quotMk u A R E a) (.quot u A R E)
  | quotRec {Γ : Ctx} {u : Level} {A R E : Term} {ms : USort} {m onMk resp sc : Term} :
      level0 u = 0 → SmallSort0 ms →
      HasTypeSmall Γ (.quot u A R E) (.sort (.type u)) →
      HasTypeSmall Γ m (.pi "_" (.type u) ms.sortOf (.quot u A R E) (.sort ms)) →
      HasTypeSmall Γ onMk (Term.quotOnMkType u A R E ms m) →
      HasTypeSmall Γ resp (Term.quotRespType u A R E ms m onMk) →
      HasTypeSmall Γ sc (.quot u A R E) →
      HasTypeSmall Γ (.quotRec u A R E ms m onMk resp sc) (.app m sc)
  | obsEq {Γ : Ctx} {s : USort} {A a b : Term} :
      SmallSort1 s →
      HasTypeSmall Γ A (.sort s) →
      HasTypeSmall Γ a A →
      HasTypeSmall Γ b A →
      HasTypeSmall Γ (.obsEq s A a b) (.sort .sprop)
  | refl {Γ : Ctx} {s : USort} {A a : Term} :
      SmallSort1 s →
      HasTypeSmall Γ A (.sort s) →
      HasTypeSmall Γ a A →
      HasTypeSmall Γ (.refl s A a) (.obsEq s A a a)
  | substS {Γ : Ctx} {s : USort} {A P a b e p : Term} :
      SmallSort1 s →
      HasTypeSmall Γ A (.sort s) →
      HasTypeSmall Γ P (.pi "_" s (.type .zero) A (.sort .sprop)) →
      HasTypeSmall Γ a A →
      HasTypeSmall Γ b A →
      HasTypeSmall Γ e (.obsEq s A a b) →
      HasTypeSmall Γ p (.app P a) →
      HasTypeSmall Γ (.substS s A P a b e p) (.app P b)
  | cast {Γ : Ctx} {u : Level} {A B e v : Term} :
      level0 u = 0 →
      HasTypeSmall Γ A (.sort (.type u)) →
      HasTypeSmall Γ B (.sort (.type u)) →
      HasTypeSmall Γ e (.obsEq (.type (.succ u)) (.sort (.type u)) A B) →
      HasTypeSmall Γ v A →
      HasTypeSmall Γ (.cast u A B e v) B
  | castRefl {Γ : Ctx} {u : Level} {A e v : Term} :
      level0 u = 0 →
      HasTypeSmall Γ A (.sort (.type u)) →
      HasTypeSmall Γ e (.obsEq (.type (.succ u)) (.sort (.type u)) A A) →
      HasTypeSmall Γ v A →
      HasTypeSmall Γ (.castRefl u A e v) (.obsEq (.type u) A (.cast u A A e v) v)
  | conv {Γ : Ctx} {s : USort} {t A B : Term} :
      SmallSort1 s →
      HasTypeSmall Γ t A →
      HasTypeSmall Γ A (.sort s) →
      HasTypeSmall Γ B (.sort s) →
      DefEqSmall Γ A B (.sort s) →
      HasTypeSmall Γ t B
  /-- Conversion without separate regularity premise on `A`, when `A` cannot reduce to `Type 1`. -/
  | convSmall {Γ : Ctx} {s : USort} {t A B : Term} :
      SmallSort1 s →
      (∀ l, level0 l = 1 → ¬ ParRedStar Env.empty A (.sort (.type l))) →
      HasTypeSmall Γ t A →
      HasTypeSmall Γ B (.sort s) →
      DefEqSmall Γ A B (.sort s) →
      HasTypeSmall Γ t B
  /-- Conversion between algebraically equivalent sorts within `SmallSort1`. -/
  | convSortEqv {Γ : Ctx} {t : Term} {s1 s2 : USort} :
      SmallSort1 s1 → s1.eqv s2 = true →
      HasTypeSmall Γ t (.sort s1) →
      HasTypeSmall Γ t (.sort s2)
  | convRed {Γ : Ctx} {t A A' : Term} :
      HasTypeSmall Γ t A →
      ParRedStar Env.empty A A' →
      HasTypeSmall Γ t A'
  /-- Weakening a closed derivation from the empty context into any local context `Γ`. -/
  | weakenClosed {Γ : Ctx} {t A : Term} :
      HasTypeSmall [] t A →
      t.shift 1 0 = t →
      A.shift 1 0 = A →
      HasTypeSmall Γ t A

inductive DefEqSmall : Ctx → Term → Term → Term → Prop where
  | refl (Γ : Ctx) (t A : Term) : DefEqSmall Γ t t A
  | redL {Γ : Ctx} {t1 t1' t2 A : Term} :
      ParRedStar Env.empty t1 t1' → DefEqSmall Γ t1' t2 A → DefEqSmall Γ t1 t2 A
  | redR {Γ : Ctx} {t1 t2 t2' A : Term} :
      ParRedStar Env.empty t2 t2' → DefEqSmall Γ t1 t2' A → DefEqSmall Γ t1 t2 A
  | redTy {Γ : Ctx} {t1 t2 A A' : Term} :
      ParRedStar Env.empty A A' → DefEqSmall Γ t1 t2 A' → DefEqSmall Γ t1 t2 A
  | spropIrrel {Γ : Ctx} {t1 t2 A : Term} :
      HasTypeSmall Γ A (.sort .sprop) → DefEqSmall Γ t1 t2 A
  | etaPi {Γ : Ctx} {nm : String} {ds cs : USort} {A B f g : Term} :
      DefEqSmall (A :: Γ) (.app (f.shift 1 0) (.var 0)) (.app (g.shift 1 0) (.var 0)) B →
      DefEqSmall Γ f g (.pi nm ds cs A B)
  | etaSigma {Γ : Ctx} {nm : String} {fs ss : USort} {A B p q : Term} :
      DefEqSmall Γ (.fst p) (.fst q) A →
      DefEqSmall Γ (.snd p) (.snd q) (B.subst 0 (.fst p)) →
      DefEqSmall Γ p q (.sigma nm fs ss A B)
  | etaULift {Γ : Ctx} {u v : Level} {A x y : Term} :
      DefEqSmall Γ (.uliftDown u v A x) (.uliftDown u v A y) A →
      DefEqSmall Γ x y (.ulift u v A)
  | etaUnit {Γ : Ctx} (x y : Term) : DefEqSmall Γ x y .unit
  | etaEmpty {Γ : Ctx} (x y : Term) : DefEqSmall Γ x y .empty
  | btrueEq (Γ : Ctx) : DefEqSmall Γ .btrue .btrue .bool
  | bfalseEq (Γ : Ctx) : DefEqSmall Γ .bfalse .bfalse .bool
  | supEq {Γ : Ctx} {u u1 u2 : Level} {A B A1 B1 A2 B2 a1 f1 a2 f2 : Term} :
      DefEqSmall Γ a1 a2 A →
      DefEqSmall Γ f1 f2 (.pi "_" (.type u) (.type u) (.app B a1) ((Term.wType u A B).shift 1 0)) →
      DefEqSmall Γ (.sup u1 A1 B1 a1 f1) (.sup u2 A2 B2 a2 f2) (.wType u A B)
  | quotMkEq {Γ : Ctx} {u u1 u2 : Level} {A R E A1 R1 E1 A2 R2 E2 a1 a2 : Term} :
      DefEqSmall Γ a1 a2 A →
      DefEqSmall Γ (.quotMk u1 A1 R1 E1 a1) (.quotMk u2 A2 R2 E2 a2) (.quot u A R E)
  | sortEq {Γ : Ctx} {s1 s2 s : USort} :
      s1.eqv s2 = true → DefEqSmall Γ (.sort s1) (.sort s2) (.sort s)
  | uliftEq {Γ : Ctx} {u1 v1 u2 v2 : Level} {A1 A2 : Term} {s : USort} :
      u1.eqv u2 = true → v1.eqv v2 = true →
      DefEqSmall Γ A1 A2 (.sort (.type u1)) →
      DefEqSmall Γ (.ulift u1 v1 A1) (.ulift u2 v2 A2) (.sort s)
  | piEq {Γ : Ctx} {n1 n2 : String} {ds1 cs1 ds2 cs2 s : USort} {A1 B1 A2 B2 : Term} :
      ds1.eqv ds2 = true → cs1.eqv cs2 = true →
      DefEqSmall Γ A1 A2 (.sort ds1) →
      DefEqSmall (A1 :: Γ) B1 B2 (.sort cs1) →
      DefEqSmall Γ (.pi n1 ds1 cs1 A1 B1) (.pi n2 ds2 cs2 A2 B2) (.sort s)
  | sigmaEq {Γ : Ctx} {n1 n2 : String} {fs1 ss1 fs2 ss2 s : USort} {A1 B1 A2 B2 : Term} :
      fs1.eqv fs2 = true → ss1.eqv ss2 = true →
      DefEqSmall Γ A1 A2 (.sort fs1) →
      DefEqSmall (A1 :: Γ) B1 B2 (.sort ss1) →
      DefEqSmall Γ (.sigma n1 fs1 ss1 A1 B1) (.sigma n2 fs2 ss2 A2 B2) (.sort s)
  | unitSEq (Γ : Ctx) (s : USort) : DefEqSmall Γ .unitS .unitS (.sort s)
  | emptySEq (Γ : Ctx) (s : USort) : DefEqSmall Γ .emptyS .emptyS (.sort s)
  | unitEq (Γ : Ctx) (s : USort) : DefEqSmall Γ .unit .unit (.sort s)
  | emptyEq (Γ : Ctx) (s : USort) : DefEqSmall Γ .empty .empty (.sort s)
  | boolEq (Γ : Ctx) (s : USort) : DefEqSmall Γ .bool .bool (.sort s)
  | wTypeEq {Γ : Ctx} {u1 u2 : Level} {A1 B1 A2 B2 : Term} {s : USort} :
      u1.eqv u2 = true →
      DefEqSmall Γ A1 A2 (.sort (.type u1)) →
      DefEqSmall Γ B1 B2 (.pi "_" (.type u1) (.type (.succ u1)) A1 (.sort (.type u1))) →
      DefEqSmall Γ (.wType u1 A1 B1) (.wType u2 A2 B2) (.sort s)
  | quotEq {Γ : Ctx} {u1 u2 : Level} {A1 R1 E1 A2 R2 E2 : Term} {s : USort} :
      u1.eqv u2 = true →
      DefEqSmall Γ A1 A2 (.sort (.type u1)) →
      DefEqSmall Γ R1 R2 (.pi "_" (.type u1) (.type u1) A1 (.pi "_" (.type u1) (.type .zero) (A1.shift 1 0) (.sort .sprop))) →
      DefEqSmall Γ (.quot u1 A1 R1 E1) (.quot u2 A2 R2 E2) (.sort s)
  | obsEqCong {Γ : Ctx} {s1 s2 s : USort} {A1 l1 r1 A2 l2 r2 : Term} :
      s1.eqv s2 = true →
      DefEqSmall Γ A1 A2 (.sort s1) →
      DefEqSmall Γ l1 l2 A1 →
      DefEqSmall Γ r1 r2 A1 →
      DefEqSmall Γ (.obsEq s1 A1 l1 r1) (.obsEq s2 A2 l2 r2) (.sort s)
  | boolRecType0 {Γ : Ctx} {l1 l2 l0 : Level} {m1 t1 f1 sc1 m2 t2 f2 sc2 : Term} :
      level0 l1 = 1 → level0 l0 = 0 → l1.eqv l2 = true →
      DefEq Env.empty Γ m1 m2 (.pi "_" .type0 (.type (.succ l1)) .bool (.sort (.type l1))) →
      ParRedStar Env.empty (.app m1 .btrue) (.sort (.type l0)) →
      ParRedStar Env.empty (.app m1 .bfalse) (.sort (.type l0)) →
      DefEqSmall Γ t1 t2 (.sort (.type l0)) →
      DefEqSmall Γ f1 f2 (.sort (.type l0)) →
      DefEqSmall Γ sc1 sc2 .bool →
      DefEqSmall Γ (.boolRec (.type l1) m1 t1 f1 sc1) (.boolRec (.type l2) m2 t2 f2 sc2) (.sort (.type l0))
  | neu {Γ : Ctx} {n1 n2 A T : Term} :
      DefEqNeuSmall Γ n1 n2 T → DefEqSmall Γ n1 n2 A

inductive DefEqNeuSmall : Ctx → Term → Term → Term → Prop where
  | var {Γ : Ctx} {ix : Ix} {A : Term} :
      Γ[ix]? = some A → DefEqNeuSmall Γ (.var ix) (.var ix) (A.shift (ix + 1) 0)
  | app {Γ : Ctx} {nm : String} {ds cs : USort} {f1 f2 a1 a2 fTy A B : Term} :
      DefEqNeuSmall Γ f1 f2 fTy →
      ParRedStar Env.empty fTy (.pi nm ds cs A B) →
      DefEqSmall Γ a1 a2 A →
      DefEqNeuSmall Γ (.app f1 a1) (.app f2 a2) (B.subst 0 a1)
  | fst {Γ : Ctx} {nm : String} {fs ss : USort} {p1 p2 pTy A B : Term} :
      DefEqNeuSmall Γ p1 p2 pTy →
      ParRedStar Env.empty pTy (.sigma nm fs ss A B) →
      DefEqNeuSmall Γ (.fst p1) (.fst p2) A
  | snd {Γ : Ctx} {nm : String} {fs ss : USort} {p1 p2 pTy A B : Term} :
      DefEqNeuSmall Γ p1 p2 pTy →
      ParRedStar Env.empty pTy (.sigma nm fs ss A B) →
      DefEqNeuSmall Γ (.snd p1) (.snd p2) (B.subst 0 (.fst p1))
  | uliftDown {Γ : Ctx} {u1 v1 u2 v2 : Level} {A1 A2 x1 x2 : Term} :
      u1.eqv u2 = true → v1.eqv v2 = true →
      DefEqSmall Γ A1 A2 (.sort (.type u1)) →
      DefEqSmall Γ x1 x2 (.ulift u1 v1 A1) →
      DefEqNeuSmall Γ (.uliftDown u1 v1 A1 x1) (.uliftDown u2 v2 A2 x2) A1
  | exfalso {Γ : Ctx} {s : USort} {A1 p1 A2 p2 : Term} :
      HasTypeSmall Γ A1 (.sort s) →
      DefEqSmall Γ A1 A2 (.sort s) →
      DefEqNeuSmall Γ (.exfalso A1 p1) (.exfalso A2 p2) A1
  | unitRec {Γ : Ctx} {ms1 ms2 : USort} {m1 o1 sc1 m2 o2 sc2 : Term} :
      ms1.eqv ms2 = true →
      DefEqSmall Γ m1 m2 (.pi "_" .type0 ms1.sortOf .unit (.sort ms1)) →
      DefEqSmall Γ o1 o2 (.app m1 .tt) →
      DefEqSmall Γ sc1 sc2 .unit →
      DefEqNeuSmall Γ (.unitRec ms1 m1 o1 sc1) (.unitRec ms2 m2 o2 sc2) (.app m1 sc1)
  | emptyRec {Γ : Ctx} {ms1 ms2 : USort} {m1 sc1 m2 sc2 : Term} :
      ms1.eqv ms2 = true →
      DefEqSmall Γ m1 m2 (.pi "_" .type0 ms1.sortOf .empty (.sort ms1)) →
      DefEqSmall Γ sc1 sc2 .empty →
      DefEqNeuSmall Γ (.emptyRec ms1 m1 sc1) (.emptyRec ms2 m2 sc2) (.app m1 sc1)
  | boolRec {Γ : Ctx} {ms1 ms2 : USort} {m1 t1 f1 sc1 m2 t2 f2 sc2 : Term} :
      SmallSort0 ms1 →
      ms1.eqv ms2 = true →
      DefEqSmall Γ m1 m2 (.pi "_" .type0 ms1.sortOf .bool (.sort ms1)) →
      DefEqSmall Γ t1 t2 (.app m1 .btrue) →
      DefEqSmall Γ f1 f2 (.app m1 .bfalse) →
      DefEqSmall Γ sc1 sc2 .bool →
      DefEqNeuSmall Γ (.boolRec ms1 m1 t1 f1 sc1) (.boolRec ms2 m2 t2 f2 sc2) (.app m1 sc1)
  | wRec {Γ : Ctx} {u1 u2 : Level} {A1 B1 A2 B2 : Term} {ms1 ms2 : USort}
      {m1 st1 sc1 m2 st2 sc2 : Term} :
      u1.eqv u2 = true → ms1.eqv ms2 = true →
      DefEqSmall Γ A1 A2 (.sort (.type u1)) →
      DefEqSmall Γ B1 B2 (.pi "_" (.type u1) (.type (.succ u1)) A1 (.sort (.type u1))) →
      DefEqSmall Γ m1 m2 (.pi "_" (.type u1) ms1.sortOf (.wType u1 A1 B1) (.sort ms1)) →
      DefEqSmall Γ st1 st2 (Term.wStepType u1 A1 B1 ms1 m1) →
      DefEqSmall Γ sc1 sc2 (.wType u1 A1 B1) →
      DefEqNeuSmall Γ (.wRec u1 A1 B1 ms1 m1 st1 sc1) (.wRec u2 A2 B2 ms2 m2 st2 sc2) (.app m1 sc1)
  | quotRec {Γ : Ctx} {u1 u2 : Level} {A1 R1 E1 A2 R2 E2 : Term} {ms1 ms2 : USort}
      {m1 o1 rp1 sc1 m2 o2 rp2 sc2 : Term} :
      u1.eqv u2 = true → ms1.eqv ms2 = true →
      DefEqSmall Γ A1 A2 (.sort (.type u1)) →
      DefEqSmall Γ R1 R2 (.pi "_" (.type u1) (.type u1) A1 (.pi "_" (.type u1) (.type .zero) (A1.shift 1 0) (.sort .sprop))) →
      DefEqSmall Γ m1 m2 (.pi "_" (.type u1) ms1.sortOf (.quot u1 A1 R1 E1) (.sort ms1)) →
      DefEqSmall Γ o1 o2 (Term.quotOnMkType u1 A1 R1 E1 ms1 m1) →
      DefEqSmall Γ sc1 sc2 (.quot u1 A1 R1 E1) →
      DefEqNeuSmall Γ (.quotRec u1 A1 R1 E1 ms1 m1 o1 rp1 sc1)
        (.quotRec u2 A2 R2 E2 ms2 m2 o2 rp2 sc2) (.app m1 sc1)
  | cast {Γ : Ctx} {u1 u2 : Level} {f1 t1 e1 v1 f2 t2 e2 v2 : Term} :
      u1.eqv u2 = true →
      DefEqSmall Γ f1 f2 (.sort (.type u1)) →
      DefEqSmall Γ t1 t2 (.sort (.type u1)) →
      DefEqSmall Γ v1 v2 f1 →
      DefEqNeuSmall Γ (.cast u1 f1 t1 e1 v1) (.cast u2 f2 t2 e2 v2) t1

end

-- Exact embedding of `HasTypeSmall` / `DefEqSmall` / `DefEqNeuSmall` into `Spec`!
mutual

theorem hasTypeSmall_to_hasType {Γ t A} (h : HasTypeSmall Γ t A) : HasType Env.empty Γ t A :=
  match h with
  | .var hlk => .var hlk
  | .sort Γ _ => .sort Γ _
  | .ulift _ _ hA => .ulift (hasTypeSmall_to_hasType hA)
  | .uliftMk _ _ hA hx => .uliftMk (hasTypeSmall_to_hasType hA) (hasTypeSmall_to_hasType hx)
  | .uliftDown _ _ hA hx => .uliftDown (hasTypeSmall_to_hasType hA) (hasTypeSmall_to_hasType hx)
  | .pi _ _ hA hB => .pi (hasTypeSmall_to_hasType hA) (hasTypeSmall_to_hasType hB)
  | .lam _ _ hA hb hB => .lam (hasTypeSmall_to_hasType hA) (hasTypeSmall_to_hasType hb) (hasTypeSmall_to_hasType hB)
  | .app hf ha => .app (hasTypeSmall_to_hasType hf) (hasTypeSmall_to_hasType ha)
  | .sigma _ _ hA hB => .sigma (hasTypeSmall_to_hasType hA) (hasTypeSmall_to_hasType hB)
  | .pair _ _ hs ha hb => .pair (hasTypeSmall_to_hasType hs) (hasTypeSmall_to_hasType ha) (hasTypeSmall_to_hasType hb)
  | .fst hp => .fst (hasTypeSmall_to_hasType hp)
  | .snd hp => .snd (hasTypeSmall_to_hasType hp)
  | .unitS Γ => .unitS Γ
  | .ttS Γ => .ttS Γ
  | .emptyS Γ => .emptyS Γ
  | .exfalso _ hA hp => .exfalso (hasTypeSmall_to_hasType hA) (hasTypeSmall_to_hasType hp)
  | .unit Γ => .unit Γ
  | .tt Γ => .tt Γ
  | .unitRec _ hm ho hsc => .unitRec (hasTypeSmall_to_hasType hm) (hasTypeSmall_to_hasType ho) (hasTypeSmall_to_hasType hsc)
  | .empty Γ => .empty Γ
  | .emptyRec _ hm hsc => .emptyRec (hasTypeSmall_to_hasType hm) (hasTypeSmall_to_hasType hsc)
  | .bool Γ => .bool Γ
  | .btrue Γ => .btrue Γ
  | .bfalse Γ => .bfalse Γ
  | .boolRec _ hm ht hf hsc =>
    .boolRec (hasTypeSmall_to_hasType hm) (hasTypeSmall_to_hasType ht) (hasTypeSmall_to_hasType hf) (hasTypeSmall_to_hasType hsc)
  | .boolRecType0 _ _ hm hmT hmF hmSc ht hf hsc =>
    .convRed
      (.boolRec hm
        (.conv (hasTypeSmall_to_hasType ht) (.app hm (.btrue _)) (.redR hmT (.refl _ _ _)))
        (.conv (hasTypeSmall_to_hasType hf) (.app hm (.bfalse _)) (.redR hmF (.refl _ _ _)))
        (hasTypeSmall_to_hasType hsc))
      hmSc
  | .wType _ hA hB => .wType (hasTypeSmall_to_hasType hA) (hasTypeSmall_to_hasType hB)
  | .sup _ hW ha hf => .sup (hasTypeSmall_to_hasType hW) (hasTypeSmall_to_hasType ha) (hasTypeSmall_to_hasType hf)
  | .wRec _ _ hW hm hst hsc =>
    .wRec (hasTypeSmall_to_hasType hW) (hasTypeSmall_to_hasType hm) (hasTypeSmall_to_hasType hst) (hasTypeSmall_to_hasType hsc)
  | .quot _ hA hR hE => .quot (hasTypeSmall_to_hasType hA) (hasTypeSmall_to_hasType hR) (hasTypeSmall_to_hasType hE)
  | .quotMk _ hQ ha => .quotMk (hasTypeSmall_to_hasType hQ) (hasTypeSmall_to_hasType ha)
  | .quotRec _ _ hQ hm ho hrp hsc =>
    .quotRec (hasTypeSmall_to_hasType hQ) (hasTypeSmall_to_hasType hm) (hasTypeSmall_to_hasType ho)
      (hasTypeSmall_to_hasType hrp) (hasTypeSmall_to_hasType hsc)
  | .obsEq _ hA ha hb => .obsEq (hasTypeSmall_to_hasType hA) (hasTypeSmall_to_hasType ha) (hasTypeSmall_to_hasType hb)
  | .refl _ hA ha => .refl (hasTypeSmall_to_hasType hA) (hasTypeSmall_to_hasType ha)
  | .substS _ hA hP ha hb he hp =>
    .substS (hasTypeSmall_to_hasType hA) (hasTypeSmall_to_hasType hP) (hasTypeSmall_to_hasType ha)
      (hasTypeSmall_to_hasType hb) (hasTypeSmall_to_hasType he) (hasTypeSmall_to_hasType hp)
  | .cast _ hA hB he hv =>
    .cast (hasTypeSmall_to_hasType hA) (hasTypeSmall_to_hasType hB) (hasTypeSmall_to_hasType he) (hasTypeSmall_to_hasType hv)
  | .castRefl _ hA he hv =>
    .castRefl (hasTypeSmall_to_hasType hA) (hasTypeSmall_to_hasType he) (hasTypeSmall_to_hasType hv)
  | .conv _ ht _ hB hEq => .conv (hasTypeSmall_to_hasType ht) (hasTypeSmall_to_hasType hB) (defEqSmall_to_defEq hEq)
  | .convSmall _ _ ht hB hEq => .conv (hasTypeSmall_to_hasType ht) (hasTypeSmall_to_hasType hB) (defEqSmall_to_defEq hEq)
  | .convSortEqv _ hEq ht => .conv (hasTypeSmall_to_hasType ht) (.sort _ _) (.sortEq hEq)
  | .convRed ht hr => .convRed (hasTypeSmall_to_hasType ht) hr
  | .weakenClosed (Γ := Γ) ht hst hsA =>
    let rec go : ∀ Δ : Ctx, HasType Env.empty [] _ _ → HasType Env.empty Δ _ _
      | [], h0 => h0
      | B :: rest, h0 => by
        have hw := Aletheia.Proofs.hasType_weaken
          (env := Env.empty) (B := B) Aletheia.Proofs.closedTyEnv_empty (go rest h0)
        rwa [hst, hsA] at hw
    go Γ (hasTypeSmall_to_hasType ht)

theorem defEqSmall_to_defEq {Γ t1 t2 A} (h : DefEqSmall Γ t1 t2 A) : DefEq Env.empty Γ t1 t2 A :=
  match h with
  | .refl Γ t A => .refl Γ t A
  | .redL hr he => .redL hr (defEqSmall_to_defEq he)
  | .redR hr he => .redR hr (defEqSmall_to_defEq he)
  | .redTy hr he => .redTy hr (defEqSmall_to_defEq he)
  | .spropIrrel hA => .spropIrrel (hasTypeSmall_to_hasType hA)
  | .etaPi hb => .etaPi (defEqSmall_to_defEq hb)
  | .etaSigma h1 h2 => .etaSigma (defEqSmall_to_defEq h1) (defEqSmall_to_defEq h2)
  | .etaULift hd => .etaULift (defEqSmall_to_defEq hd)
  | .etaUnit x y => .etaUnit x y
  | .etaEmpty x y => .etaEmpty x y
  | .btrueEq Γ => .btrueEq Γ
  | .bfalseEq Γ => .bfalseEq Γ
  | .supEq ha hf => .supEq (defEqSmall_to_defEq ha) (defEqSmall_to_defEq hf)
  | .quotMkEq ha => .quotMkEq (defEqSmall_to_defEq ha)
  | .sortEq h => .sortEq h
  | .uliftEq hu hv hA => .uliftEq hu hv (defEqSmall_to_defEq hA)
  | .piEq hd hc hA hB => .piEq hd hc (defEqSmall_to_defEq hA) (defEqSmall_to_defEq hB)
  | .sigmaEq hf hs hA hB => .sigmaEq hf hs (defEqSmall_to_defEq hA) (defEqSmall_to_defEq hB)
  | .unitSEq Γ s => .unitSEq Γ s
  | .emptySEq Γ s => .emptySEq Γ s
  | .unitEq Γ s => .unitEq Γ s
  | .emptyEq Γ s => .emptyEq Γ s
  | .boolEq Γ s => .boolEq Γ s
  | .wTypeEq hu hA hB => .wTypeEq hu (defEqSmall_to_defEq hA) (defEqSmall_to_defEq hB)
  | .quotEq hu hA hR => .quotEq hu (defEqSmall_to_defEq hA) (defEqSmall_to_defEq hR)
  | .obsEqCong hs hA hl hr => .obsEqCong hs (defEqSmall_to_defEq hA) (defEqSmall_to_defEq hl) (defEqSmall_to_defEq hr)
  | .boolRecType0 _ _ hleq hm hmT hmF ht hf hsc =>
    .neu (.boolRec hleq hm
      (.redTy hmT (defEqSmall_to_defEq ht))
      (.redTy hmF (defEqSmall_to_defEq hf))
      (defEqSmall_to_defEq hsc))
  | .neu hn => .neu (defEqNeuSmall_to_defEqNeu hn)

theorem defEqNeuSmall_to_defEqNeu {Γ n1 n2 T} (h : DefEqNeuSmall Γ n1 n2 T) : DefEqNeu Env.empty Γ n1 n2 T :=
  match h with
  | .var hlk => .var hlk
  | .app hf hr ha => .app (defEqNeuSmall_to_defEqNeu hf) hr (defEqSmall_to_defEq ha)
  | .fst hp hr => .fst (defEqNeuSmall_to_defEqNeu hp) hr
  | .snd hp hr => .snd (defEqNeuSmall_to_defEqNeu hp) hr
  | .uliftDown hu hv hA hx => .uliftDown hu hv (defEqSmall_to_defEq hA) (defEqSmall_to_defEq hx)
  | .exfalso hA1 hEq => .exfalso (hasTypeSmall_to_hasType hA1) (defEqSmall_to_defEq hEq)
  | .unitRec hm hme ho hsc => .unitRec hm (defEqSmall_to_defEq hme) (defEqSmall_to_defEq ho) (defEqSmall_to_defEq hsc)
  | .emptyRec hm hme hsc => .emptyRec hm (defEqSmall_to_defEq hme) (defEqSmall_to_defEq hsc)
  | .boolRec _ hm hme ht hf hsc =>
    .boolRec hm (defEqSmall_to_defEq hme) (defEqSmall_to_defEq ht) (defEqSmall_to_defEq hf) (defEqSmall_to_defEq hsc)
  | .wRec hu hm hA hB hme hst hsc =>
    .wRec hu hm (defEqSmall_to_defEq hA) (defEqSmall_to_defEq hB) (defEqSmall_to_defEq hme)
      (defEqSmall_to_defEq hst) (defEqSmall_to_defEq hsc)
  | .quotRec hu hm hA hR hme ho hsc =>
    .quotRec hu hm (defEqSmall_to_defEq hA) (defEqSmall_to_defEq hR) (defEqSmall_to_defEq hme)
      (defEqSmall_to_defEq ho) (defEqSmall_to_defEq hsc)
  | .cast hu hf ht hv => .cast hu (defEqSmall_to_defEq hf) (defEqSmall_to_defEq ht) (defEqSmall_to_defEq hv)

end

-- ==================== 5a. Semantic Context & Soundness Predicates + Helpers ====================

/-- Semantic context satisfaction: every bound variable `ix` in `Γ` carries a semantic value
    whose type matches the shifted syntactic type `Γ[ix]`. -/
def SemCtx (ρ : SemEnv) (Γ : Ctx) : Prop :=
  ∀ ix A, Γ[ix]? = some A → DenotesTy ρ (A.shift (ix + 1) 0) (ρ ix).1

theorem semCtx_nil (ρ : SemEnv) : SemCtx ρ [] := fun _ _ h => by cases h

theorem semCtx_ext {ρ : SemEnv} {Γ : Ctx} {A : Term} {S : SemTy}
    (hΓ : SemCtx ρ Γ) (hA : DenotesTy ρ A S) (x : SemEl S) :
    SemCtx (extEnv ρ S x) (A :: Γ) := by
  intro ix B hlk
  cases ix with
  | zero =>
    simp at hlk; subst hlk
    exact denotesTy_shift1 hA
  | succ k =>
    simp at hlk
    have hk := hΓ k B hlk
    have hsh : B.shift (k + 1 + 1) 0 = (B.shift (k + 1) 0).shift 1 0 := by
      rw [shift_eq_renTerm, shift_eq_renTerm, shift_eq_renTerm, renTerm_comp]
      exact congrArg (fun f => renTerm f B) (funext fun i => by simp [shiftRen]; omega)
    rw [hsh]
    exact denotesTy_shift1 hk

/-- Semantic interpretation of `HasTypeSmall Γ t A`:
    - either `A` denotes a semantic type `S` and `t` denotes a value `v : SemEl S`,
    - or `A` reduces to `Type 1` (`level0 l = 1`) and `t` itself denotes a `Type 1` semantic type `S`. -/
def SemHasType (ρ : SemEnv) (t A : Term) : Prop :=
  (∃ S, DenotesTy ρ A S ∧ ∃ v : SemEl S, Denotes ρ t ⟨S, v⟩) ∨
  (∃ l, ParRedStar Env.empty A (.sort (.type l)) ∧ level0 l = 1 ∧
    ∃ S, DenotesTy ρ t S ∧ SortMatches (.type l) S)

/-- Semantic interpretation of `DefEqSmall Γ t1 t2 A`:
    - at any semantic type `S` denoted by `A`, any denotations of `t1, t2` at `S` are equal;
    - at any sort `Sort s`, any `SemTy` denotations of `t1, t2` are equal. -/
def SemDefEq (ρ : SemEnv) (t1 t2 A : Term) : Prop :=
  (∀ S v1 v2, DenotesTy ρ A S → Denotes ρ t1 ⟨S, v1⟩ → Denotes ρ t2 ⟨S, v2⟩ → v1 = v2) ∧
  (∀ s S1 S2, ParRedStar Env.empty A (.sort s) →
    DenotesTy ρ t1 S1 → DenotesTy ρ t2 S2 → S1 = S2)

/-- Semantic interpretation of `DefEqNeuSmall Γ n1 n2 T`:
    1. Any non-`SProp` denotation of `n1` has type denoted by `T`.
    2. Any pair of non-`SProp` denotations of `n1` and `n2` share the same semantic type `S`.
    3. Any pair of denotations of `n1` and `n2` at the same semantic type `S` are equal values. -/
def SemDefEqNeu (ρ : SemEnv) (n1 n2 T : Term) : Prop :=
  (∀ S v1, (∀ P, S ≠ .sprop P) → Denotes ρ n1 ⟨S, v1⟩ → DenotesTy ρ T S) ∧
  (∀ S1 S2 v1 v2, (∀ P, S1 ≠ .sprop P) → (∀ P, S2 ≠ .sprop P) →
    Denotes ρ n1 ⟨S1, v1⟩ → Denotes ρ n2 ⟨S2, v2⟩ → S1 = S2) ∧
  (∀ S v1 v2, Denotes ρ n1 ⟨S, v1⟩ → Denotes ρ n2 ⟨S, v2⟩ → v1 = v2)

private theorem parRedStar_sort_eq_self {s1 s2 : USort}
    (h : ParRedStar Env.empty (.sort s1) (.sort s2)) : s1 = s2 :=
  Aletheia.Proofs.parRedStar_sort_inj rfl rfl h (.refl _)

private theorem denotesTy_sort_type_level1_absurd {ρ l S} (hl : level0 l = 1)
    (h : DenotesTy ρ (.sort (.type l)) S) : False := by
  cases h with
  | sprop h0 => exact denotes_sort_type_absurd (fun _ e => by cases e) h0
  | ty0 h0 => exact denotes_sort_type_absurd (fun _ e => by cases e) h0
  | sort0 hl0 => omega

private theorem semHasType_sort_to_denotesTy {ρ A s} (hs : SmallSort1 s)
    (h : SemHasType ρ A (.sort s)) :
    ∃ S, DenotesTy ρ A S ∧ SortMatches s S := by
  rcases h with ⟨Ssort, hSsort, v, hv⟩ | ⟨l, hr, hl1, S, hS, hsm⟩
  · rcases hs with rfl | ⟨l, rfl, hl⟩
    · have hEq : Ssort = .ty0 ⟨Prop, .sortSProp⟩ := denotesTy_unique hSsort (.ty0 .sortSProp)
      subst hEq
      cases v with | up P =>
      exact ⟨.sprop P, .sprop hv, trivial⟩
    · have h0 : level0 l = 0 := by
        cases hSsort with
        | sprop h0 => exact False.elim (denotes_sort_type_absurd (fun _ e => by cases e) h0)
        | ty0 h0 => exact False.elim (denotes_sort_type_absurd (fun _ e => by cases e) h0)
        | sort0 hl0 => exact hl0
      have hEq : Ssort = .sort0 := denotesTy_unique hSsort (.sort0 h0)
      subst hEq
      exact ⟨.ty0 v, .ty0 hv, h0⟩
  · have hEq := parRedStar_sort_eq_self hr
    subst hEq
    exact ⟨S, hS, hsm⟩

private theorem denotesTy_to_semHasType_sort {ρ A s S}
    (hA : DenotesTy ρ A S) (hsm : SortMatches s S) :
    SemHasType ρ A (.sort s) := by
  cases s with
  | sprop =>
    cases S with
    | sprop P =>
      cases hA with
      | sprop hD => exact Or.inl ⟨.ty0 ⟨Prop, .sortSProp⟩, .ty0 .sortSProp, ⟨P⟩, hD⟩
      | piFam fp _ _ _ => cases fp
    | _ => simp [SortMatches] at hsm
  | type l =>
    cases S with
    | ty0 c =>
      have hl : level0 l = 0 := hsm
      cases hA with
      | ty0 hD => exact Or.inl ⟨.sort0, .sort0 hl, c, hD⟩
      | piFam fp _ _ _ => cases fp
    | sprop _ => simp [SortMatches] at hsm
    | sort0 => exact Or.inr ⟨l, .refl _, hsm, .sort0, hA, hsm⟩
    | ulift01 c => exact Or.inr ⟨l, .refl _, hsm, .ulift01 c, hA, hsm⟩
    | famST0 P B => exact Or.inr ⟨l, .refl _, hsm, .famST0 P B, hA, hsm⟩
    | famT0 c B => exact Or.inr ⟨l, .refl _, hsm, .famT0 c B, hA, hsm⟩
    | famSort0 B => exact Or.inr ⟨l, .refl _, hsm, .famSort0 B, hA, hsm⟩
    | famULift01 c B => exact Or.inr ⟨l, .refl _, hsm, .famULift01 c B, hA, hsm⟩

private theorem semHasType_val {ρ t A S} (h : SemHasType ρ t A) (hA : DenotesTy ρ A S) :
    ∃ v : SemEl S, Denotes ρ t ⟨S, v⟩ := by
  rcases h with ⟨S', hA', v, hv⟩ | ⟨l, hr, hl1, _, _, _⟩
  · have hEq := denotesTy_unique hA hA'; subst hEq; exact ⟨v, hv⟩
  · exact False.elim (denotesTy_sort_type_level1_absurd hl1 (parRedStar_denotesTy hr hA))

private theorem semHasType_sprop_prop {ρ A} (h : SemHasType ρ A (.sort .sprop)) :
    ∃ P : Prop, Denotes ρ A ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨P⟩⟩ := by
  obtain ⟨S, hS, hsm⟩ := semHasType_sort_to_denotesTy (Or.inl rfl) h
  cases S with
  | sprop P =>
    cases hS with
    | sprop hD => exact ⟨P, hD⟩
    | piFam fp _ _ _ => cases fp
  | _ => simp [SortMatches] at hsm

private theorem semHasType_ty0_code {ρ u A} (hu : level0 u = 0) (h : SemHasType ρ A (.sort (.type u))) :
    ∃ c : U0, Denotes ρ A ⟨.sort0, c⟩ := by
  obtain ⟨S, hS, hsm⟩ := semHasType_sort_to_denotesTy (Or.inr ⟨u, rfl, by omega⟩) h
  cases S with
  | ty0 c =>
    cases hS with
    | ty0 hD => exact ⟨c, hD⟩
    | piFam fp _ _ _ => cases fp
  | sprop _ => simp [SortMatches] at hsm
  | sort0 => simp [SortMatches] at hsm; omega
  | ulift01 _ => simp [SortMatches] at hsm; omega
  | famST0 _ _ => simp [SortMatches] at hsm; omega
  | famT0 _ _ => simp [SortMatches] at hsm; omega
  | famSort0 _ => simp [SortMatches] at hsm; omega
  | famULift01 _ _ => simp [SortMatches] at hsm; omega

private theorem PiForm.eta_ext {Spi Sdom Scod} (pf : PiForm Spi Sdom Scod)
    {f g : SemEl Spi} (h : ∀ x : SemEl Sdom, pf.mkApp f x = pf.mkApp g x) : f = g := by
  cases pf with
  | propS _ _ | propT0 _ _ | propSort0 _ | propULift01 _ _ =>
    cases f with | up p1 => cases g with | up p2 => cases p1; cases p2; rfl
  | ty0S _ _ =>
    cases f with | up f1 => cases g with | up f2 =>
    congr 1; funext p; exact congrArg ULift.down (h ⟨⟨p⟩⟩)
  | ty0T0 _ _ =>
    cases f with | up f1 => cases g with | up f2 =>
    congr 1; funext a; exact congrArg ULift.down (h ⟨a⟩)
  | famS _ _ => funext p; exact h ⟨⟨p⟩⟩
  | famT0 _ _ => funext a; exact h ⟨a⟩
  | famSort0 _ => funext c; exact h c
  | famULift01 _ _ => funext a; exact h ⟨a⟩

private theorem SigForm.eta_ext {Ssig S1 S2} (sf : SigForm Ssig S1 S2)
    {p q : SemEl Ssig}
    (h1 : sf.mkFst p = sf.mkFst q)
    (h2 : h1 ▸ sf.mkSnd p = sf.mkSnd q) : p = q := by
  cases sf with
  | propSS _ _ =>
    cases p with | up p1 => cases q with | up q1 => cases p1; cases q1; rfl
  | ty0T0S _ _ =>
    cases p with | up p1 => cases q with | up q1 =>
    cases p1; cases q1
    have hf : _ = _ := congrArg ULift.down h1
    subst hf; rfl
  | ty0ST0 _ _ =>
    cases p with | up p1 => cases q with | up q1 =>
    cases p1; cases q1
    dsimp [SigForm.mkFst, SigForm.mkSnd] at h1 h2
    have hs := ULift.up.inj h2
    subst hs; rfl
  | ty0T0T0 _ _ =>
    cases p with | up p1 => cases q with | up q1 =>
    cases p1; cases q1
    dsimp [SigForm.mkFst, SigForm.mkSnd] at h1 h2
    have hf := ULift.up.inj h1
    subst hf
    have hs := ULift.up.inj h2
    subst hs; rfl

/-- Extract the domain/codomain `DenotesTy` and `PiForm` from `DenotesTy ρ (.pi nm ds cs A B) Spi`. -/
private theorem inv_denotesTy_pi {ρ nm ds cs A B Spi}
    (h : DenotesTy ρ (.pi nm ds cs A B) Spi) :
    ∃ Sdom Scod, Nonempty (PiForm Spi Sdom Scod) ∧
      DenotesTy ρ A Sdom ∧ (∀ x : SemEl Sdom, DenotesTy (extEnv ρ Sdom x) B (Scod x)) := by
  cases h with
  | sprop hD =>
    cases hD with
    | piProp pp hA hB => exact ⟨_, _, ⟨pp.toPiForm⟩, hA, fun x => .sprop (hB x)⟩
  | ty0 hD =>
    cases hD with
    | piTy0S _ hA hB => exact ⟨_, _, ⟨.ty0S _ _⟩, .sprop hA, fun p => .ty0 (hB p.down.down)⟩
    | piTy0T0 _ _ hA hB => exact ⟨_, _, ⟨.ty0T0 _ _⟩, .ty0 hA, fun a => .ty0 (hB a.down)⟩
  | piFam fp hA hB _ => exact ⟨_, _, ⟨fp.toPiForm⟩, hA, hB⟩

/-- Extract the component `DenotesTy` and `SigForm` from `DenotesTy ρ (.sigma nm fs ss A B) Ssig`. -/
private theorem inv_denotesTy_sigma {ρ nm fs ss A B Ssig}
    (h : DenotesTy ρ (.sigma nm fs ss A B) Ssig) :
    ∃ S1 S2, Nonempty (SigForm Ssig S1 S2) ∧
      DenotesTy ρ A S1 ∧ (∀ x : SemEl S1, DenotesTy (extEnv ρ S1 x) B (S2 x)) := by
  cases h with
  | sprop hD =>
    cases hD with
    | sigProp hA hB => exact ⟨_, _, ⟨.propSS _ _⟩, .sprop hA, fun p => .sprop (hB p.down.down)⟩
  | ty0 hD =>
    cases hD with
    | sigT0S _ hA hB => exact ⟨_, _, ⟨.ty0T0S _ _⟩, .ty0 hA, fun a => .sprop (hB a.down)⟩
    | sigST0 _ hA hB => exact ⟨_, _, ⟨.ty0ST0 _ _⟩, .sprop hA, fun p => .ty0 (hB p.down.down)⟩
    | sigT0T0 _ _ hA hB => exact ⟨_, _, ⟨.ty0T0T0 _ _⟩, .ty0 hA, fun a => .ty0 (hB a.down)⟩

private def SemTy.spropProp : SemTy → Prop
  | .sprop P => P
  | _ => True

private def SemTy.ty0Code : SemTy → U0
  | .ty0 c => c
  | _ => ⟨PUnit, .unit⟩

/-- Construct `DenotesTy ρ (.pi nm ds cs A B) Spi` and `SortMatches (USort.piSort ds cs) Spi`
    from `SmallPiDom ds A`, `SmallSort1 cs`, and domain/codomain `DenotesTy`. -/
private theorem mk_denotesTy_pi {ρ nm ds cs A B Sdom} {Scod : SemEl Sdom → SemTy}
    (hdom : SmallPiDom ds A) (hcs : SmallSort1 cs)
    (hA : DenotesTy ρ A Sdom) (hsmA : SortMatches ds Sdom)
    (hB : ∀ x : SemEl Sdom, DenotesTy (extEnv ρ Sdom x) B (Scod x))
    (hsmB : ∀ x : SemEl Sdom, SortMatches cs (Scod x)) :
    ∃ Spi, Nonempty (PiForm Spi Sdom Scod) ∧
      DenotesTy ρ (.pi nm ds cs A B) Spi ∧ SortMatches (USort.piSort ds cs) Spi := by
  have hSdomForm :
      (ds = .sprop ∧ ∃ P, Sdom = .sprop P) ∨
      (∃ ld, ds = .type ld ∧ level0 ld = 0 ∧ ∃ cA, Sdom = .ty0 cA) ∨
      (∃ ld, ds = .type ld ∧ level0 ld = 1 ∧ Sdom = .sort0) ∨
      (∃ ld, ds = .type ld ∧ level0 ld = 1 ∧ ∃ cA, Sdom = .ulift01 cA) := by
    rcases hdom with (rfl | ⟨ld, rfl, hld⟩) | ⟨ld, rfl, hld, hAred⟩
    · cases Sdom with | sprop P => exact Or.inl ⟨rfl, P, rfl⟩ | _ => simp [SortMatches] at hsmA
    · cases Sdom with
      | ty0 cA => exact Or.inr (Or.inl ⟨ld, rfl, hld, cA, rfl⟩)
      | sprop _ => simp [SortMatches] at hsmA
      | sort0 | ulift01 _ | famST0 _ _ | famT0 _ _ | famSort0 _ | famULift01 _ _ =>
        simp [SortMatches] at hsmA; omega
    · rcases hAred with ⟨l0, hr, hl0⟩ | ⟨u, v, A0, hr, hu, hv⟩
      · have hT := parRedStar_denotesTy hr hA
        exact Or.inr (Or.inr (Or.inl ⟨ld, rfl, hld, denotesTy_unique hT (.sort0 hl0)⟩))
      · have hT := parRedStar_denotesTy hr hA
        cases hT with
        | sprop h0 => obtain ⟨_, _, _, _, heq⟩ := inv_ulift (fun _ e => by cases e) h0; cases heq
        | ty0 h0 => obtain ⟨_, _, hv0, _, _⟩ := inv_ulift (fun _ e => by cases e) h0; omega
        | ulift01 _ _ _ => exact Or.inr (Or.inr (Or.inr ⟨ld, rfl, hld, _, rfl⟩))
  rcases hcs with rfl | ⟨lc, rfl, hlc⟩
  · -- Codomain in `SProp`
    have hQex : ∃ Q : SemEl Sdom → Prop, Scod = fun x => .sprop (Q x) :=
      ⟨fun x => (Scod x).spropProp, funext fun x => by
        have hx := hsmB x
        cases hEq : Scod x with
        | sprop P => simp [SemTy.spropProp, hEq]
        | _ => rw [hEq] at hx; simp [SortMatches] at hx⟩
    obtain ⟨Q, rfl⟩ := hQex
    have hBD : ∀ x, Denotes (extEnv ρ Sdom x) B ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨Q x⟩⟩ := fun x => by
      cases hB x with | sprop hD => exact hD | piFam fp _ _ _ => cases fp
    rcases hSdomForm with ⟨rfl, P, rfl⟩ | ⟨ld, rfl, hld, cA, rfl⟩ | ⟨ld, rfl, hld, rfl⟩ | ⟨ld, rfl, hld, cA, rfl⟩
    · refine ⟨.sprop (∀ p : P, Q ⟨⟨p⟩⟩), ⟨.propS P (fun p => Q ⟨⟨p⟩⟩)⟩,
        .sprop (.piProp (.propS P (fun p => Q ⟨⟨p⟩⟩)) hA hBD), trivial⟩
    · refine ⟨.sprop (∀ a : cA.1, Q ⟨a⟩), ⟨.propT0 cA (fun a => Q ⟨a⟩)⟩,
        .sprop (.piProp (.propT0 ld hld cA (fun a => Q ⟨a⟩)) hA hBD), trivial⟩
    · refine ⟨.sprop (∀ c : U0, Q c), ⟨.propSort0 Q⟩,
        .sprop (.piProp (.propSort0 ld hld Q) hA hBD), trivial⟩
    · refine ⟨.sprop (∀ a : cA.1, Q ⟨a⟩), ⟨.propULift01 cA (fun a => Q ⟨a⟩)⟩,
        .sprop (.piProp (.propULift01 ld hld cA (fun a => Q ⟨a⟩)) hA hBD), trivial⟩
  · -- Codomain in `Type lc` (`level0 lc ≤ 1`)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlc with hlc0 | hlc1
    · -- `level0 lc = 0`
      rcases hSdomForm with ⟨rfl, P, rfl⟩ | ⟨ld, rfl, hld, cA, rfl⟩ | ⟨ld, rfl, hld, rfl⟩ | ⟨ld, rfl, hld, cA, rfl⟩
      · have hBex : ∃ cB : P → U0, Scod = fun p => .ty0 (cB p.down.down) :=
          ⟨fun p => (Scod ⟨⟨p⟩⟩).ty0Code, funext fun ⟨⟨p⟩⟩ => by
            have hp := hsmB ⟨⟨p⟩⟩
            cases hEq : Scod ⟨⟨p⟩⟩ with
            | ty0 c => simp [SemTy.ty0Code, hEq]
            | sprop _ => rw [hEq] at hp; simp [SortMatches] at hp
            | _ => rw [hEq] at hp; simp [SortMatches] at hp; omega⟩
        obtain ⟨cB, rfl⟩ := hBex
        cases hA with
        | sprop hAD =>
          have hBD : ∀ p : P, Denotes (extEnv ρ (.sprop P) ⟨⟨p⟩⟩) B ⟨.sort0, cB p⟩ := fun p => by
            cases hB ⟨⟨p⟩⟩ with | ty0 hD => exact hD | piFam fp _ _ _ => cases fp
          refine ⟨.ty0 ⟨∀ p : P, (cB p).1, .piST0 P (fun p => (cB p).2)⟩, ⟨.ty0S P cB⟩,
            .ty0 (.piTy0S hlc0 hAD hBD), hlc0⟩
        | piFam fp _ _ _ => cases fp
      · have hBex : ∃ cB : cA.1 → U0, Scod = fun a => .ty0 (cB a.down) :=
          ⟨fun a => (Scod ⟨a⟩).ty0Code, funext fun ⟨a⟩ => by
            have ha := hsmB ⟨a⟩
            cases hEq : Scod ⟨a⟩ with
            | ty0 c => simp [SemTy.ty0Code, hEq]
            | sprop _ => rw [hEq] at ha; simp [SortMatches] at ha
            | _ => rw [hEq] at ha; simp [SortMatches] at ha; omega⟩
        obtain ⟨cB, rfl⟩ := hBex
        cases hA with
        | ty0 hAD =>
          have hBD : ∀ a : cA.1, Denotes (extEnv ρ (.ty0 cA) ⟨a⟩) B ⟨.sort0, cB a⟩ := fun a => by
            cases hB ⟨a⟩ with | ty0 hD => exact hD | piFam fp _ _ _ => cases fp
          refine ⟨.ty0 ⟨∀ a : cA.1, (cB a).1, .piT0T0 cA.2 (fun a => (cB a).2)⟩, ⟨.ty0T0 cA cB⟩,
            .ty0 (.piTy0T0 hld hlc0 hAD hBD), by simp [USort.piSort, SortMatches, level0_mkMax, hld, hlc0]⟩
        | piFam fp _ _ _ => cases fp
      · refine ⟨.famSort0 Scod, ⟨.famSort0 Scod⟩,
          .piFam (.famSort0 ld lc hld (by omega) Scod) hA hB hsmB,
          by simp [USort.piSort, SortMatches, level0_mkMax, hld, hlc0]⟩
      · refine ⟨.famULift01 cA (fun a => Scod ⟨a⟩), ⟨.famULift01 cA (fun a => Scod ⟨a⟩)⟩,
          .piFam (.famULift01 ld lc hld (by omega) cA (fun a => Scod ⟨a⟩)) hA hB hsmB,
          by simp [USort.piSort, SortMatches, level0_mkMax, hld, hlc0]⟩
    · -- `level0 lc = 1`
      rcases hSdomForm with ⟨rfl, P, rfl⟩ | ⟨ld, rfl, hld, cA, rfl⟩ | ⟨ld, rfl, hld, rfl⟩ | ⟨ld, rfl, hld, cA, rfl⟩
      · refine ⟨.famST0 P (fun p => Scod ⟨⟨p⟩⟩), ⟨.famS P (fun p => Scod ⟨⟨p⟩⟩)⟩,
          .piFam (.famS lc hlc1 P (fun p => Scod ⟨⟨p⟩⟩)) hA hB hsmB, hlc1⟩
      · refine ⟨.famT0 cA (fun a => Scod ⟨a⟩), ⟨.famT0 cA (fun a => Scod ⟨a⟩)⟩,
          .piFam (.famT0 ld lc hld hlc1 cA (fun a => Scod ⟨a⟩)) hA hB hsmB,
          by simp [USort.piSort, SortMatches, level0_mkMax, hld, hlc1]⟩
      · refine ⟨.famSort0 Scod, ⟨.famSort0 Scod⟩,
          .piFam (.famSort0 ld lc hld (by omega) Scod) hA hB hsmB,
          by simp [USort.piSort, SortMatches, level0_mkMax, hld, hlc1]⟩
      · refine ⟨.famULift01 cA (fun a => Scod ⟨a⟩), ⟨.famULift01 cA (fun a => Scod ⟨a⟩)⟩,
          .piFam (.famULift01 ld lc hld (by omega) cA (fun a => Scod ⟨a⟩)) hA hB hsmB,
          by simp [USort.piSort, SortMatches, level0_mkMax, hld, hlc1]⟩

/-- Construct `MotiveForm ms cBase Sm` and `DenotesTy ρ (.pi "_" (.type u) ms.sortOf base (.sort ms)) Sm`
    for any `SmallSort0 ms` and `base` denoting `cBase : U0`. -/
private theorem mk_motiveForm {ρ u base ms cBase}
    (hu : level0 u = 0) (hms : SmallSort0 ms) (hBase : Denotes ρ base ⟨.sort0, cBase⟩) :
    ∃ Sm, Nonempty (MotiveForm ms cBase Sm) ∧
      DenotesTy ρ (.pi "_" (.type u) ms.sortOf base (.sort ms)) Sm := by
  rcases hms with rfl | ⟨lm, rfl, hlm⟩
  · refine ⟨.ty0 ⟨cBase.1 → Prop, .piT0T0 cBase.2 (fun _ => .sortSProp)⟩, ⟨.sprop cBase⟩,
      .ty0 (.piTy0T0 hu rfl hBase (fun _ => .sortSProp))⟩
  · have hlm1 : level0 (.succ lm) = 1 := by change level0 lm + 1 = 1; omega
    refine ⟨.famT0 cBase (fun _ => .sort0), ⟨.ty0 lm hlm cBase⟩,
      .piFam (.famT0 u (.succ lm) hu hlm1 cBase (fun _ => .sort0)) (.ty0 hBase)
        (fun _ => .sort0 hlm) (fun _ => hlm1)⟩

/-- `DenotesTy` for `Term.isEquivType u A R`. -/
private theorem denotesTy_isEquivType {ρ u A R cA} {vR : cA.1 → cA.1 → Prop}
    (hu : level0 u = 0) (hA : Denotes ρ A ⟨.sort0, cA⟩)
    (hR : Denotes ρ R ⟨.ty0 ⟨cA.1 → cA.1 → Prop,
      .piT0T0 cA.2 (fun _ => .piT0T0 cA.2 (fun _ => .sortSProp))⟩, ⟨vR⟩⟩) :
    DenotesTy ρ (Term.isEquivType u A R) (.sprop (EquivProp vR)) := by
  let pfRa := PiForm.ty0T0 cA (fun _ => ⟨cA.1 → Prop, .piT0T0 cA.2 (fun _ => .sortSProp)⟩)
  let pfRb := PiForm.ty0T0 cA (fun _ => ⟨Prop, .sortSProp⟩)
  have hRefl : Denotes ρ (.pi "x" (.type u) .sprop A (.app (.app (R.shift 1 0) (.var 0)) (.var 0)))
      ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨∀ x : cA.1, vR x x⟩⟩ :=
    .piProp (.propT0 u hu cA (fun x => vR x x)) (.ty0 hA) fun ⟨x⟩ =>
      .app pfRb (.app pfRa (denotes_shift1 hR) (Denotes.var (i := 0))) (Denotes.var (i := 0))
  have hSymm : Denotes ρ
      (.pi "x" (.type u) .sprop A
        (.pi "y" (.type u) .sprop (A.shift 1 0)
          (.pi "_" .sprop .sprop (.app (.app (R.shift 2 0) (.var 1)) (.var 0))
            (.app (.app (R.shift 3 0) (.var 1)) (.var 2)))))
      ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨∀ x y : cA.1, vR x y → vR y x⟩⟩ := by
    refine .piProp (.propT0 u hu cA (fun x => ∀ y, vR x y → vR y x)) (.ty0 hA) fun ⟨x⟩ => ?_
    refine .piProp (.propT0 u hu cA (fun y => vR x y → vR y x)) (.ty0 (denotes_shift1 hA)) fun ⟨y⟩ => ?_
    let ρ2 := extEnv (extEnv ρ (.ty0 cA) ⟨x⟩) (.ty0 cA) ⟨y⟩
    have hRxy : Denotes ρ2 (.app (.app (R.shift 2 0) (.var 1)) (.var 0))
        ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨vR x y⟩⟩ :=
      .app pfRb (.app pfRa (denotes_shiftN 2 hR (fun _ => rfl)) (Denotes.var (i := 1))) (Denotes.var (i := 0))
    exact .piProp (.propS (vR x y) (fun _ => vR y x)) (.sprop hRxy) fun _ =>
      .app pfRb (.app pfRa (denotes_shiftN 3 hR (fun _ => rfl)) (Denotes.var (i := 1))) (Denotes.var (i := 2))
  have hTrans : Denotes ρ
      (.pi "x" (.type u) .sprop A
        (.pi "y" (.type u) .sprop (A.shift 1 0)
          (.pi "z" (.type u) .sprop (A.shift 2 0)
            (.pi "_" .sprop .sprop (.app (.app (R.shift 3 0) (.var 2)) (.var 1))
              (.pi "_" .sprop .sprop (.app (.app (R.shift 4 0) (.var 2)) (.var 1))
                (.app (.app (R.shift 5 0) (.var 4)) (.var 2)))))))
      ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨∀ x y z : cA.1, vR x y → vR y z → vR x z⟩⟩ := by
    refine .piProp (.propT0 u hu cA (fun x => ∀ y z, vR x y → vR y z → vR x z)) (.ty0 hA) fun ⟨x⟩ => ?_
    refine .piProp (.propT0 u hu cA (fun y => ∀ z, vR x y → vR y z → vR x z)) (.ty0 (denotes_shift1 hA)) fun ⟨y⟩ => ?_
    refine .piProp (.propT0 u hu cA (fun z => vR x y → vR y z → vR x z)) (.ty0 (denotes_shiftN 2 hA (fun _ => rfl))) fun ⟨z⟩ => ?_
    let ρ3 := extEnv (extEnv (extEnv ρ (.ty0 cA) ⟨x⟩) (.ty0 cA) ⟨y⟩) (.ty0 cA) ⟨z⟩
    have hRxy : Denotes ρ3 (.app (.app (R.shift 3 0) (.var 2)) (.var 1))
        ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨vR x y⟩⟩ :=
      .app pfRb (.app pfRa (denotes_shiftN 3 hR (fun _ => rfl)) (Denotes.var (i := 2))) (Denotes.var (i := 1))
    refine .piProp (.propS (vR x y) (fun _ => vR y z → vR x z)) (.sprop hRxy) fun h1 => ?_
    let ρ4 := extEnv ρ3 (.sprop (vR x y)) h1
    have hRyz : Denotes ρ4 (.app (.app (R.shift 4 0) (.var 2)) (.var 1))
        ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨vR y z⟩⟩ :=
      .app pfRb (.app pfRa (denotes_shiftN 4 hR (fun _ => rfl)) (Denotes.var (i := 2))) (Denotes.var (i := 1))
    exact .piProp (.propS (vR y z) (fun _ => vR x z)) (.sprop hRyz) fun _ =>
      .app pfRb (.app pfRa (denotes_shiftN 5 hR (fun _ => rfl)) (Denotes.var (i := 4))) (Denotes.var (i := 2))
  exact .sprop (denotes_eq_prop_val (denotes_andS hRefl (denotes_andS hSymm hTrans))
    (propext ⟨fun ⟨hr, hs, ht⟩ => ⟨hr, hs, ht⟩, fun ⟨hr, hs, ht⟩ => ⟨hr, hs, ht⟩⟩))

/-- `DenotesTy` for `Term.wStepType u A B ms m`. -/
private theorem denotesTy_wStepType {ρ u A B ms m} {cA : U0} {Sm : SemTy} {cB : cA.1 → U0}
    (mf : MotiveForm ms ⟨WType cA.1 (fun a => (cB a).1), .w0 cA.2 (fun a => (cB a).2)⟩ Sm)
    {vm : SemEl Sm} (hu : level0 u = 0)
    (hA : Denotes ρ A ⟨.sort0, cA⟩)
    (hB : Denotes ρ B ⟨.famT0 cA (fun _ => .sort0), cB⟩)
    (hm : Denotes ρ m ⟨Sm, vm⟩) :
    DenotesTy ρ (Term.wStepType u A B ms m) (mf.wStepTy vm) := by
  let cW : U0 := ⟨WType cA.1 (fun a => (cB a).1), .w0 cA.2 (fun a => (cB a).2)⟩
  dsimp only [Term.wStepType, MotiveForm.wStepTy]
  have hw2 : ((Term.wType u A B).shift 1 0).shift 1 0 = (Term.wType u A B).shift 2 0 := by
    rw [shift_eq_renTerm, shift_eq_renTerm, shift_eq_renTerm, renTerm_comp]
    exact congrArg (fun f => renTerm f (Term.wType u A B)) (funext fun i => by simp [shiftRen])
  cases mf with
  | sprop _ =>
    dsimp only [USort.piSort, USort.isSProp]
    refine .sprop (.piProp (.propT0 u hu cA _) (.ty0 hA) fun ⟨a⟩ => ?_)
    let ρ1 := extEnv ρ (.ty0 cA) ⟨a⟩
    have hBa1 : Denotes ρ1 (.app (B.shift 1 0) (.var 0)) ⟨.sort0, cB a⟩ :=
      .app (.famT0 cA (fun _ => .sort0)) (denotes_shift1 hB) (Denotes.var (i := 0))
    have hfDom : Denotes ρ1 (.pi "b" (.type u) (.type u) (.app (B.shift 1 0) (.var 0))
        (((Term.wType u A B).shift 1 0).shift 1 0))
        ⟨.sort0, ⟨(cB a).1 → cW.1, .piT0T0 (cB a).2 (fun _ => cW.2)⟩⟩ := by
      rw [hw2]
      exact .piTy0T0 hu hu hBa1 fun _ => .wType hu (denotes_shiftN 2 hA (fun _ => rfl)) (denotes_shiftN 2 hB (fun _ => rfl))
    refine .piProp (.propT0 u hu ⟨(cB a).1 → cW.1, .piT0T0 (cB a).2 (fun _ => cW.2)⟩ _) (.ty0 hfDom) fun ⟨f⟩ => ?_
    let ρ2 := extEnv ρ1 (.ty0 ⟨(cB a).1 → cW.1, .piT0T0 (cB a).2 (fun _ => cW.2)⟩) ⟨f⟩
    have hBa2 : Denotes ρ2 (.app (B.shift 2 0) (.var 1)) ⟨.sort0, cB a⟩ :=
      .app (.famT0 cA (fun _ => .sort0)) (denotes_shiftN 2 hB (fun _ => rfl)) (Denotes.var (i := 1))
    have hihDom : Denotes ρ2
        (.pi "b" (.type u) .sprop (.app (B.shift 2 0) (.var 1))
          (.app (m.shift 3 0) (.app (.var 1) (.var 0))))
        ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨∀ b : (cB a).1, vm.down (f b)⟩⟩ := by
      refine .piProp (.propT0 u hu (cB a) (fun b => vm.down (f b))) (.ty0 hBa2) fun ⟨b⟩ => ?_
      let ρ3 := extEnv ρ2 (.ty0 (cB a)) ⟨b⟩
      have hfb : Denotes ρ3 (.app (.var 1) (.var 0)) ⟨.ty0 cW, ⟨f b⟩⟩ :=
        .app (.ty0T0 (cB a) (fun _ => cW)) (Denotes.var (i := 1)) (Denotes.var (i := 0))
      exact .app (.ty0T0 cW (fun _ => ⟨Prop, .sortSProp⟩)) (denotes_shiftN 3 hm (fun _ => rfl)) hfb
    refine .piProp (.propS (∀ b : (cB a).1, vm.down (f b)) (fun _ => vm.down (.sup a f))) (.sprop hihDom) fun hih => ?_
    let ρ3 := extEnv ρ2 (.sprop (∀ b : (cB a).1, vm.down (f b))) hih
    have hsup : Denotes ρ3 (.sup u (A.shift 3 0) (B.shift 3 0) (.var 2) (.var 1)) ⟨.ty0 cW, ⟨.sup a f⟩⟩ :=
      .sup hu (denotes_shiftN 3 hA (fun _ => rfl)) (denotes_shiftN 3 hB (fun _ => rfl)) (Denotes.var (i := 2)) (Denotes.var (i := 1))
    exact .app (.ty0T0 cW (fun _ => ⟨Prop, .sortSProp⟩)) (denotes_shiftN 3 hm (fun _ => rfl)) hsup
  | ty0 lm hlm _ =>
    dsimp only [USort.piSort, USort.isSProp]
    have hlm0 : level0 (Level.mkMax u lm) = 0 := by simp [level0_mkMax, hu, hlm]
    have h1 : level0 (Level.mkMax (Level.mkMax u lm) lm) = 0 := by simp [level0_mkMax, hu, hlm]
    have h2 : level0 (Level.mkMax u (Level.mkMax (Level.mkMax u lm) lm)) = 0 := by simp [level0_mkMax, hu, hlm]
    let cF : cA.1 → U0 := fun a => ⟨(cB a).1 → cW.1, .piT0T0 (cB a).2 (fun _ => cW.2)⟩
    let cIH : ∀ a : cA.1, (cF a).1 → U0 := fun a f =>
      ⟨∀ b : (cB a).1, (vm (f b)).1, .piT0T0 (cB a).2 (fun b => (vm (f b)).2)⟩
    let cR2 : ∀ a : cA.1, (cF a).1 → U0 := fun a f =>
      ⟨(cIH a f).1 → (vm (.sup a f)).1, .piT0T0 (cIH a f).2 (fun _ => (vm (.sup a f)).2)⟩
    let cR1 : cA.1 → U0 := fun a =>
      ⟨∀ f : (cF a).1, (cR2 a f).1, .piT0T0 (cF a).2 (fun f => (cR2 a f).2)⟩
    refine .ty0 (Denotes.piTy0T0 (cB := cR1) hu h2 hA fun a => ?_)
    let ρ1 := extEnv ρ (.ty0 cA) ⟨a⟩
    have hBa1 : Denotes ρ1 (.app (B.shift 1 0) (.var 0)) ⟨.sort0, cB a⟩ :=
      .app (.famT0 cA (fun _ => .sort0)) (denotes_shift1 hB) (Denotes.var (i := 0))
    have hfDom : Denotes ρ1 (.pi "b" (.type u) (.type u) (.app (B.shift 1 0) (.var 0))
        (((Term.wType u A B).shift 1 0).shift 1 0)) ⟨.sort0, cF a⟩ := by
      rw [hw2]
      exact .piTy0T0 hu hu hBa1 fun _ => .wType hu (denotes_shiftN 2 hA (fun _ => rfl)) (denotes_shiftN 2 hB (fun _ => rfl))
    refine Denotes.piTy0T0 (cB := cR2 a) hu h1 hfDom fun f => ?_
    let ρ2 := extEnv ρ1 (.ty0 (cF a)) ⟨f⟩
    have hBa2 : Denotes ρ2 (.app (B.shift 2 0) (.var 1)) ⟨.sort0, cB a⟩ :=
      .app (.famT0 cA (fun _ => .sort0)) (denotes_shiftN 2 hB (fun _ => rfl)) (Denotes.var (i := 1))
    have hihDom : Denotes ρ2
        (.pi "b" (.type u) (.type lm) (.app (B.shift 2 0) (.var 1))
          (.app (m.shift 3 0) (.app (.var 1) (.var 0)))) ⟨.sort0, cIH a f⟩ := by
      refine .piTy0T0 hu hlm hBa2 fun b => ?_
      let ρ3 := extEnv ρ2 (.ty0 (cB a)) ⟨b⟩
      have hfb : Denotes ρ3 (.app (.var 1) (.var 0)) ⟨.ty0 cW, ⟨f b⟩⟩ :=
        .app (.ty0T0 (cB a) (fun _ => cW)) (Denotes.var (i := 1)) (Denotes.var (i := 0))
      exact .app (.famT0 cW (fun _ => .sort0)) (denotes_shiftN 3 hm (fun _ => rfl)) hfb
    refine Denotes.piTy0T0 (cB := fun _ => vm (.sup a f)) hlm0 hlm hihDom fun ih => ?_
    let ρ3 := extEnv ρ2 (.ty0 (cIH a f)) ⟨ih⟩
    have hsup : Denotes ρ3 (.sup u (A.shift 3 0) (B.shift 3 0) (.var 2) (.var 1)) ⟨.ty0 cW, ⟨.sup a f⟩⟩ :=
      .sup hu (denotes_shiftN 3 hA (fun _ => rfl)) (denotes_shiftN 3 hB (fun _ => rfl)) (Denotes.var (i := 2)) (Denotes.var (i := 1))
    exact .app (.famT0 cW (fun _ => .sort0)) (denotes_shiftN 3 hm (fun _ => rfl)) hsup

/-- `DenotesTy` for `Term.quotOnMkType u A R E ms m`. -/
private theorem denotesTy_quotOnMkType {ρ u A R E ms m cA Sm}
    {vR : cA.1 → cA.1 → Prop} {hE : EquivProp vR}
    (mf : MotiveForm ms ⟨Quot vR, .quot0 cA.2 vR hE.toEquivalence⟩ Sm)
    {vm : SemEl Sm} (hu : level0 u = 0)
    (hA : Denotes ρ A ⟨.sort0, cA⟩)
    (hR : Denotes ρ R ⟨.ty0 ⟨cA.1 → cA.1 → Prop,
      .piT0T0 cA.2 (fun _ => .piT0T0 cA.2 (fun _ => .sortSProp))⟩, ⟨vR⟩⟩)
    (hED : Denotes ρ E ⟨.sprop (EquivProp vR), ⟨⟨hE⟩⟩⟩)
    (hm : Denotes ρ m ⟨Sm, vm⟩) :
    DenotesTy ρ (Term.quotOnMkType u A R E ms m) (mf.quotOnMkTy vm) := by
  let cQ : U0 := ⟨Quot vR, .quot0 cA.2 vR hE.toEquivalence⟩
  dsimp only [Term.quotOnMkType, MotiveForm.quotOnMkTy]
  cases mf with
  | sprop _ =>
    refine .sprop (.piProp (.propT0 u hu cA (fun a => vm.down (Quot.mk vR a))) (.ty0 hA) fun ⟨a⟩ => ?_)
    have hq : Denotes _ (.quotMk u (A.shift 1 0) (R.shift 1 0) (E.shift 1 0) (.var 0)) ⟨.ty0 cQ, ⟨Quot.mk vR a⟩⟩ :=
      .quotMk hu (denotes_shift1 hA) (denotes_shift1 hR) (denotes_shift1 hED) (Denotes.var (i := 0))
    exact .app (.ty0T0 cQ (fun _ => ⟨Prop, .sortSProp⟩)) (denotes_shift1 hm) hq
  | ty0 lm hlm _ =>
    refine .ty0 (.piTy0T0 hu hlm hA fun a => ?_)
    have hq : Denotes _ (.quotMk u (A.shift 1 0) (R.shift 1 0) (E.shift 1 0) (.var 0)) ⟨.ty0 cQ, ⟨Quot.mk vR a⟩⟩ :=
      .quotMk hu (denotes_shift1 hA) (denotes_shift1 hR) (denotes_shift1 hED) (Denotes.var (i := 0))
    exact .app (.famT0 cQ (fun _ => .sort0)) (denotes_shift1 hm) hq

/-- `DenotesTy` for `Term.quotRespType u A R E ms m onMk`. -/
private theorem denotesTy_quotRespType {ρ u A R E ms m onMk cA Sm}
    {vR : cA.1 → cA.1 → Prop} {hE : EquivProp vR}
    (mf : MotiveForm ms ⟨Quot vR, .quot0 cA.2 vR hE.toEquivalence⟩ Sm)
    {vm : SemEl Sm} {vonMk : SemEl (mf.quotOnMkTy vm)} (hu : level0 u = 0)
    (hA : Denotes ρ A ⟨.sort0, cA⟩)
    (hR : Denotes ρ R ⟨.ty0 ⟨cA.1 → cA.1 → Prop,
      .piT0T0 cA.2 (fun _ => .piT0T0 cA.2 (fun _ => .sortSProp))⟩, ⟨vR⟩⟩)
    (hED : Denotes ρ E ⟨.sprop (EquivProp vR), ⟨⟨hE⟩⟩⟩)
    (hm : Denotes ρ m ⟨Sm, vm⟩)
    (ho : Denotes ρ onMk ⟨mf.quotOnMkTy vm, vonMk⟩) :
    DenotesTy ρ (Term.quotRespType u A R E ms m onMk) (.sprop (mf.quotRespProp vm vonMk)) := by
  let cQ : U0 := ⟨Quot vR, .quot0 cA.2 vR hE.toEquivalence⟩
  let pfRa := PiForm.ty0T0 cA (fun _ => ⟨cA.1 → Prop, .piT0T0 cA.2 (fun _ => .sortSProp)⟩)
  let pfRb := PiForm.ty0T0 cA (fun _ => ⟨Prop, .sortSProp⟩)
  dsimp only [Term.quotRespType, MotiveForm.quotRespProp]
  cases mf with
  | sprop _ => exact .sprop .unitS
  | ty0 ml hml _ =>
    have hml1 : level0 (.succ ml) = 1 := by change level0 ml + 1 = 1; omega
    refine .sprop (.piProp (.propT0 u hu cA _) (.ty0 hA) fun ⟨x⟩ => ?_)
    refine .piProp (.propT0 u hu cA _) (.ty0 (denotes_shift1 hA)) fun ⟨y⟩ => ?_
    let ρ2 := extEnv (extEnv ρ (.ty0 cA) ⟨x⟩) (.ty0 cA) ⟨y⟩
    have hRxy : Denotes ρ2 (.app (.app (R.shift 2 0) (.var 1)) (.var 0))
        ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨vR x y⟩⟩ :=
      .app pfRb (.app pfRa (denotes_shiftN 2 hR (fun _ => rfl)) (Denotes.var (i := 1))) (Denotes.var (i := 0))
    refine .piProp (.propS (vR x y) _) (.sprop hRxy) fun ⟨⟨hr⟩⟩ => ?_
    let ρ3 := extEnv ρ2 (.sprop (vR x y)) ⟨⟨hr⟩⟩
    have hqx : Denotes ρ3 (.quotMk u (A.shift 3 0) (R.shift 3 0) (E.shift 3 0) (.var 2))
        ⟨.ty0 cQ, ⟨Quot.mk vR x⟩⟩ :=
      .quotMk hu (denotes_shiftN 3 hA (fun _ => rfl)) (denotes_shiftN 3 hR (fun _ => rfl)) (denotes_shiftN 3 hED (fun _ => rfl)) (Denotes.var (i := 2))
    have hqy : Denotes ρ3 (.quotMk u (A.shift 3 0) (R.shift 3 0) (E.shift 3 0) (.var 1))
        ⟨.ty0 cQ, ⟨Quot.mk vR y⟩⟩ :=
      .quotMk hu (denotes_shiftN 3 hA (fun _ => rfl)) (denotes_shiftN 3 hR (fun _ => rfl)) (denotes_shiftN 3 hED (fun _ => rfl)) (Denotes.var (i := 1))
    have hmx : Denotes ρ3 (.app (m.shift 3 0) (.quotMk u (A.shift 3 0) (R.shift 3 0) (E.shift 3 0) (.var 2)))
        ⟨.sort0, vm (Quot.mk vR x)⟩ :=
      .app (.famT0 cQ (fun _ => .sort0)) (denotes_shiftN 3 hm (fun _ => rfl)) hqx
    have hmy : Denotes ρ3 (.app (m.shift 3 0) (.quotMk u (A.shift 3 0) (R.shift 3 0) (E.shift 3 0) (.var 1)))
        ⟨.sort0, vm (Quot.mk vR y)⟩ :=
      .app (.famT0 cQ (fun _ => .sort0)) (denotes_shiftN 3 hm (fun _ => rfl)) hqy
    have hox : Denotes ρ3 (.app (onMk.shift 3 0) (.var 2))
        ⟨.ty0 (vm (Quot.mk vR x)), ⟨vonMk.down x⟩⟩ :=
      .app (.ty0T0 cA (fun a => vm (Quot.mk vR a))) (denotes_shiftN 3 ho (fun _ => rfl)) (Denotes.var (i := 2))
    have hoy : Denotes ρ3 (.app (onMk.shift 3 0) (.var 1))
        ⟨.ty0 (vm (Quot.mk vR y)), ⟨vonMk.down y⟩⟩ :=
      .app (.ty0T0 cA (fun a => vm (Quot.mk vR a))) (denotes_shiftN 3 ho (fun _ => rfl)) (Denotes.var (i := 1))
    exact .obsEq (s := .type ml) (S := .ty0 (vm (Quot.mk vR y))) hml (.ty0 hmy)
      (.cast hml hmx hmy (.spropTrue (congrArg vm (Quot.sound hr))) hox) hoy

-- ==================== 5b. Additional Soundness Helpers ====================

private theorem smallPiDom_to_smallSort1 {ds A} (h : SmallPiDom ds A) : SmallSort1 ds := by
  rcases h with (rfl | ⟨l, rfl, hl⟩) | ⟨l, rfl, hl, _⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨l, rfl, by omega⟩
  · exact Or.inr ⟨l, rfl, by omega⟩

private theorem semDefEq_types_eq {ρ s A1 A2 S1 S2}
    (hs : SmallSort1 s) (hEq : SemDefEq ρ A1 A2 (.sort s))
    (h1 : DenotesTy ρ A1 S1) (h2 : DenotesTy ρ A2 S2)
    (hsm1 : SortMatches s S1) (hsm2 : SortMatches s S2) : S1 = S2 := by
  rcases hs with rfl | ⟨l, rfl, hl⟩
  · cases S1 with
    | sprop P1 =>
      cases S2 with
      | sprop P2 =>
        cases h1 with
        | sprop hD1 =>
          cases h2 with
          | sprop hD2 =>
            have hP := ULift.up.inj (hEq.1 _ _ _ (.ty0 .sortSProp) hD1 hD2)
            rw [hP]
          | piFam fp _ _ _ => cases fp
        | piFam fp _ _ _ => cases fp
      | _ => simp [SortMatches] at hsm2
    | _ => simp [SortMatches] at hsm1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with hl0 | hl1
    · cases S1 with
      | ty0 c1 =>
        cases S2 with
        | ty0 c2 =>
          cases h1 with
          | ty0 hD1 =>
            cases h2 with
            | ty0 hD2 =>
              have hc := hEq.1 _ _ _ (.sort0 hl0) hD1 hD2
              rw [hc]
            | piFam fp _ _ _ => cases fp
          | piFam fp _ _ _ => cases fp
        | sprop _ => simp [SortMatches] at hsm2
        | _ => simp [SortMatches] at hsm2; omega
      | sprop _ => simp [SortMatches] at hsm1
      | _ => simp [SortMatches] at hsm1; omega
    · exact hEq.2 (.type l) S1 S2 (.refl _) h1 h2

private def canonTyHeadTag : Term → Nat
  | .sort _ => 0
  | .pi _ _ _ _ _ => 1
  | .sigma _ _ _ _ _ => 2
  | .ulift _ _ _ => 3
  | .unit => 4
  | .empty => 5
  | .bool => 6
  | .wType _ _ _ => 7
  | .quot _ _ _ _ => 8
  | _ => 9

private theorem parRed_canonTyHeadTag {a b : Term} (h : ParRed Env.empty a b)
    (ht : canonTyHeadTag a ≤ 8) : canonTyHeadTag b = canonTyHeadTag a := by
  cases h <;> simp [canonTyHeadTag] at ht ⊢

private theorem parRedStar_canonTyHeadTag {a b : Term} (h : ParRedStar Env.empty a b)
    (ht : canonTyHeadTag a ≤ 8) : canonTyHeadTag b = canonTyHeadTag a := by
  induction h with
  | refl _ => rfl
  | step hab _ ih =>
    have h1 := parRed_canonTyHeadTag hab ht
    exact (ih (by omega)).trans h1

private theorem parRedStar_sort_head_self {s : USort} {t : Term}
    (h : ParRedStar Env.empty (.sort s) t) : t = .sort s := by
  have h1 : ∀ a b, ParRedStar Env.empty a b → a = .sort s → b = .sort s := fun a b hr => by
    induction hr with
    | refl _ => exact id
    | step hab _ ih => intro ha; subst ha; cases hab; exact ih rfl
  exact h1 _ _ h rfl

private theorem semVal_cast_eq {S1 S2 : SemTy} (h : S1 = S2) (v : SemEl S1) :
    (⟨S1, v⟩ : SemVal) = ⟨S2, h ▸ v⟩ := by
  subst h; rfl

private theorem eq_rec_congr_symm {S1 : SemTy} {S2 : SemEl S1 → SemTy} {x y : SemEl S1}
    (h : x = y) {u : SemEl (S2 x)} {v : SemEl (S2 y)}
    (heq : u = (congrArg S2 h.symm) ▸ v) : h ▸ u = v := by
  subst h; exact heq

private theorem parRedStar_pi_not_sort {nm ds cs A B s}
    (h : ParRedStar Env.empty (.pi nm ds cs A B) (.sort s)) : False := by
  have := parRedStar_canonTyHeadTag h (by simp [canonTyHeadTag]); simp [canonTyHeadTag] at this

private theorem parRedStar_sigma_not_sort {nm fs ss A B s}
    (h : ParRedStar Env.empty (.sigma nm fs ss A B) (.sort s)) : False := by
  have := parRedStar_canonTyHeadTag h (by simp [canonTyHeadTag]); simp [canonTyHeadTag] at this

private theorem parRedStar_ulift_not_sort {u v A s}
    (h : ParRedStar Env.empty (.ulift u v A) (.sort s)) : False := by
  have := parRedStar_canonTyHeadTag h (by simp [canonTyHeadTag]); simp [canonTyHeadTag] at this

private theorem parRedStar_unit_not_sort {s}
    (h : ParRedStar Env.empty .unit (.sort s)) : False := by
  have := parRedStar_canonTyHeadTag h (by simp [canonTyHeadTag]); simp [canonTyHeadTag] at this

private theorem parRedStar_empty_not_sort {s}
    (h : ParRedStar Env.empty .empty (.sort s)) : False := by
  have := parRedStar_canonTyHeadTag h (by simp [canonTyHeadTag]); simp [canonTyHeadTag] at this

private theorem parRedStar_bool_not_sort {s}
    (h : ParRedStar Env.empty .bool (.sort s)) : False := by
  have := parRedStar_canonTyHeadTag h (by simp [canonTyHeadTag]); simp [canonTyHeadTag] at this

private theorem parRedStar_wType_not_sort {u A B s}
    (h : ParRedStar Env.empty (.wType u A B) (.sort s)) : False := by
  have := parRedStar_canonTyHeadTag h (by simp [canonTyHeadTag]); simp [canonTyHeadTag] at this

private theorem parRedStar_quot_not_sort {u A R E s}
    (h : ParRedStar Env.empty (.quot u A R E) (.sort s)) : False := by
  have := parRedStar_canonTyHeadTag h (by simp [canonTyHeadTag]); simp [canonTyHeadTag] at this

private theorem closedEnv_empty : Aletheia.Proofs.ClosedEnv Env.empty :=
  fun _ _ _ _ _ => by simp [Env.empty, Env.lookup]

private theorem usort_eqv_symm {s1 s2 : USort} (h : s1.eqv s2 = true) : s2.eqv s1 = true := by
  cases s1 with
  | sprop => cases s2 with | sprop => rfl | type _ => simp [USort.eqv] at h
  | type l1 =>
    cases s2 with
    | sprop => simp [USort.eqv] at h
    | type l2 => exact Level.eqv_symm (by simpa [USort.eqv] using h)

private theorem denotesTy_app_motive {ρ m sc ms cBase Sm}
    (mf : MotiveForm ms cBase Sm) {vm : SemEl Sm} {vsc : cBase.1}
    (hm : Denotes ρ m ⟨Sm, vm⟩) (hsc : Denotes ρ sc ⟨.ty0 cBase, ⟨vsc⟩⟩) :
    DenotesTy ρ (.app m sc) (mf.eval vm vsc) := by
  cases mf with
  | sprop _ => exact .sprop (.app (.ty0T0 cBase (fun _ => ⟨Prop, .sortSProp⟩)) hm hsc)
  | ty0 _ _ _ => exact .ty0 (.app (.famT0 cBase (fun _ => .sort0)) hm hsc)

private theorem motiveForm_ty0_unique {ms1 ms2 cBase Sm1 Sm2}
    (mf1 : MotiveForm ms1 cBase Sm1) (mf2 : MotiveForm ms2 cBase Sm2)
    (heq : ms1.eqv ms2 = true) :
    Sm1 = Sm2 := by
  cases mf1 with
  | sprop _ =>
    cases mf2 with
    | sprop _ => rfl
    | ty0 _ _ _ => simp [USort.eqv] at heq
  | ty0 _ _ _ =>
    cases mf2 with
    | sprop _ => simp [USort.eqv] at heq
    | ty0 _ _ _ => rfl

private theorem denotesTy_nonSpecial_eq {ρ t1 t2 T S1 S2}
    (h1not : isSpecialTy1Head t1 = false) (h2not : isSpecialTy1Head t2 = false)
    (hneu : SemDefEqNeu ρ t1 t2 T)
    (hT1 : DenotesTy ρ t1 S1) (hT2 : DenotesTy ρ t2 S2) : S1 = S2 := by
  cases hT1 with
  | sprop h1 =>
    cases hT2 with
    | sprop h2 =>
      have hP := ULift.up.inj (hneu.2.2 _ _ _ h1 h2)
      rw [hP]
    | ty0 h2 =>
      have hEq := hneu.2.1 _ _ _ _ (fun _ h => by cases h) (fun _ h => by cases h) h1 h2
      cases hEq
    | sort0 _ => simp [isSpecialTy1Head] at h2not
    | ulift01 _ _ _ => simp [isSpecialTy1Head] at h2not
    | piFam _ _ _ _ => simp [isSpecialTy1Head] at h2not
  | ty0 h1 =>
    cases hT2 with
    | sprop h2 =>
      have hEq := hneu.2.1 _ _ _ _ (fun _ h => by cases h) (fun _ h => by cases h) h1 h2
      cases hEq
    | ty0 h2 =>
      have hc := hneu.2.2 _ _ _ h1 h2
      rw [hc]
    | sort0 _ => simp [isSpecialTy1Head] at h2not
    | ulift01 _ _ _ => simp [isSpecialTy1Head] at h2not
    | piFam _ _ _ _ => simp [isSpecialTy1Head] at h2not
  | sort0 _ => simp [isSpecialTy1Head] at h1not
  | ulift01 _ _ _ => simp [isSpecialTy1Head] at h1not
  | piFam _ _ _ _ => simp [isSpecialTy1Head] at h1not

private theorem defEqNeuSmall_nonSpecial {Γ n1 n2 T} (h : DefEqNeuSmall Γ n1 n2 T) :
    isSpecialTy1Head n1 = false ∧ isSpecialTy1Head n2 = false := by
  cases h <;> exact ⟨rfl, rfl⟩

private theorem inv_denotesTy_pi_eq {ρ nm ds cs A B Spi Sdom Scod}
    (pf : PiForm Spi Sdom Scod) (hns : ∀ P, Spi ≠ .sprop P)
    (h : DenotesTy ρ (.pi nm ds cs A B) Spi) :
    DenotesTy ρ A Sdom ∧ (∀ x : SemEl Sdom, DenotesTy (extEnv ρ Sdom x) B (Scod x)) := by
  obtain ⟨Sdom', Scod', ⟨pf'⟩, hA, hB⟩ := inv_denotesTy_pi h
  obtain ⟨hd, hc, _⟩ := PiForm.non_sprop_unique pf' pf rfl hns
  cases hd; cases hc; exact ⟨hA, hB⟩

private theorem inv_denotesTy_sigma_eq {ρ nm fs ss A B Ssig S1 S2}
    (sf : SigForm Ssig S1 S2) (hns : ∀ P, Ssig ≠ .sprop P)
    (h : DenotesTy ρ (.sigma nm fs ss A B) Ssig) :
    DenotesTy ρ A S1 ∧ (∀ x : SemEl S1, DenotesTy (extEnv ρ S1 x) B (S2 x)) := by
  obtain ⟨S1', S2', ⟨sf'⟩, hA, hB⟩ := inv_denotesTy_sigma h
  obtain ⟨h1, h2, _⟩ := SigForm.non_sprop_unique sf' sf rfl hns
  cases h1; cases h2; exact ⟨hA, hB⟩

private theorem usort_eqv_sprop_iff {s1 s2 : USort} (h : s1.eqv s2 = true) :
    s1 = .sprop ↔ s2 = .sprop := by
  cases s1 <;> cases s2 <;> simp [USort.eqv] at h ⊢

private theorem usort_eqv_type_level0 {l1 l2 : Level} (h : (USort.type l1).eqv (.type l2) = true) :
    level0 l1 = level0 l2 :=
  level0_eq_of_eqv (by simpa [USort.eqv] using h)

private theorem semDefEq_at_sprop_eq {ρ A B P1 P2}
    (hEq : SemDefEq ρ A B (.sort .sprop))
    (h1 : Denotes ρ A ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨P1⟩⟩)
    (h2 : Denotes ρ B ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨P2⟩⟩) : P1 = P2 :=
  ULift.up.inj (hEq.1 _ _ _ (.ty0 .sortSProp) h1 h2)

private theorem semDefEq_at_ty0_eq {ρ u A B c1 c2}
    (hu : level0 u = 0) (hEq : SemDefEq ρ A B (.sort (.type u)))
    (h1 : Denotes ρ A ⟨.sort0, c1⟩) (h2 : Denotes ρ B ⟨.sort0, c2⟩) : c1 = c2 :=
  hEq.1 _ _ _ (.sort0 hu) h1 h2

private theorem semDefEq_sort_any_denotesTy {ρ s A1 A2 S1 S2}
    (hEq : SemDefEq ρ A1 A2 (.sort s))
    (h1 : DenotesTy ρ A1 S1) (h2 : DenotesTy ρ A2 S2)
    (hsm1 : SortMatches s S1) (hsm2 : SortMatches s S2) : S1 = S2 := by
  cases s with
  | sprop => exact semDefEq_types_eq (Or.inl rfl) hEq h1 h2 hsm1 hsm2
  | type l =>
    cases S1 with
    | ty0 c1 => exact semDefEq_types_eq (Or.inr ⟨l, rfl, by simp [SortMatches] at hsm1; omega⟩) hEq h1 h2 hsm1 hsm2
    | sprop _ => simp [SortMatches] at hsm1
    | sort0 | ulift01 _ | famST0 _ _ | famT0 _ _ | famSort0 _ | famULift01 _ _ =>
      exact hEq.2 (.type l) _ _ (.refl _) h1 h2

private theorem semDefEq_piEq_denotesTy {ρ n1 n2 ds1 cs1 ds2 cs2 A1 B1 A2 B2 S1 S2}
    (hd : ds1.eqv ds2 = true) (hc : cs1.eqv cs2 = true)
    (ihA : SemDefEq ρ A1 A2 (.sort ds1))
    (ihB : ∀ Sdom (_ : DenotesTy ρ A1 Sdom) (x : SemEl Sdom),
      SemDefEq (extEnv ρ Sdom x) B1 B2 (.sort cs1))
    (h1 : DenotesTy ρ (.pi n1 ds1 cs1 A1 B1) S1)
    (h2 : DenotesTy ρ (.pi n2 ds2 cs2 A2 B2) S2) : S1 = S2 := by
  cases h1 with
  | sprop hD1 =>
    cases hD1 with
    | @piProp _ _ _ _ _ P1 Sdom1 _ pp1 hA1 hB1 =>
      have hcs2 : cs2 = .sprop := (usort_eqv_sprop_iff hc).mp rfl
      subst hcs2
      cases h2 with
      | sprop hD2 =>
        cases hD2 with
        | @piProp _ _ _ _ _ P2 Sdom2 _ pp2 hA2 hB2 =>
          have hsm1 : SortMatches ds1 Sdom1 := by cases pp1 <;> simp [SortMatches, *]
          have hsm2 : SortMatches ds1 Sdom2 := sortMatches_eqv (usort_eqv_symm hd) (by cases pp2 <;> simp [SortMatches, *])
          have hDomEq := semDefEq_sort_any_denotesTy ihA hA1 hA2 hsm1 hsm2
          subst hDomEq
          have hQ : ∀ x, _ = _ := fun x =>
            semDefEq_at_sprop_eq (ihB _ hA1 x) (hB1 x) (hB2 x)
          congr 1
          cases pp1 <;> cases pp2 <;> try (simp [USort.eqv] at hd; done)
          · exact propext ⟨fun f p => Eq.mp (hQ ⟨⟨p⟩⟩) (f p), fun f p => Eq.mpr (hQ ⟨⟨p⟩⟩) (f p)⟩
          · exact propext ⟨fun f a => Eq.mp (hQ ⟨a⟩) (f a), fun f a => Eq.mpr (hQ ⟨a⟩) (f a)⟩
          · exact propext ⟨fun f c => Eq.mp (hQ c) (f c), fun f c => Eq.mpr (hQ c) (f c)⟩
          · exact propext ⟨fun f a => Eq.mp (hQ ⟨a⟩) (f a), fun f a => Eq.mpr (hQ ⟨a⟩) (f a)⟩
      | ty0 hD2 => cases hD2
      | piFam fp2 _ _ _ => cases fp2
  | ty0 hD1 =>
    cases hD1 with
    | @piTy0S _ _ _ _ _ _ cB1 hlc1 hA1 hB1 =>
      have hds2 : ds2 = .sprop := (usort_eqv_sprop_iff hd).mp rfl; subst hds2
      cases h2 with
      | sprop hD2 => cases hD2 with | piProp _ _ _ => simp [USort.eqv] at hc
      | ty0 hD2 =>
        cases hD2 with
        | @piTy0S _ _ _ _ _ _ cB2 _ hA2 hB2 =>
          have hP := semDefEq_at_sprop_eq ihA hA1 hA2; subst hP
          have hB : cB1 = cB2 := funext fun p =>
            semDefEq_at_ty0_eq hlc1 (ihB _ (.sprop hA1) ⟨⟨p⟩⟩) (hB1 p) (hB2 p)
          subst hB; rfl
      | piFam fp2 _ _ _ =>
        cases fp2 with
        | famS lc2 hlc2 _ _ =>
          have := usort_eqv_type_level0 hc; omega
    | @piTy0T0 _ _ _ _ _ _ _ cB1 hld1 hlc1 hA1 hB1 =>
      cases h2 with
      | sprop hD2 => cases hD2 with | piProp _ _ _ => simp [USort.eqv] at hc
      | ty0 hD2 =>
        cases hD2 with
        | piTy0S _ _ _ => simp [USort.eqv] at hd
        | @piTy0T0 _ _ _ _ _ _ _ cB2 _ _ hA2 hB2 =>
          have hcA := semDefEq_at_ty0_eq hld1 ihA hA1 hA2; subst hcA
          have hB : cB1 = cB2 := funext fun a =>
            semDefEq_at_ty0_eq hlc1 (ihB _ (.ty0 hA1) ⟨a⟩) (hB1 a) (hB2 a)
          subst hB; rfl
      | piFam fp2 _ _ _ =>
        cases fp2 with
        | famS _ _ _ _ => simp [USort.eqv] at hd
        | famT0 _ _ _ hlc2 _ _ => have := usort_eqv_type_level0 hc; omega
        | famSort0 _ _ hld2 _ _ => have := usort_eqv_type_level0 hd; omega
        | famULift01 _ _ hld2 _ _ _ => have := usort_eqv_type_level0 hd; omega
  | @piFam _ _ _ _ _ _ _ Sdom1 Scod1 fp1 hA1 hB1 hsmB1 =>
    cases h2 with
    | sprop hD2 =>
      cases hD2 with
      | piProp _ _ _ =>
        have := fp1.cod_sort_ne_sprop
        cases cs1 <;> simp [USort.isSProp, USort.eqv] at this hc
    | ty0 hD2 =>
      cases fp1 <;> cases hD2 <;> try (simp [USort.eqv] at hd; done)
      · have := usort_eqv_type_level0 hc; omega
      · have := usort_eqv_type_level0 hc; omega
      · have := usort_eqv_type_level0 hd; omega
      · have := usort_eqv_type_level0 hd; omega
    | @piFam _ _ _ _ _ _ _ Sdom2 Scod2 fp2 hA2 hB2 hsmB2 =>
      have hsm1 : SortMatches ds1 Sdom1 := by cases fp1 <;> simp [SortMatches, *]
      have hsm2 : SortMatches ds1 Sdom2 := sortMatches_eqv (usort_eqv_symm hd) (by cases fp2 <;> simp [SortMatches, *])
      have hDomEq := semDefEq_sort_any_denotesTy ihA hA1 hA2 hsm1 hsm2
      subst hDomEq
      have hCodEq : ∀ x, Scod1 x = Scod2 x := fun x =>
        semDefEq_sort_any_denotesTy (ihB _ hA1 x) (hB1 x) (hB2 x) (hsmB1 x)
          (sortMatches_eqv (usort_eqv_symm hc) (hsmB2 x))
      cases fp1 <;> cases fp2 <;> try (simp [USort.eqv] at hd; done)
      · congr 1; funext p; exact hCodEq ⟨⟨p⟩⟩
      · congr 1; funext a; exact hCodEq ⟨a⟩
      · congr 1; funext c; exact hCodEq c
      · congr 1; funext a; exact hCodEq ⟨a⟩

-- ==================== 5c. Main Mutual Soundness Theorem ====================

mutual

/-- Soundness of `HasTypeSmall` in the Tarski-OTT denotational model on real `Aletheia.Term`. -/
theorem hasTypeSmall_sound {Γ t A} (h : HasTypeSmall Γ t A) :
    ∀ ρ, SemCtx ρ Γ → SemHasType ρ t A :=
  match h with
  | .var hlk => fun ρ hΓ => Or.inl ⟨(ρ _).1, hΓ _ _ hlk, (ρ _).2, .var⟩
  | .sort _ hs => fun _ _ => by
    rcases hs with rfl | ⟨l, rfl, hl⟩
    · exact Or.inl ⟨.sort0, .sort0 rfl, ⟨Prop, .sortSProp⟩, .sortSProp⟩
    · have hl1 : level0 (.succ l) = 1 := by change level0 l + 1 = 1; omega
      exact Or.inr ⟨.succ l, .refl _, hl1, .sort0, .sort0 hl, hl1⟩
  | .ulift (u := u) (v := v) hu hv hA =>
    have ihA := hasTypeSmall_sound hA
    fun ρ hΓ => by
      obtain ⟨cA, hAD⟩ := semHasType_ty0_code hu (ihA ρ hΓ)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with hv0 | hv1
      · have hm0 : level0 (Level.mkMax u v) = 0 := by simp [level0_mkMax, hu, hv0]
        exact Or.inl ⟨.sort0, .sort0 hm0, ⟨ULift cA.1, .ulift00 cA.2⟩, .ulift00 hu hv0 hAD⟩
      · have hm1 : level0 (Level.mkMax u v) = 1 := by simp [level0_mkMax, hu, hv1]
        exact Or.inr ⟨Level.mkMax u v, .refl _, hm1, .ulift01 cA, .ulift01 hu hv1 hAD, hm1⟩
  | .uliftMk hu hv hA hx =>
    have ihA := hasTypeSmall_sound hA; have ihx := hasTypeSmall_sound hx
    fun ρ hΓ => by
      obtain ⟨cA, hAD⟩ := semHasType_ty0_code hu (ihA ρ hΓ)
      obtain ⟨⟨vx⟩, hxD⟩ := semHasType_val (ihx ρ hΓ) (.ty0 hAD)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with hv0 | hv1
      · exact Or.inl ⟨.ty0 ⟨ULift cA.1, .ulift00 cA.2⟩, .ty0 (.ulift00 hu hv0 hAD), ⟨⟨vx⟩⟩, .uliftMk00 hu hv0 hAD hxD⟩
      · exact Or.inl ⟨.ulift01 cA, .ulift01 hu hv1 hAD, ⟨vx⟩, .uliftMk01 hu hv1 hAD hxD⟩
  | .uliftDown hu hv hA hx =>
    have ihA := hasTypeSmall_sound hA; have ihx := hasTypeSmall_sound hx
    fun ρ hΓ => by
      obtain ⟨cA, hAD⟩ := semHasType_ty0_code hu (ihA ρ hΓ)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with hv0 | hv1
      · obtain ⟨⟨⟨vx⟩⟩, hxD⟩ := semHasType_val (ihx ρ hΓ) (.ty0 (.ulift00 hu hv0 hAD))
        exact Or.inl ⟨.ty0 cA, .ty0 hAD, ⟨vx⟩, .uliftDown00 hu hv0 hAD hxD⟩
      · obtain ⟨⟨vx⟩, hxD⟩ := semHasType_val (ihx ρ hΓ) (.ulift01 hu hv1 hAD)
        exact Or.inl ⟨.ty0 cA, .ty0 hAD, ⟨vx⟩, .uliftDown01 hu hv1 hAD hxD⟩
  | .pi hdom hcs hA hB =>
    have ihA := hasTypeSmall_sound hA; have ihB := hasTypeSmall_sound hB
    fun ρ hΓ => by
      obtain ⟨Sdom, hAD, hsmA⟩ := semHasType_sort_to_denotesTy (smallPiDom_to_smallSort1 hdom) (ihA ρ hΓ)
      have hBex : ∀ x : SemEl Sdom, ∃ Sc, DenotesTy (extEnv ρ Sdom x) _ Sc ∧ SortMatches _ Sc :=
        fun x => semHasType_sort_to_denotesTy hcs (ihB (extEnv ρ Sdom x) (semCtx_ext hΓ hAD x))
      let Scod : SemEl Sdom → SemTy := fun x => Classical.choose (hBex x)
      have hBD : ∀ x, DenotesTy (extEnv ρ Sdom x) _ (Scod x) := fun x => (Classical.choose_spec (hBex x)).1
      have hsmB : ∀ x, SortMatches _ (Scod x) := fun x => (Classical.choose_spec (hBex x)).2
      obtain ⟨Spi, _, hPi, hsmPi⟩ := mk_denotesTy_pi hdom hcs hAD hsmA hBD hsmB
      exact denotesTy_to_semHasType_sort hPi hsmPi
  | .lam hdom hcs hA hbody hB =>
    have ihA := hasTypeSmall_sound hA; have ihbody := hasTypeSmall_sound hbody; have ihB := hasTypeSmall_sound hB
    fun ρ hΓ => by
      obtain ⟨Sdom, hAD, hsmA⟩ := semHasType_sort_to_denotesTy (smallPiDom_to_smallSort1 hdom) (ihA ρ hΓ)
      have hBex : ∀ x : SemEl Sdom, ∃ Sc, DenotesTy (extEnv ρ Sdom x) _ Sc ∧ SortMatches _ Sc :=
        fun x => semHasType_sort_to_denotesTy hcs (ihB (extEnv ρ Sdom x) (semCtx_ext hΓ hAD x))
      let Scod : SemEl Sdom → SemTy := fun x => Classical.choose (hBex x)
      have hBD : ∀ x, DenotesTy (extEnv ρ Sdom x) _ (Scod x) := fun x => (Classical.choose_spec (hBex x)).1
      have hsmB : ∀ x, SortMatches _ (Scod x) := fun x => (Classical.choose_spec (hBex x)).2
      obtain ⟨Spi, ⟨pf⟩, hPi, _⟩ := mk_denotesTy_pi hdom hcs hAD hsmA hBD hsmB
      have hfex : ∀ x : SemEl Sdom, ∃ v : SemEl (Scod x), Denotes (extEnv ρ Sdom x) _ ⟨Scod x, v⟩ :=
        fun x => semHasType_val (ihbody (extEnv ρ Sdom x) (semCtx_ext hΓ hAD x)) (hBD x)
      let f : ∀ x : SemEl Sdom, SemEl (Scod x) := fun x => Classical.choose (hfex x)
      have hf : ∀ x, Denotes (extEnv ρ Sdom x) _ ⟨Scod x, f x⟩ := fun x => Classical.choose_spec (hfex x)
      exact Or.inl ⟨Spi, hPi, pf.mkLam f, .lam pf f hAD hf⟩
  | .app hf ha =>
    have ihf := hasTypeSmall_sound hf; have iha := hasTypeSmall_sound ha
    fun ρ hΓ => by
      rcases ihf ρ hΓ with ⟨Spi, hPi, vfn, hfn⟩ | ⟨_, hr, _, _, _, _⟩
      · obtain ⟨Sdom, Scod, ⟨pf⟩, hA, hB⟩ := inv_denotesTy_pi hPi
        obtain ⟨vx, hax⟩ := semHasType_val (iha ρ hΓ) hA
        exact Or.inl ⟨Scod vx, denotesTy_subst0 (hB vx) hax, pf.mkApp vfn vx, .app pf hfn hax⟩
      · exact False.elim (parRedStar_pi_not_sort hr)
  | .sigma hfs hss hA hB =>
    have ihA := hasTypeSmall_sound hA; have ihB := hasTypeSmall_sound hB
    fun ρ hΓ => by
      rcases hfs with rfl | ⟨lf, rfl, hlf⟩
      · obtain ⟨P, hAD⟩ := semHasType_sprop_prop (ihA ρ hΓ)
        rcases hss with rfl | ⟨ls, rfl, hls⟩
        · have hQ : ∀ p : P, ∃ Q : Prop, Denotes (extEnv ρ (.sprop P) ⟨⟨p⟩⟩) _ ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨Q⟩⟩ :=
            fun p => semHasType_sprop_prop (ihB (extEnv ρ (.sprop P) ⟨⟨p⟩⟩) (semCtx_ext hΓ (.sprop hAD) ⟨⟨p⟩⟩))
          let Q : P → Prop := fun p => Classical.choose (hQ p)
          exact Or.inl ⟨.ty0 ⟨Prop, .sortSProp⟩, .ty0 .sortSProp, ⟨∃ p : P, Q p⟩,
            .sigProp hAD (fun p => Classical.choose_spec (hQ p))⟩
        · have hC : ∀ p : P, ∃ c : U0, Denotes (extEnv ρ (.sprop P) ⟨⟨p⟩⟩) _ ⟨.sort0, c⟩ :=
            fun p => semHasType_ty0_code hls (ihB (extEnv ρ (.sprop P) ⟨⟨p⟩⟩) (semCtx_ext hΓ (.sprop hAD) ⟨⟨p⟩⟩))
          let cB : P → U0 := fun p => Classical.choose (hC p)
          exact Or.inl ⟨.sort0, .sort0 hls, ⟨PSigma (fun p : P => (cB p).1), .sigST0 P (fun p => (cB p).2)⟩,
            .sigST0 hls hAD (fun p => Classical.choose_spec (hC p))⟩
      · obtain ⟨cA, hAD⟩ := semHasType_ty0_code hlf (ihA ρ hΓ)
        rcases hss with rfl | ⟨ls, rfl, hls⟩
        · have hQ : ∀ a : cA.1, ∃ Q : Prop, Denotes (extEnv ρ (.ty0 cA) ⟨a⟩) _ ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨Q⟩⟩ :=
            fun a => semHasType_sprop_prop (ihB (extEnv ρ (.ty0 cA) ⟨a⟩) (semCtx_ext hΓ (.ty0 hAD) ⟨a⟩))
          let Q : cA.1 → Prop := fun a => Classical.choose (hQ a)
          exact Or.inl ⟨.sort0, .sort0 hlf, ⟨PSigma Q, .sigT0S cA.2 Q⟩,
            .sigT0S hlf hAD (fun a => Classical.choose_spec (hQ a))⟩
        · have hC : ∀ a : cA.1, ∃ c : U0, Denotes (extEnv ρ (.ty0 cA) ⟨a⟩) _ ⟨.sort0, c⟩ :=
            fun a => semHasType_ty0_code hls (ihB (extEnv ρ (.ty0 cA) ⟨a⟩) (semCtx_ext hΓ (.ty0 hAD) ⟨a⟩))
          let cB : cA.1 → U0 := fun a => Classical.choose (hC a)
          have hm0 : level0 (Level.mkMax lf ls) = 0 := by simp [level0_mkMax, hlf, hls]
          exact Or.inl ⟨.sort0, .sort0 hm0, ⟨PSigma (fun a : cA.1 => (cB a).1), .sigT0T0 cA.2 (fun a => (cB a).2)⟩,
            .sigT0T0 hlf hls hAD (fun a => Classical.choose_spec (hC a))⟩
  | .pair (fs := fs) (ss := ss) hfs hss hSig ha hb =>
    have ihSig := hasTypeSmall_sound hSig; have iha := hasTypeSmall_sound ha; have ihb := hasTypeSmall_sound hb
    fun ρ hΓ => by
      have hsmSig : SmallSort1 (USort.sigmaSort fs ss) := by
        rcases hfs with rfl | ⟨lf, rfl, hlf⟩ <;> rcases hss with rfl | ⟨ls, rfl, hls⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨ls, rfl, by omega⟩
        · exact Or.inr ⟨lf, rfl, by omega⟩
        · exact Or.inr ⟨Level.mkMax lf ls, rfl, by simp [level0_mkMax, hlf, hls]⟩
      obtain ⟨Ssig, hSigT, _⟩ := semHasType_sort_to_denotesTy hsmSig (ihSig ρ hΓ)
      obtain ⟨S1, S2, ⟨sf⟩, hA, hB⟩ := inv_denotesTy_sigma hSigT
      obtain ⟨va, haD⟩ := semHasType_val (iha ρ hΓ) hA
      obtain ⟨vb, hbD⟩ := semHasType_val (ihb ρ hΓ) (denotesTy_subst0 (hB va) haD)
      exact Or.inl ⟨Ssig, hSigT, sf.mkPair va vb, .pair sf hSigT haD hbD⟩
  | .fst hp =>
    have ihp := hasTypeSmall_sound hp
    fun ρ hΓ => by
      rcases ihp ρ hΓ with ⟨Ssig, hSigT, vp, hpD⟩ | ⟨_, hr, _, _, _, _⟩
      · obtain ⟨S1, _, ⟨sf⟩, hA, _⟩ := inv_denotesTy_sigma hSigT
        exact Or.inl ⟨S1, hA, sf.mkFst vp, .fst sf hpD⟩
      · exact False.elim (parRedStar_sigma_not_sort hr)
  | .snd hp =>
    have ihp := hasTypeSmall_sound hp
    fun ρ hΓ => by
      rcases ihp ρ hΓ with ⟨Ssig, hSigT, vp, hpD⟩ | ⟨_, hr, _, _, _, _⟩
      · obtain ⟨_, S2, ⟨sf⟩, _, hB⟩ := inv_denotesTy_sigma hSigT
        exact Or.inl ⟨S2 (sf.mkFst vp), denotesTy_subst0 (hB (sf.mkFst vp)) (.fst sf hpD), sf.mkSnd vp, .snd sf hpD⟩
      · exact False.elim (parRedStar_sigma_not_sort hr)
  | .unitS _ => fun _ _ => Or.inl ⟨.ty0 ⟨Prop, .sortSProp⟩, .ty0 .sortSProp, ⟨True⟩, .unitS⟩
  | .ttS _ => fun _ _ => Or.inl ⟨.sprop True, .sprop .unitS, ⟨⟨trivial⟩⟩, .ttS⟩
  | .emptyS _ => fun _ _ => Or.inl ⟨.ty0 ⟨Prop, .sortSProp⟩, .ty0 .sortSProp, ⟨False⟩, .emptyS⟩
  | .exfalso _ _ hp =>
    have ihp := hasTypeSmall_sound hp
    fun ρ hΓ => by
      obtain ⟨⟨⟨hFalse⟩⟩, _⟩ := semHasType_val (ihp ρ hΓ) (.sprop .emptyS)
      exact False.elim hFalse
  | .unit _ => fun _ _ => Or.inl ⟨.sort0, .sort0 rfl, ⟨PUnit, .unit⟩, .unit⟩
  | .tt _ => fun _ _ => Or.inl ⟨.ty0 ⟨PUnit, .unit⟩, .ty0 .unit, ⟨PUnit.unit⟩, .tt⟩
  | .unitRec hms hm ho hsc =>
    have ihm := hasTypeSmall_sound hm; have iho := hasTypeSmall_sound ho; have ihsc := hasTypeSmall_sound hsc
    fun ρ hΓ => by
      obtain ⟨Sm, ⟨mf⟩, hmT⟩ := mk_motiveForm (u := .zero) rfl hms (Denotes.unit (ρ := ρ))
      obtain ⟨vm, hmD⟩ := semHasType_val (ihm ρ hΓ) hmT
      obtain ⟨vo, hoD⟩ := semHasType_val (iho ρ hΓ) (denotesTy_app_motive mf hmD .tt)
      obtain ⟨⟨vsc⟩, hscD⟩ := semHasType_val (ihsc ρ hΓ) (.ty0 .unit)
      cases vsc
      exact Or.inl ⟨mf.eval vm PUnit.unit, denotesTy_app_motive mf hmD hscD, vo, .unitRec mf hmD hoD hscD⟩
  | .empty _ => fun _ _ => Or.inl ⟨.sort0, .sort0 rfl, ⟨PEmpty, .empty⟩, .empty⟩
  | .emptyRec _ _ hsc =>
    have ihsc := hasTypeSmall_sound hsc
    fun ρ hΓ => by
      obtain ⟨⟨vsc⟩, _⟩ := semHasType_val (ihsc ρ hΓ) (.ty0 .empty)
      exact PEmpty.elim vsc
  | .bool _ => fun _ _ => Or.inl ⟨.sort0, .sort0 rfl, ⟨Bool, .bool⟩, .bool⟩
  | .btrue _ => fun _ _ => Or.inl ⟨.ty0 ⟨Bool, .bool⟩, .ty0 .bool, ⟨true⟩, .btrue⟩
  | .bfalse _ => fun _ _ => Or.inl ⟨.ty0 ⟨Bool, .bool⟩, .ty0 .bool, ⟨false⟩, .bfalse⟩
  | .boolRec hms hm ht hf hsc =>
    have ihm := hasTypeSmall_sound hm; have iht := hasTypeSmall_sound ht
    have ihf := hasTypeSmall_sound hf; have ihsc := hasTypeSmall_sound hsc
    fun ρ hΓ => by
      obtain ⟨Sm, ⟨mf⟩, hmT⟩ := mk_motiveForm (u := .zero) rfl hms (Denotes.bool (ρ := ρ))
      obtain ⟨vm, hmD⟩ := semHasType_val (ihm ρ hΓ) hmT
      obtain ⟨vt, htD⟩ := semHasType_val (iht ρ hΓ) (denotesTy_app_motive mf hmD .btrue)
      obtain ⟨vf, hfD⟩ := semHasType_val (ihf ρ hΓ) (denotesTy_app_motive mf hmD .bfalse)
      obtain ⟨⟨vsc⟩, hscD⟩ := semHasType_val (ihsc ρ hΓ) (.ty0 .bool)
      exact Or.inl ⟨mf.eval vm vsc, denotesTy_app_motive mf hmD hscD,
        Bool.rec (motive := fun b => SemEl (mf.eval vm b)) vf vt vsc,
        .boolRec mf hmD htD hfD hscD⟩
  | .boolRecType0 hl hl0 _ _ _ _ ht hf hsc =>
    have iht := hasTypeSmall_sound ht
    have ihf := hasTypeSmall_sound hf
    have ihsc := hasTypeSmall_sound hsc
    fun ρ hΓ => by
      obtain ⟨cT, htD⟩ := semHasType_ty0_code hl0 (iht ρ hΓ)
      obtain ⟨cF, hfD⟩ := semHasType_ty0_code hl0 (ihf ρ hΓ)
      obtain ⟨⟨vsc⟩, hscD⟩ := semHasType_val (ihsc ρ hΓ) (.ty0 .bool)
      exact Or.inl ⟨.sort0, .sort0 hl0, Bool.casesOn vsc cF cT,
        .boolRecType0 hl htD hfD hscD⟩
  | .wType (u := u) (A := A) hu hA hB =>
    have ihA := hasTypeSmall_sound hA; have ihB := hasTypeSmall_sound hB
    fun ρ hΓ => by
      obtain ⟨cA, hAD⟩ := semHasType_ty0_code hu (ihA ρ hΓ)
      have hu1 : level0 (.succ u) = 1 := by change level0 u + 1 = 1; omega
      have hBT : DenotesTy ρ (.pi "_" (.type u) (.type (.succ u)) A (.sort (.type u))) (.famT0 cA (fun _ => .sort0)) :=
        .piFam (.famT0 u (.succ u) hu hu1 cA (fun _ => .sort0)) (.ty0 hAD) (fun _ => .sort0 hu) (fun _ => hu1)
      obtain ⟨cB, hBD⟩ := semHasType_val (ihB ρ hΓ) hBT
      exact Or.inl ⟨.sort0, .sort0 hu, ⟨WType cA.1 (fun a => (cB a).1), .w0 cA.2 (fun a => (cB a).2)⟩, .wType hu hAD hBD⟩
  | .sup (u := u) (A := A) (B := B) (a := a) hu hW ha hf =>
    have ihW := hasTypeSmall_sound hW; have iha := hasTypeSmall_sound ha; have ihf := hasTypeSmall_sound hf
    fun ρ hΓ => by
      obtain ⟨cW, hWD⟩ := semHasType_ty0_code hu (ihW ρ hΓ)
      obtain ⟨cA, cB, _, hAD, hBD, heqW⟩ := inv_wType (fun _ h => by cases h) hWD
      have hcW : cW = ⟨WType cA.1 (fun a => (cB a).1), .w0 cA.2 (fun a => (cB a).2)⟩ :=
        @sigma_snd_eq SemTy SemEl .sort0 _ _ heqW
      subst hcW
      obtain ⟨⟨va⟩, haD⟩ := semHasType_val (iha ρ hΓ) (.ty0 hAD)
      have hBa : Denotes ρ (.app B a) ⟨.sort0, cB va⟩ := .app (.famT0 cA (fun _ => .sort0)) hBD haD
      have hfT : DenotesTy ρ (.pi "_" (.type u) (.type u) (.app B a) ((Term.wType u A B).shift 1 0))
          (.ty0 ⟨(cB va).1 → WType cA.1 (fun a => (cB a).1),
            .piT0T0 (cB va).2 (fun _ => .w0 cA.2 (fun a => (cB a).2))⟩) :=
        .ty0 (.piTy0T0 hu hu hBa (fun _ => denotes_shift1 hWD))
      obtain ⟨⟨vf⟩, hfD⟩ := semHasType_val (ihf ρ hΓ) hfT
      exact Or.inl ⟨.ty0 ⟨WType cA.1 (fun a => (cB a).1), .w0 cA.2 (fun a => (cB a).2)⟩,
        .ty0 hWD, ⟨.sup va vf⟩, .sup hu hAD hBD haD hfD⟩
  | .wRec hu hms hW hm hst hsc =>
    have ihW := hasTypeSmall_sound hW; have ihm := hasTypeSmall_sound hm
    have ihst := hasTypeSmall_sound hst; have ihsc := hasTypeSmall_sound hsc
    fun ρ hΓ => by
      obtain ⟨cW, hWD⟩ := semHasType_ty0_code hu (ihW ρ hΓ)
      obtain ⟨cA, cB, _, hAD, hBD, heqW⟩ := inv_wType (fun _ h => by cases h) hWD
      have hcW : cW = ⟨WType cA.1 (fun a => (cB a).1), .w0 cA.2 (fun a => (cB a).2)⟩ :=
        @sigma_snd_eq SemTy SemEl .sort0 _ _ heqW
      subst hcW
      obtain ⟨Sm, ⟨mf⟩, hmT⟩ := mk_motiveForm hu hms hWD
      obtain ⟨vm, hmD⟩ := semHasType_val (ihm ρ hΓ) hmT
      obtain ⟨vst, hstD⟩ := semHasType_val (ihst ρ hΓ) (denotesTy_wStepType mf hu hAD hBD hmD)
      obtain ⟨⟨w⟩, hscD⟩ := semHasType_val (ihsc ρ hΓ) (.ty0 hWD)
      exact Or.inl ⟨mf.eval vm w, denotesTy_app_motive mf hmD hscD, semWRec (mf.wStepApply vm vst) w,
        .wRec mf hu hAD hBD hmD hstD hscD⟩
  | .quot (u := u) (A := A) hu hA hR hE =>
    have ihA := hasTypeSmall_sound hA; have ihR := hasTypeSmall_sound hR; have ihE := hasTypeSmall_sound hE
    fun ρ hΓ => by
      obtain ⟨cA, hAD⟩ := semHasType_ty0_code hu (ihA ρ hΓ)
      have hRT : DenotesTy ρ (.pi "_" (.type u) (.type u) A (.pi "_" (.type u) (.type .zero) (A.shift 1 0) (.sort .sprop)))
          (.ty0 ⟨cA.1 → cA.1 → Prop, .piT0T0 cA.2 (fun _ => .piT0T0 cA.2 (fun _ => .sortSProp))⟩) :=
        .ty0 (.piTy0T0 hu hu hAD (fun _ => .piTy0T0 hu rfl (denotes_shift1 hAD) (fun _ => .sortSProp)))
      obtain ⟨⟨vR⟩, hRD⟩ := semHasType_val (ihR ρ hΓ) hRT
      obtain ⟨⟨⟨hE⟩⟩, hED⟩ := semHasType_val (ihE ρ hΓ) (denotesTy_isEquivType hu hAD hRD)
      exact Or.inl ⟨.sort0, .sort0 hu, ⟨Quot vR, .quot0 cA.2 vR hE.toEquivalence⟩, .quot hu hAD hRD hED⟩
  | .quotMk hu hQ ha =>
    have ihQ := hasTypeSmall_sound hQ; have iha := hasTypeSmall_sound ha
    fun ρ hΓ => by
      obtain ⟨cQ, hQD⟩ := semHasType_ty0_code hu (ihQ ρ hΓ)
      obtain ⟨cA, vR, hE, _, hAD, hRD, hED, heqQ⟩ := inv_quot (fun _ h => by cases h) hQD
      have hcQ : cQ = ⟨Quot vR, .quot0 cA.2 vR hE.toEquivalence⟩ :=
        @sigma_snd_eq SemTy SemEl .sort0 _ _ heqQ
      subst hcQ
      obtain ⟨⟨va⟩, haD⟩ := semHasType_val (iha ρ hΓ) (.ty0 hAD)
      exact Or.inl ⟨.ty0 ⟨Quot vR, .quot0 cA.2 vR hE.toEquivalence⟩, .ty0 hQD,
        ⟨Quot.mk vR va⟩, .quotMk hu hAD hRD hED haD⟩
  | .quotRec hu hms hQ hm ho hrp hsc =>
    have ihQ := hasTypeSmall_sound hQ; have ihm := hasTypeSmall_sound hm
    have iho := hasTypeSmall_sound ho; have ihrp := hasTypeSmall_sound hrp; have ihsc := hasTypeSmall_sound hsc
    fun ρ hΓ => by
      obtain ⟨cQ, hQD⟩ := semHasType_ty0_code hu (ihQ ρ hΓ)
      obtain ⟨cA, vR, hE, _, hAD, hRD, hED, heqQ⟩ := inv_quot (fun _ h => by cases h) hQD
      have hcQ : cQ = ⟨Quot vR, .quot0 cA.2 vR hE.toEquivalence⟩ :=
        @sigma_snd_eq SemTy SemEl .sort0 _ _ heqQ
      subst hcQ
      obtain ⟨Sm, ⟨mf⟩, hmT⟩ := mk_motiveForm hu hms hQD
      obtain ⟨vm, hmD⟩ := semHasType_val (ihm ρ hΓ) hmT
      obtain ⟨vo, hoD⟩ := semHasType_val (iho ρ hΓ) (denotesTy_quotOnMkType mf hu hAD hRD hED hmD)
      obtain ⟨⟨⟨hrpP⟩⟩, hrpD⟩ := semHasType_val (ihrp ρ hΓ)
        (denotesTy_quotRespType mf hu hAD hRD hED hmD hoD)
      obtain ⟨⟨q⟩, hscD⟩ := semHasType_val (ihsc ρ hΓ) (.ty0 hQD)
      exact Or.inl ⟨mf.eval vm q, denotesTy_app_motive mf hmD hscD, mf.semQuotRec vm vo hrpP q,
        .quotRec mf hu hAD hRD hED hmD hoD hrpD hscD⟩
  | .obsEq hs hA ha hb =>
    have ihA := hasTypeSmall_sound hA; have iha := hasTypeSmall_sound ha; have ihb := hasTypeSmall_sound hb
    fun ρ hΓ => by
      obtain ⟨S, hAT, hsm⟩ := semHasType_sort_to_denotesTy hs (ihA ρ hΓ)
      obtain ⟨vl, hl⟩ := semHasType_val (iha ρ hΓ) hAT
      obtain ⟨vr, hr⟩ := semHasType_val (ihb ρ hΓ) hAT
      exact Or.inl ⟨.ty0 ⟨Prop, .sortSProp⟩, .ty0 .sortSProp, ⟨semObsEq S vl vr⟩, .obsEq hsm hAT hl hr⟩
  | .refl hs hA ha =>
    have ihA := hasTypeSmall_sound hA; have iha := hasTypeSmall_sound ha
    fun ρ hΓ => by
      obtain ⟨S, hAT, hsm⟩ := semHasType_sort_to_denotesTy hs (ihA ρ hΓ)
      obtain ⟨v, hv⟩ := semHasType_val (iha ρ hΓ) hAT
      exact Or.inl ⟨.sprop (semObsEq S v v), .sprop (.obsEq hsm hAT hv hv),
        ⟨⟨semObsEq_refl S v⟩⟩, .spropTrue (semObsEq_refl S v)⟩
  | .substS (P := P) (a := a) (b := b) hs hA hP ha hb he hp =>
    have ihA := hasTypeSmall_sound hA; have ihP := hasTypeSmall_sound hP
    have iha := hasTypeSmall_sound ha; have ihb := hasTypeSmall_sound hb
    have ihe := hasTypeSmall_sound he; have ihp := hasTypeSmall_sound hp
    fun ρ hΓ => by
      obtain ⟨S, hAT, hsm⟩ := semHasType_sort_to_denotesTy hs (ihA ρ hΓ)
      obtain ⟨va, haD⟩ := semHasType_val (iha ρ hΓ) hAT
      obtain ⟨vb, hbD⟩ := semHasType_val (ihb ρ hΓ) hAT
      obtain ⟨⟨⟨heq⟩⟩, _⟩ := semHasType_val (ihe ρ hΓ) (.sprop (.obsEq hsm hAT haD hbD))
      have hveq : va = vb := semObsEq_eq heq
      subst hveq
      rcases ihP ρ hΓ with ⟨SP, hPT, vP, hPD⟩ | ⟨_, hr, _, _, _, _⟩
      · obtain ⟨Sdom, Scod, ⟨pf⟩, hA2, hB2⟩ := inv_denotesTy_pi hPT
        have hSdom := denotesTy_unique hAT hA2; subst hSdom
        have hScod : Scod va = .ty0 ⟨Prop, .sortSProp⟩ := denotesTy_unique (hB2 va) (.ty0 .sortSProp)
        have hPaRaw : Denotes ρ (.app P a) ⟨Scod va, pf.mkApp vP va⟩ := .app pf hPD haD
        have hPbRaw : Denotes ρ (.app P b) ⟨Scod va, pf.mkApp vP va⟩ := .app pf hPD hbD
        have hPairEq : (⟨Scod va, pf.mkApp vP va⟩ : SemVal) = ⟨.ty0 ⟨Prop, .sortSProp⟩, hScod ▸ pf.mkApp vP va⟩ :=
          semVal_cast_eq hScod (pf.mkApp vP va)
        have hAppPa : Denotes ρ (.app P a) ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨(hScod ▸ pf.mkApp vP va).down⟩⟩ :=
          hPairEq ▸ hPaRaw
        have hAppPb : Denotes ρ (.app P b) ⟨.ty0 ⟨Prop, .sortSProp⟩, ⟨(hScod ▸ pf.mkApp vP va).down⟩⟩ :=
          hPairEq ▸ hPbRaw
        obtain ⟨⟨⟨hpp⟩⟩, _⟩ := semHasType_val (ihp ρ hΓ) (.sprop hAppPa)
        exact Or.inl ⟨.sprop (hScod ▸ pf.mkApp vP va).down, .sprop hAppPb, ⟨⟨hpp⟩⟩, .spropTrue hpp⟩
      · exact False.elim (parRedStar_pi_not_sort hr)
  | .cast (u := u) hu hA hB he hv =>
    have ihA := hasTypeSmall_sound hA; have ihB := hasTypeSmall_sound hB
    have ihe := hasTypeSmall_sound he; have ihv := hasTypeSmall_sound hv
    fun ρ hΓ => by
      obtain ⟨cA, hAD⟩ := semHasType_ty0_code hu (ihA ρ hΓ)
      obtain ⟨cB, hBD⟩ := semHasType_ty0_code hu (ihB ρ hΓ)
      have hu1 : level0 (.succ u) = 1 := by change level0 u + 1 = 1; omega
      obtain ⟨⟨⟨heq⟩⟩, heD⟩ := semHasType_val (ihe ρ hΓ)
        (.sprop (.obsEq (s := .type (.succ u)) (S := .sort0) hu1 (.sort0 hu) hAD hBD))
      obtain ⟨⟨vv⟩, hvD⟩ := semHasType_val (ihv ρ hΓ) (.ty0 hAD)
      exact Or.inl ⟨.ty0 cB, .ty0 hBD, ⟨u0Cast heq vv⟩, .cast hu hAD hBD heD hvD⟩
  | .castRefl (u := u) hu hA he hv =>
    have ihA := hasTypeSmall_sound hA; have ihe := hasTypeSmall_sound he; have ihv := hasTypeSmall_sound hv
    fun ρ hΓ => by
      obtain ⟨cA, hAD⟩ := semHasType_ty0_code hu (ihA ρ hΓ)
      have hu1 : level0 (.succ u) = 1 := by change level0 u + 1 = 1; omega
      obtain ⟨⟨⟨heq⟩⟩, heD⟩ := semHasType_val (ihe ρ hΓ)
        (.sprop (.obsEq (s := .type (.succ u)) (S := .sort0) hu1 (.sort0 hu) hAD hAD))
      obtain ⟨⟨vv⟩, hvD⟩ := semHasType_val (ihv ρ hΓ) (.ty0 hAD)
      have hcr : semObsEq (.ty0 cA) ⟨u0Cast heq vv⟩ ⟨vv⟩ := rfl
      exact Or.inl ⟨.sprop (semObsEq (.ty0 cA) ⟨u0Cast heq vv⟩ ⟨vv⟩),
        .sprop (.obsEq (s := .type u) (S := .ty0 cA) hu (.ty0 hAD) (.cast hu hAD hAD heD hvD) hvD),
        ⟨⟨hcr⟩⟩, .spropTrue hcr⟩
  | .conv hs ht hA hB hEq =>
    have iht := hasTypeSmall_sound ht; have ihA := hasTypeSmall_sound hA
    have ihB := hasTypeSmall_sound hB; have ihEq := defEqSmall_sound hEq
    fun ρ hΓ => by
      obtain ⟨SA, hAT, hsmA⟩ := semHasType_sort_to_denotesTy hs (ihA ρ hΓ)
      obtain ⟨SB, hBT, hsmB⟩ := semHasType_sort_to_denotesTy hs (ihB ρ hΓ)
      obtain ⟨v, hv⟩ := semHasType_val (iht ρ hΓ) hAT
      have hSEq := semDefEq_types_eq hs (ihEq ρ hΓ) hAT hBT hsmA hsmB
      subst hSEq
      exact Or.inl ⟨SA, hBT, v, hv⟩
  | .convSmall (s := s) hs hnot1 ht hB hEq =>
    have iht := hasTypeSmall_sound ht
    have ihB := hasTypeSmall_sound hB; have ihEq := defEqSmall_sound hEq
    fun ρ hΓ => by
      obtain ⟨SB, hBT, _⟩ := semHasType_sort_to_denotesTy hs (ihB ρ hΓ)
      rcases iht ρ hΓ with ⟨SA, hAT, v, hv⟩ | ⟨l, hr, hl1, _, _, _⟩
      · have hSEq := (ihEq ρ hΓ).2 s SA SB (.refl _) hAT hBT
        subst hSEq
        exact Or.inl ⟨SA, hBT, v, hv⟩
      · exact False.elim (hnot1 l hl1 hr)
  | .convSortEqv hs1 hEq ht =>
    have iht := hasTypeSmall_sound ht
    fun ρ hΓ => by
      obtain ⟨S, hS, hsm⟩ := semHasType_sort_to_denotesTy hs1 (iht ρ hΓ)
      exact denotesTy_to_semHasType_sort hS (sortMatches_eqv hEq hsm)
  | .convRed ht hr =>
    have iht := hasTypeSmall_sound ht
    fun ρ hΓ => by
      rcases iht ρ hΓ with ⟨S, hAT, v, hv⟩ | ⟨l, hr0, hl1, S, hS, hsm⟩
      · exact Or.inl ⟨S, parRedStar_denotesTy hr hAT, v, hv⟩
      · obtain ⟨u, hu1, hu2⟩ := Aletheia.Proofs.parRedStar_confluence closedEnv_empty hr0 hr
        have hEq := parRedStar_sort_head_self hu1
        subst hEq
        exact Or.inr ⟨l, hu2, hl1, S, hS, hsm⟩
  | .weakenClosed ht _ _ =>
    have iht := hasTypeSmall_sound ht
    fun ρ _ => iht ρ (fun _ _ hlk => by cases hlk)

/-- Soundness of `DefEqSmall` in the Tarski-OTT denotational model on real `Aletheia.Term`. -/
theorem defEqSmall_sound {Γ t1 t2 A} (h : DefEqSmall Γ t1 t2 A) :
    ∀ ρ, SemCtx ρ Γ → SemDefEq ρ t1 t2 A :=
  match h with
  | .refl _ _ _ => fun _ _ =>
    ⟨fun _ _ _ _ h1 h2 => denotes_unique h1 h2, fun _ _ _ _ h1 h2 => denotesTy_unique h1 h2⟩
  | .redL hr he =>
    have ih := defEqSmall_sound he
    fun ρ hΓ =>
      ⟨fun _ _ _ hA h1 h2 => (ih ρ hΓ).1 _ _ _ hA (parRedStar_denotes hr h1) h2,
       fun _ _ _ hAr h1 h2 => (ih ρ hΓ).2 _ _ _ hAr (parRedStar_denotesTy hr h1) h2⟩
  | .redR hr he =>
    have ih := defEqSmall_sound he
    fun ρ hΓ =>
      ⟨fun _ _ _ hA h1 h2 => (ih ρ hΓ).1 _ _ _ hA h1 (parRedStar_denotes hr h2),
       fun _ _ _ hAr h1 h2 => (ih ρ hΓ).2 _ _ _ hAr h1 (parRedStar_denotesTy hr h2)⟩
  | .redTy hr he =>
    have ih := defEqSmall_sound he
    fun ρ hΓ =>
      ⟨fun _ _ _ hA h1 h2 => (ih ρ hΓ).1 _ _ _ (parRedStar_denotesTy hr hA) h1 h2,
       fun s _ _ hAr h1 h2 => by
         obtain ⟨u, hu1, hu2⟩ := Aletheia.Proofs.parRedStar_confluence closedEnv_empty hAr hr
         have hEq := parRedStar_sort_head_self hu1
         subst hEq
         exact (ih ρ hΓ).2 s _ _ hu2 h1 h2⟩
  | .spropIrrel hA =>
    have ihA := hasTypeSmall_sound hA
    fun ρ hΓ => by
      obtain ⟨P, hAD⟩ := semHasType_sprop_prop (ihA ρ hΓ)
      refine ⟨fun S v1 v2 hAT _ _ => ?_, fun s _ _ hAr _ _ => ?_⟩
      · have hS := denotesTy_unique hAT (.sprop hAD); subst hS
        cases v1 with | up p1 => cases v2 with | up p2 => cases p1; cases p2; rfl
      · have hS := parRedStar_denotesTy hAr (.sprop hAD)
        cases s with
        | sprop => exact False.elim (by cases hS with | sprop h0 => cases h0)
        | type l =>
          exact False.elim (by cases hS with | sprop h0 => exact denotes_sort_type_absurd (fun _ e => by cases e) h0)
  | .etaPi hb =>
    have ihb := defEqSmall_sound hb
    fun ρ hΓ =>
      ⟨fun S v1 v2 hAT h1 h2 => by
        obtain ⟨Sdom, Scod, ⟨pf⟩, hA, hB⟩ := inv_denotesTy_pi hAT
        apply pf.eta_ext; intro x
        exact (ihb (extEnv ρ Sdom x) (semCtx_ext hΓ hA x)).1 (Scod x) _ _ (hB x)
          (.app pf (denotes_shift1 h1) .var) (.app pf (denotes_shift1 h2) .var),
       fun _ _ _ hr _ _ => False.elim (parRedStar_pi_not_sort hr)⟩
  | .etaSigma (B := B) (p := p) (q := q) h1eq h2eq =>
    have ih1 := defEqSmall_sound h1eq; have ih2 := defEqSmall_sound h2eq
    fun ρ hΓ =>
      ⟨fun S v1 v2 hAT h1 h2 => by
        obtain ⟨S1, S2, ⟨sf⟩, hA, hB⟩ := inv_denotesTy_sigma hAT
        have hfst : sf.mkFst v1 = sf.mkFst v2 := (ih1 ρ hΓ).1 S1 _ _ hA (.fst sf h1) (.fst sf h2)
        have hBT : DenotesTy ρ (B.subst 0 (.fst p)) (S2 (sf.mkFst v1)) :=
          denotesTy_subst0 (hB (sf.mkFst v1)) (.fst sf h1)
        have h2raw : Denotes ρ (.snd q) ⟨S2 (sf.mkFst v2), sf.mkSnd v2⟩ := .snd sf h2
        have h2' : Denotes ρ (.snd q) ⟨S2 (sf.mkFst v1), (congrArg S2 hfst.symm) ▸ sf.mkSnd v2⟩ :=
          semVal_cast_eq (congrArg S2 hfst.symm) (sf.mkSnd v2) ▸ h2raw
        have hsnd : sf.mkSnd v1 = (congrArg S2 hfst.symm) ▸ sf.mkSnd v2 :=
          (ih2 ρ hΓ).1 _ _ _ hBT (.snd sf h1) h2'
        exact sf.eta_ext hfst (eq_rec_congr_symm hfst hsnd),
       fun _ _ _ hr _ _ => False.elim (parRedStar_sigma_not_sort hr)⟩
  | .etaULift hd =>
    have ih := defEqSmall_sound hd
    fun ρ hΓ =>
      ⟨fun S v1 v2 hAT h1 h2 => by
        cases hAT with
        | sprop h0 => obtain ⟨_, _, _, _, heq⟩ := inv_ulift (fun _ e => by cases e) h0; cases heq
        | ty0 h0 =>
          obtain ⟨cA, hu, hv, hAD, heq⟩ := inv_ulift (fun _ e => by cases e) h0
          have hc : _ = (⟨ULift cA.1, .ulift00 cA.2⟩ : U0) := @sigma_snd_eq SemTy SemEl .sort0 _ _ heq
          subst hc
          cases v1 with | up w1 => cases w1 with | up x1 =>
          cases v2 with | up w2 => cases w2 with | up x2 =>
          have hEq := ULift.up.inj ((ih ρ hΓ).1 (.ty0 cA) ⟨x1⟩ ⟨x2⟩ (.ty0 hAD) (.uliftDown00 hu hv hAD h1) (.uliftDown00 hu hv hAD h2))
          subst hEq; rfl
        | @ulift01 _ _ _ _ cA hu hv hAD =>
          cases v1 with | up x1 => cases v2 with | up x2 =>
          have hEq := ULift.up.inj ((ih ρ hΓ).1 (.ty0 cA) ⟨x1⟩ ⟨x2⟩ (.ty0 hAD) (.uliftDown01 hu hv hAD h1) (.uliftDown01 hu hv hAD h2))
          subst hEq; rfl,
       fun _ _ _ hr _ _ => False.elim (parRedStar_ulift_not_sort hr)⟩
  | .etaUnit _ _ => fun _ _ =>
    ⟨fun S v1 v2 hAT _ _ => by
      have hS := denotesTy_unique hAT (.ty0 .unit); subst hS
      cases v1 with | up x => cases v2 with | up y => cases x; cases y; rfl,
     fun _ _ _ hr _ _ => False.elim (parRedStar_unit_not_sort hr)⟩
  | .etaEmpty _ _ => fun _ _ =>
    ⟨fun S v1 _ hAT _ _ => by
      have hS := denotesTy_unique hAT (.ty0 .empty); subst hS
      cases v1 with | up x => exact PEmpty.elim x,
     fun _ _ _ hr _ _ => False.elim (parRedStar_empty_not_sort hr)⟩
  | .btrueEq _ => fun _ _ =>
    ⟨fun _ _ _ _ h1 h2 => denotes_unique h1 h2, fun _ _ _ hr _ _ => False.elim (parRedStar_bool_not_sort hr)⟩
  | .bfalseEq _ => fun _ _ =>
    ⟨fun _ _ _ _ h1 h2 => denotes_unique h1 h2, fun _ _ _ hr _ _ => False.elim (parRedStar_bool_not_sort hr)⟩
  | .supEq ha hf =>
    have iha0 := defEqSmall_sound ha; have ihf0 := defEqSmall_sound hf
    fun ρ hΓ =>
      let iha := iha0 ρ hΓ; let ihf := ihf0 ρ hΓ
    ⟨fun S v1 v2 hAT h1 h2 => by
      cases hAT with
      | sprop h0 => obtain ⟨_, _, _, _, _, heq⟩ := inv_wType (fun _ e => by cases e) h0; cases heq
      | ty0 h0 =>
        obtain ⟨cA, cB, hu, hAD, hBD, heqW⟩ := inv_wType (fun _ e => by cases e) h0
        have hcW : _ = (⟨WType cA.1 (fun a => (cB a).1), .w0 cA.2 (fun a => (cB a).2)⟩ : U0) :=
          @sigma_snd_eq SemTy SemEl .sort0 _ _ heqW
        subst hcW
        obtain ⟨cA1, cB1, va1, vf1, _, _, _, ha1, hf1, heq1⟩ := inv_sup (fun _ e => by cases e) h1
        have hp1 := Option.some.inj (congrArg U0.w0Parts (SemTy.ty0.inj (congrArg Sigma.fst heq1)))
        have hA1 : cA = cA1 := congrArg Sigma.fst hp1; subst hA1
        have hB1 : (cB : cA.1 → U0) = cB1 := @sigma_snd_eq U0 (fun c => c.1 → U0) cA cB cB1 hp1; subst hB1
        have hv1 : v1 = ⟨.sup va1 vf1⟩ := @sigma_snd_eq SemTy SemEl _ _ _ heq1; subst hv1
        obtain ⟨cA2, cB2, va2, vf2, _, _, _, ha2, hf2, heq2⟩ := inv_sup (fun _ e => by cases e) h2
        have hp2 := Option.some.inj (congrArg U0.w0Parts (SemTy.ty0.inj (congrArg Sigma.fst heq2)))
        have hA2 : cA = cA2 := congrArg Sigma.fst hp2; subst hA2
        have hB2 : (cB : cA.1 → U0) = cB2 := @sigma_snd_eq U0 (fun c => c.1 → U0) cA cB cB2 hp2; subst hB2
        have hv2 : v2 = ⟨.sup va2 vf2⟩ := @sigma_snd_eq SemTy SemEl _ _ _ heq2; subst hv2
        have hva : va1 = va2 := ULift.up.inj (iha.1 (.ty0 cA) ⟨va1⟩ ⟨va2⟩ (.ty0 hAD) ha1 ha2)
        subst hva
        have hBa : Denotes ρ (.app _ _) ⟨.sort0, cB va1⟩ := .app (.famT0 cA (fun _ => .sort0)) hBD ha1
        have hfT : DenotesTy ρ (.pi "_" (.type _) (.type _) (.app _ _) ((Term.wType _ _ _).shift 1 0))
            (.ty0 ⟨(cB va1).1 → WType cA.1 (fun a => (cB a).1),
              .piT0T0 (cB va1).2 (fun _ => .w0 cA.2 (fun a => (cB a).2))⟩) :=
          .ty0 (.piTy0T0 hu hu hBa (fun _ => denotes_shift1 h0))
        have hvf : vf1 = vf2 := ULift.up.inj (ihf.1 (.ty0 ⟨(cB va1).1 → WType cA.1 (fun a => (cB a).1),
          .piT0T0 (cB va1).2 (fun _ => .w0 cA.2 (fun a => (cB a).2))⟩) ⟨vf1⟩ ⟨vf2⟩ hfT hf1 hf2)
        subst hvf; rfl,
     fun _ _ _ hr _ _ => False.elim (parRedStar_wType_not_sort hr)⟩
  | .quotMkEq ha =>
    have iha0 := defEqSmall_sound ha
    fun ρ hΓ =>
      let iha := iha0 ρ hΓ
    ⟨fun S v1 v2 hAT h1 h2 => by
      cases hAT with
      | sprop h0 => obtain ⟨_, _, _, _, _, _, _, heq⟩ := inv_quot (fun _ e => by cases e) h0; cases heq
      | ty0 h0 =>
        obtain ⟨cA, vR, hE, _, hAD, _, _, heqQ⟩ := inv_quot (fun _ e => by cases e) h0
        have hcQ : _ = (⟨Quot vR, .quot0 cA.2 vR hE.toEquivalence⟩ : U0) :=
          @sigma_snd_eq SemTy SemEl .sort0 _ _ heqQ
        subst hcQ
        obtain ⟨cA1, vR1, _, va1, _, _, _, _, ha1, heq1⟩ := inv_quotMk (fun _ e => by cases e) h1
        have hp1 := Option.some.inj (congrArg U0.quot0Parts (SemTy.ty0.inj (congrArg Sigma.fst heq1)))
        have hA1 : cA = cA1 := congrArg Sigma.fst hp1; subst hA1
        have hR1 : vR = vR1 := @sigma_snd_eq U0 (fun c => c.1 → c.1 → Prop) cA vR vR1 hp1; subst hR1
        have hv1 : v1 = ⟨Quot.mk vR va1⟩ := @sigma_snd_eq SemTy SemEl _ _ _ heq1; subst hv1
        obtain ⟨cA2, vR2, _, va2, _, _, _, _, ha2, heq2⟩ := inv_quotMk (fun _ e => by cases e) h2
        have hp2 := Option.some.inj (congrArg U0.quot0Parts (SemTy.ty0.inj (congrArg Sigma.fst heq2)))
        have hA2 : cA = cA2 := congrArg Sigma.fst hp2; subst hA2
        have hR2 : vR = vR2 := @sigma_snd_eq U0 (fun c => c.1 → c.1 → Prop) cA vR vR2 hp2; subst hR2
        have hv2 : v2 = ⟨Quot.mk vR va2⟩ := @sigma_snd_eq SemTy SemEl _ _ _ heq2; subst hv2
        have hva : va1 = va2 := ULift.up.inj (iha.1 (.ty0 cA) ⟨va1⟩ ⟨va2⟩ (.ty0 hAD) ha1 ha2)
        subst hva; rfl,
     fun _ _ _ hr _ _ => False.elim (parRedStar_quot_not_sort hr)⟩
  | .sortEq hEq => fun _ _ =>
    ⟨fun S v1 v2 _ h1 h2 => by
      rcases semTy_sprop_dec S with ⟨P, hP⟩ | hns
      · subst hP; cases v1 with | up p1 => cases v2 with | up p2 => cases p1; cases p2; rfl
      · cases h1 with
        | spropTrue _ => exact absurd rfl (hns _)
        | sortSProp =>
          have h2s : _ = USort.sprop := (usort_eqv_sprop_iff hEq).mp rfl
          subst h2s; exact denotes_unique .sortSProp h2,
     fun _ _ _ _ h1 h2 => by
       cases h1 with
       | sprop h0 => cases h0
       | ty0 h0 =>
         cases h0 with
         | sortSProp =>
           have h2s : _ = USort.sprop := (usort_eqv_sprop_iff hEq).mp rfl
           subst h2s; exact denotesTy_unique (.ty0 .sortSProp) h2
       | sort0 hl1 =>
         cases h2 with
         | sprop h0 => cases h0
         | ty0 h0 =>
           cases h0 with
           | sortSProp => simp [USort.eqv] at hEq
         | sort0 _ => rfl⟩
  | .uliftEq hu hv hA =>
    have ihA0 := defEqSmall_sound hA
    fun ρ hΓ =>
      let ihA := ihA0 ρ hΓ
    ⟨fun S v1 v2 _ h1 h2 => by
      rcases semTy_sprop_dec S with ⟨P, hP⟩ | hns
      · subst hP; cases v1 with | up p1 => cases v2 with | up p2 => cases p1; cases p2; rfl
      · obtain ⟨cA1, hu1, _, hA1, heq1⟩ := inv_ulift hns h1
        have hS : S = .sort0 := congrArg Sigma.fst heq1; subst hS
        have hv1 : v1 = ⟨ULift cA1.1, .ulift00 cA1.2⟩ := @sigma_snd_eq SemTy SemEl .sort0 _ _ heq1; subst hv1
        obtain ⟨cA2, _, _, hA2, heq2⟩ := inv_ulift hns h2
        have hv2 : v2 = ⟨ULift cA2.1, .ulift00 cA2.2⟩ := @sigma_snd_eq SemTy SemEl .sort0 _ _ heq2; subst hv2
        have hcA := semDefEq_at_ty0_eq hu1 ihA hA1 hA2; subst hcA; rfl,
     fun _ _ _ _ h1 h2 => by
       cases h1 with
       | sprop h0 => obtain ⟨_, _, _, _, heq⟩ := inv_ulift (fun _ e => by cases e) h0; cases heq
       | ty0 h0 =>
         obtain ⟨cA1, hu1, hv1, hA1, heq1⟩ := inv_ulift (fun _ e => by cases e) h0
         have hc1 : _ = (⟨ULift cA1.1, .ulift00 cA1.2⟩ : U0) := @sigma_snd_eq SemTy SemEl .sort0 _ _ heq1; subst hc1
         cases h2 with
         | sprop h20 => obtain ⟨_, _, _, _, heq⟩ := inv_ulift (fun _ e => by cases e) h20; cases heq
         | ty0 h20 =>
           obtain ⟨cA2, _, _, hA2, heq2⟩ := inv_ulift (fun _ e => by cases e) h20
           have hc2 : _ = (⟨ULift cA2.1, .ulift00 cA2.2⟩ : U0) := @sigma_snd_eq SemTy SemEl .sort0 _ _ heq2; subst hc2
           have hcA := semDefEq_at_ty0_eq hu1 ihA hA1 hA2; subst hcA; rfl
         | ulift01 _ hv2 _ => have := level0_eq_of_eqv hv; omega
       | ulift01 hu1 hv1 hA1 =>
         cases h2 with
         | sprop h20 => obtain ⟨_, _, _, _, heq⟩ := inv_ulift (fun _ e => by cases e) h20; cases heq
         | ty0 h20 => obtain ⟨_, _, hv2, _, _⟩ := inv_ulift (fun _ e => by cases e) h20; have := level0_eq_of_eqv hv; omega
         | ulift01 _ _ hA2 =>
           have hcA := semDefEq_at_ty0_eq hu1 ihA hA1 hA2; subst hcA; rfl⟩
  | .piEq (n1 := n1) hd hc hA hB =>
    have ihA0 := defEqSmall_sound hA; have ihB0 := defEqSmall_sound hB
    fun ρ hΓ =>
      let ihA := ihA0 ρ hΓ
      let ihB : ∀ Sdom (_ : DenotesTy ρ _ Sdom) (x : SemEl Sdom), SemDefEq (extEnv ρ Sdom x) _ _ _ :=
        fun Sdom hAD x => ihB0 (extEnv ρ Sdom x) (semCtx_ext hΓ hAD x)
    ⟨fun S v1 v2 _ h1 h2 => by
      rcases semTy_sprop_dec S with ⟨P, hP⟩ | hns
      · subst hP; cases v1 with | up p1 => cases v2 with | up p2 => cases p1; cases p2; rfl
      · cases h1 with
        | spropTrue _ => exact absurd rfl (hns _)
        | piProp pp1 hA1 hB1 =>
          have hT := semDefEq_piEq_denotesTy hd hc ihA ihB (.sprop (.piProp (nm := n1) pp1 hA1 hB1)) (.sprop h2)
          cases hT; rfl
        | piTy0S hlc1 hA1 hB1 =>
          have hT := semDefEq_piEq_denotesTy hd hc ihA ihB (.ty0 (.piTy0S (nm := n1) hlc1 hA1 hB1)) (.ty0 h2)
          exact SemTy.ty0.inj hT
        | piTy0T0 hld1 hlc1 hA1 hB1 =>
          have hT := semDefEq_piEq_denotesTy hd hc ihA ihB (.ty0 (.piTy0T0 (nm := n1) hld1 hlc1 hA1 hB1)) (.ty0 h2)
          exact SemTy.ty0.inj hT,
     fun _ _ _ _ h1 h2 => semDefEq_piEq_denotesTy hd hc ihA ihB h1 h2⟩
  | .sigmaEq hf hs hA hB =>
    have ihA0 := defEqSmall_sound hA; have ihB0 := defEqSmall_sound hB
    fun ρ hΓ =>
      let ihA := ihA0 ρ hΓ
      let ihB : ∀ Sdom (_ : DenotesTy ρ _ Sdom) (x : SemEl Sdom), SemDefEq (extEnv ρ Sdom x) _ _ _ :=
        fun Sdom hAD x => ihB0 (extEnv ρ Sdom x) (semCtx_ext hΓ hAD x)
    have hVal : ∀ S v1 v2, Denotes ρ (.sigma _ _ _ _ _) ⟨S, v1⟩ → Denotes ρ (.sigma _ _ _ _ _) ⟨S, v2⟩ → v1 = v2 := by
      intro S v1 v2 h1 h2
      rcases semTy_sprop_dec S with ⟨P, hP⟩ | hns
      · subst hP; cases v1 with | up p1 => cases v2 with | up p2 => cases p1; cases p2; rfl
      · cases h1 with
        | spropTrue _ => exact absurd rfl (hns _)
        | @sigProp _ _ _ _ _ Q1 hA1 hB1 =>
          cases h2 with
          | @sigProp _ _ _ _ _ Q2 hA2 hB2 =>
            have hP := semDefEq_at_sprop_eq ihA hA1 hA2; subst hP
            have hQ : Q1 = Q2 := funext fun p =>
              semDefEq_at_sprop_eq (ihB _ (.sprop hA1) ⟨⟨p⟩⟩) (hB1 p) (hB2 p)
            subst hQ; rfl
        | @sigT0S _ _ _ _ _ _ Q1 hlf1 hA1 hB1 =>
          cases h2 with
          | @sigT0S _ _ _ _ _ _ Q2 _ hA2 hB2 =>
            have hcA := semDefEq_at_ty0_eq hlf1 ihA hA1 hA2; subst hcA
            have hQ : Q1 = Q2 := funext fun a =>
              semDefEq_at_sprop_eq (ihB _ (.ty0 hA1) ⟨a⟩) (hB1 a) (hB2 a)
            subst hQ; rfl
          | sigST0 _ _ _ => simp [USort.eqv] at hf
          | sigT0T0 _ _ _ _ => simp [USort.eqv] at hs
        | @sigST0 _ _ _ _ _ _ cB1 hls1 hA1 hB1 =>
          cases h2 with
          | sigT0S _ _ _ => simp [USort.eqv] at hf
          | @sigST0 _ _ _ _ _ _ cB2 _ hA2 hB2 =>
            have hP := semDefEq_at_sprop_eq ihA hA1 hA2; subst hP
            have hcB : cB1 = cB2 := funext fun p =>
              semDefEq_at_ty0_eq hls1 (ihB _ (.sprop hA1) ⟨⟨p⟩⟩) (hB1 p) (hB2 p)
            subst hcB; rfl
          | sigT0T0 _ _ _ _ => simp [USort.eqv] at hf
        | @sigT0T0 _ _ _ _ _ _ _ cB1 hlf1 hls1 hA1 hB1 =>
          cases h2 with
          | sigT0S _ _ _ => simp [USort.eqv] at hs
          | sigST0 _ _ _ => simp [USort.eqv] at hf
          | @sigT0T0 _ _ _ _ _ _ _ cB2 _ _ hA2 hB2 =>
            have hcA := semDefEq_at_ty0_eq hlf1 ihA hA1 hA2; subst hcA
            have hcB : cB1 = cB2 := funext fun a =>
              semDefEq_at_ty0_eq hls1 (ihB _ (.ty0 hA1) ⟨a⟩) (hB1 a) (hB2 a)
            subst hcB; rfl
    ⟨fun S v1 v2 _ h1 h2 => hVal S v1 v2 h1 h2,
     fun _ _ _ _ h1 h2 => by
       cases h1 with
       | sprop h1' =>
         cases h2 with
         | sprop h2' => have hP := ULift.up.inj (hVal _ _ _ h1' h2'); rw [hP]
         | ty0 h2' => cases h1'; cases h2' <;> simp [USort.eqv] at hf hs
       | ty0 h1' =>
         cases h2 with
         | sprop h2' => cases h2'; cases h1' <;> simp [USort.eqv] at hf hs
         | ty0 h2' => have hc := hVal _ _ _ h1' h2'; rw [hc]⟩
  | .unitSEq _ _ => fun _ _ => ⟨fun _ _ _ _ h1 h2 => denotes_unique h1 h2, fun _ _ _ _ h1 h2 => denotesTy_unique h1 h2⟩
  | .emptySEq _ _ => fun _ _ => ⟨fun _ _ _ _ h1 h2 => denotes_unique h1 h2, fun _ _ _ _ h1 h2 => denotesTy_unique h1 h2⟩
  | .unitEq _ _ => fun _ _ => ⟨fun _ _ _ _ h1 h2 => denotes_unique h1 h2, fun _ _ _ _ h1 h2 => denotesTy_unique h1 h2⟩
  | .emptyEq _ _ => fun _ _ => ⟨fun _ _ _ _ h1 h2 => denotes_unique h1 h2, fun _ _ _ _ h1 h2 => denotesTy_unique h1 h2⟩
  | .boolEq _ _ => fun _ _ => ⟨fun _ _ _ _ h1 h2 => denotes_unique h1 h2, fun _ _ _ _ h1 h2 => denotesTy_unique h1 h2⟩
  | .wTypeEq (u1 := u1) (A1 := A1) _ hA hB =>
    have ihA0 := defEqSmall_sound hA; have ihB0 := defEqSmall_sound hB
    fun ρ hΓ =>
      let ihA := ihA0 ρ hΓ; let ihB := ihB0 ρ hΓ
      have hVal : ∀ S v1 v2, Denotes ρ (.wType _ _ _) ⟨S, v1⟩ → Denotes ρ (.wType _ _ _) ⟨S, v2⟩ → v1 = v2 := by
        intro S v1 v2 h1 h2
        rcases semTy_sprop_dec S with ⟨P, hP⟩ | hns
        · subst hP; cases v1 with | up p1 => cases v2 with | up p2 => cases p1; cases p2; rfl
        · obtain ⟨cA1, cB1, hu1, hA1, hB1, heq1⟩ := inv_wType hns h1
          have hS : S = .sort0 := congrArg Sigma.fst heq1; subst hS
          have hv1 : v1 = ⟨WType cA1.1 (fun a => (cB1 a).1), .w0 cA1.2 (fun a => (cB1 a).2)⟩ :=
            @sigma_snd_eq SemTy SemEl .sort0 _ _ heq1; subst hv1
          obtain ⟨cA2, cB2, _, hA2, hB2, heq2⟩ := inv_wType hns h2
          have hv2 : v2 = ⟨WType cA2.1 (fun a => (cB2 a).1), .w0 cA2.2 (fun a => (cB2 a).2)⟩ :=
            @sigma_snd_eq SemTy SemEl .sort0 _ _ heq2; subst hv2
          have hcA := semDefEq_at_ty0_eq hu1 ihA hA1 hA2; subst hcA
          have hu1' : level0 (.succ u1) = 1 := by change level0 u1 + 1 = 1; omega
          have hBT : DenotesTy ρ (.pi "_" (.type u1) (.type (.succ u1)) A1 (.sort (.type u1))) (.famT0 cA1 (fun _ => .sort0)) :=
            .piFam (.famT0 u1 (.succ u1) hu1 hu1' cA1 (fun _ => .sort0)) (.ty0 hA1) (fun _ => .sort0 hu1) (fun _ => hu1')
          have hcB : cB1 = cB2 := ihB.1 (.famT0 cA1 (fun _ => .sort0)) cB1 cB2 hBT hB1 hB2
          subst hcB; rfl
      ⟨fun S v1 v2 _ h1 h2 => hVal S v1 v2 h1 h2,
       fun _ _ _ _ h1 h2 => by
         cases h1 with
         | sprop h1' => obtain ⟨_, _, _, _, _, heq⟩ := inv_wType (fun _ e => by cases e) h1'; cases heq
         | ty0 h1' =>
           cases h2 with
           | sprop h2' => obtain ⟨_, _, _, _, _, heq⟩ := inv_wType (fun _ e => by cases e) h2'; cases heq
           | ty0 h2' => rw [hVal _ _ _ h1' h2']⟩
  | .quotEq (u1 := u1) (A1 := A1) _ hA hR =>
    have ihA0 := defEqSmall_sound hA; have ihR0 := defEqSmall_sound hR
    fun ρ hΓ =>
      let ihA := ihA0 ρ hΓ; let ihR := ihR0 ρ hΓ
      have hVal : ∀ S v1 v2, Denotes ρ (.quot _ _ _ _) ⟨S, v1⟩ → Denotes ρ (.quot _ _ _ _) ⟨S, v2⟩ → v1 = v2 := by
        intro S v1 v2 h1 h2
        rcases semTy_sprop_dec S with ⟨P, hP⟩ | hns
        · subst hP; cases v1 with | up p1 => cases v2 with | up p2 => cases p1; cases p2; rfl
        · obtain ⟨cA1, vR1, hE1, hu1, hA1, hR1, _, heq1⟩ := inv_quot hns h1
          have hS : S = .sort0 := congrArg Sigma.fst heq1; subst hS
          have hv1 : v1 = ⟨Quot vR1, .quot0 cA1.2 vR1 hE1.toEquivalence⟩ :=
            @sigma_snd_eq SemTy SemEl .sort0 _ _ heq1; subst hv1
          obtain ⟨cA2, vR2, hE2, _, hA2, hR2, _, heq2⟩ := inv_quot hns h2
          have hv2 : v2 = ⟨Quot vR2, .quot0 cA2.2 vR2 hE2.toEquivalence⟩ :=
            @sigma_snd_eq SemTy SemEl .sort0 _ _ heq2; subst hv2
          have hcA := semDefEq_at_ty0_eq hu1 ihA hA1 hA2; subst hcA
          have hRT : DenotesTy ρ (.pi "_" (.type u1) (.type u1) A1 (.pi "_" (.type u1) (.type .zero) (A1.shift 1 0) (.sort .sprop)))
              (.ty0 ⟨cA1.1 → cA1.1 → Prop, .piT0T0 cA1.2 (fun _ => .piT0T0 cA1.2 (fun _ => .sortSProp))⟩) :=
            .ty0 (.piTy0T0 hu1 hu1 hA1 (fun _ => .piTy0T0 hu1 rfl (denotes_shift1 hA1) (fun _ => .sortSProp)))
          have hvR : vR1 = vR2 := ULift.up.inj (ihR.1 (.ty0 ⟨cA1.1 → cA1.1 → Prop,
            .piT0T0 cA1.2 (fun _ => .piT0T0 cA1.2 (fun _ => .sortSProp))⟩) ⟨vR1⟩ ⟨vR2⟩ hRT hR1 hR2)
          subst hvR; rfl
      ⟨fun S v1 v2 _ h1 h2 => hVal S v1 v2 h1 h2,
       fun _ _ _ _ h1 h2 => by
         cases h1 with
         | sprop h1' => obtain ⟨_, _, _, _, _, _, _, heq⟩ := inv_quot (fun _ e => by cases e) h1'; cases heq
         | ty0 h1' =>
           cases h2 with
           | sprop h2' => obtain ⟨_, _, _, _, _, _, _, heq⟩ := inv_quot (fun _ e => by cases e) h2'; cases heq
           | ty0 h2' => rw [hVal _ _ _ h1' h2']⟩
  | .obsEqCong (s1 := s1) (s2 := s2) hs hA hl hr =>
    have ihA0 := defEqSmall_sound hA; have ihl0 := defEqSmall_sound hl; have ihr0 := defEqSmall_sound hr
    fun ρ hΓ =>
      let ihA := ihA0 ρ hΓ; let ihl := ihl0 ρ hΓ; let ihr := ihr0 ρ hΓ
      have hVal : ∀ S v1 v2, Denotes ρ (.obsEq _ _ _ _) ⟨S, v1⟩ → Denotes ρ (.obsEq _ _ _ _) ⟨S, v2⟩ → v1 = v2 := by
        intro S v1 v2 h1 h2
        rcases semTy_sprop_dec S with ⟨P, hP⟩ | hns
        · subst hP; cases v1 with | up p1 => cases v2 with | up p2 => cases p1; cases p2; rfl
        · obtain ⟨S1, vl1, vr1, hsm1, hA1, hl1, hr1, heq1⟩ := inv_obsEq hns h1
          have hS : S = .ty0 ⟨Prop, .sortSProp⟩ := congrArg Sigma.fst heq1; subst hS
          have hv1 : v1 = ⟨semObsEq S1 vl1 vr1⟩ := @sigma_snd_eq SemTy SemEl _ _ _ heq1; subst hv1
          obtain ⟨S2, vl2, vr2, hsm2, hA2, hl2, hr2, heq2⟩ := inv_obsEq hns h2
          have hv2 : v2 = ⟨semObsEq S2 vl2 vr2⟩ := @sigma_snd_eq SemTy SemEl _ _ _ heq2; subst hv2
          have hsm2' := sortMatches_eqv (usort_eqv_symm hs) hsm2
          have hSEq := semDefEq_sort_any_denotesTy ihA hA1 hA2 hsm1 hsm2'
          subst hSEq
          have hvl := ihl.1 S1 vl1 vl2 hA1 hl1 hl2
          have hvr := ihr.1 S1 vr1 vr2 hA1 hr1 hr2
          subst hvl; subst hvr; rfl
      ⟨fun S v1 v2 _ h1 h2 => hVal S v1 v2 h1 h2,
       fun _ _ _ _ h1 h2 => by
         cases h1 with
         | sprop h1' =>
           cases h2 with
           | sprop h2' => have hP := ULift.up.inj (hVal _ _ _ h1' h2'); rw [hP]
           | ty0 h2' => obtain ⟨_, _, _, _, _, _, _, heq⟩ := inv_obsEq (fun _ e => by cases e) h2'; cases heq
         | ty0 h1' => obtain ⟨_, _, _, _, _, _, _, heq⟩ := inv_obsEq (fun _ e => by cases e) h1'; cases heq⟩
  | .boolRecType0 hl1 hl0 hleq _ _ _ ht hf hsc =>
    have iht0 := defEqSmall_sound ht; have ihf0 := defEqSmall_sound hf; have ihsc0 := defEqSmall_sound hsc
    fun ρ hΓ =>
      let iht := iht0 ρ hΓ; let ihf := ihf0 ρ hΓ; let ihsc := ihsc0 ρ hΓ
      have hl2 : level0 _ = 1 := by rw [← level0_eq_of_eqv hleq]; exact hl1
      have hVal : ∀ S v1 v2, Denotes ρ (.boolRec _ _ _ _ _) ⟨S, v1⟩ → Denotes ρ (.boolRec _ _ _ _ _) ⟨S, v2⟩ → v1 = v2 := by
        intro S v1 v2 h1 h2
        rcases semTy_sprop_dec S with ⟨P, hP⟩ | hns
        · subst hP; cases v1 with | up p1 => cases v2 with | up p2 => cases p1; cases p2; rfl
        · obtain ⟨cT1, cF1, b1, ht1, hf1, hsc1, heq1⟩ := inv_boolRecType0 hns hl1 h1
          have hS : S = .sort0 := congrArg Sigma.fst heq1; subst hS
          have hv1 : v1 = Bool.casesOn b1 cF1 cT1 := @sigma_snd_eq SemTy SemEl .sort0 _ _ heq1; subst hv1
          obtain ⟨cT2, cF2, b2, ht2, hf2, hsc2, heq2⟩ := inv_boolRecType0 hns hl2 h2
          have hv2 : v2 = Bool.casesOn b2 cF2 cT2 := @sigma_snd_eq SemTy SemEl .sort0 _ _ heq2; subst hv2
          have hb := ULift.up.inj (ihsc.1 (.ty0 ⟨Bool, .bool⟩) ⟨b1⟩ ⟨b2⟩ (.ty0 .bool) hsc1 hsc2); subst hb
          have hcT := semDefEq_at_ty0_eq hl0 iht ht1 ht2; subst hcT
          have hcF := semDefEq_at_ty0_eq hl0 ihf hf1 hf2; subst hcF
          rfl
      ⟨fun S v1 v2 _ h1 h2 => hVal S v1 v2 h1 h2,
       fun _ _ _ _ h1 h2 => by
         cases h1 with
         | sprop h1' => obtain ⟨_, _, _, _, _, _, heq⟩ := inv_boolRecType0 (fun _ e => by cases e) hl1 h1'; cases heq
         | ty0 h1' =>
           cases h2 with
           | sprop h2' => obtain ⟨_, _, _, _, _, _, heq⟩ := inv_boolRecType0 (fun _ e => by cases e) hl2 h2'; cases heq
           | ty0 h2' => rw [hVal _ _ _ h1' h2']⟩
  | .neu hn =>
    have ih0 := defEqNeuSmall_sound hn
    fun ρ hΓ =>
      let ih := ih0 ρ hΓ
      let hnot := defEqNeuSmall_nonSpecial hn
      ⟨fun _ _ _ _ h1 h2 => ih.2.2 _ _ _ h1 h2,
       fun _ _ _ _ h1 h2 => denotesTy_nonSpecial_eq hnot.1 hnot.2 ih h1 h2⟩

/-- Soundness of `DefEqNeuSmall` in the Tarski-OTT denotational model on real `Aletheia.Term`. -/
theorem defEqNeuSmall_sound {Γ n1 n2 T} (h : DefEqNeuSmall Γ n1 n2 T) :
    ∀ ρ, SemCtx ρ Γ → SemDefEqNeu ρ n1 n2 T :=
  match h with
  | .var hlk => fun ρ hΓ =>
    ⟨fun S v1 hns h1 => by
      generalize hsv : (⟨S, v1⟩ : SemVal) = sv at h1
      cases h1 with
      | spropTrue _ => cases hsv; exact absurd rfl (hns _)
      | var => have hS : S = (ρ _).1 := congrArg Sigma.fst hsv; subst hS; exact hΓ _ _ hlk,
     fun S1 S2 v1 v2 hns1 hns2 h1 h2 => by
      generalize hsv1 : (⟨S1, v1⟩ : SemVal) = sv1 at h1
      generalize hsv2 : (⟨S2, v2⟩ : SemVal) = sv2 at h2
      cases h1 with
      | spropTrue _ => cases hsv1; exact absurd rfl (hns1 _)
      | var =>
        cases h2 with
        | spropTrue _ => cases hsv2; exact absurd rfl (hns2 _)
        | var => exact (congrArg Sigma.fst hsv1).trans (congrArg Sigma.fst hsv2).symm,
     fun _ _ _ h1 h2 => denotes_unique h1 h2⟩
  | .app hf hr ha =>
    have ihf0 := defEqNeuSmall_sound hf; have iha0 := defEqSmall_sound ha
    fun ρ hΓ =>
      let ihf := ihf0 ρ hΓ; let iha := iha0 ρ hΓ
    ⟨fun S v1 hns h1 => by
      obtain ⟨Spi, Sdom, Scod, pf, _, x, hf1, ha1, heq1⟩ := inv_app hns h1
      have hS : S = Scod x := congrArg Sigma.fst heq1; subst hS
      have hnsPi : ∀ P, Spi ≠ .sprop P := fun P hP => by
        subst hP; obtain ⟨Q, hQ⟩ := pf.sprop_cod x; exact hns Q hQ
      have hPiT := parRedStar_denotesTy hr (ihf.1 Spi _ hnsPi hf1)
      obtain ⟨_, hB⟩ := inv_denotesTy_pi_eq pf hnsPi hPiT
      exact denotesTy_subst0 (hB x) ha1,
     fun S1 S2 v1 v2 hns1 hns2 h1 h2 => by
      obtain ⟨Spi1, Sdom1, Scod1, pf1, _, x1, hf1, ha1, heq1⟩ := inv_app hns1 h1
      have hS1 : S1 = Scod1 x1 := congrArg Sigma.fst heq1; subst hS1
      obtain ⟨Spi2, Sdom2, Scod2, pf2, _, x2, hf2, ha2, heq2⟩ := inv_app hns2 h2
      have hS2 : S2 = Scod2 x2 := congrArg Sigma.fst heq2; subst hS2
      have hnsPi1 : ∀ P, Spi1 ≠ .sprop P := fun P hP => by
        subst hP; obtain ⟨Q, hQ⟩ := pf1.sprop_cod x1; exact hns1 Q hQ
      have hnsPi2 : ∀ P, Spi2 ≠ .sprop P := fun P hP => by
        subst hP; obtain ⟨Q, hQ⟩ := pf2.sprop_cod x2; exact hns2 Q hQ
      have hSpi := ihf.2.1 _ _ _ _ hnsPi1 hnsPi2 hf1 hf2; subst hSpi
      obtain ⟨hd, hc, hpf⟩ := PiForm.non_sprop_unique pf1 pf2 rfl hnsPi1
      cases hd; cases hc; cases hpf
      have hPiT := parRedStar_denotesTy hr (ihf.1 Spi1 _ hnsPi1 hf1)
      obtain ⟨hA, _⟩ := inv_denotesTy_pi_eq pf1 hnsPi1 hPiT
      have hx := iha.1 Sdom1 x1 x2 hA ha1 ha2; subst hx; rfl,
     fun S v1 v2 h1 h2 => by
      rcases semTy_sprop_dec S with ⟨P, hP⟩ | hns
      · subst hP; cases v1 with | up p1 => cases v2 with | up p2 => cases p1; cases p2; rfl
      · obtain ⟨Spi1, Sdom1, Scod1, pf1, fn1, x1, hf1, ha1, heq1⟩ := inv_app hns h1
        have hS1 : S = Scod1 x1 := congrArg Sigma.fst heq1; subst hS1
        have hv1 : v1 = pf1.mkApp fn1 x1 := @sigma_snd_eq SemTy SemEl _ _ _ heq1; subst hv1
        obtain ⟨Spi2, Sdom2, Scod2, pf2, fn2, x2, hf2, ha2, heq2⟩ := inv_app hns h2
        have hnsPi1 : ∀ P, Spi1 ≠ .sprop P := fun P hP => by
          subst hP; obtain ⟨Q, hQ⟩ := pf1.sprop_cod x1; exact hns Q hQ
        have hnsPi2 : ∀ P, Spi2 ≠ .sprop P := fun P hP => by
          subst hP; obtain ⟨Q, hQ⟩ := pf2.sprop_cod x2
          exact hns Q ((congrArg Sigma.fst heq2).trans hQ)
        have hSpi := ihf.2.1 _ _ _ _ hnsPi1 hnsPi2 hf1 hf2; subst hSpi
        obtain ⟨hd, hc, hpf⟩ := PiForm.non_sprop_unique pf1 pf2 rfl hnsPi1
        cases hd; cases hc; cases hpf
        have hPiT := parRedStar_denotesTy hr (ihf.1 Spi1 _ hnsPi1 hf1)
        obtain ⟨hA, _⟩ := inv_denotesTy_pi_eq pf1 hnsPi1 hPiT
        have hfn := ihf.2.2 Spi1 fn1 fn2 hf1 hf2; subst hfn
        have hx := iha.1 Sdom1 x1 x2 hA ha1 ha2; subst hx
        have hv2 : v2 = pf1.mkApp fn1 x1 := @sigma_snd_eq SemTy SemEl _ _ _ heq2
        exact hv2.symm⟩
  | .fst hp hr =>
    have ihp0 := defEqNeuSmall_sound hp
    fun ρ hΓ =>
      let ihp := ihp0 ρ hΓ
    ⟨fun S v1 hns h1 => by
      obtain ⟨Ssig, S1, S2, sf, _, hp1, heq1⟩ := inv_fst hns h1
      have hS : S = S1 := congrArg Sigma.fst heq1; subst hS
      have hnsSig : ∀ P, Ssig ≠ .sprop P := fun P hP => by
        subst hP; obtain ⟨⟨Q, hQ⟩, _⟩ := sf.sprop_parts; exact hns Q hQ
      have hSigT := parRedStar_denotesTy hr (ihp.1 Ssig _ hnsSig hp1)
      exact (inv_denotesTy_sigma_eq sf hnsSig hSigT).1,
     fun S1 S2 v1 v2 hns1 hns2 h1 h2 => by
      obtain ⟨Ssig1, S1a, _, sf1, _, hp1, heq1⟩ := inv_fst hns1 h1
      have hS1 : S1 = S1a := congrArg Sigma.fst heq1; subst hS1
      obtain ⟨Ssig2, S1b, _, sf2, _, hp2, heq2⟩ := inv_fst hns2 h2
      have hS2 : S2 = S1b := congrArg Sigma.fst heq2; subst hS2
      have hnsSig1 : ∀ P, Ssig1 ≠ .sprop P := fun P hP => by
        subst hP; obtain ⟨⟨Q, hQ⟩, _⟩ := sf1.sprop_parts; exact hns1 Q hQ
      have hnsSig2 : ∀ P, Ssig2 ≠ .sprop P := fun P hP => by
        subst hP; obtain ⟨⟨Q, hQ⟩, _⟩ := sf2.sprop_parts; exact hns2 Q hQ
      have hSig := ihp.2.1 _ _ _ _ hnsSig1 hnsSig2 hp1 hp2; subst hSig
      exact (SigForm.non_sprop_unique sf1 sf2 rfl hnsSig1).1,
     fun S v1 v2 h1 h2 => by
      rcases semTy_sprop_dec S with ⟨P, hP⟩ | hns
      · subst hP; cases v1 with | up p1 => cases v2 with | up p2 => cases p1; cases p2; rfl
      · obtain ⟨Ssig1, S1a, S2a, sf1, vp1, hp1, heq1⟩ := inv_fst hns h1
        have hS : S = S1a := congrArg Sigma.fst heq1; subst hS
        have hv1 : v1 = sf1.mkFst vp1 := @sigma_snd_eq SemTy SemEl _ _ _ heq1; subst hv1
        obtain ⟨Ssig2, S1b, S2b, sf2, vp2, hp2, heq2⟩ := inv_fst hns h2
        have hnsSig1 : ∀ P, Ssig1 ≠ .sprop P := fun P hP => by
          subst hP; obtain ⟨⟨Q, hQ⟩, _⟩ := sf1.sprop_parts; exact hns Q hQ
        have hnsSig2 : ∀ P, Ssig2 ≠ .sprop P := fun P hP => by
          subst hP; obtain ⟨⟨Q, hQ⟩, _⟩ := sf2.sprop_parts
          exact hns Q ((congrArg Sigma.fst heq2).trans hQ)
        have hSig := ihp.2.1 _ _ _ _ hnsSig1 hnsSig2 hp1 hp2; subst hSig
        obtain ⟨h1e, h2e, hsf⟩ := SigForm.non_sprop_unique sf1 sf2 rfl hnsSig1
        cases h1e; cases h2e; cases hsf
        have hvp := ihp.2.2 Ssig1 vp1 vp2 hp1 hp2; subst hvp
        have hv2 : v2 = sf1.mkFst vp1 := @sigma_snd_eq SemTy SemEl _ _ _ heq2
        exact hv2.symm⟩
  | .snd hp hr =>
    have ihp0 := defEqNeuSmall_sound hp
    fun ρ hΓ =>
      let ihp := ihp0 ρ hΓ
    ⟨fun S v1 hns h1 => by
      obtain ⟨Ssig, S1, S2, sf, vp, hp1, heq1⟩ := inv_snd hns h1
      have hS : S = S2 (sf.mkFst vp) := congrArg Sigma.fst heq1; subst hS
      have hnsSig : ∀ P, Ssig ≠ .sprop P := fun P hP => by
        subst hP; obtain ⟨_, h2p⟩ := sf.sprop_parts; obtain ⟨Q, hQ⟩ := h2p (sf.mkFst vp); exact hns Q hQ
      have hSigT := parRedStar_denotesTy hr (ihp.1 Ssig _ hnsSig hp1)
      have hB := (inv_denotesTy_sigma_eq sf hnsSig hSigT).2
      exact denotesTy_subst0 (hB (sf.mkFst vp)) (.fst sf hp1),
     fun S1 S2 v1 v2 hns1 hns2 h1 h2 => by
      obtain ⟨Ssig1, S1a, S2a, sf1, vp1, hp1, heq1⟩ := inv_snd hns1 h1
      have hS1 : S1 = S2a (sf1.mkFst vp1) := congrArg Sigma.fst heq1; subst hS1
      obtain ⟨Ssig2, S1b, S2b, sf2, vp2, hp2, heq2⟩ := inv_snd hns2 h2
      have hS2 : S2 = S2b (sf2.mkFst vp2) := congrArg Sigma.fst heq2; subst hS2
      have hnsSig1 : ∀ P, Ssig1 ≠ .sprop P := fun P hP => by
        subst hP; obtain ⟨_, h2p⟩ := sf1.sprop_parts; obtain ⟨Q, hQ⟩ := h2p (sf1.mkFst vp1); exact hns1 Q hQ
      have hnsSig2 : ∀ P, Ssig2 ≠ .sprop P := fun P hP => by
        subst hP; obtain ⟨_, h2p⟩ := sf2.sprop_parts; obtain ⟨Q, hQ⟩ := h2p (sf2.mkFst vp2); exact hns2 Q hQ
      have hSig := ihp.2.1 _ _ _ _ hnsSig1 hnsSig2 hp1 hp2; subst hSig
      obtain ⟨h1e, h2e, hsf⟩ := SigForm.non_sprop_unique sf1 sf2 rfl hnsSig1
      cases h1e; cases h2e; cases hsf
      have hvp := ihp.2.2 Ssig1 vp1 vp2 hp1 hp2; subst hvp; rfl,
     fun S v1 v2 h1 h2 => by
      rcases semTy_sprop_dec S with ⟨P, hP⟩ | hns
      · subst hP; cases v1 with | up p1 => cases v2 with | up p2 => cases p1; cases p2; rfl
      · obtain ⟨Ssig1, S1a, S2a, sf1, vp1, hp1, heq1⟩ := inv_snd hns h1
        have hS : S = S2a (sf1.mkFst vp1) := congrArg Sigma.fst heq1; subst hS
        have hv1 : v1 = sf1.mkSnd vp1 := @sigma_snd_eq SemTy SemEl _ _ _ heq1; subst hv1
        obtain ⟨Ssig2, S1b, S2b, sf2, vp2, hp2, heq2⟩ := inv_snd hns h2
        have hnsSig1 : ∀ P, Ssig1 ≠ .sprop P := fun P hP => by
          subst hP; obtain ⟨_, h2p⟩ := sf1.sprop_parts; obtain ⟨Q, hQ⟩ := h2p (sf1.mkFst vp1); exact hns Q hQ
        have hnsSig2 : ∀ P, Ssig2 ≠ .sprop P := fun P hP => by
          subst hP; obtain ⟨_, h2p⟩ := sf2.sprop_parts; obtain ⟨Q, hQ⟩ := h2p (sf2.mkFst vp2)
          exact hns Q ((congrArg Sigma.fst heq2).trans hQ)
        have hSig := ihp.2.1 _ _ _ _ hnsSig1 hnsSig2 hp1 hp2; subst hSig
        obtain ⟨h1e, h2e, hsf⟩ := SigForm.non_sprop_unique sf1 sf2 rfl hnsSig1
        cases h1e; cases h2e; cases hsf
        have hvp := ihp.2.2 Ssig1 vp1 vp2 hp1 hp2; subst hvp
        have hv2 : v2 = sf1.mkSnd vp1 := @sigma_snd_eq SemTy SemEl _ _ _ heq2
        exact hv2.symm⟩
  | .uliftDown _ hv hA hx =>
    have ihA0 := defEqSmall_sound hA; have ihx0 := defEqSmall_sound hx
    fun ρ hΓ =>
      let ihA := ihA0 ρ hΓ; let ihx := ihx0 ρ hΓ
    ⟨fun S v1 hns h1 => by
      cases h1 with
      | spropTrue _ => exact absurd rfl (hns _)
      | uliftDown00 _ _ hA1 _ => exact .ty0 hA1
      | uliftDown01 _ _ hA1 _ => exact .ty0 hA1,
     fun S1 S2 v1 v2 hns1 hns2 h1 h2 => by
      cases h1 with
      | spropTrue _ => exact absurd rfl (hns1 _)
      | uliftDown00 hu1 _ hA1 _ =>
        cases h2 with
        | spropTrue _ => exact absurd rfl (hns2 _)
        | uliftDown00 _ _ hA2 _ => rw [semDefEq_at_ty0_eq hu1 ihA hA1 hA2]
        | uliftDown01 _ _ hA2 _ => rw [semDefEq_at_ty0_eq hu1 ihA hA1 hA2]
      | uliftDown01 hu1 _ hA1 _ =>
        cases h2 with
        | spropTrue _ => exact absurd rfl (hns2 _)
        | uliftDown00 _ _ hA2 _ => rw [semDefEq_at_ty0_eq hu1 ihA hA1 hA2]
        | uliftDown01 _ _ hA2 _ => rw [semDefEq_at_ty0_eq hu1 ihA hA1 hA2],
     fun S v1 v2 h1 h2 => by
      rcases semTy_sprop_dec S with ⟨P, hP⟩ | hns
      · subst hP; cases v1 with | up p1 => cases v2 with | up p2 => cases p1; cases p2; rfl
      · cases h1 with
        | spropTrue _ => exact absurd rfl (hns _)
        | uliftDown00 hu1 hv1 hA1 hx1 =>
          cases h2 with
          | uliftDown00 _ _ _ hx2 =>
            have hEq := ihx.1 _ _ _ (.ty0 (.ulift00 hu1 hv1 hA1)) hx1 hx2
            exact congrArg (fun z : ULift (ULift _) => ULift.up z.down.down) hEq
          | uliftDown01 _ hv2 _ _ => have := level0_eq_of_eqv hv; omega
        | uliftDown01 hu1 hv1 hA1 hx1 =>
          cases h2 with
          | uliftDown00 _ hv2 _ _ => have := level0_eq_of_eqv hv; omega
          | uliftDown01 _ _ _ hx2 => exact ihx.1 _ _ _ (.ulift01 hu1 hv1 hA1) hx1 hx2⟩
  | .exfalso _ _ => fun _ _ =>
    ⟨fun _ _ hns h1 => False.elim (by cases h1 with | spropTrue _ => exact hns _ rfl | @exfalso _ _ _ _ hFalse _ _ => exact hFalse),
     fun _ _ _ _ hns1 _ h1 _ => False.elim (by cases h1 with | spropTrue _ => exact hns1 _ rfl | @exfalso _ _ _ _ hFalse _ _ => exact hFalse),
     fun S v1 v2 h1 _ => by
      rcases semTy_sprop_dec S with ⟨P, hP⟩ | hns
      · subst hP; cases v1 with | up p1 => cases v2 with | up p2 => cases p1; cases p2; rfl
      · cases h1 with | spropTrue _ => exact absurd rfl (hns _) | @exfalso _ _ _ _ hFalse _ _ => exact False.elim hFalse⟩
  | .unitRec hms hm ho hsc =>
    have ihm0 := defEqSmall_sound hm; have iho0 := defEqSmall_sound ho
    fun ρ hΓ =>
      let ihm := ihm0 ρ hΓ; let iho := iho0 ρ hΓ
    ⟨fun S v1 hns h1 => by
      obtain ⟨Sm, mf, vm, vo, u, hm1, _, hsc1, heq1⟩ := inv_unitRec hns h1
      have hS : S = mf.eval vm u := congrArg Sigma.fst heq1; subst hS
      exact denotesTy_app_motive mf hm1 hsc1,
     fun S1 S2 v1 v2 hns1 hns2 h1 h2 => by
      obtain ⟨Sm1, mf1, vm1, _, u1, hm1, _, _, heq1⟩ := inv_unitRec hns1 h1
      have hS1 : S1 = mf1.eval vm1 u1 := congrArg Sigma.fst heq1; subst hS1
      obtain ⟨Sm2, mf2, vm2, _, u2, hm2, _, _, heq2⟩ := inv_unitRec hns2 h2
      have hS2 : S2 = mf2.eval vm2 u2 := congrArg Sigma.fst heq2; subst hS2
      cases u1; cases u2
      cases mf1 with
      | sprop _ => exact absurd rfl (hns1 _)
      | ty0 lm1 hlm1 _ =>
        cases mf2 with
        | sprop _ => exact absurd rfl (hns2 _)
        | ty0 lm2 hlm2 _ =>
          have hlm1' : level0 (.succ lm1) = 1 := by change level0 lm1 + 1 = 1; omega
          have hmT : DenotesTy ρ (.pi "_" .type0 (.type (.succ lm1)) .unit (.sort (.type lm1)))
              (.famT0 ⟨PUnit, .unit⟩ (fun _ => .sort0)) :=
            .piFam (.famT0 .zero (.succ lm1) rfl hlm1' ⟨PUnit, .unit⟩ (fun _ => .sort0)) (.ty0 .unit)
              (fun _ => .sort0 hlm1) (fun _ => hlm1')
          have hvm := ihm.1 _ vm1 vm2 hmT hm1 hm2
          subst hvm; rfl,
     fun S v1 v2 h1 h2 => by
      rcases semTy_sprop_dec S with ⟨P, hP⟩ | hns
      · subst hP; cases v1 with | up p1 => cases v2 with | up p2 => cases p1; cases p2; rfl
      · obtain ⟨Sm1, mf1, vm1, vo1, u1, hm1, ho1, _, heq1⟩ := inv_unitRec hns h1
        cases u1
        have hS : S = mf1.eval vm1 PUnit.unit := congrArg Sigma.fst heq1; subst hS
        have hv1 : v1 = vo1 := @sigma_snd_eq SemTy SemEl _ _ _ heq1; subst hv1
        obtain ⟨Sm2, mf2, vm2, vo2, u2, hm2, ho2, _, heq2⟩ := inv_unitRec hns h2
        cases u2
        cases mf1 with
        | sprop _ => exact absurd rfl (hns _)
        | ty0 lm1 hlm1 _ =>
          cases mf2 with
          | sprop _ => exact absurd (congrArg Sigma.fst heq2) (hns _)
          | ty0 lm2 hlm2 _ =>
            have hlm1' : level0 (.succ lm1) = 1 := by change level0 lm1 + 1 = 1; omega
            have hmT : DenotesTy ρ (.pi "_" .type0 (.type (.succ lm1)) .unit (.sort (.type lm1)))
                (.famT0 ⟨PUnit, .unit⟩ (fun _ => .sort0)) :=
              .piFam (.famT0 .zero (.succ lm1) rfl hlm1' ⟨PUnit, .unit⟩ (fun _ => .sort0)) (.ty0 .unit)
                (fun _ => .sort0 hlm1) (fun _ => hlm1')
            have hvm := ihm.1 _ vm1 vm2 hmT hm1 hm2; subst hvm
            have hv2 : v2 = vo2 := @sigma_snd_eq SemTy SemEl _ _ _ heq2; subst hv2
            exact iho.1 _ v1 v2 (denotesTy_app_motive (.ty0 lm1 hlm1 ⟨PUnit, .unit⟩) hm1 .tt) ho1 ho2⟩
  | .emptyRec _ _ _ => fun _ _ =>
    ⟨fun _ _ hns h1 => by cases h1 with | spropTrue _ => exact absurd rfl (hns _) | @emptyRec _ _ _ _ _ _ _ v _ _ => exact PEmpty.elim v,
     fun _ _ _ _ hns1 _ h1 _ => by cases h1 with | spropTrue _ => exact absurd rfl (hns1 _) | @emptyRec _ _ _ _ _ _ _ v _ _ => exact PEmpty.elim v,
     fun S v1 v2 h1 _ => by
      rcases semTy_sprop_dec S with ⟨P, hP⟩ | hns
      · subst hP; cases v1 with | up p1 => cases v2 with | up p2 => cases p1; cases p2; rfl
      · cases h1 with | spropTrue _ => exact absurd rfl (hns _) | @emptyRec _ _ _ _ _ _ _ v _ _ => exact PEmpty.elim v⟩
  | .boolRec (ms1 := ms1) (ms2 := ms2) hsm1 hms hm ht hf hsc =>
    have ihm0 := defEqSmall_sound hm; have iht0 := defEqSmall_sound ht
    have ihf0 := defEqSmall_sound hf; have ihsc0 := defEqSmall_sound hsc
    have hsm2 : SmallSort0 ms2 := by
      rcases hsm1 with rfl | ⟨l1, rfl, hl1⟩
      · cases ms2 with
        | sprop => exact Or.inl rfl
        | type _ => simp [USort.eqv] at hms
      · cases ms2 with
        | sprop => simp [USort.eqv] at hms
        | type l2 => exact Or.inr ⟨l2, rfl, by rw [← level0_eq_of_eqv hms]; exact hl1⟩
    fun ρ hΓ =>
      let ihm := ihm0 ρ hΓ; let iht := iht0 ρ hΓ; let ihf := ihf0 ρ hΓ; let ihsc := ihsc0 ρ hΓ
    ⟨fun S v1 hns h1 => by
      obtain ⟨Sm, mf, vm, _, _, vsc, hm1, _, _, hsc1, heq1⟩ := inv_boolRec hns hsm1 h1
      have hS : S = mf.eval vm vsc := congrArg Sigma.fst heq1; subst hS
      exact denotesTy_app_motive mf hm1 hsc1,
     fun S1 S2 v1 v2 hns1 hns2 h1 h2 => by
      obtain ⟨Sm1, mf1, vm1, _, _, vsc1, hm1, _, _, hsc1, heq1⟩ := inv_boolRec hns1 hsm1 h1
      have hS1 : S1 = mf1.eval vm1 vsc1 := congrArg Sigma.fst heq1; subst hS1
      obtain ⟨Sm2, mf2, vm2, _, _, vsc2, hm2, _, _, hsc2, heq2⟩ := inv_boolRec hns2 hsm2 h2
      have hS2 : S2 = mf2.eval vm2 vsc2 := congrArg Sigma.fst heq2; subst hS2
      cases mf1 with
      | sprop _ => exact absurd rfl (hns1 _)
      | ty0 lm1 hlm1 _ =>
        cases mf2 with
        | sprop _ => exact absurd rfl (hns2 _)
        | ty0 lm2 hlm2 _ =>
          have hlm1' : level0 (.succ lm1) = 1 := by change level0 lm1 + 1 = 1; omega
          have hmT : DenotesTy ρ (.pi "_" .type0 (.type (.succ lm1)) .bool (.sort (.type lm1)))
              (.famT0 ⟨Bool, .bool⟩ (fun _ => .sort0)) :=
            .piFam (.famT0 .zero (.succ lm1) rfl hlm1' ⟨Bool, .bool⟩ (fun _ => .sort0)) (.ty0 .bool)
              (fun _ => .sort0 hlm1) (fun _ => hlm1')
          have hvm := ihm.1 _ vm1 vm2 hmT hm1 hm2; subst hvm
          have hvsc := ULift.up.inj (ihsc.1 (.ty0 ⟨Bool, .bool⟩) ⟨vsc1⟩ ⟨vsc2⟩ (.ty0 .bool) hsc1 hsc2); subst hvsc; rfl,
     fun S v1 v2 h1 h2 => by
      rcases semTy_sprop_dec S with ⟨P, hP⟩ | hns
      · subst hP; cases v1 with | up p1 => cases v2 with | up p2 => cases p1; cases p2; rfl
      · obtain ⟨Sm1, mf1, vm1, vt1, vf1, vsc1, hm1, ht1, hf1, hsc1, heq1⟩ := inv_boolRec hns hsm1 h1
        have hS : S = mf1.eval vm1 vsc1 := congrArg Sigma.fst heq1; subst hS
        have hv1 : v1 = Bool.rec (motive := fun b => SemEl (mf1.eval vm1 b)) vf1 vt1 vsc1 :=
          @sigma_snd_eq SemTy SemEl _ _ _ heq1; subst hv1
        obtain ⟨Sm2, mf2, vm2, vt2, vf2, vsc2, hm2, ht2, hf2, hsc2, heq2⟩ := inv_boolRec hns hsm2 h2
        cases mf1 with
        | sprop _ => exact absurd rfl (hns _)
        | ty0 lm1 hlm1 _ =>
          cases mf2 with
          | sprop _ => exact absurd (congrArg Sigma.fst heq2) (hns _)
          | ty0 lm2 hlm2 _ =>
            have hlm1' : level0 (.succ lm1) = 1 := by change level0 lm1 + 1 = 1; omega
            have hmT : DenotesTy ρ (.pi "_" .type0 (.type (.succ lm1)) .bool (.sort (.type lm1)))
                (.famT0 ⟨Bool, .bool⟩ (fun _ => .sort0)) :=
              .piFam (.famT0 .zero (.succ lm1) rfl hlm1' ⟨Bool, .bool⟩ (fun _ => .sort0)) (.ty0 .bool)
                (fun _ => .sort0 hlm1) (fun _ => hlm1')
            have hvm := ihm.1 _ vm1 vm2 hmT hm1 hm2; subst hvm
            have hvsc := ULift.up.inj (ihsc.1 (.ty0 ⟨Bool, .bool⟩) ⟨vsc1⟩ ⟨vsc2⟩ (.ty0 .bool) hsc1 hsc2); subst hvsc
            have hv2 : v2 = Bool.rec (motive := fun b => SemEl (.ty0 (vm1 b))) vf2 vt2 vsc1 :=
              @sigma_snd_eq SemTy SemEl _ _ _ heq2; subst hv2
            cases vsc1 with
            | false => exact ihf.1 _ vf1 vf2 (denotesTy_app_motive (.ty0 lm1 hlm1 ⟨Bool, .bool⟩) hm1 .bfalse) hf1 hf2
            | true => exact iht.1 _ vt1 vt2 (denotesTy_app_motive (.ty0 lm1 hlm1 ⟨Bool, .bool⟩) hm1 .btrue) ht1 ht2⟩
  | .wRec (u1 := u1) (A1 := A1) (B1 := B1) _ _ hA hB hm hst hsc =>
    have ihA0 := defEqSmall_sound hA; have ihB0 := defEqSmall_sound hB
    have ihm0 := defEqSmall_sound hm; have ihst0 := defEqSmall_sound hst; have ihsc0 := defEqSmall_sound hsc
    fun ρ hΓ =>
      let ihA := ihA0 ρ hΓ; let ihB := ihB0 ρ hΓ; let ihm := ihm0 ρ hΓ
      let ihst := ihst0 ρ hΓ; let ihsc := ihsc0 ρ hΓ
    ⟨fun S v1 hns h1 => by
      obtain ⟨cA, cB, Sm, mf, vm, _, w, _, _, _, hm1, _, hsc1, heq1⟩ := inv_wRec hns h1
      have hS : S = mf.eval vm w := congrArg Sigma.fst heq1; subst hS
      exact denotesTy_app_motive mf hm1 hsc1,
     fun S1 S2 v1 v2 hns1 hns2 h1 h2 => by
      obtain ⟨cA1, cB1, Sm1, mf1, vm1, _, w1, hu1, hA1, hB1, hm1, _, hsc1, heq1⟩ := inv_wRec hns1 h1
      have hS1 : S1 = mf1.eval vm1 w1 := congrArg Sigma.fst heq1; subst hS1
      obtain ⟨cA2, cB2, Sm2, mf2, vm2, _, w2, _, hA2, hB2, hm2, _, hsc2, heq2⟩ := inv_wRec hns2 h2
      have hS2 : S2 = mf2.eval vm2 w2 := congrArg Sigma.fst heq2; subst hS2
      have hcA := semDefEq_at_ty0_eq hu1 ihA hA1 hA2; subst hcA
      have hu1' : level0 (.succ u1) = 1 := by change level0 u1 + 1 = 1; omega
      have hBT : DenotesTy ρ (.pi "_" (.type u1) (.type (.succ u1)) A1 (.sort (.type u1))) (.famT0 cA1 (fun _ => .sort0)) :=
        .piFam (.famT0 u1 (.succ u1) hu1 hu1' cA1 (fun _ => .sort0)) (.ty0 hA1) (fun _ => .sort0 hu1) (fun _ => hu1')
      have hcB := ihB.1 (.famT0 cA1 (fun _ => .sort0)) cB1 cB2 hBT hB1 hB2; subst hcB
      cases mf1 with
      | sprop _ => exact absurd rfl (hns1 _)
      | ty0 lm1 hlm1 _ =>
        cases mf2 with
        | sprop _ => exact absurd rfl (hns2 _)
        | ty0 lm2 hlm2 _ =>
          have hlm1' : level0 (.succ lm1) = 1 := by change level0 lm1 + 1 = 1; omega
          have hWD := Denotes.wType hu1 hA1 hB1
          have hmT : DenotesTy ρ (.pi "_" (.type u1) (.type (.succ lm1)) (.wType u1 A1 B1) (.sort (.type lm1)))
              (.famT0 ⟨WType cA1.1 (fun a => (cB1 a).1), .w0 cA1.2 (fun a => (cB1 a).2)⟩ (fun _ => .sort0)) :=
            .piFam (.famT0 u1 (.succ lm1) hu1 hlm1' _ (fun _ => .sort0)) (.ty0 hWD) (fun _ => .sort0 hlm1) (fun _ => hlm1')
          have hvm := ihm.1 _ vm1 vm2 hmT hm1 hm2; subst hvm
          have hw := ULift.up.inj (ihsc.1 (.ty0 ⟨WType cA1.1 (fun a => (cB1 a).1), .w0 cA1.2 (fun a => (cB1 a).2)⟩)
            ⟨w1⟩ ⟨w2⟩ (.ty0 hWD) hsc1 hsc2); subst hw; rfl,
     fun S v1 v2 h1 h2 => by
      rcases semTy_sprop_dec S with ⟨P, hP⟩ | hns
      · subst hP; cases v1 with | up p1 => cases v2 with | up p2 => cases p1; cases p2; rfl
      · obtain ⟨cA1, cB1, Sm1, mf1, vm1, vst1, w1, hu1, hA1, hB1, hm1, hst1, hsc1, heq1⟩ := inv_wRec hns h1
        have hS : S = mf1.eval vm1 w1 := congrArg Sigma.fst heq1; subst hS
        have hv1 : v1 = semWRec (mf1.wStepApply vm1 vst1) w1 := @sigma_snd_eq SemTy SemEl _ _ _ heq1; subst hv1
        obtain ⟨cA2, cB2, Sm2, mf2, vm2, vst2, w2, _, hA2, hB2, hm2, hst2, hsc2, heq2⟩ := inv_wRec hns h2
        have hcA := semDefEq_at_ty0_eq hu1 ihA hA1 hA2; subst hcA
        have hu1' : level0 (.succ u1) = 1 := by change level0 u1 + 1 = 1; omega
        have hBT : DenotesTy ρ (.pi "_" (.type u1) (.type (.succ u1)) A1 (.sort (.type u1))) (.famT0 cA1 (fun _ => .sort0)) :=
          .piFam (.famT0 u1 (.succ u1) hu1 hu1' cA1 (fun _ => .sort0)) (.ty0 hA1) (fun _ => .sort0 hu1) (fun _ => hu1')
        have hcB := ihB.1 (.famT0 cA1 (fun _ => .sort0)) cB1 cB2 hBT hB1 hB2; subst hcB
        cases mf1 with
        | sprop _ => exact absurd rfl (hns _)
        | ty0 lm1 hlm1 _ =>
          cases mf2 with
          | sprop _ => exact absurd (congrArg Sigma.fst heq2) (hns _)
          | ty0 lm2 hlm2 _ =>
            have hlm1' : level0 (.succ lm1) = 1 := by change level0 lm1 + 1 = 1; omega
            have hWD := Denotes.wType hu1 hA1 hB1
            have hmT : DenotesTy ρ (.pi "_" (.type u1) (.type (.succ lm1)) (.wType u1 A1 B1) (.sort (.type lm1)))
                (.famT0 ⟨WType cA1.1 (fun a => (cB1 a).1), .w0 cA1.2 (fun a => (cB1 a).2)⟩ (fun _ => .sort0)) :=
              .piFam (.famT0 u1 (.succ lm1) hu1 hlm1' _ (fun _ => .sort0)) (.ty0 hWD) (fun _ => .sort0 hlm1) (fun _ => hlm1')
            have hvm := ihm.1 _ vm1 vm2 hmT hm1 hm2; subst hvm
            have hw := ULift.up.inj (ihsc.1 (.ty0 ⟨WType cA1.1 (fun a => (cB1 a).1), .w0 cA1.2 (fun a => (cB1 a).2)⟩)
              ⟨w1⟩ ⟨w2⟩ (.ty0 hWD) hsc1 hsc2); subst hw
            have hstT := denotesTy_wStepType (.ty0 lm1 hlm1 _) hu1 hA1 hB1 hm1
            have hvst := ihst.1 _ vst1 vst2 hstT hst1 hst2; subst hvst
            have hv2 : v2 = semWRec ((MotiveForm.ty0 lm2 hlm2 _).wStepApply vm1 vst1) w1 :=
              @sigma_snd_eq SemTy SemEl _ _ _ heq2
            subst hv2; rfl⟩
  | .quotRec (u1 := u1) (A1 := A1) (R1 := R1) (E1 := E1) _ _ hA hR hm ho hsc =>
    have ihA0 := defEqSmall_sound hA; have ihR0 := defEqSmall_sound hR
    have ihm0 := defEqSmall_sound hm; have iho0 := defEqSmall_sound ho; have ihsc0 := defEqSmall_sound hsc
    fun ρ hΓ =>
      let ihA := ihA0 ρ hΓ; let ihR := ihR0 ρ hΓ; let ihm := ihm0 ρ hΓ
      let iho := iho0 ρ hΓ; let ihsc := ihsc0 ρ hΓ
    ⟨fun S v1 hns h1 => by
      obtain ⟨cA, vR, hE, Sm, mf, vm, _, _, q, _, _, _, _, hm1, _, _, hsc1, heq1⟩ := inv_quotRec hns h1
      have hS : S = mf.eval vm q := congrArg Sigma.fst heq1; subst hS
      exact denotesTy_app_motive mf hm1 hsc1,
     fun S1 S2 v1 v2 hns1 hns2 h1 h2 => by
      obtain ⟨cA1, vR1, hE1, Sm1, mf1, vm1, _, _, q1, hu1, hA1, hR1, hE1D, hm1, _, _, hsc1, heq1⟩ := inv_quotRec hns1 h1
      have hS1 : S1 = mf1.eval vm1 q1 := congrArg Sigma.fst heq1; subst hS1
      obtain ⟨cA2, vR2, hE2, Sm2, mf2, vm2, _, _, q2, _, hA2, hR2, _, hm2, _, _, hsc2, heq2⟩ := inv_quotRec hns2 h2
      have hS2 : S2 = mf2.eval vm2 q2 := congrArg Sigma.fst heq2; subst hS2
      have hcA := semDefEq_at_ty0_eq hu1 ihA hA1 hA2; subst hcA
      have hRT : DenotesTy ρ (.pi "_" (.type u1) (.type u1) A1 (.pi "_" (.type u1) (.type .zero) (A1.shift 1 0) (.sort .sprop)))
          (.ty0 ⟨cA1.1 → cA1.1 → Prop, .piT0T0 cA1.2 (fun _ => .piT0T0 cA1.2 (fun _ => .sortSProp))⟩) :=
        .ty0 (.piTy0T0 hu1 hu1 hA1 (fun _ => .piTy0T0 hu1 rfl (denotes_shift1 hA1) (fun _ => .sortSProp)))
      have hvR := ULift.up.inj (ihR.1 (.ty0 ⟨cA1.1 → cA1.1 → Prop,
        .piT0T0 cA1.2 (fun _ => .piT0T0 cA1.2 (fun _ => .sortSProp))⟩) ⟨vR1⟩ ⟨vR2⟩ hRT hR1 hR2); subst hvR
      cases mf1 with
      | sprop _ => exact absurd rfl (hns1 _)
      | ty0 lm1 hlm1 _ =>
        cases mf2 with
        | sprop _ => exact absurd rfl (hns2 _)
        | ty0 lm2 hlm2 _ =>
          have hlm1' : level0 (.succ lm1) = 1 := by change level0 lm1 + 1 = 1; omega
          have hQD := Denotes.quot hu1 hA1 hR1 hE1D
          have hmT : DenotesTy ρ (.pi "_" (.type u1) (.type (.succ lm1)) (.quot u1 A1 R1 E1) (.sort (.type lm1)))
              (.famT0 ⟨Quot vR1, .quot0 cA1.2 vR1 hE1.toEquivalence⟩ (fun _ => .sort0)) :=
            .piFam (.famT0 u1 (.succ lm1) hu1 hlm1' _ (fun _ => .sort0)) (.ty0 hQD) (fun _ => .sort0 hlm1) (fun _ => hlm1')
          have hvm := ihm.1 _ vm1 vm2 hmT hm1 hm2; subst hvm
          have hq := ULift.up.inj (ihsc.1 (.ty0 ⟨Quot vR1, .quot0 cA1.2 vR1 hE1.toEquivalence⟩)
            ⟨q1⟩ ⟨q2⟩ (.ty0 hQD) hsc1 hsc2); subst hq; rfl,
     fun S v1 v2 h1 h2 => by
      rcases semTy_sprop_dec S with ⟨P, hP⟩ | hns
      · subst hP; cases v1 with | up p1 => cases v2 with | up p2 => cases p1; cases p2; rfl
      · obtain ⟨cA1, vR1, hE1, Sm1, mf1, vm1, vo1, hrp1, q1, hu1, hA1, hR1, hE1D, hm1, ho1, _, hsc1, heq1⟩ := inv_quotRec hns h1
        have hS : S = mf1.eval vm1 q1 := congrArg Sigma.fst heq1; subst hS
        have hv1 : v1 = mf1.semQuotRec vm1 vo1 hrp1 q1 := @sigma_snd_eq SemTy SemEl _ _ _ heq1; subst hv1
        obtain ⟨cA2, vR2, hE2, Sm2, mf2, vm2, vo2, hrp2, q2, _, hA2, hR2, _, hm2, ho2, _, hsc2, heq2⟩ := inv_quotRec hns h2
        have hcA := semDefEq_at_ty0_eq hu1 ihA hA1 hA2; subst hcA
        have hRT : DenotesTy ρ (.pi "_" (.type u1) (.type u1) A1 (.pi "_" (.type u1) (.type .zero) (A1.shift 1 0) (.sort .sprop)))
            (.ty0 ⟨cA1.1 → cA1.1 → Prop, .piT0T0 cA1.2 (fun _ => .piT0T0 cA1.2 (fun _ => .sortSProp))⟩) :=
          .ty0 (.piTy0T0 hu1 hu1 hA1 (fun _ => .piTy0T0 hu1 rfl (denotes_shift1 hA1) (fun _ => .sortSProp)))
        have hvR := ULift.up.inj (ihR.1 (.ty0 ⟨cA1.1 → cA1.1 → Prop,
          .piT0T0 cA1.2 (fun _ => .piT0T0 cA1.2 (fun _ => .sortSProp))⟩) ⟨vR1⟩ ⟨vR2⟩ hRT hR1 hR2); subst hvR
        cases mf1 with
        | sprop _ => exact absurd rfl (hns _)
        | ty0 lm1 hlm1 _ =>
          cases mf2 with
          | sprop _ => exact absurd (congrArg Sigma.fst heq2) (hns _)
          | ty0 lm2 hlm2 _ =>
            have hlm1' : level0 (.succ lm1) = 1 := by change level0 lm1 + 1 = 1; omega
            have hQD := Denotes.quot hu1 hA1 hR1 hE1D
            have hmT : DenotesTy ρ (.pi "_" (.type u1) (.type (.succ lm1)) (.quot u1 A1 R1 E1) (.sort (.type lm1)))
                (.famT0 ⟨Quot vR1, .quot0 cA1.2 vR1 hE1.toEquivalence⟩ (fun _ => .sort0)) :=
              .piFam (.famT0 u1 (.succ lm1) hu1 hlm1' _ (fun _ => .sort0)) (.ty0 hQD) (fun _ => .sort0 hlm1) (fun _ => hlm1')
            have hvm := ihm.1 _ vm1 vm2 hmT hm1 hm2; subst hvm
            have hq := ULift.up.inj (ihsc.1 (.ty0 ⟨Quot vR1, .quot0 cA1.2 vR1 hE1.toEquivalence⟩)
              ⟨q1⟩ ⟨q2⟩ (.ty0 hQD) hsc1 hsc2); subst hq
            have hoT := denotesTy_quotOnMkType (.ty0 lm1 hlm1 _) hu1 hA1 hR1 hE1D hm1
            have hvo := iho.1 _ vo1 vo2 hoT ho1 ho2; subst hvo
            have hv2 : v2 = MotiveForm.semQuotRec (.ty0 lm2 hlm2 _) vm1 vo1 hrp2 q1 :=
              @sigma_snd_eq SemTy SemEl _ _ _ heq2
            subst hv2; rfl⟩
  | .cast _ hf ht hv =>
    have ihf0 := defEqSmall_sound hf; have iht0 := defEqSmall_sound ht; have ihv0 := defEqSmall_sound hv
    fun ρ hΓ =>
      let ihf := ihf0 ρ hΓ; let iht := iht0 ρ hΓ; let ihv := ihv0 ρ hΓ
    ⟨fun S v1 hns h1 => by
      obtain ⟨_, c2a, _, _, _, _, ht1, _, _, heq1⟩ := inv_cast hns h1
      have hS : S = .ty0 c2a := congrArg Sigma.fst heq1; subst hS
      exact .ty0 ht1,
     fun S1 S2 v1 v2 hns1 hns2 h1 h2 => by
      obtain ⟨_, c2a, _, _, hu1, _, ht1, _, _, heq1⟩ := inv_cast hns1 h1
      have hS1 : S1 = .ty0 c2a := congrArg Sigma.fst heq1; subst hS1
      obtain ⟨_, c2b, _, _, _, _, ht2, _, _, heq2⟩ := inv_cast hns2 h2
      have hS2 : S2 = .ty0 c2b := congrArg Sigma.fst heq2; subst hS2
      rw [semDefEq_at_ty0_eq hu1 iht ht1 ht2],
     fun S v1 v2 h1 h2 => by
      rcases semTy_sprop_dec S with ⟨P, hP⟩ | hns
      · subst hP; cases v1 with | up p1 => cases v2 with | up p2 => cases p1; cases p2; rfl
      · obtain ⟨c1a, c2a, hea, vva, hu1, hf1, ht1, _, hv1, heq1⟩ := inv_cast hns h1
        have hS : S = .ty0 c2a := congrArg Sigma.fst heq1; subst hS
        have hv1eq : v1 = ⟨u0Cast hea vva⟩ := @sigma_snd_eq SemTy SemEl _ _ _ heq1; subst hv1eq
        obtain ⟨c1b, c2b, heb, vvb, _, hf2, ht2, _, hv2, heq2⟩ := inv_cast hns h2
        have hc1 := semDefEq_at_ty0_eq hu1 ihf hf1 hf2; subst hc1
        have hc2 := semDefEq_at_ty0_eq hu1 iht ht1 ht2; subst hc2
        have hvv := ULift.up.inj (ihv.1 (.ty0 c1a) ⟨vva⟩ ⟨vvb⟩ (.ty0 hf1) hv1 hv2); subst hvv
        have hv2eq : v2 = ⟨u0Cast heb vva⟩ := @sigma_snd_eq SemTy SemEl _ _ _ heq2; subst hv2eq
        rfl⟩

end

-- ==================== 6. Real-Term OTT Consistency & Disjointness Corollaries ====================

/-- Dummy closed semantic environment for evaluating closed judgments `Γ = []`. -/
private def emptySemEnv : SemEnv := fun _ => ⟨.sprop True, ⟨⟨trivial⟩⟩⟩

/-- **Real-Term OTT Consistency**: No closed term in `Aletheia.Term` is well-typed at `EmptyS`
    in the `{SProp, Type 0}` + `Type 0 : Type 1` full structural OTT + `SProp` + `W` + `Quot` fragment. -/
theorem ott_real_term_consistency : ∀ t : Term, ¬ HasTypeSmall [] t .emptyS := by
  intro t ht
  obtain ⟨⟨⟨hFalse⟩⟩, _⟩ := semHasType_val (hasTypeSmall_sound ht emptySemEnv (semCtx_nil _)) (.sprop .emptyS)
  exact hFalse

/-- **Uninhabitation of `Empty` (`Type 0`)**: No closed term in `Aletheia.Term` inhabits `Empty`. -/
theorem ott_real_term_empty_uninhabited : ∀ t : Term, ¬ HasTypeSmall [] t .empty := by
  intro t ht
  obtain ⟨⟨hEmpty⟩, _⟩ := semHasType_val (hasTypeSmall_sound ht emptySemEnv (semCtx_nil _)) (.ty0 .empty)
  exact PEmpty.elim hEmpty

/-- **Boolean Disjointness (`true ≠ false`)**: No closed term in `Aletheia.Term` proves
    `ObsEq (Type 0) Bool true false`. -/
theorem ott_real_term_bool_disj :
    ∀ t : Term, ¬ HasTypeSmall [] t (.obsEq .type0 .bool .btrue .bfalse) := by
  intro t ht
  have hObs : DenotesTy emptySemEnv (.obsEq .type0 .bool .btrue .bfalse)
      (.sprop (semObsEq (.ty0 ⟨Bool, .bool⟩) ⟨true⟩ ⟨false⟩)) :=
    .sprop (.obsEq (s := .type0) (S := .ty0 ⟨Bool, .bool⟩) rfl (.ty0 .bool) .btrue .bfalse)
  obtain ⟨⟨⟨heq⟩⟩, _⟩ := semHasType_val (hasTypeSmall_sound ht emptySemEnv (semCtx_nil _)) hObs
  cases ULift.up.inj heq

/-- **Type-Level OTT Disjointness (`Bool ≠ Unit` in `Type 0`)**: No closed term in `Aletheia.Term`
    proves `ObsEq (Type 1) (Type 0) Bool Unit`. -/
theorem ott_real_term_ty_disj :
    ∀ t : Term, ¬ HasTypeSmall [] t (.obsEq (.type (.succ .zero)) (.sort .type0) .bool .unit) := by
  intro t ht
  have hObs : DenotesTy emptySemEnv (.obsEq (.type (.succ .zero)) (.sort .type0) .bool .unit)
      (.sprop (semObsEq .sort0 ⟨Bool, .bool⟩ ⟨PUnit, .unit⟩)) :=
    .sprop (.obsEq (s := .type (.succ .zero)) (S := .sort0) rfl (.sort0 rfl) .bool .unit)
  obtain ⟨⟨⟨heq⟩⟩, _⟩ := semHasType_val (hasTypeSmall_sound ht emptySemEnv (semCtx_nil _)) hObs
  exact u0_ne_of_tag (by simp [Code0.tag]) heq

/-- **Universe/Type Disjointness (`SProp ≠ Bool` in `Type 0`)**: No closed term proves `SProp ~ Bool`. -/
theorem ott_real_term_sprop_bool_disj :
    ∀ t : Term, ¬ HasTypeSmall [] t (.obsEq (.type (.succ .zero)) (.sort .type0) (.sort .sprop) .bool) := by
  intro t ht
  have hObs : DenotesTy emptySemEnv (.obsEq (.type (.succ .zero)) (.sort .type0) (.sort .sprop) .bool)
      (.sprop (semObsEq .sort0 ⟨Prop, .sortSProp⟩ ⟨Bool, .bool⟩)) :=
    .sprop (.obsEq (s := .type (.succ .zero)) (S := .sort0) rfl (.sort0 rfl) .sortSProp .bool)
  obtain ⟨⟨⟨heq⟩⟩, _⟩ := semHasType_val (hasTypeSmall_sound ht emptySemEnv (semCtx_nil _)) hObs
  exact u0_ne_of_tag (by simp [Code0.tag]) heq

/-- **Type-Former Disjointness (`(Bool → Bool) ≠ (Bool × Bool)` in `Type 0`)**:
    No closed term proves `Π (_ : Bool), Bool ~ Σ (_ : Bool), Bool`. -/
theorem ott_real_term_pi_sigma_disj :
    ∀ t : Term, ¬ HasTypeSmall [] t
      (.obsEq (.type (.succ .zero)) (.sort .type0)
        (.pi "_" .type0 .type0 .bool .bool) (.sigma "_" .type0 .type0 .bool .bool)) := by
  intro t ht
  have hPi : Denotes emptySemEnv (.pi "_" .type0 .type0 .bool .bool)
      ⟨.sort0, ⟨Bool → Bool, .piT0T0 .bool (fun _ => .bool)⟩⟩ :=
    .piTy0T0 rfl rfl .bool (fun _ => .bool)
  have hSig : Denotes emptySemEnv (.sigma "_" .type0 .type0 .bool .bool)
      ⟨.sort0, ⟨PSigma (fun _ : Bool => Bool), .sigT0T0 .bool (fun _ => .bool)⟩⟩ :=
    .sigT0T0 rfl rfl .bool (fun _ => .bool)
  have hObs : DenotesTy emptySemEnv
      (.obsEq (.type (.succ .zero)) (.sort .type0)
        (.pi "_" .type0 .type0 .bool .bool) (.sigma "_" .type0 .type0 .bool .bool))
      (.sprop (semObsEq .sort0
        ⟨Bool → Bool, .piT0T0 .bool (fun _ => .bool)⟩
        ⟨PSigma (fun _ : Bool => Bool), .sigT0T0 .bool (fun _ => .bool)⟩)) :=
    .sprop (.obsEq (s := .type (.succ .zero)) (S := .sort0) rfl (.sort0 rfl) hPi hSig)
  obtain ⟨⟨⟨heq⟩⟩, _⟩ := semHasType_val (hasTypeSmall_sound ht emptySemEnv (semCtx_nil _)) hObs
  exact u0_ne_of_tag (by simp [Code0.tag]) heq

-- ==================== 7. Concrete W-Type `Nat` Encoding Coverage (Matching Rust Tests 1-to-1) ====================

/-- Exact Lean mirror of `nat_b_fam` from `tests/whitebox.rs` & `tests/differential.rs`. -/
def natBFam : Term :=
  .lam "b" .bool
    (.boolRec (.type (.succ .zero))
      (.lam "_" .bool (.sort .type0))
      .unit .empty (.var 0))

/-- Exact Lean mirror of `nat_type` (`W 0 Bool natBFam`) from `tests/whitebox.rs` & `tests/differential.rs`. -/
def natTy : Term :=
  .wType .zero .bool natBFam

/-- Exact Lean mirror of `nat_zero` from `tests/whitebox.rs` & `tests/differential.rs`. -/
def natZero : Term :=
  .sup .zero .bool natBFam .bfalse
    (.lam "e" .empty
      (.emptyRec .type0 (.lam "_" .empty (natTy.shift 1 0)) (.var 0)))

/-- Exact Lean mirror of `nat_succ` from `tests/whitebox.rs` & `tests/differential.rs`. -/
def natSucc (n : Term) : Term :=
  .sup .zero .bool natBFam .btrue (.lam "_" .unit (n.shift 1 0))

/-- The executable checker accepts `natTy : Type 0`. -/
theorem natTy_check_ok : Check.check 64 Env.empty [] natTy (.sort .type0) = .ok () := rfl

private theorem parRedStar_const_type0 (x : Term) :
    ParRedStar Env.empty (.app (.lam "_" .bool (.sort .type0)) x) (.sort .type0) :=
  .step (.betaPi (.sort _) (parRed_refl _ _)) (.refl _)

/-- Helper: `natBFam : Bool → Type 0` in ANY context `Γ` within `HasTypeSmall`. -/
private theorem natBFam_hasTypeSmall_ctx (Γ : Ctx) :
    HasTypeSmall Γ natBFam (.pi "_" .type0 (.type (.succ .zero)) .bool (.sort .type0)) := by
  have hDom0 : SmallPiDom .type0 .bool := Or.inl (Or.inr ⟨.zero, rfl, rfl⟩)
  have hSort1 : SmallSort1 (.type (.succ .zero)) := Or.inr ⟨.succ .zero, rfl, Nat.le_refl 1⟩
  have hSort0 : SmallSort0 .type0 := Or.inr ⟨.zero, rfl, rfl⟩
  have hm : HasType Env.empty (.bool :: Γ) (.lam "_" .bool (.sort .type0))
      (.pi "_" .type0 (.type (.succ (.succ .zero))) .bool (.sort (.type (.succ .zero)))) :=
    .lam (.bool _) (.sort _ .type0) (.sort _ (.type (.succ .zero)))
  have hVar0 : HasTypeSmall (.bool :: Γ) (.var 0) .bool :=
    HasTypeSmall.var (ix := 0) (A := .bool) rfl
  have hBody : HasTypeSmall (.bool :: Γ)
      (.boolRec (.type (.succ .zero)) (.lam "_" .bool (.sort .type0)) .unit .empty (.var 0))
      (.sort .type0) :=
    .boolRecType0 rfl rfl hm
      (parRedStar_const_type0 .btrue)
      (parRedStar_const_type0 .bfalse)
      (parRedStar_const_type0 (.var 0))
      (.unit _) (.empty _) hVar0
  exact .conv (s := .type (.succ .zero)) hSort1
    (.lam hDom0 hSort1 (.bool _) hBody (.sort _ hSort0))
    (.pi hDom0 hSort1 (.bool _) (.sort _ hSort0))
    (.pi hDom0 hSort1 (.bool _) (.sort _ hSort0))
    (.piEq rfl rfl (.refl _ _ _) (.refl _ _ _))

/-- Helper: `natTy : Type 0` in ANY context `Γ` within `HasTypeSmall`. -/
theorem natTy_hasTypeSmall_ctx (Γ : Ctx) : HasTypeSmall Γ natTy (.sort .type0) :=
  .wType rfl (.bool _) (natBFam_hasTypeSmall_ctx Γ)

/-- `natTy` is directly covered by `HasTypeSmall` (via `boolRecType0` large elimination). -/
theorem natTy_hasTypeSmall : HasTypeSmall [] natTy (.sort .type0) :=
  natTy_hasTypeSmall_ctx []

/-- `natZero : natTy` is covered by `HasTypeSmall`. -/
theorem natZero_hasTypeSmall : HasTypeSmall [] natZero natTy := by
  have hDomE : SmallPiDom .type0 .empty := Or.inl (Or.inr ⟨.zero, rfl, rfl⟩)
  have hDomApp : SmallPiDom .type0 (.app natBFam .bfalse) := Or.inl (Or.inr ⟨.zero, rfl, rfl⟩)
  have hSort0_1 : SmallSort1 .type0 := Or.inr ⟨.zero, rfl, Nat.zero_le 1⟩
  have hSort1 : SmallSort1 (.type (.succ .zero)) := Or.inr ⟨.succ .zero, rfl, Nat.le_refl 1⟩
  have hSort0 : SmallSort0 .type0 := Or.inr ⟨.zero, rfl, rfl⟩
  have hbf : ParRedStar Env.empty (.app natBFam .bfalse) .empty :=
    .step (.betaPi (.boolRec (.lam (parRed_refl _ _) (.sort _)) .unit .empty (parRed_refl _ _)) .bfalse)
      (.step (.betaBoolFalse .empty) (.refl _))
  have hNatShift : ∀ Γ, HasTypeSmall Γ (natTy.shift 1 0) (.sort .type0) := fun Γ => by
    have heq : natTy.shift 1 0 = natTy := rfl
    rw [heq]; exact natTy_hasTypeSmall_ctx Γ
  have hMotive : HasTypeSmall [.empty] (.lam "_" .empty (natTy.shift 1 0))
      (.pi "_" .type0 (.type (.succ .zero)) .empty (.sort .type0)) :=
    .lam hDomE hSort1 (.empty _) (hNatShift _) (.sort _ hSort0)
  have hVarE : HasTypeSmall [.empty] (.var 0) .empty :=
    HasTypeSmall.var (ix := 0) (A := .empty) rfl
  have hBody : HasTypeSmall [.empty]
      (.emptyRec .type0 (.lam "_" .empty (natTy.shift 1 0)) (.var 0)) (natTy.shift 1 0) :=
    .convRed
      (.emptyRec hSort0 hMotive hVarE)
      (.step (.betaPi (parRed_refl _ _) (parRed_refl _ _)) (.refl _))
  have hAppTy : HasTypeSmall [] (.app natBFam .bfalse) (.sort .type0) :=
    .app (natBFam_hasTypeSmall_ctx []) (.bfalse _)
  have hf : HasTypeSmall []
      (.lam "e" .empty (.emptyRec .type0 (.lam "_" .empty (natTy.shift 1 0)) (.var 0)))
      (.pi "_" .type0 .type0 (.app natBFam .bfalse) (natTy.shift 1 0)) :=
    .conv (s := .type0) hSort0_1
      (.lam hDomE hSort0_1 (.empty _) hBody (hNatShift _))
      (.pi hDomE hSort0_1 (.empty _) (hNatShift _))
      (.pi hDomApp hSort0_1 hAppTy (hNatShift _))
      (.piEq rfl rfl (.redR hbf (.refl _ _ _)) (.refl _ _ _))
  exact .sup rfl natTy_hasTypeSmall (.bfalse _) hf

/-- Semantic non-confusion on the concrete W-type `Nat` encoding:
    no closed term in `HasTypeSmall` proves `natZero ~ natSucc natZero`. -/
theorem ott_real_term_nat_zero_neq_one :
    ∀ t : Term, ¬ HasTypeSmall [] t (.obsEq .type0 natTy natZero (natSucc natZero)) := by
  intro t ht
  let cB : Bool → U0 := fun b => Bool.casesOn b ⟨PEmpty, .empty⟩ ⟨PUnit, .unit⟩
  let cNat : U0 := ⟨WType Bool (fun b => (cB b).1), .w0 .bool (fun b => (cB b).2)⟩
  have hBFamD : Denotes emptySemEnv natBFam ⟨.famT0 ⟨Bool, .bool⟩ (fun _ => .sort0), cB⟩ :=
    .lam (.famT0 ⟨Bool, .bool⟩ (fun _ => .sort0)) (fun x => cB x.down) (.ty0 .bool) fun ⟨b⟩ =>
      .boolRecType0 rfl .unit .empty (Denotes.var (i := 0))
  have hNatD : Denotes emptySemEnv natTy ⟨.sort0, cNat⟩ :=
    .wType rfl .bool hBFamD
  have hZeroD : Denotes emptySemEnv natZero ⟨.ty0 cNat, ⟨WType.sup false (fun e => PEmpty.elim e)⟩⟩ := by
    refine .sup rfl .bool hBFamD .bfalse ?_
    refine .lam (.ty0T0 ⟨PEmpty, .empty⟩ (fun _ => cNat))
      (fun e => ⟨PEmpty.elim e.down⟩) (.ty0 .empty) fun ⟨e⟩ => PEmpty.elim e
  have hOneD : Denotes emptySemEnv (natSucc natZero)
      ⟨.ty0 cNat, ⟨WType.sup true (fun _ => WType.sup false (fun e => PEmpty.elim e))⟩⟩ := by
    refine .sup rfl .bool hBFamD .btrue ?_
    refine .lam (.ty0T0 ⟨PUnit, .unit⟩ (fun _ => cNat))
      (fun _ => ⟨WType.sup false (fun e => PEmpty.elim e)⟩) (.ty0 .unit) fun _ => denotes_shift1 hZeroD
  have hObs : DenotesTy emptySemEnv (.obsEq .type0 natTy natZero (natSucc natZero))
      (.sprop (semObsEq (.ty0 cNat)
        ⟨WType.sup false (fun e => PEmpty.elim e)⟩
        ⟨WType.sup true (fun _ => WType.sup false (fun e => PEmpty.elim e))⟩)) :=
    .sprop (.obsEq (s := .type0) (S := .ty0 cNat) rfl (.ty0 hNatD) hZeroD hOneD)
  obtain ⟨⟨⟨heq⟩⟩, _⟩ := semHasType_val (hasTypeSmall_sound ht emptySemEnv (semCtx_nil _)) hObs
  have hSup := ULift.up.inj heq
  cases hSup

end Aletheia.Proofs.OTTModel
