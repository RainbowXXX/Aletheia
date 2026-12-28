use std::path::Path;

use aletheia::elab::ElabState;

fn new_elab() -> ElabState {
    let mut e = ElabState::new();
    e.add_search_path(Path::new(env!("CARGO_MANIFEST_DIR")).join("stdlib"));
    e
}

fn manifest_file(rel: &str) -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(rel)
}

#[test]
fn test_example_01_observational_eq() {
    let mut elab = new_elab();
    elab.load_file(&manifest_file("examples/01_observational_eq.ale"))
        .expect("01_observational_eq.ale should verify");
    assert!(
        elab.outputs.iter().any(|l| l == "#eval 42"),
        "expected `#eval 42` in outputs: {:?}",
        elab.outputs
    );
    assert_eq!(
        elab.outputs.iter().filter(|l| *l == "#eval 42").count(),
        2,
        "both cast demos should evaluate to 42: {:?}",
        elab.outputs
    );
}

#[test]
fn test_example_02_integers_quotient() {
    let mut elab = new_elab();
    elab.load_file(&manifest_file("examples/02_integers_quotient.ale"))
        .expect("02_integers_quotient.ale should verify");
    assert!(
        elab.outputs.iter().any(|l| l == "#eval ⟦⟨5, 6⟩⟧"),
        "expected `#eval ⟦⟨5, 6⟩⟧` in outputs: {:?}",
        elab.outputs
    );
}

#[test]
fn test_example_03_classical_and_sprop() {
    let mut elab = new_elab();
    elab.load_file(&manifest_file("examples/03_classical_and_sprop.ale"))
        .expect("03_classical_and_sprop.ale should verify");
    assert!(
        elab.outputs
            .iter()
            .any(|l| l.starts_with("noncomputable def choose_witness")),
        "expected choose_witness to be marked noncomputable: {:?}",
        elab.outputs
    );
}

#[test]
fn test_example_04_typeclasses_and_structures() {
    let mut elab = new_elab();
    elab.load_file(&manifest_file("examples/04_typeclasses_and_structures.ale"))
        .expect("04_typeclasses_and_structures.ale should verify");
    assert!(
        elab.outputs.iter().any(|l| l == "#eval PairNat.mk 7 3"),
        "expected `#eval PairNat.mk 7 3` in outputs: {:?}",
        elab.outputs
    );
    assert!(
        elab.outputs.iter().any(|l| l == "#eval 42"),
        "expected `double 21` to evaluate to 42: {:?}",
        elab.outputs
    );
}

// ==================== Soundness & Rejection Tests ====================

#[test]
fn soundness_reject_sprop_elim_to_type() {
    let mut elab = new_elab();
    let src = r#"
import prelude
def bad_elim (P Q : SProp) (h : P ∨ Q) : Nat :=
  match h with
  | OrS.inl _ => 0
  | OrS.inr _ => 1
"#;
    let err = elab
        .load_source(src, None)
        .expect_err("eliminating OrS (SProp) into Nat (Type) MUST be rejected");
    assert!(
        err.msg.contains("SProp") || err.msg.contains("eliminate"),
        "unexpected error: {err}"
    );
}

#[test]
fn soundness_reject_unmarked_noncomputable() {
    let mut elab = new_elab();
    let src = r#"
import prelude
def sneaky_choice (A : Type) (h : NonemptyS A) : A :=
  Classical.choice h
"#;
    let err = elab
        .load_source(src, None)
        .expect_err("using Classical.choice without `noncomputable` MUST be rejected");
    assert!(
        err.msg.contains("noncomputable"),
        "unexpected error: {err}"
    );
}

#[test]
fn soundness_reject_non_positive_inductive() {
    let mut elab = new_elab();
    let src = r#"
import prelude
inductive Bad : Type where
  | mk (f : Bad → Nat)
"#;
    let err = elab
        .load_source(src, None)
        .expect_err("non-strictly-positive inductive MUST be rejected");
    assert!(
        err.msg.contains("positivity"),
        "unexpected error: {err}"
    );
}

#[test]
fn soundness_reject_zero_eq_one() {
    let mut elab = new_elab();
    let src = r#"
import prelude
theorem bogus : 0 ~ 1 := refl
"#;
    assert!(
        elab.load_source(src, None).is_err(),
        "proving 0 ~ 1 MUST be rejected"
    );
}

#[test]
fn soundness_reject_theorem_not_in_sprop() {
    let mut elab = new_elab();
    let src = r#"
import prelude
theorem not_a_prop : Nat := 42
"#;
    let err = elab
        .load_source(src, None)
        .expect_err("theorem with Type return MUST be rejected");
    assert!(
        err.msg.contains("SProp"),
        "unexpected error: {err}"
    );
}

#[test]
fn soundness_reject_universe_impredicativity_in_type() {
    let mut elab = new_elab();
    let src = r#"
inductive BigBox : Type 0 where
  | mk (A : Type 0)
"#;
    let err = elab
        .load_source(src, None)
        .expect_err("putting Type 0 (which inhabits Type 1) into Type 0 inductive MUST be rejected");
    assert!(
        err.msg.contains("universe"),
        "unexpected error: {err}"
    );
}

#[test]
fn test_rewrite_and_tactic_combinators() {
    let mut elab = new_elab();
    let src = r#"
import prelude

theorem rw_demo (a b c : Nat) (h1 : a ~ b) (h2 : b ~ c) : a + 0 ~ c := by
  rw [Nat.add_zero a, h1]
  exact h2
"#;
    elab.load_source(src, None)
        .expect("rw_demo should verify cleanly");
}
