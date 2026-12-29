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

// ==================== Phase 0: Adversarial Soundness Tests ====================

#[test]
fn adv_reject_unbound_universe_param_in_def() {
    let mut elab = new_elab();
    let src = r#"
def bad_univ (A : Type u) : Type u := A
"#;
    let err = elab
        .load_source(src, None)
        .expect_err("unbound universe parameter `u` MUST be rejected by kernel");
    assert!(
        err.msg.contains("unbound universe parameter"),
        "unexpected error: {err}"
    );
}

#[test]
fn adv_reject_unbound_universe_param_in_axiom() {
    let mut elab = new_elab();
    let src = r#"
axiom bad_ax : Type u
"#;
    let err = elab
        .load_source(src, None)
        .expect_err("unbound universe parameter in axiom MUST be rejected");
    assert!(
        err.msg.contains("unbound universe parameter"),
        "unexpected error: {err}"
    );
}

#[test]
fn adv_reject_unbound_universe_param_in_inductive() {
    let mut elab = new_elab();
    let src = r#"
inductive BadInd (A : Type u) : Type u where
  | mk (a : A)
"#;
    let err = elab
        .load_source(src, None)
        .expect_err("unbound universe parameter in inductive MUST be rejected");
    assert!(
        err.msg.contains("unbound universe parameter"),
        "unexpected error: {err}"
    );
}

#[test]
fn adv_reject_duplicate_universe_param() {
    let mut elab = new_elab();
    let src = r#"
def dup_univ.{u, u} (A : Type u) : Type u := A
"#;
    let err = elab
        .load_source(src, None)
        .expect_err("duplicate universe param MUST be rejected");
    assert!(
        err.msg.contains("duplicate universe parameter"),
        "unexpected error: {err}"
    );
}

#[test]
fn adv_reject_redefinition_attack() {
    let mut elab = new_elab();
    let src = r#"
import prelude
def foo : Nat := 1
def foo : Bool := Bool.true
"#;
    let err = elab
        .load_source(src, None)
        .expect_err("redefining an existing constant MUST be rejected");
    assert!(
        err.msg.contains("redefine"),
        "unexpected error: {err}"
    );
}

#[test]
fn adv_reject_duplicate_ctor_name() {
    let mut elab = new_elab();
    let src = r#"
inductive DupCtor : Type where
  | a
  | a
"#;
    let err = elab
        .load_source(src, None)
        .expect_err("duplicate constructor name MUST be rejected");
    assert!(
        err.msg.contains("duplicate") || err.msg.contains("conflicting"),
        "unexpected error: {err}"
    );
}

#[test]
fn adv_reject_double_negative_inductive() {
    let mut elab = new_elab();
    let src = r#"
import prelude
inductive BadDoubleNeg : Type where
  | mk (f : (BadDoubleNeg → Nat) → Nat)
"#;
    let err = elab
        .load_source(src, None)
        .expect_err("double-negative occurrence in domain MUST be rejected");
    assert!(
        err.msg.contains("positivity"),
        "unexpected error: {err}"
    );
}

#[test]
fn adv_reject_self_arrow_self_inductive() {
    let mut elab = new_elab();
    let src = r#"
inductive BadSelf : Type where
  | mk (f : BadSelf → BadSelf)
"#;
    let err = elab
        .load_source(src, None)
        .expect_err("negative occurrence `BadSelf → BadSelf` MUST be rejected");
    assert!(
        err.msg.contains("positivity"),
        "unexpected error: {err}"
    );
}

#[test]
fn adv_reject_nested_inductive() {
    let mut elab = new_elab();
    let src = r#"
import prelude
inductive BadNested : Type where
  | mk (xs : List BadNested)
"#;
    let err = elab
        .load_source(src, None)
        .expect_err("nested occurrence `List BadNested` MUST be rejected by minimal kernel");
    assert!(
        err.msg.contains("positivity"),
        "unexpected error: {err}"
    );
}

#[test]
fn adv_reject_non_uniform_recursive_param() {
    let mut elab = new_elab();
    let src = r#"
import prelude
inductive NonUniform (A : Type) : Type where
  | mk (x : NonUniform Nat)
"#;
    let err = elab
        .load_source(src, None)
        .expect_err("non-uniform parameter recursive occurrence MUST be rejected");
    assert!(
        err.msg.contains("positivity") || err.msg.contains("non-uniform"),
        "unexpected error: {err}"
    );
}

#[test]
fn adv_reject_sprop_exists_elim_to_type() {
    let mut elab = new_elab();
    let src = r#"
import prelude
def bad_extract (h : ExistsS Nat (fun _ => ⊤)) : Nat :=
  match h with
  | ExistsS.intro w _ => w
"#;
    let err = elab
        .load_source(src, None)
        .expect_err("eliminating ExistsS (SProp) into Nat (Type) MUST be rejected");
    assert!(
        err.msg.contains("SProp") || err.msg.contains("eliminate"),
        "unexpected error: {err}"
    );
}

#[test]
fn adv_reject_sprop_subtyping_into_type() {
    let mut elab = new_elab();
    let src = r#"
def bad_sub (P : SProp) : Type := P
"#;
    assert!(
        elab.load_source(src, None).is_err(),
        "SProp must NOT be a subtype of Type"
    );
}

#[test]
fn adv_reject_forged_cast_between_distinct_types() {
    let mut elab = new_elab();
    let src = r#"
import prelude
def bad_cast : Bool :=
  cast Nat Bool refl 0
"#;
    assert!(
        elab.load_source(src, None).is_err(),
        "casting Nat to Bool with `refl` MUST be rejected"
    );
}

#[test]
fn adv_reject_quot_with_type_valued_relation() {
    let mut elab = new_elab();
    let src = r#"
import prelude
def BadRel (a b : Nat) : Type := Nat
quotient BadQ := Nat / BadRel by refl
"#;
    assert!(
        elab.load_source(src, None).is_err(),
        "Quot relation returning Type instead of SProp MUST be rejected"
    );
}

// ==================== Phase 0 & Phase 1: Completeness & Computation Tests ====================

#[test]
fn test_complete_cast_sprop_pi_and_subtypes_and_list() {
    let mut elab = new_elab();
    let src = r#"
import prelude

-- 1. Casting `SProp → Type` (`(P → Nat) ~ (Q → Nat)`) computes!
def cast_sprop_fn : (⊤ → Nat) :=
  cast (⊤ → Nat) (⊤ → Nat) refl (fun (_ : ⊤) => 77)

#eval cast_sprop_fn tt

-- 2. Casting Subtype `{x : Nat // x ~ x}` (`Σ (x : Nat), x ~ x`) computes!
def SubNat : Type := Σ (x : Nat), x ~ x

def cast_subtype : SubNat :=
  cast SubNat SubNat refl (⟨19, refl⟩ : SubNat)

#eval cast_subtype.1

-- 3. Casting Parameterized Inductive `List Nat` along genuine congruence proof computes!
def cast_list : List Nat :=
  cast (List Nat) (List Nat) refl (List.cons 3 (List.cons 4 List.nil))

#eval cast_list

-- 4. Disjoint canonical types reduce to `⊥_s`: `¬(Nat ~[Type] Bool)`!
theorem nat_ne_bool : ¬(Nat ~[Type] Bool) :=
  fun h => h
"#;
    elab.load_source(src, None)
        .expect("complete cast tests should verify");
    assert!(
        elab.outputs.iter().any(|l| l == "#eval 77"),
        "expected cast_sprop_fn to evaluate to 77: {:?}",
        elab.outputs
    );
    assert!(
        elab.outputs.iter().any(|l| l == "#eval 19"),
        "expected cast_subtype.1 to evaluate to 19: {:?}",
        elab.outputs
    );
    assert!(
        elab.outputs
            .iter()
            .any(|l| l.contains("List.cons") && l.contains("3") && l.contains("4")),
        "expected cast_list to evaluate to List.cons 3 (List.cons 4 List.nil): {:?}",
        elab.outputs
    );
}

#[test]
fn test_example_05_wtypes_and_wellfounded() {
    let mut elab = new_elab();
    elab.load_file(&manifest_file("examples/05_wtypes_and_wellfounded.ale"))
        .expect("05_wtypes_and_wellfounded.ale should verify");
    assert!(
        elab.outputs.iter().any(|l| l == "#eval 7"),
        "expected `(ω + 2)` sampled at 5 to evaluate to 7: {:?}",
        elab.outputs
    );
    assert!(
        elab.outputs.iter().any(|l| l == "#eval 2"),
        "expected `List.length sampleVec.1` to evaluate to 2: {:?}",
        elab.outputs
    );
}
