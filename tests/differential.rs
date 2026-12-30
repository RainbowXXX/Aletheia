use std::fs;
use std::path::PathBuf;
use std::process::Command;

use aletheia_reset::DEFAULT_FUEL;
use aletheia_reset::check::check_decls;
use aletheia_reset::level::{Level, USort};
use aletheia_reset::sexpr::{encode_decls, parse_decls};
use aletheia_reset::syntax::{RawDecl, Term};

fn lean_checker_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("formal")
        .join(".lake")
        .join("build")
        .join("bin")
        .join("aletheia-check")
}

fn run_lean_checker(name: &str, source: &str) -> (bool, String, String) {
    let bin = lean_checker_bin();
    assert!(
        bin.exists(),
        "Lean reference binary not found at {}; build it with `lake build aletheia-check`",
        bin.display()
    );
    let tmp_path = std::env::temp_dir().join(format!(
        "aletheia_reset_diff_{}_{}.alecore",
        std::process::id(),
        name
    ));
    fs::write(&tmp_path, source).expect("write temp .alecore file");
    let out = Command::new(&bin)
        .arg(&tmp_path)
        .output()
        .expect("spawn Lean aletheia-check");
    let _ = fs::remove_file(&tmp_path);
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    (out.status.success(), stdout, stderr)
}

fn assert_both_accept(name: &str, decls: &[RawDecl]) {
    let src = encode_decls(decls);
    let parsed = parse_decls(&src).unwrap_or_else(|e| panic!("[{name}] Rust parse failed: {e}"));
    let rust_env = check_decls(DEFAULT_FUEL, &parsed)
        .unwrap_or_else(|e| panic!("[{name}] Rust kernel rejected valid program: {e}"));
    let (lean_ok, lean_out, lean_err) = run_lean_checker(name, &src);
    assert!(
        lean_ok,
        "[{name}] DIVERGENCE: Rust accepted ({} decls), Lean REJECTED!\nstdout: {lean_out}\nstderr: {lean_err}",
        rust_env.len()
    );
    let expected_msg = format!("OK ({} declarations verified)", rust_env.len());
    assert!(
        lean_out.contains(&expected_msg),
        "[{name}] unexpected Lean output: {lean_out}"
    );
}

fn assert_both_reject_raw(name: &str, src: &str) {
    let rust_ok = parse_decls(src)
        .ok()
        .and_then(|ds| check_decls(DEFAULT_FUEL, &ds).ok())
        .is_some();
    let (lean_ok, lean_out, lean_err) = run_lean_checker(name, src);
    assert!(
        !rust_ok,
        "[{name}] Rust kernel ACCEPTED adversarial program!"
    );
    assert!(
        !lean_ok,
        "[{name}] Lean kernel ACCEPTED adversarial program!\nstdout: {lean_out}\nstderr: {lean_err}"
    );
}

fn assert_both_reject(name: &str, decls: &[RawDecl]) {
    let src = encode_decls(decls);
    assert_both_reject_raw(name, &src);
}

fn ty0() -> USort {
    USort::type0()
}

fn ty1() -> USort {
    USort::Type(Level::succ(Level::Zero))
}

fn ty2() -> USort {
    USort::Type(Level::from_nat(2))
}

fn nat_b_fam() -> Term {
    Term::lam(
        "b",
        Term::Bool,
        Term::bool_rec(
            ty1(),
            Term::lam("_", Term::Bool, Term::sort(ty0())),
            Term::Unit,
            Term::Empty,
            Term::var(0),
        ),
    )
}

fn nat_type() -> Term {
    Term::w_type(Level::Zero, Term::Bool, nat_b_fam())
}

fn nat_zero() -> Term {
    let b = nat_b_fam();
    let nat = nat_type();
    let f = Term::lam(
        "e",
        Term::Empty,
        Term::empty_rec(
            ty0(),
            Term::lam("_", Term::Empty, nat.shift(1, 0)),
            Term::var(0),
        ),
    );
    Term::sup(Level::Zero, Term::Bool, b, Term::BFalse, f)
}

fn nat_succ(n: Term) -> Term {
    Term::sup(
        Level::Zero,
        Term::Bool,
        nat_b_fam(),
        Term::BTrue,
        Term::lam("_", Term::Unit, n.shift(1, 0)),
    )
}

// ==================== VALID DIFFERENTIAL SUITE (Rust == Lean == ACCEPT) ====================

#[test]
fn diff_valid_01_poly_id_and_ulift() {
    let u = Level::param("u");
    let v = Level::param("v");
    let su = USort::Type(u.clone());
    let su_succ = USort::Type(Level::succ(u.clone()));
    // poly_id.{u} : (A : Type u) -> A -> A
    let id_ty = Term::pi(
        "A",
        su_succ.clone(),
        su.clone(),
        Term::sort(su.clone()),
        Term::pi("x", su.clone(), su.clone(), Term::var(0), Term::var(1)),
    );
    let id_body = Term::lam("A", Term::sort(su.clone()), Term::lam("x", Term::var(0), Term::var(0)));

    // lift_roundtrip.{u, v} : (A : Type u) -> (x : A) -> ObsEq (Type u) A (uliftDown u v A (uliftMk u v A x)) x
    let rt_ty = Term::pi(
        "A",
        su_succ,
        USort::SProp,
        Term::sort(su.clone()),
        Term::pi(
            "x",
            su.clone(),
            USort::SProp,
            Term::var(0),
            Term::obs_eq(
                su.clone(),
                Term::var(1),
                Term::ulift_down(
                    u.clone(),
                    v.clone(),
                    Term::var(1),
                    Term::ulift_mk(u.clone(), v.clone(), Term::var(1), Term::var(0)),
                ),
                Term::var(0),
            ),
        ),
    );
    let rt_body = Term::lam(
        "A",
        Term::sort(su.clone()),
        Term::lam("x", Term::var(0), Term::refl(su, Term::var(1), Term::var(0))),
    );

    assert_both_accept(
        "valid_01_poly_id_and_ulift",
        &[
            RawDecl::DefDecl {
                name: "poly_id".to_string(),
                univ_params: vec!["u".to_string()],
                ty: id_ty,
                body: id_body,
                is_theorem: false,
                is_noncomp: false,
            },
            RawDecl::DefDecl {
                name: "lift_roundtrip".to_string(),
                univ_params: vec!["u".to_string(), "v".to_string()],
                ty: rt_ty,
                body: rt_body,
                is_theorem: true,
                is_noncomp: false,
            },
        ],
    );
}

#[test]
fn diff_valid_02_sprop_irrelevance_and_propext() {
    // proof_irrel : (P : SProp) -> (p : P) -> (q : P) -> ObsEq SProp P p q
    let irrel_ty = Term::pi(
        "P",
        ty0(),
        USort::SProp,
        Term::sort(USort::SProp),
        Term::pi(
            "p",
            USort::SProp,
            USort::SProp,
            Term::var(0),
            Term::pi(
                "q",
                USort::SProp,
                USort::SProp,
                Term::var(1),
                Term::obs_eq(USort::SProp, Term::var(2), Term::var(1), Term::var(0)),
            ),
        ),
    );
    let irrel_body = Term::lam(
        "P",
        Term::sort(USort::SProp),
        Term::lam("p", Term::var(0), Term::lam("q", Term::var(1), Term::TtS)),
    );

    // propext_iff : (P Q : SProp) -> (P -> Q) -> (Q -> P) -> ObsEq (Type 0) SProp P Q
    let propext_ty = Term::pi(
        "P",
        ty0(),
        USort::SProp,
        Term::sort(USort::SProp),
        Term::pi(
            "Q",
            ty0(),
            USort::SProp,
            Term::sort(USort::SProp),
            Term::pi(
                "f",
                USort::SProp,
                USort::SProp,
                Term::imp_s(Term::var(1), Term::var(0)),
                Term::pi(
                    "g",
                    USort::SProp,
                    USort::SProp,
                    Term::imp_s(Term::var(1), Term::var(2)),
                    Term::obs_eq(ty0(), Term::sort(USort::SProp), Term::var(3), Term::var(2)),
                ),
            ),
        ),
    );
    let propext_body = Term::lam(
        "P",
        Term::sort(USort::SProp),
        Term::lam(
            "Q",
            Term::sort(USort::SProp),
            Term::lam(
                "f",
                Term::imp_s(Term::var(1), Term::var(0)),
                Term::lam(
                    "g",
                    Term::imp_s(Term::var(1), Term::var(2)),
                    Term::pair(
                        Term::var(1),
                        Term::var(0),
                        Term::and_s(
                            Term::imp_s(Term::var(3), Term::var(2)),
                            Term::imp_s(Term::var(2), Term::var(3)),
                        ),
                    ),
                ),
            ),
        ),
    );

    assert_both_accept(
        "valid_02_sprop_propext",
        &[
            RawDecl::DefDecl {
                name: "proof_irrel".to_string(),
                univ_params: vec![],
                ty: irrel_ty,
                body: irrel_body,
                is_theorem: true,
                is_noncomp: false,
            },
            RawDecl::DefDecl {
                name: "propext_iff".to_string(),
                univ_params: vec![],
                ty: propext_ty,
                body: propext_body,
                is_theorem: true,
                is_noncomp: false,
            },
        ],
    );
}

#[test]
fn diff_valid_03_w_type_nat_and_arithmetic() {
    let nat = nat_type();
    let b = nat_b_fam();
    let nat_to_nat = Term::pi("m", ty0(), ty0(), nat.clone(), nat.shift(1, 0));
    let motive = Term::lam("_", nat.clone(), nat_to_nat.shift(1, 0));

    let b_x = Term::app(b.shift(1, 0), Term::var(0));
    let ih_of_x = Term::pi("y", ty0(), ty0(), b_x, nat_to_nat.shift(2, 0));
    let br_motive = Term::lam(
        "x",
        Term::Bool,
        Term::pi("k", ty0(), ty0(), ih_of_x, nat_to_nat.shift(2, 0)),
    );
    let on_true = Term::lam(
        "k",
        Term::pi("y", ty0(), ty0(), Term::Unit, nat_to_nat.shift(1, 0)),
        Term::lam(
            "m",
            nat.clone(),
            nat_succ(Term::app(Term::app(Term::var(1), Term::Tt), Term::var(0))),
        ),
    );
    let on_false = Term::lam(
        "k",
        Term::pi("y", ty0(), ty0(), Term::Empty, nat_to_nat.shift(1, 0)),
        Term::lam("m", nat.clone(), Term::var(0)),
    );
    let step_body = Term::app(
        Term::bool_rec(ty0(), br_motive, on_true, on_false, Term::var(2)),
        Term::var(0),
    );
    let f_dom = Term::pi(
        "y",
        ty0(),
        ty0(),
        Term::app(b.shift(1, 0), Term::var(0)),
        nat.shift(2, 0),
    );
    let ih_dom = Term::pi(
        "y",
        ty0(),
        ty0(),
        Term::app(b.shift(2, 0), Term::var(1)),
        nat_to_nat.shift(3, 0),
    );
    let step = Term::lam(
        "a",
        Term::Bool,
        Term::lam("f", f_dom, Term::lam("ih", ih_dom, step_body)),
    );
    let add = Term::lam(
        "n",
        nat.clone(),
        Term::w_rec(Level::Zero, Term::Bool, b, ty0(), motive, step, Term::var(0)),
    );

    let zero = nat_zero();
    let one = nat_succ(zero.clone());
    let two = nat_succ(one.clone());
    let three = nat_succ(two.clone());

    let thm_ty = Term::obs_eq(
        ty0(),
        Term::konst("Nat", vec![]),
        Term::app(Term::app(Term::konst("add", vec![]), two), one),
        three.clone(),
    );

    assert_both_accept(
        "valid_03_w_nat_add",
        &[
            RawDecl::DefDecl {
                name: "Nat".to_string(),
                univ_params: vec![],
                ty: Term::sort(ty0()),
                body: nat.clone(),
                is_theorem: false,
                is_noncomp: false,
            },
            RawDecl::DefDecl {
                name: "add".to_string(),
                univ_params: vec![],
                ty: Term::pi(
                    "n",
                    ty0(),
                    ty0(),
                    Term::konst("Nat", vec![]),
                    Term::pi(
                        "m",
                        ty0(),
                        ty0(),
                        Term::konst("Nat", vec![]),
                        Term::konst("Nat", vec![]),
                    ),
                ),
                body: add,
                is_theorem: false,
                is_noncomp: false,
            },
            RawDecl::DefDecl {
                name: "two_plus_one_eq_three".to_string(),
                univ_params: vec![],
                ty: thm_ty,
                body: Term::refl(ty0(), Term::konst("Nat", vec![]), three),
                is_theorem: true,
                is_noncomp: false,
            },
        ],
    );
}

#[test]
fn diff_valid_04_effective_quotient_and_diagonal() {
    // 1. Collapsed quotient of Bool (total relation)
    let rel_total = Term::lam("x", Term::Bool, Term::lam("y", Term::Bool, Term::UnitS));
    let equiv_ty = Term::is_equiv_type(&Level::Zero, &Term::Bool, &rel_total);
    let symm_trans_ty = match &equiv_ty {
        Term::Sigma(_, _, _, _, snd_ty) => (**snd_ty).clone(),
        _ => panic!("unexpected is_equiv_type"),
    };
    let equiv_total = Term::pair(
        Term::lam("x", Term::Bool, Term::TtS),
        Term::pair(
            Term::lam(
                "x",
                Term::Bool,
                Term::lam("y", Term::Bool, Term::lam("_", Term::UnitS, Term::TtS)),
            ),
            Term::lam(
                "x",
                Term::Bool,
                Term::lam(
                    "y",
                    Term::Bool,
                    Term::lam(
                        "z",
                        Term::Bool,
                        Term::lam("_", Term::UnitS, Term::lam("_", Term::UnitS, Term::TtS)),
                    ),
                ),
            ),
            symm_trans_ty,
        ),
        equiv_ty,
    );
    let q_total = Term::quot(Level::Zero, Term::Bool, rel_total.clone(), equiv_total.clone());
    let qt = Term::quot_mk(Level::Zero, Term::Bool, rel_total.clone(), equiv_total.clone(), Term::BTrue);
    let qf = Term::quot_mk(Level::Zero, Term::Bool, rel_total.clone(), equiv_total.clone(), Term::BFalse);

    // 2. Diagonal quotient of Bool (R x y = ObsEq Bool x y): proves `quotMk btrue != quotMk bfalse`!
    let rel_diag = Term::lam(
        "x",
        Term::Bool,
        Term::lam(
            "y",
            Term::Bool,
            Term::obs_eq(ty0(), Term::Bool, Term::var(1), Term::var(0)),
        ),
    );
    let diag_eq_ty = Term::is_equiv_type(&Level::Zero, &Term::Bool, &rel_diag);
    let diag_st_ty = match &diag_eq_ty {
        Term::Sigma(_, _, _, _, snd_ty) => (**snd_ty).clone(),
        _ => panic!("unexpected is_equiv_type"),
    };
    let diag_refl = Term::lam(
        "x",
        Term::Bool,
        Term::refl(ty0(), Term::Bool, Term::var(0)),
    );
    let diag_symm = Term::lam(
        "x",
        Term::Bool,
        Term::lam(
            "y",
            Term::Bool,
            Term::lam(
                "e",
                Term::obs_eq(ty0(), Term::Bool, Term::var(1), Term::var(0)),
                Term::obs_symm(&ty0(), &Term::Bool, &Term::var(2), &Term::var(1), Term::var(0)),
            ),
        ),
    );
    let diag_trans = Term::lam(
        "x",
        Term::Bool,
        Term::lam(
            "y",
            Term::Bool,
            Term::lam(
                "z",
                Term::Bool,
                Term::lam(
                    "e1",
                    Term::obs_eq(ty0(), Term::Bool, Term::var(2), Term::var(1)),
                    Term::lam(
                        "e2",
                        Term::obs_eq(ty0(), Term::Bool, Term::var(2), Term::var(1)),
                        Term::obs_trans(
                            &ty0(),
                            &Term::Bool,
                            &Term::var(4),
                            &Term::var(3),
                            &Term::var(2),
                            Term::var(1),
                            Term::var(0),
                        ),
                    ),
                ),
            ),
        ),
    );
    let equiv_diag = Term::pair(
        diag_refl,
        Term::pair(diag_symm, diag_trans, diag_st_ty),
        diag_eq_ty,
    );
    let q_diag = Term::quot(Level::Zero, Term::Bool, rel_diag.clone(), equiv_diag.clone());
    let qdt = Term::quot_mk(Level::Zero, Term::Bool, rel_diag.clone(), equiv_diag.clone(), Term::BTrue);
    let qdf = Term::quot_mk(Level::Zero, Term::Bool, rel_diag, equiv_diag, Term::BFalse);

    assert_both_accept(
        "valid_04_effective_quotients",
        &[
            RawDecl::DefDecl {
                name: "collapsed_eq".to_string(),
                univ_params: vec![],
                ty: Term::obs_eq(ty0(), q_total, qt, qf),
                body: Term::TtS,
                is_theorem: true,
                is_noncomp: false,
            },
            RawDecl::DefDecl {
                name: "diagonal_neq".to_string(),
                univ_params: vec![],
                ty: Term::imp_s(Term::obs_eq(ty0(), q_diag, qdt, qdf), Term::EmptyS),
                body: Term::lam("e", Term::EmptyS, Term::var(0)),
                is_theorem: true,
                is_noncomp: false,
            },
        ],
    );
}

#[test]
fn diff_valid_05_ott_funext_discrimination_and_structural_cast() {
    // 1. Bool != Unit in Type 0
    let disc_ty = Term::imp_s(
        Term::obs_eq(ty1(), Term::sort(ty0()), Term::Bool, Term::Unit),
        Term::EmptyS,
    );

    // 2. FunExt: id == boolRec-id
    let f1 = Term::lam("b", Term::Bool, Term::var(0));
    let f2 = Term::lam(
        "b",
        Term::Bool,
        Term::bool_rec(
            ty0(),
            Term::lam("_", Term::Bool, Term::Bool),
            Term::BTrue,
            Term::BFalse,
            Term::var(0),
        ),
    );
    let b2b = Term::pi("b", ty0(), ty0(), Term::Bool, Term::Bool);
    let funext_ty = Term::obs_eq(ty0(), b2b.clone(), f1.clone(), f2.clone());
    let funext_proof = Term::lam(
        "b",
        Term::Bool,
        Term::bool_rec(
            USort::SProp,
            Term::lam(
                "x",
                Term::Bool,
                Term::obs_eq(
                    ty0(),
                    Term::Bool,
                    Term::app(f1.shift(1, 0), Term::var(0)),
                    Term::app(f2.shift(1, 0), Term::var(0)),
                ),
            ),
            Term::TtS,
            Term::TtS,
            Term::var(0),
        ),
    );

    // 3. Structural Cast across Pi (Bool -> Bool) ~ (Bool -> Bool) + CastRefl
    let pi_eq = Term::refl(ty1(), Term::sort(ty0()), b2b.clone());
    let cast_fn = Term::cast(Level::Zero, b2b.clone(), b2b.clone(), pi_eq.clone(), f1.clone());
    let cast_refl_thm = Term::cast_refl(Level::Zero, b2b.clone(), pi_eq, f1.clone());

    assert_both_accept(
        "valid_05_ott_funext_disc_cast",
        &[
            RawDecl::DefDecl {
                name: "bool_neq_unit".to_string(),
                univ_params: vec![],
                ty: disc_ty,
                body: Term::lam("e", Term::EmptyS, Term::var(0)),
                is_theorem: true,
                is_noncomp: false,
            },
            RawDecl::DefDecl {
                name: "funext_bool_id".to_string(),
                univ_params: vec![],
                ty: funext_ty,
                body: funext_proof,
                is_theorem: true,
                is_noncomp: false,
            },
            RawDecl::DefDecl {
                name: "casted_id".to_string(),
                univ_params: vec![],
                ty: b2b.clone(),
                body: cast_fn.clone(),
                is_theorem: false,
                is_noncomp: false,
            },
            RawDecl::DefDecl {
                name: "cast_id_refl".to_string(),
                univ_params: vec![],
                ty: Term::obs_eq(ty0(), b2b, cast_fn, f1),
                body: cast_refl_thm,
                is_theorem: true,
                is_noncomp: false,
            },
        ],
    );
}

#[test]
fn diff_valid_06_noncomputable_axiom_and_theorem_allowed() {
    assert_both_accept(
        "valid_06_noncomputable_rules",
        &[
            RawDecl::AxiomDecl {
                name: "lem_ax".to_string(),
                univ_params: vec![],
                ty: Term::UnitS,
                is_noncomp: true,
            },
            // Theorems MAY reference noncomputable axioms even with is_noncomp=false
            RawDecl::DefDecl {
                name: "thm_uses_ax".to_string(),
                univ_params: vec![],
                ty: Term::UnitS,
                body: Term::konst("lem_ax", vec![]),
                is_theorem: true,
                is_noncomp: false,
            },
            // Noncomputable defs MAY reference noncomputable axioms
            RawDecl::DefDecl {
                name: "nc_def_uses_ax".to_string(),
                univ_params: vec![],
                ty: Term::UnitS,
                body: Term::konst("lem_ax", vec![]),
                is_theorem: false,
                is_noncomp: true,
            },
        ],
    );
}

#[test]
fn diff_valid_07_structural_cast_sigma_ulift_w_quot_and_unit_rec() {
    let l1 = Level::succ(Level::Zero);
    let sig_ty = Term::sigma("b", ty0(), ty0(), Term::Bool, Term::Unit);
    let sig_val = Term::pair(Term::BTrue, Term::Tt, sig_ty.clone());
    let sig_eq = Term::refl(ty1(), Term::sort(ty0()), sig_ty.clone());
    let cast_sig = Term::cast(Level::Zero, sig_ty.clone(), sig_ty.clone(), sig_eq, sig_val);

    let ul_ty = Term::ulift(Level::Zero, l1.clone(), Term::Bool);
    let ul_val = Term::ulift_mk(Level::Zero, l1.clone(), Term::Bool, Term::BFalse);
    let ul_eq = Term::refl(ty2(), Term::sort(ty1()), ul_ty.clone());
    let cast_ul = Term::cast(l1.clone(), ul_ty.clone(), ul_ty.clone(), ul_eq, ul_val);

    let nat = nat_type();
    let nat_eq = Term::refl(ty1(), Term::sort(ty0()), nat.clone());
    let one = nat_succ(nat_zero());
    let cast_w = Term::cast(
        Level::Zero,
        nat.clone(),
        nat.clone(),
        nat_eq.clone(),
        one.clone(),
    );
    let cast_w_proof = Term::cast_refl(Level::Zero, nat.clone(), nat_eq, one.clone());

    let urec_val = Term::unit_rec(
        ty0(),
        Term::lam("_", Term::Unit, Term::Bool),
        Term::BTrue,
        Term::Tt,
    );

    assert_both_accept(
        "valid_07_cast_all_and_unit_rec",
        &[
            RawDecl::DefDecl {
                name: "cast_sig_check".to_string(),
                univ_params: vec![],
                ty: Term::obs_eq(ty0(), Term::Bool, Term::fst(cast_sig), Term::BTrue),
                body: Term::TtS,
                is_theorem: true,
                is_noncomp: false,
            },
            RawDecl::DefDecl {
                name: "cast_ulift_check".to_string(),
                univ_params: vec![],
                ty: Term::obs_eq(
                    ty0(),
                    Term::Bool,
                    Term::ulift_down(Level::Zero, l1, Term::Bool, cast_ul),
                    Term::BFalse,
                ),
                body: Term::TtS,
                is_theorem: true,
                is_noncomp: false,
            },
            RawDecl::DefDecl {
                name: "cast_w_check".to_string(),
                univ_params: vec![],
                ty: Term::obs_eq(ty0(), nat, cast_w, one),
                body: cast_w_proof,
                is_theorem: true,
                is_noncomp: false,
            },
            RawDecl::DefDecl {
                name: "unit_rec_check".to_string(),
                univ_params: vec![],
                ty: Term::obs_eq(ty0(), Term::Bool, urec_val, Term::BTrue),
                body: Term::TtS,
                is_theorem: true,
                is_noncomp: false,
            },
        ],
    );
}

#[test]
fn diff_valid_08_cli_binary_parity() {
    let rust_bin = PathBuf::from(env!("CARGO_BIN_EXE_aletheia-reset"));
    let lean_bin = lean_checker_bin();
    let src = encode_decls(&[
        RawDecl::DefDecl {
            name: "id_bool".to_string(),
            univ_params: vec![],
            ty: Term::pi("x", ty0(), ty0(), Term::Bool, Term::Bool),
            body: Term::lam("x", Term::Bool, Term::var(0)),
            is_theorem: false,
            is_noncomp: false,
        },
        RawDecl::DefDecl {
            name: "id_true".to_string(),
            univ_params: vec![],
            ty: Term::obs_eq(
                ty0(),
                Term::Bool,
                Term::app(Term::konst("id_bool", vec![]), Term::BTrue),
                Term::BTrue,
            ),
            body: Term::TtS,
            is_theorem: true,
            is_noncomp: false,
        },
    ]);
    let tmp_path = std::env::temp_dir().join(format!(
        "aletheia_reset_cli_parity_{}.alecore",
        std::process::id()
    ));
    fs::write(&tmp_path, &src).expect("write temp file");

    let r_out = Command::new(&rust_bin)
        .args(["check", tmp_path.to_str().expect("utf8 path")])
        .output()
        .expect("run rust cli");
    let l_out = Command::new(&lean_bin)
        .arg(&tmp_path)
        .output()
        .expect("run lean cli");
    let _ = fs::remove_file(&tmp_path);

    assert!(r_out.status.success(), "Rust CLI failed: {:?}", r_out);
    assert!(l_out.status.success(), "Lean CLI failed: {:?}", l_out);
    assert_eq!(
        String::from_utf8_lossy(&r_out.stdout).trim(),
        String::from_utf8_lossy(&l_out.stdout).trim(),
        "Rust CLI and Lean CLI stdout must match identically"
    );
}

#[test]
fn diff_valid_09_ulift_neutral_defeq_regression() {
    let l1 = Level::succ(Level::Zero);
    let ul_bool = Term::ulift(Level::Zero, l1.clone(), Term::Bool);
    let f_ty = Term::pi("b", ty0(), ty1(), Term::Bool, ul_bool.clone());
    let id_btrue = Term::app(Term::lam("x", Term::Bool, Term::var(0)), Term::BTrue);

    // refl proves `f (id btrue) ~ f btrue` at `ULift 0 1 Bool` when both sides are neutral!
    let thm_ty = Term::pi(
        "f",
        ty1(),
        USort::SProp,
        f_ty.clone(),
        Term::obs_eq(
            ty1(),
            ul_bool.clone(),
            Term::app(Term::var(0), id_btrue),
            Term::app(Term::var(0), Term::BTrue),
        ),
    );
    let thm_body = Term::lam(
        "f",
        f_ty.clone(),
        Term::refl(ty1(), ul_bool.clone(), Term::app(Term::var(0), Term::BTrue)),
    );

    // Also verify neutral vs eta-expanded neutral: `f (id btrue) ~ uliftMk (uliftDown (f btrue))`
    let eta_thm_ty = Term::pi(
        "f",
        ty1(),
        USort::SProp,
        f_ty.clone(),
        Term::obs_eq(
            ty1(),
            ul_bool.clone(),
            Term::app(
                Term::var(0),
                Term::app(Term::lam("x", Term::Bool, Term::var(0)), Term::BTrue),
            ),
            Term::ulift_mk(
                Level::Zero,
                l1.clone(),
                Term::Bool,
                Term::ulift_down(
                    Level::Zero,
                    l1,
                    Term::Bool,
                    Term::app(Term::var(0), Term::BTrue),
                ),
            ),
        ),
    );
    let eta_thm_body = Term::lam(
        "f",
        f_ty,
        Term::refl(ty1(), ul_bool, Term::app(Term::var(0), Term::BTrue)),
    );

    assert_both_accept(
        "valid_09_ulift_neutral_defeq",
        &[
            RawDecl::DefDecl {
                name: "ulift_neutral_eq".to_string(),
                univ_params: vec![],
                ty: thm_ty,
                body: thm_body,
                is_theorem: true,
                is_noncomp: false,
            },
            RawDecl::DefDecl {
                name: "ulift_neutral_eta_eq".to_string(),
                univ_params: vec![],
                ty: eta_thm_ty,
                body: eta_thm_body,
                is_theorem: true,
                is_noncomp: false,
            },
        ],
    );
}

// ==================== ADVERSARIAL DIFFERENTIAL SUITE (Rust == Lean == REJECT) ====================

#[test]
fn diff_adversarial_all_rejected_by_both_kernels() {
    // 1. Bogus EmptyS proof
    assert_both_reject(
        "adv_01_empty_s",
        &[RawDecl::DefDecl {
            name: "boom".to_string(),
            univ_params: vec![],
            ty: Term::EmptyS,
            body: Term::TtS,
            is_theorem: true,
            is_noncomp: false,
        }],
    );

    // 2. False Bool equality
    assert_both_reject(
        "adv_02_true_eq_false",
        &[RawDecl::DefDecl {
            name: "tf".to_string(),
            univ_params: vec![],
            ty: Term::obs_eq(ty0(), Term::Bool, Term::BTrue, Term::BFalse),
            body: Term::TtS,
            is_theorem: true,
            is_noncomp: false,
        }],
    );

    // 3. Type discrimination attack: Bool ~ Unit
    assert_both_reject(
        "adv_03_bool_eq_unit",
        &[RawDecl::DefDecl {
            name: "bu".to_string(),
            univ_params: vec![],
            ty: Term::obs_eq(ty1(), Term::sort(ty0()), Term::Bool, Term::Unit),
            body: Term::TtS,
            is_theorem: true,
            is_noncomp: false,
        }],
    );

    // 4. Pi ~ Sigma confusion
    assert_both_reject(
        "adv_04_pi_eq_sigma",
        &[RawDecl::DefDecl {
            name: "ps".to_string(),
            univ_params: vec![],
            ty: Term::obs_eq(
                ty1(),
                Term::sort(ty0()),
                Term::pi("x", ty0(), ty0(), Term::Bool, Term::Bool),
                Term::sigma("x", ty0(), ty0(), Term::Bool, Term::Bool),
            ),
            body: Term::TtS,
            is_theorem: true,
            is_noncomp: false,
        }],
    );

    // 5. Polymorphic Type u ~ Type v collapse attack
    let u = Level::param("u");
    let v = Level::param("v");
    let max_uv_1 = Level::succ(Level::max(u.clone(), v.clone()));
    let max_uv_2 = Level::succ(max_uv_1.clone());
    assert_both_reject(
        "adv_05_poly_sort_collapse",
        &[RawDecl::DefDecl {
            name: "poly_sort".to_string(),
            univ_params: vec!["u".to_string(), "v".to_string()],
            ty: Term::obs_eq(
                USort::Type(max_uv_2),
                Term::sort(USort::Type(max_uv_1)),
                Term::sort(USort::Type(u)),
                Term::sort(USort::Type(v)),
            ),
            body: Term::TtS,
            is_theorem: true,
            is_noncomp: false,
        }],
    );

    // 6. Implicit cumulativity attack: Bool : Type 1 without ULift
    assert_both_reject(
        "adv_06_implicit_cumulativity_bool",
        &[RawDecl::DefDecl {
            name: "cum_bool".to_string(),
            univ_params: vec![],
            ty: Term::sort(ty1()),
            body: Term::Bool,
            is_theorem: false,
            is_noncomp: false,
        }],
    );

    // 7. Implicit cumulativity attack: Type 0 : Type 2
    assert_both_reject(
        "adv_07_implicit_cumulativity_sort",
        &[RawDecl::DefDecl {
            name: "cum_sort".to_string(),
            univ_params: vec![],
            ty: Term::sort(ty2()),
            body: Term::sort(ty0()),
            is_theorem: false,
            is_noncomp: false,
        }],
    );

    // 8. Theorem in Type 0 instead of SProp
    assert_both_reject(
        "adv_08_theorem_not_sprop",
        &[RawDecl::DefDecl {
            name: "bad_thm".to_string(),
            univ_params: vec![],
            ty: Term::Bool,
            body: Term::BTrue,
            is_theorem: true,
            is_noncomp: false,
        }],
    );

    // 9. Computable def tainted by noncomputable axiom
    assert_both_reject(
        "adv_09_noncomputable_taint",
        &[
            RawDecl::AxiomDecl {
                name: "magic".to_string(),
                univ_params: vec![],
                ty: Term::Bool,
                is_noncomp: true,
            },
            RawDecl::DefDecl {
                name: "bad_comp".to_string(),
                univ_params: vec![],
                ty: Term::Bool,
                body: Term::konst("magic", vec![]),
                is_theorem: false,
                is_noncomp: false,
            },
        ],
    );

    // 10. Redefinition
    assert_both_reject(
        "adv_10_redefinition",
        &[
            RawDecl::DefDecl {
                name: "x".to_string(),
                univ_params: vec![],
                ty: Term::Bool,
                body: Term::BTrue,
                is_theorem: false,
                is_noncomp: false,
            },
            RawDecl::DefDecl {
                name: "x".to_string(),
                univ_params: vec![],
                ty: Term::Bool,
                body: Term::BFalse,
                is_theorem: false,
                is_noncomp: false,
            },
        ],
    );

    // 11. Duplicate universe parameter
    assert_both_reject(
        "adv_11_dup_univ_param",
        &[RawDecl::AxiomDecl {
            name: "dup".to_string(),
            univ_params: vec!["u".to_string(), "u".to_string()],
            ty: Term::Bool,
            is_noncomp: false,
        }],
    );

    // 12. Unbound universe parameter
    assert_both_reject(
        "adv_12_unbound_univ_param",
        &[RawDecl::AxiomDecl {
            name: "ub".to_string(),
            univ_params: vec![],
            ty: Term::sort(USort::Type(Level::param("u"))),
            is_noncomp: false,
        }],
    );

    // 13. Universe arity mismatch
    assert_both_reject(
        "adv_13_univ_arity_mismatch",
        &[
            RawDecl::AxiomDecl {
                name: "poly_ax".to_string(),
                univ_params: vec!["u".to_string()],
                ty: Term::Bool,
                is_noncomp: false,
            },
            RawDecl::DefDecl {
                name: "bad_use".to_string(),
                univ_params: vec![],
                ty: Term::Bool,
                body: Term::konst("poly_ax", vec![]),
                is_theorem: false,
                is_noncomp: false,
            },
        ],
    );

    // 14. Unbound De Bruijn variable
    assert_both_reject(
        "adv_14_unbound_var",
        &[RawDecl::DefDecl {
            name: "free".to_string(),
            univ_params: vec![],
            ty: Term::Bool,
            body: Term::var(0),
            is_theorem: false,
            is_noncomp: false,
        }],
    );

    // 15. Unknown constant
    assert_both_reject(
        "adv_15_unknown_const",
        &[RawDecl::DefDecl {
            name: "ghost".to_string(),
            univ_params: vec![],
            ty: Term::Bool,
            body: Term::konst("nonexistent", vec![]),
            is_theorem: false,
            is_noncomp: false,
        }],
    );

    // 16. Ill-typed WRec step (regression test for the old var(0) vs var(1) De Bruijn bug!)
    let b = nat_b_fam();
    let nat = nat_type();
    let bad_ih_dom = Term::pi(
        "y",
        ty0(),
        ty0(),
        Term::app(b.shift(2, 0), Term::var(0)), // BUGGY: var(0) is f, not a!
        Term::Bool,
    );
    let f_dom = Term::pi(
        "y",
        ty0(),
        ty0(),
        Term::app(b.shift(1, 0), Term::var(0)),
        nat.shift(2, 0),
    );
    assert_both_reject(
        "adv_16_wrec_bad_step_regression",
        &[RawDecl::DefDecl {
            name: "bad_wrec".to_string(),
            univ_params: vec![],
            ty: Term::Bool,
            body: Term::w_rec(
                Level::Zero,
                Term::Bool,
                b,
                ty0(),
                Term::lam("_", nat, Term::Bool),
                Term::lam(
                    "a",
                    Term::Bool,
                    Term::lam("f", f_dom, Term::lam("ih", bad_ih_dom, Term::BTrue)),
                ),
                nat_zero(),
            ),
            is_theorem: false,
            is_noncomp: false,
        }],
    );

    // 17. Ill-typed QuotRec extracting Bool from collapsed quotient
    let rel_total = Term::lam("x", Term::Bool, Term::lam("y", Term::Bool, Term::UnitS));
    let equiv_ty = Term::is_equiv_type(&Level::Zero, &Term::Bool, &rel_total);
    let symm_trans_ty = match &equiv_ty {
        Term::Sigma(_, _, _, _, snd_ty) => (**snd_ty).clone(),
        _ => panic!("unexpected is_equiv_type"),
    };
    let equiv_total = Term::pair(
        Term::lam("x", Term::Bool, Term::TtS),
        Term::pair(
            Term::lam(
                "x",
                Term::Bool,
                Term::lam("y", Term::Bool, Term::lam("_", Term::UnitS, Term::TtS)),
            ),
            Term::lam(
                "x",
                Term::Bool,
                Term::lam(
                    "y",
                    Term::Bool,
                    Term::lam(
                        "z",
                        Term::Bool,
                        Term::lam("_", Term::UnitS, Term::lam("_", Term::UnitS, Term::TtS)),
                    ),
                ),
            ),
            symm_trans_ty,
        ),
        equiv_ty,
    );
    let q_total = Term::quot(Level::Zero, Term::Bool, rel_total.clone(), equiv_total.clone());
    assert_both_reject(
        "adv_17_bad_quot_rec",
        &[RawDecl::DefDecl {
            name: "bad_qr".to_string(),
            univ_params: vec![],
            ty: Term::Bool,
            body: Term::quot_rec(
                Level::Zero,
                Term::Bool,
                rel_total.clone(),
                equiv_total.clone(),
                ty0(),
                Term::lam("_", q_total, Term::Bool),
                Term::lam("x", Term::Bool, Term::var(0)),
                Term::lam(
                    "x",
                    Term::Bool,
                    Term::lam("y", Term::Bool, Term::lam("r", Term::UnitS, Term::TtS)),
                ),
                Term::quot_mk(Level::Zero, Term::Bool, rel_total, equiv_total, Term::BTrue),
            ),
            is_theorem: false,
            is_noncomp: false,
        }],
    );

    // 18. Malformed .alecore v1 header / syntax errors
    assert_both_reject_raw("adv_18a_wrong_version", "(alecore 1)");
    assert_both_reject_raw("adv_18b_unterminated", "(alecore 2 (axiom a () bool false");
    assert_both_reject_raw("adv_18c_bad_nat", "(alecore 2 (def a () bool (var +0) false false))");

    // 19. Distinct neutral ULift terms `f btrue` vs `f bfalse` must be rejected (NOT equal, NOT stack overflow!)
    let l1 = Level::succ(Level::Zero);
    let ul_bool = Term::ulift(Level::Zero, l1, Term::Bool);
    let f_ty = Term::pi("b", ty0(), ty1(), Term::Bool, ul_bool.clone());
    assert_both_reject(
        "adv_19_ulift_neutral_neq",
        &[RawDecl::DefDecl {
            name: "bad_ulift_neq".to_string(),
            univ_params: vec![],
            ty: Term::pi(
                "f",
                ty1(),
                USort::SProp,
                f_ty.clone(),
                Term::obs_eq(
                    ty1(),
                    ul_bool.clone(),
                    Term::app(Term::var(0), Term::BTrue),
                    Term::app(Term::var(0), Term::BFalse),
                ),
            ),
            body: Term::lam(
                "f",
                f_ty,
                Term::refl(ty1(), ul_bool, Term::app(Term::var(0), Term::BTrue)),
            ),
            is_theorem: true,
            is_noncomp: false,
        }],
    );
}

fn run_lean_cli_with_flag(
    name: &str,
    extra_flag: Option<&str>,
    flag_before_path: bool,
    source: &str,
) -> (Option<i32>, String, String) {
    let bin = lean_checker_bin();
    assert!(
        bin.exists(),
        "Lean reference binary not found at {}; build it with `lake build aletheia-check`",
        bin.display()
    );
    let tmp_path = std::env::temp_dir().join(format!(
        "aletheia_reset_vsmall_{}_{}.alecore",
        std::process::id(),
        name
    ));
    fs::write(&tmp_path, source).expect("write temp .alecore file");
    let mut cmd = Command::new(&bin);
    match (extra_flag, flag_before_path) {
        (Some(flag), true) => {
            cmd.arg(flag).arg(&tmp_path);
        }
        (Some(flag), false) => {
            cmd.arg(&tmp_path).arg(flag);
        }
        (None, _) => {
            cmd.arg(&tmp_path);
        }
    }
    let out = cmd.output().expect("spawn Lean aletheia-check");
    let _ = fs::remove_file(&tmp_path);
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn diff_valid_10_lean_verified_small_cli() {
    let id_bool = RawDecl::DefDecl {
        name: "id_bool".to_string(),
        univ_params: vec![],
        ty: Term::pi("x", ty0(), ty0(), Term::Bool, Term::Bool),
        body: Term::lam("x", Term::Bool, Term::var(0)),
        is_theorem: false,
        is_noncomp: false,
    };

    // 1. Positive case A: valid_08 (`id_bool -> id_true`)
    let valid_08 = vec![
        id_bool.clone(),
        RawDecl::DefDecl {
            name: "id_true".to_string(),
            univ_params: vec![],
            ty: Term::obs_eq(
                ty0(),
                Term::Bool,
                Term::app(Term::konst("id_bool", vec![]), Term::BTrue),
                Term::BTrue,
            ),
            body: Term::TtS,
            is_theorem: true,
            is_noncomp: false,
        },
    ];
    let valid_08_src = encode_decls(&valid_08);

    // Default mode output compatibility preserved verbatim
    let (code, out, err) = run_lean_cli_with_flag("v08_default", None, true, &valid_08_src);
    assert_eq!(code, Some(0), "default mode failed: stderr={err}");
    assert_eq!(out.trim(), "OK (2 declarations verified)");
    assert!(err.is_empty(), "unexpected stderr: {err}");

    // `--verified-small` mode accepts both flag placements
    let (code, out, err) =
        run_lean_cli_with_flag("v08_vsmall_pre", Some("--verified-small"), true, &valid_08_src);
    assert_eq!(code, Some(0), "verified-small failed: stderr={err}");
    assert_eq!(
        out.trim(),
        "OK (2 declarations verified; verified-small fragment)"
    );
    assert!(err.is_empty(), "unexpected stderr: {err}");

    let (code, out, err) = run_lean_cli_with_flag(
        "v08_vsmall_post",
        Some("--verified-small"),
        false,
        &valid_08_src,
    );
    assert_eq!(code, Some(0), "verified-small (post-flag) failed: stderr={err}");
    assert_eq!(
        out.trim(),
        "OK (2 declarations verified; verified-small fragment)"
    );
    assert!(err.is_empty(), "unexpected stderr: {err}");

    // 2. Positive case B: 3-layer reference chain (`id_bool -> not_bool -> not_not_true`)
    let chain3 = vec![
        id_bool.clone(),
        RawDecl::DefDecl {
            name: "not_bool".to_string(),
            univ_params: vec![],
            ty: Term::pi("b", ty0(), ty0(), Term::Bool, Term::Bool),
            body: Term::lam(
                "b",
                Term::Bool,
                Term::bool_rec(
                    ty0(),
                    Term::lam("_", Term::Bool, Term::Bool),
                    Term::BFalse,
                    Term::BTrue,
                    Term::app(Term::konst("id_bool", vec![]), Term::var(0)),
                ),
            ),
            is_theorem: false,
            is_noncomp: false,
        },
        RawDecl::DefDecl {
            name: "not_not_true".to_string(),
            univ_params: vec![],
            ty: Term::obs_eq(
                ty0(),
                Term::Bool,
                Term::app(
                    Term::konst("not_bool", vec![]),
                    Term::app(Term::konst("not_bool", vec![]), Term::BTrue),
                ),
                Term::BTrue,
            ),
            body: Term::TtS,
            is_theorem: true,
            is_noncomp: false,
        },
    ];
    // Confirm cross-kernel agreement on the 3-layer chain as well
    assert_both_accept("valid_10_chain3", &chain3);
    let chain3_src = encode_decls(&chain3);
    let (code, out, err) =
        run_lean_cli_with_flag("chain3_vsmall", Some("--verified-small"), true, &chain3_src);
    assert_eq!(code, Some(0), "chain3 verified-small failed: stderr={err}");
    assert_eq!(
        out.trim(),
        "OK (3 declarations verified; verified-small fragment)"
    );
    assert!(err.is_empty(), "unexpected stderr: {err}");

    // 3. Negative case A1: universe-polymorphic `poly_id.{u}` is accepted by normal mode,
    //    but rejected by `--verified-small` specifically as FRAGMENT ERROR (exit code 4).
    let u = Level::Param("u".to_string());
    let ty_u = USort::Type(u.clone());
    let ty_su = USort::Type(Level::succ(u));
    let poly_id = vec![RawDecl::DefDecl {
        name: "poly_id".to_string(),
        univ_params: vec!["u".to_string()],
        ty: Term::pi(
            "A",
            ty_su,
            ty_u.clone(),
            Term::sort(ty_u.clone()),
            Term::pi("x", ty_u.clone(), ty_u.clone(), Term::var(0), Term::var(1)),
        ),
        body: Term::lam(
            "A",
            Term::sort(ty_u),
            Term::lam("x", Term::var(0), Term::var(0)),
        ),
        is_theorem: false,
        is_noncomp: false,
    }];
    let poly_src = encode_decls(&poly_id);
    let (code_def, out_def, err_def) =
        run_lean_cli_with_flag("poly_default", None, true, &poly_src);
    assert_eq!(code_def, Some(0), "normal mode must accept poly_id: {err_def}");
    assert_eq!(out_def.trim(), "OK (1 declarations verified)");

    let (code_vs, out_vs, err_vs) =
        run_lean_cli_with_flag("poly_vsmall", Some("--verified-small"), true, &poly_src);
    assert_eq!(
        code_vs,
        Some(4),
        "poly_id must exit with code 4 (fragment error), got {code_vs:?}, stderr={err_vs}"
    );
    assert!(out_vs.trim().is_empty(), "expected empty stdout, got: {out_vs}");
    assert!(
        err_vs.starts_with("FRAGMENT ERROR:"),
        "expected FRAGMENT ERROR prefix, got: {err_vs}"
    );

    // 4. Negative case A2: axiom declaration accepted by normal mode, rejected with FRAGMENT ERROR (exit 4)
    let ax_decls = vec![RawDecl::AxiomDecl {
        name: "P".to_string(),
        univ_params: vec![],
        ty: Term::sort(USort::SProp),
        is_noncomp: true,
    }];
    let ax_src = encode_decls(&ax_decls);
    let (code_def, out_def, err_def) = run_lean_cli_with_flag("ax_default", None, true, &ax_src);
    assert_eq!(code_def, Some(0), "normal mode must accept axiom P: {err_def}");
    assert_eq!(out_def.trim(), "OK (1 declarations verified)");

    let (code_vs, out_vs, err_vs) =
        run_lean_cli_with_flag("ax_vsmall", Some("--verified-small"), true, &ax_src);
    assert_eq!(
        code_vs,
        Some(4),
        "axiom must exit with code 4 (fragment error), got {code_vs:?}, stderr={err_vs}"
    );
    assert!(out_vs.trim().is_empty());
    assert!(
        err_vs.starts_with("FRAGMENT ERROR:"),
        "expected FRAGMENT ERROR prefix, got: {err_vs}"
    );

    // 5. Negative case B: in-fragment type mismatch (`id_bool true ~ false`) -> KERNEL ERROR (exit 1)
    let bad_small = vec![
        id_bool,
        RawDecl::DefDecl {
            name: "bad_id".to_string(),
            univ_params: vec![],
            ty: Term::obs_eq(
                ty0(),
                Term::Bool,
                Term::app(Term::konst("id_bool", vec![]), Term::BTrue),
                Term::BFalse,
            ),
            body: Term::TtS,
            is_theorem: true,
            is_noncomp: false,
        },
    ];
    let bad_small_src = encode_decls(&bad_small);
    let (code_vs, out_vs, err_vs) =
        run_lean_cli_with_flag("bad_small_vsmall", Some("--verified-small"), true, &bad_small_src);
    assert_eq!(
        code_vs,
        Some(1),
        "in-fragment mismatch must exit with code 1 (kernel error), got {code_vs:?}, stderr={err_vs}"
    );
    assert!(out_vs.trim().is_empty());
    assert!(
        err_vs.starts_with("KERNEL ERROR:"),
        "expected KERNEL ERROR prefix, got: {err_vs}"
    );

    // 6. Negative case C: malformed source -> PARSE ERROR (exit 3)
    let (code_vs, out_vs, err_vs) =
        run_lean_cli_with_flag("parse_err_vsmall", Some("--verified-small"), true, "(def broken");
    assert_eq!(
        code_vs,
        Some(3),
        "parse failure must exit with code 3 (parse error), got {code_vs:?}, stderr={err_vs}"
    );
    assert!(out_vs.trim().is_empty());
    assert!(
        err_vs.starts_with("PARSE ERROR:"),
        "expected PARSE ERROR prefix, got: {err_vs}"
    );

    // 7. Usage error: `--verified-small` without a file path -> exit 2 + Usage message
    let out_usage = Command::new(lean_checker_bin())
        .arg("--verified-small")
        .output()
        .expect("spawn Lean aletheia-check for usage check");
    assert_eq!(out_usage.status.code(), Some(2));
    let err_usage = String::from_utf8_lossy(&out_usage.stderr);
    assert!(
        err_usage.starts_with("Usage:"),
        "expected Usage prefix, got: {err_usage}"
    );
}
