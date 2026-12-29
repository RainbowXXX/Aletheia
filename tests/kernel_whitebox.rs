use std::collections::hash_map::DefaultHasher;
use std::collections::BTreeMap;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use aletheia::core::{CtorDecl, Environment, FieldDecl, InductiveDecl, ParamDecl, RecShape, Term};
use aletheia::kernel::{self, LocalCtx};
use aletheia::level::{Level, LevelEq, Sort};
use aletheia::nbe::{self, Fuel, Neutral, Val};

fn env_with_nat_and_bool() -> Environment {
    let mut env = Environment::new();
    let nat = InductiveDecl {
        name: "Nat".to_string(),
        univ_params: vec![],
        params: vec![],
        sort: Sort::type0(),
        ctors: vec![
            CtorDecl {
                name: "Nat.zero".to_string(),
                fields: vec![],
            },
            CtorDecl {
                name: "Nat.succ".to_string(),
                fields: vec![FieldDecl {
                    name: "n".to_string(),
                    ty: Term::cnst("Nat", vec![]),
                    sort: Sort::type0(),
                    rec_shape: RecShape::Rec(vec![]),
                }],
            },
        ],
    };
    kernel::add_inductive(&mut env, nat).expect("Nat should register");

    let bool_ind = InductiveDecl {
        name: "Bool".to_string(),
        univ_params: vec![],
        params: vec![],
        sort: Sort::type0(),
        ctors: vec![
            CtorDecl {
                name: "Bool.false".to_string(),
                fields: vec![],
            },
            CtorDecl {
                name: "Bool.true".to_string(),
                fields: vec![],
            },
        ],
    };
    kernel::add_inductive(&mut env, bool_ind).expect("Bool should register");
    env
}

/// 1. Cumulativity + OTT `eval_obs_eq_type`:
///    `Nat →_{Type 0} Nat` and `Nat →_{Type 1} Nat` are the SAME function type lifted into `Type 1`.
///    Their observational equality in `Type 1` MUST NOT reduce to `⊥_s` (it must be inhabited by `refl`)!
#[test]
fn whitebox_cumulativity_pi_and_sigma_obseq_consistent() {
    let mut env = env_with_nat_and_bool();
    let nat = Term::cnst("Nat", vec![]);

    let pi_lvl0 = Term::pi("_", Sort::type0(), Sort::type0(), nat.clone(), nat.clone());
    let pi_lvl1 = Term::pi(
        "_",
        Sort::Type(Level::one()),
        Sort::Type(Level::one()),
        nat.clone(),
        nat.clone(),
    );

    // Check `pi_lvl0 ~[Type 1] pi_lvl1` is provable by `refl` (and NOT `⊥_s`)!
    let eq_ty = Rc::new(Term::ObsEq {
        ty_sort: Sort::Type(Level::from_usize(2)),
        ty: Term::sort(Sort::Type(Level::one())),
        lhs: pi_lvl0.clone(),
        rhs: pi_lvl1.clone(),
    });
    let eq_val = nbe::eval(&env, &[], &eq_ty).unwrap();
    assert!(
        !matches!(eq_val.as_ref(), Val::EmptyS),
        "cumulatively lifted Pi types must NOT reduce to ⊥_s!"
    );

    let proof = Rc::new(Term::Refl {
        ty_sort: Sort::Type(Level::from_usize(2)),
        ty: Term::sort(Sort::Type(Level::one())),
        val: pi_lvl0,
    });
    kernel::add_def(
        &mut env,
        "pi_cumul_eq".to_string(),
        vec![],
        eq_ty,
        proof,
        true,
        false,
    )
    .expect("cumulatively lifted Pi observational equality should verify");

    // Also verify `Sigma` cumulativity: `Σ (_ : Type 0), Nat <= Σ (_ : Type 1), Nat`!
    let sig0 = Term::sigma(
        "_",
        Sort::Type(Level::one()),
        Sort::type0(),
        Term::sort(Sort::type0()),
        nat.clone(),
    );
    let sig1 = Term::sigma(
        "_",
        Sort::Type(Level::from_usize(2)),
        Sort::type0(),
        Term::sort(Sort::Type(Level::one())),
        nat,
    );
    let v0 = nbe::eval(&env, &[], &sig0).unwrap();
    let v1 = nbe::eval(&env, &[], &sig1).unwrap();
    assert!(
        nbe::conv_subtype(&env, 0, &[], &v0, &v1).unwrap(),
        "Sigma should be covariant under cumulativity"
    );
}

/// 2. Typed `Neutral::App` conversion:
///    For `f : ∀ (P : SProp) (h : P), Nat`, given two distinct proof variables `h1, h2 : P`,
///    `f P h1` and `f P h2` MUST be definitionally equal (`refl`)!
#[test]
fn whitebox_sprop_param_function_app_irrelevance() {
    let mut env = env_with_nat_and_bool();
    let nat = Term::cnst("Nat", vec![]);

    // axiom f : ∀ (P : SProp), P → Nat
    let f_ty = Term::pi(
        "P",
        Sort::type0(),
        Sort::type0(),
        Term::sort(Sort::SProp),
        Term::pi("h", Sort::SProp, Sort::type0(), Term::var(0), nat.clone()),
    );
    kernel::add_axiom(&mut env, "f".to_string(), vec![], f_ty, false).unwrap();

    // theorem f_irrel : ∀ (P : SProp) (h1 h2 : P), f P h1 ~[Nat] f P h2 := fun P h1 h2 => refl
    let lhs = Term::apps(Term::cnst("f", vec![]), [Term::var(2), Term::var(1)]);
    let rhs = Term::apps(Term::cnst("f", vec![]), [Term::var(2), Term::var(0)]);
    let thm_ty = Term::pi(
        "P",
        Sort::type0(),
        Sort::SProp,
        Term::sort(Sort::SProp),
        Term::pi(
            "h1",
            Sort::SProp,
            Sort::SProp,
            Term::var(0),
            Term::pi(
                "h2",
                Sort::SProp,
                Sort::SProp,
                Term::var(1),
                Rc::new(Term::ObsEq {
                    ty_sort: Sort::type0(),
                    ty: nat.clone(),
                    lhs: lhs.clone(),
                    rhs,
                }),
            ),
        ),
    );
    let thm_body = Term::lam(
        "P",
        Term::sort(Sort::SProp),
        Term::lam(
            "h1",
            Term::var(0),
            Term::lam(
                "h2",
                Term::var(1),
                Rc::new(Term::Refl {
                    ty_sort: Sort::type0(),
                    ty: nat,
                    val: lhs,
                }),
            ),
        ),
    );
    kernel::add_def(
        &mut env,
        "f_irrel".to_string(),
        vec![],
        thm_ty,
        thm_body,
        true,
        false,
    )
    .expect("f P h1 ~ f P h2 must hold definitionally via typed Neutral::App conversion");
}

/// 3. Typed inductive parameter conversion:
///    For `inductive Guarded (P : SProp) (h : P) : Type | mk (n : Nat)`,
///    `Guarded P h1` and `Guarded P h2` MUST be definitionally equal,
///    and `Guarded.mk P h1 0` ≡ `Guarded.mk P h2 0`!
#[test]
fn whitebox_sprop_param_inductive_irrelevance() {
    let mut env = env_with_nat_and_bool();
    let nat = Term::cnst("Nat", vec![]);

    let guarded = InductiveDecl {
        name: "Guarded".to_string(),
        univ_params: vec![],
        params: vec![
            ParamDecl {
                name: "P".to_string(),
                ty: Term::sort(Sort::SProp),
                sort: Sort::type0(),
            },
            ParamDecl {
                name: "h".to_string(),
                ty: Term::var(0),
                sort: Sort::SProp,
            },
        ],
        sort: Sort::type0(),
        ctors: vec![CtorDecl {
            name: "Guarded.mk".to_string(),
            fields: vec![FieldDecl {
                name: "n".to_string(),
                ty: nat.clone(),
                sort: Sort::type0(),
                rec_shape: RecShape::NonRec,
            }],
        }],
    };
    kernel::add_inductive(&mut env, guarded).expect("Guarded inductive should register");

    // Check `Guarded P h1` ≡ `Guarded P h2` and `Guarded.mk P h1 0` ≡ `Guarded.mk P h2 0`!
    let mut ctx = LocalCtx::new();
    ctx.push("P".to_string(), Rc::new(Val::Sort(Sort::SProp)));
    ctx.push("h1".to_string(), Val::var(0));
    ctx.push("h2".to_string(), Val::var(0));

    let g1 = Term::apps(Term::cnst("Guarded", vec![]), [Term::var(2), Term::var(1)]);
    let g2 = Term::apps(Term::cnst("Guarded", vec![]), [Term::var(2), Term::var(0)]);
    let g1_v = nbe::eval(&env, &ctx.vals, &g1).unwrap();
    let g2_v = nbe::eval(&env, &ctx.vals, &g2).unwrap();
    assert!(
        nbe::conv_val(&env, ctx.lvl(), &ctx.types, &g1_v, &g2_v, false).unwrap(),
        "Guarded P h1 must be convertible to Guarded P h2"
    );

    let mk1 = Term::apps(
        Term::cnst("Guarded.mk", vec![]),
        [Term::var(2), Term::var(1), Term::cnst("Nat.zero", vec![])],
    );
    let mk2 = Term::apps(
        Term::cnst("Guarded.mk", vec![]),
        [Term::var(2), Term::var(0), Term::cnst("Nat.zero", vec![])],
    );
    let mk1_v = nbe::eval(&env, &ctx.vals, &mk1).unwrap();
    let mk2_v = nbe::eval(&env, &ctx.vals, &mk2).unwrap();
    assert!(
        nbe::conv_typed(&env, ctx.lvl(), &ctx.types, &g1_v, &mk1_v, &mk2_v).unwrap(),
        "Guarded.mk P h1 0 must be convertible to Guarded.mk P h2 0"
    );
}

/// 4. Compound neutral `SProp` types (`Neutral::Fst`, `Neutral::IndRec`, dependent `Neutral::App`):
///    Proof irrelevance MUST hold when an `SProp` type comes from a projection, a match (`IndRec`),
///    or a dependent function application!
#[test]
fn whitebox_compound_neutral_sprop_types() {
    let env = env_with_nat_and_bool();
    let nat = Term::cnst("Nat", vec![]);
    let bool_t = Term::cnst("Bool", vec![]);

    // 4a. `Neutral::Fst`: `p : Σ (P : SProp), Nat`, then `p.1` is an `SProp`!
    let mut ctx = LocalCtx::new();
    let sig_t = Term::sigma("_", Sort::type0(), Sort::type0(), Term::sort(Sort::SProp), nat.clone());
    let sig_v = nbe::eval(&env, &[], &sig_t).unwrap();
    ctx.push("p".to_string(), sig_v);
    let p_fst_v = nbe::eval(&env, &ctx.vals, &Rc::new(Term::Fst(Term::var(0)))).unwrap();
    assert!(
        nbe::is_sprop_type(&env, &ctx.types, &p_fst_v).unwrap(),
        "Neutral::Fst of `Σ (P : SProp), Nat` MUST be recognized as SProp"
    );
    ctx.push("x".to_string(), p_fst_v.clone());
    ctx.push("y".to_string(), p_fst_v.clone());
    assert!(
        nbe::conv_typed(&env, ctx.lvl(), &ctx.types, &p_fst_v, &Val::var(1), &Val::var(2)).unwrap(),
        "two inhabitants of `p.1 : SProp` MUST be definitionally equal"
    );

    // 4b. `Neutral::IndRec`: `b : Bool`, `P Q : SProp`, `match b with false => P | true => Q` is `SProp`!
    let mut ctx2 = LocalCtx::new();
    ctx2.push("P".to_string(), Rc::new(Val::Sort(Sort::SProp)));
    ctx2.push("Q".to_string(), Rc::new(Val::Sort(Sort::SProp)));
    ctx2.push("b".to_string(), nbe::eval(&env, &[], &bool_t).unwrap());
    let ind_rec_prop = Rc::new(Term::IndRec {
        ind_name: "Bool".to_string(),
        levels: vec![],
        motive_sort: Sort::type0(),
        params: vec![],
        motive: Term::lam("_", bool_t.clone(), Term::sort(Sort::SProp)),
        branches: vec![Term::var(2), Term::var(1)],
        scrut: Term::var(0),
    });
    let ind_rec_v = nbe::eval(&env, &ctx2.vals, &ind_rec_prop).unwrap();
    assert!(
        nbe::is_sprop_type(&env, &ctx2.types, &ind_rec_v).unwrap(),
        "Neutral::IndRec returning SProp MUST be recognized as SProp"
    );
    ctx2.push("u".to_string(), ind_rec_v.clone());
    ctx2.push("v".to_string(), ind_rec_v.clone());
    assert!(
        nbe::conv_typed(&env, ctx2.lvl(), &ctx2.types, &ind_rec_v, &Val::var(3), &Val::var(4))
            .unwrap(),
        "two inhabitants of `IndRec b P Q : SProp` MUST be definitionally equal"
    );

    // 4c. Dependent `Neutral::App`: `F : ∀ (b : Bool), (if b then SProp else Type 0)`
    //     `F Bool.true` has type `SProp` (so `is_sprop_type` = true),
    //     while `F Bool.false` has type `Type 0` (so `is_sprop_type` = false)!
    let mut ctx3 = LocalCtx::new();
    let dep_cod = Rc::new(Term::IndRec {
        ind_name: "Bool".to_string(),
        levels: vec![],
        motive_sort: Sort::Type(Level::one()),
        params: vec![],
        motive: Term::lam("_", bool_t.clone(), Term::sort(Sort::Type(Level::one()))),
        branches: vec![Term::sort(Sort::type0()), Term::sort(Sort::SProp)],
        scrut: Term::var(0),
    });
    let f_dep_ty = Term::pi("b", Sort::type0(), Sort::Type(Level::one()), bool_t, dep_cod);
    ctx3.push("F".to_string(), nbe::eval(&env, &[], &f_dep_ty).unwrap());
    let f_true = nbe::eval(
        &env,
        &ctx3.vals,
        &Term::app(Term::var(0), Term::cnst("Bool.true", vec![])),
    )
    .unwrap();
    let f_false = nbe::eval(
        &env,
        &ctx3.vals,
        &Term::app(Term::var(0), Term::cnst("Bool.false", vec![])),
    )
    .unwrap();
    assert!(
        nbe::is_sprop_type(&env, &ctx3.types, &f_true).unwrap(),
        "dependent `F Bool.true` must be recognized as SProp (using real argument!)"
    );
    assert!(
        !nbe::is_sprop_type(&env, &ctx3.types, &f_false).unwrap(),
        "dependent `F Bool.false` must NOT be recognized as SProp"
    );
}

/// 5. Atomic rollback of `kernel::add_inductive`:
///    If ctor #0 is valid and ctor #1 fails validation, NEITHER the inductive NOR ctor #0 may remain in `env`!
#[test]
fn whitebox_add_inductive_atomic_rollback() {
    let mut env = env_with_nat_and_bool();
    let before_len = env.len();
    let before_names = env.names().to_vec();

    let half_bad = InductiveDecl {
        name: "HalfBad".to_string(),
        univ_params: vec![],
        params: vec![],
        sort: Sort::type0(),
        ctors: vec![
            CtorDecl {
                name: "HalfBad.good".to_string(),
                fields: vec![],
            },
            CtorDecl {
                name: "HalfBad.bad".to_string(),
                fields: vec![FieldDecl {
                    name: "f".to_string(),
                    ty: Term::pi(
                        "_",
                        Sort::type0(),
                        Sort::type0(),
                        Term::cnst("HalfBad", vec![]),
                        Term::cnst("Nat", vec![]),
                    ),
                    sort: Sort::type0(),
                    rec_shape: RecShape::NonRec,
                }],
            },
        ],
    };

    assert!(
        kernel::add_inductive(&mut env, half_bad).is_err(),
        "HalfBad must be rejected"
    );
    assert!(env.get("HalfBad").is_none(), "HalfBad leaked into env");
    assert!(
        env.get("HalfBad.good").is_none(),
        "HalfBad.good leaked into env after ctor #1 failed!"
    );
    assert_eq!(env.len(), before_len);
    assert_eq!(env.names(), before_names.as_slice());
}

/// 6. Direct white-box attack: forged `RecShape` on raw `InductiveDecl` MUST be rejected!
#[test]
fn whitebox_reject_forged_rec_shape() {
    let mut env = env_with_nat_and_bool();

    // Attack A: claim a recursive field is `NonRec`
    let forged_a = InductiveDecl {
        name: "FakeNat".to_string(),
        univ_params: vec![],
        params: vec![],
        sort: Sort::type0(),
        ctors: vec![CtorDecl {
            name: "FakeNat.succ".to_string(),
            fields: vec![FieldDecl {
                name: "n".to_string(),
                ty: Term::cnst("FakeNat", vec![]),
                sort: Sort::type0(),
                rec_shape: RecShape::NonRec, // FORGED!
            }],
        }],
    };
    assert!(
        kernel::add_inductive(&mut env, forged_a).is_err(),
        "forged NonRec on recursive field MUST be rejected"
    );

    // Attack B: claim a non-recursive field is `Rec`
    let forged_b = InductiveDecl {
        name: "FakeBox".to_string(),
        univ_params: vec![],
        params: vec![],
        sort: Sort::type0(),
        ctors: vec![CtorDecl {
            name: "FakeBox.mk".to_string(),
            fields: vec![FieldDecl {
                name: "n".to_string(),
                ty: Term::cnst("Nat", vec![]),
                sort: Sort::type0(),
                rec_shape: RecShape::Rec(vec![]), // FORGED!
            }],
        }],
    };
    assert!(
        kernel::add_inductive(&mut env, forged_b).is_err(),
        "forged Rec on non-recursive field MUST be rejected"
    );
}

/// 7. Direct white-box attack: forged `ty_sort = SProp` on `ObsEq` over `Nat` MUST be rejected!
///    (If accepted, `0 ~[Nat] 1` would wrongly reduce to `⊤_s`!)
#[test]
fn whitebox_reject_forged_obseq_sprop_tag() {
    let mut env = env_with_nat_and_bool();
    let nat = Term::cnst("Nat", vec![]);
    let zero = Term::cnst("Nat.zero", vec![]);
    let one = Term::app(Term::cnst("Nat.succ", vec![]), zero.clone());

    let forged_eq = Rc::new(Term::ObsEq {
        ty_sort: Sort::SProp, // FORGED! Nat lives in Type 0, NOT SProp!
        ty: nat,
        lhs: zero,
        rhs: one,
    });
    let res = kernel::add_def(
        &mut env,
        "forged_zero_eq_one".to_string(),
        vec![],
        forged_eq,
        Rc::new(Term::TtS),
        true,
        false,
    );
    assert!(
        res.is_err(),
        "forging `ty_sort: SProp` on `Nat` ObsEq MUST be rejected by kernel"
    );
}

/// 8. Strict bounds checking: out-of-scope de Bruijn index in `eval` MUST return `Err` (zero panic!).
#[test]
fn whitebox_strict_eval_oob_returns_err() {
    let env = Environment::new();
    let err = nbe::eval(&env, &[], &Term::var(5)).expect_err("OOB de Bruijn index must return Err");
    assert!(
        err.0.contains("out of scope"),
        "unexpected error: {}",
        err.0
    );
}

/// 9. Strict bounds checking: out-of-scope de Bruijn level in `quote` MUST return `Err` (zero panic!).
#[test]
fn whitebox_strict_quote_oob_returns_err() {
    let env = Environment::new();
    let err = nbe::quote(&env, 1, &Val::Neutral(Rc::new(Neutral::Var(5))))
        .expect_err("OOB de Bruijn level must return Err");
    assert!(
        err.0.contains("out of scope"),
        "unexpected error: {}",
        err.0
    );
}

/// 10. One-sided η-conversion guard: comparing a lambda against a non-callable canonical value
///     (e.g., `Nat`, `Nat.zero`) MUST return `Ok(false)` and NEVER panic!
#[test]
fn whitebox_one_sided_eta_non_callable_no_panic() {
    let env = env_with_nat_and_bool();
    let nat = Term::cnst("Nat", vec![]);
    let lam = Term::lam("x", nat.clone(), Term::var(0));
    let zero = Term::cnst("Nat.zero", vec![]);

    let lam_v = nbe::eval(&env, &[], &lam).unwrap();
    let nat_v = nbe::eval(&env, &[], &nat).unwrap();
    let zero_v = nbe::eval(&env, &[], &zero).unwrap();

    assert_eq!(
        nbe::conv_val(&env, 0, &[], &lam_v, &nat_v, false).unwrap(),
        false
    );
    assert_eq!(
        nbe::conv_val(&env, 0, &[], &nat_v, &lam_v, false).unwrap(),
        false
    );
    assert_eq!(
        nbe::conv_val(&env, 0, &[], &lam_v, &zero_v, false).unwrap(),
        false
    );
    assert_eq!(
        nbe::conv_val(&env, 0, &[], &zero_v, &lam_v, false).unwrap(),
        false
    );

    let mut ctx = LocalCtx::new();
    assert!(
        kernel::check(&env, &mut ctx, &lam, &nat_v).is_err(),
        "checking a lambda against Nat must cleanly return Err"
    );
}

/// 11. `Neutral::QuotRec` `SProp` proof-irrelevance symmetry:
///     When `motive_sort` is `SProp`, two `Neutral::QuotRec` nodes with identical quotient, motive,
///     and scrutinee MUST be definitionally equal even if their `on_mk` proofs differ syntactically!
///     When `motive_sort` is `Type 0`, differing `on_mk` functions MUST remain unequal.
#[test]
fn whitebox_quotrec_sprop_neutral_symmetry() {
    let env = env_with_nat_and_bool();
    let nat = Term::cnst("Nat", vec![]);
    let rel = Term::lam("_", nat.clone(), Term::lam("_", nat.clone(), Rc::new(Term::UnitS)));
    let equiv = Rc::new(Term::Pair {
        fst: Term::lam("_", nat.clone(), Rc::new(Term::TtS)),
        snd: Rc::new(Term::Pair {
            fst: Term::lam(
                "_",
                nat.clone(),
                Term::lam(
                    "_",
                    nat.clone(),
                    Term::lam("_", Rc::new(Term::UnitS), Rc::new(Term::TtS)),
                ),
            ),
            snd: Term::lam(
                "_",
                nat.clone(),
                Term::lam(
                    "_",
                    nat.clone(),
                    Term::lam(
                        "_",
                        nat.clone(),
                        Term::lam(
                            "_",
                            Rc::new(Term::UnitS),
                            Term::lam("_", Rc::new(Term::UnitS), Rc::new(Term::TtS)),
                        ),
                    ),
                ),
            ),
            sigma_ty: Rc::new(Term::UnitS),
        }),
        sigma_ty: Rc::new(Term::UnitS),
    });
    let quot = Rc::new(Term::Quot {
        level: Level::zero(),
        ty: nat.clone(),
        rel: rel.clone(),
        equiv: equiv.clone(),
    });

    let mut ctx = LocalCtx::new();
    ctx.push("P".to_string(), Rc::new(Val::Sort(Sort::SProp)));
    ctx.push("h1".to_string(), Val::var(0));
    ctx.push("h2".to_string(), Val::var(0));
    ctx.push("q".to_string(), nbe::eval(&env, &[], &quot).unwrap());

    // Two `QuotRec` into `SProp` with differing `on_mk` (`fun _ => h1` vs `fun _ => h2`)
    let qrec_sprop_1 = Rc::new(Term::QuotRec {
        level: Level::zero(),
        ty: nat.clone(),
        rel: rel.clone(),
        equiv: equiv.clone(),
        motive_sort: Sort::SProp,
        motive: Term::lam("_", quot.clone(), Term::var(4)), // P
        on_mk: Term::lam("_", nat.clone(), Term::var(3)),  // h1
        resp: Term::lam(
            "_",
            nat.clone(),
            Term::lam("_", nat.clone(), Term::lam("_", Rc::new(Term::UnitS), Rc::new(Term::TtS))),
        ),
        scrut: Term::var(0), // q
    });
    let qrec_sprop_2 = Rc::new(Term::QuotRec {
        level: Level::zero(),
        ty: nat.clone(),
        rel: rel.clone(),
        equiv: equiv.clone(),
        motive_sort: Sort::SProp,
        motive: Term::lam("_", quot.clone(), Term::var(4)), // P
        on_mk: Term::lam("_", nat.clone(), Term::var(2)),  // h2 (different proof!)
        resp: Term::lam(
            "_",
            nat.clone(),
            Term::lam("_", nat.clone(), Term::lam("_", Rc::new(Term::UnitS), Rc::new(Term::TtS))),
        ),
        scrut: Term::var(0), // q
    });
    let v1 = nbe::eval(&env, &ctx.vals, &qrec_sprop_1).unwrap();
    let v2 = nbe::eval(&env, &ctx.vals, &qrec_sprop_2).unwrap();
    assert!(
        nbe::conv_val(&env, ctx.lvl(), &ctx.types, &v1, &v2, false).unwrap(),
        "Neutral::QuotRec into SProp must treat differing `on_mk` proofs as equal (proof irrelevance)"
    );

    // Counter-check: `QuotRec` into `Type 0` with differing `on_mk` (`0` vs `1`) MUST be unequal!
    let qrec_type_1 = Rc::new(Term::QuotRec {
        level: Level::zero(),
        ty: nat.clone(),
        rel: rel.clone(),
        equiv: equiv.clone(),
        motive_sort: Sort::type0(),
        motive: Term::lam("_", quot.clone(), nat.clone()),
        on_mk: Term::lam("_", nat.clone(), Term::cnst("Nat.zero", vec![])),
        resp: Term::lam(
            "_",
            nat.clone(),
            Term::lam("_", nat.clone(), Term::lam("_", Rc::new(Term::UnitS), Rc::new(Term::TtS))),
        ),
        scrut: Term::var(0),
    });
    let qrec_type_2 = Rc::new(Term::QuotRec {
        level: Level::zero(),
        ty: nat.clone(),
        rel,
        equiv,
        motive_sort: Sort::type0(),
        motive: Term::lam("_", quot, nat.clone()),
        on_mk: Term::lam(
            "_",
            nat,
            Term::app(Term::cnst("Nat.succ", vec![]), Term::cnst("Nat.zero", vec![])),
        ),
        resp: Term::lam(
            "_",
            Term::cnst("Nat", vec![]),
            Term::lam(
                "_",
                Term::cnst("Nat", vec![]),
                Term::lam("_", Rc::new(Term::UnitS), Rc::new(Term::TtS)),
            ),
        ),
        scrut: Term::var(0),
    });
    let vt1 = nbe::eval(&env, &ctx.vals, &qrec_type_1).unwrap();
    let vt2 = nbe::eval(&env, &ctx.vals, &qrec_type_2).unwrap();
    assert!(
        !nbe::conv_val(&env, ctx.lvl(), &ctx.types, &vt1, &vt2, false).unwrap(),
        "Neutral::QuotRec into Type 0 with different `on_mk` must NOT be equal"
    );
}

/// 12. Explicit `Fuel` budget exhaustion:
///     Running NbE or kernel checking with an insufficient fuel budget MUST cleanly return
///     `Err(KernelError)` containing `"fuel exhausted"` instead of panicking or hanging.
#[test]
fn whitebox_fuel_exhaustion_returns_err() {
    let mut env = env_with_nat_and_bool();
    let nat = Term::cnst("Nat", vec![]);
    let mut ten = Term::cnst("Nat.zero", vec![]);
    for _ in 0..10 {
        ten = Term::app(Term::cnst("Nat.succ", vec![]), ten);
    }

    // 12a. Direct NbE fuel exhaustion
    let mut tiny_fuel = Fuel::new(3);
    let err = nbe::eval_with_fuel(&env, &[], &ten, &mut tiny_fuel)
        .expect_err("evaluating 10 successors with fuel=3 must return fuel exhausted error");
    assert!(
        err.0.contains("fuel exhausted"),
        "unexpected error: {}",
        err.0
    );

    // 12b. Kernel `add_def_with_fuel` exhaustion vs normal budget
    let err2 = kernel::add_def_with_fuel(
        &mut env,
        "ten".to_string(),
        vec![],
        nat.clone(),
        ten.clone(),
        false,
        false,
        5,
    )
    .expect_err("add_def_with_fuel with fuel=5 must fail cleanly");
    assert!(
        err2.0.contains("fuel exhausted"),
        "unexpected error: {}",
        err2.0
    );
    assert!(
        env.get("ten").is_none(),
        "failed add_def_with_fuel must not pollute environment"
    );

    // With normal budget, it succeeds cleanly!
    kernel::add_def(&mut env, "ten".to_string(), vec![], nat, ten, false, false)
        .expect("add_def with default fuel should succeed");

    // 12c. `add_axiom_with_fuel` and `add_inductive_with_fuel` symmetry
    let ax_ty = Term::pi(
        "x",
        Sort::type0(),
        Sort::type0(),
        Term::cnst("Nat", vec![]),
        Term::cnst("Nat", vec![]),
    );
    let err_ax = kernel::add_axiom_with_fuel(&mut env, "tiny_ax".to_string(), vec![], ax_ty.clone(), false, 0)
        .expect_err("add_axiom_with_fuel with fuel=0 must fail cleanly");
    assert!(err_ax.0.contains("fuel exhausted"), "unexpected error: {}", err_ax.0);
    assert!(env.get("tiny_ax").is_none());

    let unit_ind = InductiveDecl {
        name: "TinyUnit".to_string(),
        univ_params: vec![],
        params: vec![ParamDecl {
            name: "n".to_string(),
            ty: Term::cnst("Nat", vec![]),
            sort: Sort::type0(),
        }],
        sort: Sort::type0(),
        ctors: vec![CtorDecl {
            name: "TinyUnit.mk".to_string(),
            fields: vec![],
        }],
    };
    let err_ind = kernel::add_inductive_with_fuel(&mut env, unit_ind.clone(), 0)
        .expect_err("add_inductive_with_fuel with fuel=0 must fail cleanly");
    assert!(err_ind.0.contains("fuel exhausted"), "unexpected error: {}", err_ind.0);
    assert!(env.get("TinyUnit").is_none());
    kernel::add_inductive_with_fuel(&mut env, unit_ind, nbe::DEFAULT_FUEL)
        .expect("add_inductive_with_fuel with default fuel should succeed");
}

/// 13. Malformed hand-crafted `Val`s (`Val::Ctor` field count mismatch, `Val::PartialCtor` bad `n_params`,
///     `Val::Ind` mismatched parameter count in `ObsEq`) MUST NEVER panic!
#[test]
fn whitebox_malformed_vals_never_panic() {
    let env = env_with_nat_and_bool();
    let zero = nbe::eval(&env, &[], &Term::cnst("Nat.zero", vec![])).unwrap();

    // 13a. `Val::Ctor` claiming to be `Nat.succ` (1 field) with 0 fields
    let bad_ctor = Rc::new(Val::Ctor {
        ind_name: "Nat".to_string(),
        ctor_idx: 1, // Nat.succ expects 1 field!
        levels: vec![],
        params: vec![],
        fields: vec![], // malformed: 0 fields
    });
    assert_eq!(
        nbe::conv_val(&env, 0, &[], &bad_ctor, &bad_ctor, false).unwrap(),
        false,
        "malformed Val::Ctor with wrong field count must return Ok(false), not panic"
    );

    // 13b. `Val::PartialCtor` with `n_params > total_arity`
    let bad_pctor = Rc::new(Val::PartialCtor {
        ind_name: "Nat".to_string(),
        ctor_idx: 1,
        levels: vec![],
        n_params: 5,
        total_arity: 1,
        args: vec![],
    });
    assert!(
        nbe::apply(&env, bad_pctor, zero.clone()).is_err(),
        "malformed PartialCtor with n_params > total_arity must return Err, not panic"
    );

    // 13c. `Val::Ind` with mismatched parameter counts in `ObsEq`
    let ind_a = Rc::new(Val::Ind {
        name: "Unregistered".to_string(),
        levels: vec![],
        params: vec![zero],
    });
    let ind_b = Rc::new(Val::Ind {
        name: "Unregistered".to_string(),
        levels: vec![],
        params: vec![],
    });
    let eq_v = nbe::eval_obs_eq(
        &env,
        &Sort::Type(Level::one()),
        Rc::new(Val::Sort(Sort::type0())),
        ind_a,
        ind_b,
    )
    .unwrap();
    assert!(
        matches!(eq_v.as_ref(), Val::EmptyS),
        "Ind values with different parameter lengths must reduce to EmptyS"
    );
}

/// 14. Universe-polymorphic parameterless inductive `cast` level guard:
///     In an open context with `h : PUnit.{0} ~[Type 1] PUnit.{1}`, casting `PUnit.star.{0}`
///     MUST stay neutral (`Neutral::Cast`), NEVER reducing to `PUnit.star.{0}` (which has the wrong
///     universe level and would break Subject Reduction), while same-level cast reduces to identity!
#[test]
fn whitebox_cast_poly_parameterless_inductive_level_guard() {
    let mut env = env_with_nat_and_bool();
    let punit = InductiveDecl {
        name: "PUnit".to_string(),
        univ_params: vec!["u".to_string()],
        params: vec![],
        sort: Sort::Type(Level::param("u")),
        ctors: vec![CtorDecl {
            name: "PUnit.star".to_string(),
            fields: vec![],
        }],
    };
    kernel::add_inductive(&mut env, punit).expect("PUnit.{u} should register");

    let punit0 = Term::cnst("PUnit", vec![Level::zero()]);
    let punit1 = Term::cnst("PUnit", vec![Level::one()]);
    let star0 = Term::cnst("PUnit.star", vec![Level::zero()]);

    // Open context with `h : PUnit.{0} ~[Type 1] PUnit.{1}` (which evaluates to `EmptyS`)
    let eq_ty = Rc::new(Term::ObsEq {
        ty_sort: Sort::Type(Level::from_usize(2)),
        ty: Term::sort(Sort::Type(Level::one())),
        lhs: punit0.clone(),
        rhs: punit1.clone(),
    });
    let eq_ty_v = nbe::eval(&env, &[], &eq_ty).unwrap();
    assert!(matches!(eq_ty_v.as_ref(), Val::EmptyS));

    let mut ctx = LocalCtx::new();
    ctx.push("h".to_string(), eq_ty_v);

    // Cross-level cast MUST stay stuck as `Neutral::Cast`, preserving Subject Reduction!
    let cross_cast = Rc::new(Term::Cast {
        level: Level::one(),
        from: punit0.clone(),
        to: punit1.clone(),
        eq: Term::var(0),
        val: star0.clone(),
    });
    let inferred = kernel::synth(&env, &mut ctx, &cross_cast)
        .expect("cross-level cast under open EmptyS context is well-typed");
    let punit1_v = nbe::eval(&env, &[], &punit1).unwrap();
    assert!(nbe::conv_val(&env, ctx.lvl(), &ctx.types, &inferred, &punit1_v, false).unwrap());

    let reduced = nbe::eval(&env, &ctx.vals, &cross_cast).unwrap();
    assert!(
        matches!(reduced.as_ref(), Val::Neutral(n) if matches!(n.as_ref(), Neutral::Cast { .. })),
        "cross-level cast on PUnit.{{0}} -> PUnit.{{1}} MUST stay Neutral::Cast, got {reduced:?}"
    );

    // Same-level cast `PUnit.{0} -> PUnit.{0}` still computes to `PUnit.star.{0}`!
    let same_cast = Rc::new(Term::Cast {
        level: Level::zero(),
        from: punit0.clone(),
        to: punit0,
        eq: Rc::new(Term::TtS),
        val: star0,
    });
    let same_reduced = nbe::eval(&env, &[], &same_cast).unwrap();
    assert!(
        matches!(
            same_reduced.as_ref(),
            Val::Ctor { ind_name, ctor_idx: 0, levels, .. }
            if ind_name == "PUnit" && levels == &[Level::zero()]
        ),
        "same-level cast on PUnit.{{0}} should reduce to PUnit.star.{{0}}"
    );
}

/// 15. P0 Regression (direct kernel): `Type 0 ~[Type (u+1)] Type u` MUST stay neutral (NOT `EmptyS`),
///     blocking the axiom-free proof of `False` via universe instantiation `u := 0`!
#[test]
fn whitebox_p0_universe_poly_sort_obseq_blocks_false() {
    let mut env = Environment::new();
    let u = Level::param("u");
    let u1 = Level::succ(u.clone());
    let u2 = Level::succ(u1.clone());

    // `Type 0 ~[Type (u+1)] Type u` MUST stay Neutral::ObsEq
    let eq_ambig = Rc::new(Term::ObsEq {
        ty_sort: Sort::Type(u2.clone()),
        ty: Term::sort(Sort::Type(u1.clone())),
        lhs: Term::sort(Sort::type0()),
        rhs: Term::sort(Sort::Type(u.clone())),
    });
    let eq_val = nbe::eval(&env, &[], &eq_ambig).unwrap();
    assert!(
        matches!(eq_val.as_ref(), Val::Neutral(n) if matches!(n.as_ref(), Neutral::ObsEq { .. })),
        "Type 0 ~ Type u must stay Neutral::ObsEq, got {eq_val:?}"
    );

    // Direct kernel attempt: `theorem bad.{u} (h : Type 0 ~[Type (u+1)] Type u) : ⊥_s := h`
    let bad_ty = Term::pi(
        "h",
        Sort::SProp,
        Sort::SProp,
        eq_ambig,
        Rc::new(Term::EmptyS),
    );
    let bad_body = Term::lam(
        "h",
        Rc::new(Term::ObsEq {
            ty_sort: Sort::Type(u2.clone()),
            ty: Term::sort(Sort::Type(u1.clone())),
            lhs: Term::sort(Sort::type0()),
            rhs: Term::sort(Sort::Type(u.clone())),
        }),
        Term::var(0),
    );
    assert!(
        kernel::add_def(
            &mut env,
            "bad".to_string(),
            vec!["u".to_string()],
            bad_ty,
            bad_body,
            true,
            false,
        )
        .is_err(),
        "P0 soundness bug: kernel MUST reject `bad.{{u}} : (Type 0 ~ Type u) -> False`"
    );

    // Meanwhile, provably disjoint levels (`Type u ~ Type (u+1)` and `Type 0 ~ Type (u+1)`) STILL reduce to EmptyS!
    assert_eq!(Level::decide_eq(&u, &u1), LevelEq::Disjoint);
    assert_eq!(Level::decide_eq(&Level::zero(), &u1), LevelEq::Disjoint);
    assert_eq!(Level::decide_eq(&Level::zero(), &u), LevelEq::Unknown);
    assert_eq!(Level::decide_eq(&u, &u), LevelEq::Equal);

    let eq_disjoint = Rc::new(Term::ObsEq {
        ty_sort: Sort::Type(Level::succ(u2.clone())),
        ty: Term::sort(Sort::Type(u2)),
        lhs: Term::sort(Sort::Type(u)),
        rhs: Term::sort(Sort::Type(u1)),
    });
    assert!(matches!(
        nbe::eval(&env, &[], &eq_disjoint).unwrap().as_ref(),
        Val::EmptyS
    ));
}

/// 16. P0 Regression (direct kernel): `X.{u} ~[Type 0] X.{0}` MUST stay neutral (NOT `EmptyS`),
///     blocking the polymorphic inductive proof of `False` via `u := 0`!
#[test]
fn whitebox_p0_universe_poly_ind_obseq_blocks_false() {
    let mut env = Environment::new();
    let x_ind = InductiveDecl {
        name: "X".to_string(),
        univ_params: vec!["u".to_string()],
        params: vec![],
        sort: Sort::type0(),
        ctors: vec![CtorDecl {
            name: "X.mk".to_string(),
            fields: vec![],
        }],
    };
    kernel::add_inductive(&mut env, x_ind).expect("X.{u} should register");

    let u = Level::param("u");
    let x_u = Term::cnst("X", vec![u.clone()]);
    let x_0 = Term::cnst("X", vec![Level::zero()]);
    let x_u1 = Term::cnst("X", vec![Level::succ(u)]);

    let eq_ambig = Rc::new(Term::ObsEq {
        ty_sort: Sort::Type(Level::one()),
        ty: Term::sort(Sort::type0()),
        lhs: x_u.clone(),
        rhs: x_0,
    });
    let eq_val = nbe::eval(&env, &[], &eq_ambig).unwrap();
    assert!(
        matches!(eq_val.as_ref(), Val::Neutral(n) if matches!(n.as_ref(), Neutral::ObsEq { .. })),
        "X.{{u}} ~ X.{{0}} must stay Neutral::ObsEq, got {eq_val:?}"
    );

    let bad_ty = Term::pi(
        "h",
        Sort::SProp,
        Sort::SProp,
        eq_ambig.clone(),
        Rc::new(Term::EmptyS),
    );
    let bad_body = Term::lam("h", eq_ambig, Term::var(0));
    assert!(
        kernel::add_def(
            &mut env,
            "bad_ind".to_string(),
            vec!["u".to_string()],
            bad_ty,
            bad_body,
            true,
            false,
        )
        .is_err(),
        "P0 soundness bug: kernel MUST reject `bad_ind.{{u}} : (X.{{u}} ~ X.{{0}}) -> False`"
    );

    // Provably disjoint universe instantiation `X.{u} ~ X.{u+1}` still reduces to `EmptyS`!
    let eq_disjoint = Rc::new(Term::ObsEq {
        ty_sort: Sort::Type(Level::one()),
        ty: Term::sort(Sort::type0()),
        lhs: x_u,
        rhs: x_u1,
    });
    assert!(matches!(
        nbe::eval(&env, &[], &eq_disjoint).unwrap().as_ref(),
        Val::EmptyS
    ));
}

/// 17. P2 Regression: `Level`'s `Hash` implementation MUST satisfy `a == b => hash(a) == hash(b)`.
#[test]
fn whitebox_level_hash_consistent_with_eq() {
    fn hash_of(l: &Level) -> u64 {
        let mut h = DefaultHasher::new();
        l.hash(&mut h);
        h.finish()
    }

    let u = Level::param("u");
    let v = Level::param("v");
    let u1 = Level::succ(u.clone());
    let u3 = Level::succ(Level::succ(u1.clone()));

    let pairs = vec![
        (u1.clone(), Rc::new(Level::Max(Level::one(), u1.clone()))),
        (u.clone(), Rc::new(Level::Max(Level::zero(), u.clone()))),
        (u3.clone(), Rc::new(Level::Max(Level::from_usize(2), u3))),
        (
            Rc::new(Level::Max(u.clone(), v.clone())),
            Rc::new(Level::Max(v, u)),
        ),
    ];
    for (a, b) in pairs {
        assert_eq!(a, b, "expected algebraic equality between {a:?} and {b:?}");
        assert_eq!(
            hash_of(&a),
            hash_of(&b),
            "Hash/Eq contract violated for {a:?} and {b:?}"
        );
    }
}

/// 18. Metatheoretic Property Test:
///     Verify Universe Substitution Preservation (`Γ[σ] ⊢ t[σ] : T[σ]`) and
///     Subject Reduction (`Γ ⊢ quote(eval(t)) : T`) across polymorphic terms and level substitutions!
#[test]
fn whitebox_metatheory_universe_substitution_and_subject_reduction() {
    let env = env_with_nat_and_bool();
    let u = Level::param("u");
    let v = Level::param("v");
    let nat = Term::cnst("Nat", vec![]);

    // Polymorphic terms to test under all substitutions `(u, v) ∈ {0, 1, 2}²`:
    // 1. Polymorphic identity: `λ (A : Type u) (x : A), x`
    let poly_id_ty = Term::pi(
        "A",
        Sort::Type(Level::succ(u.clone())),
        Sort::Type(u.clone()),
        Term::sort(Sort::Type(u.clone())),
        Term::pi("x", Sort::Type(u.clone()), Sort::Type(u.clone()), Term::var(0), Term::var(1)),
    );
    let poly_id = Term::lam(
        "A",
        Term::sort(Sort::Type(u.clone())),
        Term::lam("x", Term::var(0), Term::var(0)),
    );

    // 2. Polymorphic cast_refl: `λ (A : Type u) (x : A), cast_refl A refl x`
    let poly_cast_refl = Term::lam(
        "A",
        Term::sort(Sort::Type(u.clone())),
        Term::lam(
            "x",
            Term::var(0),
            Rc::new(Term::CastRefl {
                level: u.clone(),
                ty: Term::var(1),
                eq: Rc::new(Term::Refl {
                    ty_sort: Sort::Type(Level::succ(u.clone())),
                    ty: Term::sort(Sort::Type(u.clone())),
                    val: Term::var(1),
                }),
                val: Term::var(0),
            }),
        ),
    );

    // 3. Polymorphic Pi cast: `cast (Nat -> Nat) (Nat -> Nat) refl (fun n => Nat.succ n)` at level `max(u, v)`
    let uv = Level::max(u.clone(), v.clone());
    let fn_ty = Term::pi("_", Sort::Type(u.clone()), Sort::Type(v.clone()), nat.clone(), nat.clone());
    let succ_fn = Term::lam("n", nat.clone(), Term::app(Term::cnst("Nat.succ", vec![]), Term::var(0)));
    let poly_cast_fn = Rc::new(Term::Cast {
        level: uv.clone(),
        from: fn_ty.clone(),
        to: fn_ty.clone(),
        eq: Rc::new(Term::Refl {
            ty_sort: Sort::Type(Level::succ(uv.clone())),
            ty: Term::sort(Sort::Type(uv)),
            val: fn_ty.clone(),
        }),
        val: succ_fn,
    });

    // 4. Polymorphic sort ObsEq reflexivity: `refl : Type u ~[Type (u+1)] Type u`
    let poly_sort_refl = Rc::new(Term::Refl {
        ty_sort: Sort::Type(Level::succ(Level::succ(u.clone()))),
        ty: Term::sort(Sort::Type(Level::succ(u.clone()))),
        val: Term::sort(Sort::Type(u.clone())),
    });

    let terms = vec![poly_id, poly_cast_refl, poly_cast_fn, poly_sort_refl];

    for term in &terms {
        // Check well-typedness & Subject Reduction polymorphically
        let mut ctx = LocalCtx::new();
        let ty_val = kernel::synth(&env, &mut ctx, term)
            .expect("polymorphic term must typecheck");
        let ty_term = nbe::quote(&env, 0, &ty_val).unwrap();
        let nf = nbe::normalize(&env, term).unwrap();
        let mut ctx_sr = LocalCtx::new();
        kernel::check(&env, &mut ctx_sr, &nf, &ty_val)
            .expect("Subject Reduction failed on polymorphic term");

        // Check Universe Substitution Preservation & Subject Reduction for all (u, v) ∈ {0, 1, 2}²
        for ui in 0..=2 {
            for vi in 0..=2 {
                let mut lmap = BTreeMap::new();
                lmap.insert("u".to_string(), Level::from_usize(ui));
                lmap.insert("v".to_string(), Level::from_usize(vi));

                let inst_term = term.subst_levels(&lmap);
                let inst_ty_term = ty_term.subst_levels(&lmap);
                let inst_ty_val = nbe::eval(&env, &[], &inst_ty_term).unwrap();

                let mut ctx_inst = LocalCtx::new();
                kernel::check(&env, &mut ctx_inst, &inst_term, &inst_ty_val)
                    .expect("Universe Substitution Lemma violated!");

                let inst_nf = nbe::normalize(&env, &inst_term).unwrap();
                let mut ctx_inst_sr = LocalCtx::new();
                kernel::check(&env, &mut ctx_inst_sr, &inst_nf, &inst_ty_val)
                    .expect("Subject Reduction violated after universe instantiation!");
            }
        }
    }
    let _ = poly_id_ty;
}

/// 19. Quot cumulativity: level is covariant (`Quot 0 A R <= Quot 1 A R`),
///     but base type `A` MUST be invariant (`Quot 0 (Type 0) R </= Quot 1 (Type 1) R`)
///     to preserve Subject Reduction of `QuotRec`!
#[test]
fn whitebox_quot_base_type_invariant_level_covariant() {
    let env = Environment::new();
    let rel = Rc::new(Val::Lam {
        name: "x".to_string(),
        dom: Rc::new(Val::Sort(Sort::type0())),
        body: nbe::Closure::Const(Rc::new(Val::Lam {
            name: "y".to_string(),
            dom: Rc::new(Val::Sort(Sort::type0())),
            body: nbe::Closure::Const(Rc::new(Val::UnitS)),
        })),
    });
    let eqv = Rc::new(Val::TtS);

    let q_t0_l1 = Val::Quot {
        level: Level::from_usize(1),
        ty: Rc::new(Val::Sort(Sort::type0())),
        rel: rel.clone(),
        equiv: eqv.clone(),
    };
    let q_t0_l2 = Val::Quot {
        level: Level::from_usize(2),
        ty: Rc::new(Val::Sort(Sort::type0())),
        rel: rel.clone(),
        equiv: eqv.clone(),
    };
    let q_t1_l2 = Val::Quot {
        level: Level::from_usize(2),
        ty: Rc::new(Val::Sort(Sort::Type(Level::from_usize(1)))),
        rel,
        equiv: eqv,
    };

    // Level cumulativity with same base type is allowed:
    assert!(
        nbe::conv_subtype(&env, 0, &[], &q_t0_l1, &q_t0_l2).unwrap(),
        "Quot level cumulativity with identical base type should succeed"
    );
    // Covariant base type MUST be rejected (would break QuotRec Subject Reduction):
    assert!(
        !nbe::conv_subtype(&env, 0, &[], &q_t0_l1, &q_t1_l2).unwrap(),
        "Quot MUST be invariant in its base type (Type 0 vs Type 1 must fail)"
    );
}
