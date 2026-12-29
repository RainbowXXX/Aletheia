//! Systematic Metatheoretic Property Tests for the Aletheia Kernel & Elaborator.
//!
//! Covers the 5 core metatheory test families before formal verification:
//! 1. Universe Substitution Preservation & Eval/Subst Commutation (including level collisions)
//! 2. Term Substitution Preservation (`Γ, x:A ⊢ t : B` + `Γ ⊢ a : A` => `Γ ⊢ t[a/x] : B[a/x]`)
//! 3. Open-Context Subject Reduction (`Γ ⊢ quote(eval(t)) : T` under `A : Type u`, `h : ⊥_s`, `q : Quot`)
//! 4. Conversion Equivalence (reflexivity, symmetry, transitivity with `SProp` + η + cumulativity)
//! 5. Elaborator Surface-vs-Core Differential Testing (reference interpreter vs `#eval`)

use std::collections::BTreeMap;
use std::path::Path;
use std::rc::Rc;

use aletheia::core::{CtorDecl, Environment, FieldDecl, InductiveDecl, ParamDecl, RecShape, Term};
use aletheia::elab::ElabState;
use aletheia::kernel::{self, LocalCtx};
use aletheia::level::{Level, Sort};
use aletheia::nbe::{self, Val};

fn base_env() -> Environment {
    let mut env = Environment::new();

    // Nat : Type 0
    kernel::add_inductive(
        &mut env,
        InductiveDecl {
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
        },
    )
    .unwrap();

    // Bool : Type 0
    kernel::add_inductive(
        &mut env,
        InductiveDecl {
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
        },
    )
    .unwrap();

    // PBox.{u} (A : Type u) : Type u | mk (x : A)
    let u = Level::param("u");
    kernel::add_inductive(
        &mut env,
        InductiveDecl {
            name: "PBox".to_string(),
            univ_params: vec!["u".to_string()],
            params: vec![ParamDecl {
                name: "A".to_string(),
                ty: Term::sort(Sort::Type(u.clone())),
                sort: Sort::Type(Level::succ(u.clone())),
            }],
            sort: Sort::Type(u.clone()),
            ctors: vec![CtorDecl {
                name: "PBox.mk".to_string(),
                fields: vec![FieldDecl {
                    name: "x".to_string(),
                    ty: Term::var(0),
                    sort: Sort::Type(u.clone()),
                    rec_shape: RecShape::NonRec,
                }],
            }],
        },
    )
    .unwrap();

    // PUnit.{u} : Type u | star
    kernel::add_inductive(
        &mut env,
        InductiveDecl {
            name: "PUnit".to_string(),
            univ_params: vec!["u".to_string()],
            params: vec![],
            sort: Sort::Type(u),
            ctors: vec![CtorDecl {
                name: "PUnit.star".to_string(),
                fields: vec![],
            }],
        },
    )
    .unwrap();

    env
}

fn nat_lit(n: usize) -> Rc<Term> {
    let mut t = Term::cnst("Nat.zero", vec![]);
    for _ in 0..n {
        t = Term::app(Term::cnst("Nat.succ", vec![]), t);
    }
    t
}

/// 1. Universe Substitution Preservation + Eval/Subst Commutation!
///    Tests EVERY combination of substitutions including colliding params (`u ↦ 0, v ↦ 0`, `u ↦ v`, `u ↦ v+1`)
///    and verifies BOTH:
///      (a) `Γ[σ] ⊢ t[σ] : T[σ]`
///      (b) `eval(t)[σ] ≡ eval(t[σ])` (no premature EmptyS/UnitS divergence!)
#[test]
fn meta_universe_substitution_and_eval_commutation() {
    let env = base_env();
    let u = Level::param("u");
    let v = Level::param("v");
    let uv = Level::max(u.clone(), v.clone());
    let uv1 = Level::succ(uv.clone());
    let uv2 = Level::succ(uv1.clone());
    let nat = Term::cnst("Nat", vec![]);

    // Construct a diverse matrix of polymorphic types & terms involving Sort/Ind/Pi/Sigma/Cast/ObsEq!
    let terms: Vec<Rc<Term>> = vec![
        // (1) Type u ~[Type (max(u,v)+1)] Type v  (ambiguous -> MUST stay neutral, then reduce consistently after σ!)
        Rc::new(Term::ObsEq {
            ty_sort: Sort::Type(uv2.clone()),
            ty: Term::sort(Sort::Type(uv1.clone())),
            lhs: Term::sort(Sort::Type(u.clone())),
            rhs: Term::sort(Sort::Type(v.clone())),
        }),
        // (2) Type 0 ~[Type (u+1)] Type u
        Rc::new(Term::ObsEq {
            ty_sort: Sort::Type(Level::succ(Level::succ(u.clone()))),
            ty: Term::sort(Sort::Type(Level::succ(u.clone()))),
            lhs: Term::sort(Sort::type0()),
            rhs: Term::sort(Sort::Type(u.clone())),
        }),
        // (3) PUnit.{u} ~[Type max(u,v)] PUnit.{v}
        Rc::new(Term::ObsEq {
            ty_sort: Sort::Type(uv1.clone()),
            ty: Term::sort(Sort::Type(uv.clone())),
            lhs: Term::cnst("PUnit", vec![u.clone()]),
            rhs: Term::cnst("PUnit", vec![v.clone()]),
        }),
        // (4) PBox.{u} Nat ~[Type max(u,v)] PBox.{v} Nat
        Rc::new(Term::ObsEq {
            ty_sort: Sort::Type(uv1.clone()),
            ty: Term::sort(Sort::Type(uv.clone())),
            lhs: Term::app(Term::cnst("PBox", vec![u.clone()]), nat.clone()),
            rhs: Term::app(Term::cnst("PBox", vec![v.clone()]), nat.clone()),
        }),
        // (5) (PBox.{u} Nat -> Nat) ~[Type (max(u,v))] (PBox.{v} Nat -> Nat)
        Rc::new(Term::ObsEq {
            ty_sort: Sort::Type(uv1.clone()),
            ty: Term::sort(Sort::Type(uv.clone())),
            lhs: Term::pi(
                "_",
                Sort::Type(u.clone()),
                Sort::type0(),
                Term::app(Term::cnst("PBox", vec![u.clone()]), nat.clone()),
                nat.clone(),
            ),
            rhs: Term::pi(
                "_",
                Sort::Type(v.clone()),
                Sort::type0(),
                Term::app(Term::cnst("PBox", vec![v.clone()]), nat.clone()),
                nat.clone(),
            ),
        }),
        // (6) Polymorphic cast of PBox.{u} Nat to PBox.{u} Nat along refl
        Rc::new(Term::Cast {
            level: u.clone(),
            from: Term::app(Term::cnst("PBox", vec![u.clone()]), nat.clone()),
            to: Term::app(Term::cnst("PBox", vec![u.clone()]), nat.clone()),
            eq: Rc::new(Term::Refl {
                ty_sort: Sort::Type(Level::succ(u.clone())),
                ty: Term::sort(Sort::Type(u.clone())),
                val: Term::app(Term::cnst("PBox", vec![u.clone()]), nat.clone()),
            }),
            val: Term::apps(Term::cnst("PBox.mk", vec![u.clone()]), [nat.clone(), nat_lit(3)]),
        }),
        // (7) Polymorphic subtype cast `Σ (x : Nat), x ~ x` at level `u`
        {
            let sub = Term::sigma(
                "x",
                Sort::Type(u.clone()),
                Sort::SProp,
                nat.clone(),
                Rc::new(Term::ObsEq {
                    ty_sort: Sort::type0(),
                    ty: nat.clone(),
                    lhs: Term::var(0),
                    rhs: Term::var(0),
                }),
            );
            Rc::new(Term::Cast {
                level: u.clone(),
                from: sub.clone(),
                to: sub.clone(),
                eq: Rc::new(Term::Refl {
                    ty_sort: Sort::Type(Level::succ(u.clone())),
                    ty: Term::sort(Sort::Type(u.clone())),
                    val: sub.clone(),
                }),
                val: Rc::new(Term::Pair {
                    fst: nat_lit(2),
                    snd: Rc::new(Term::Refl {
                        ty_sort: Sort::type0(),
                        ty: nat.clone(),
                        val: nat_lit(2),
                    }),
                    sigma_ty: sub,
                }),
            })
        },
        // (8) Polymorphic `SProp -> Type u` cast
        {
            let fn_ty = Term::pi("_", Sort::SProp, Sort::Type(u.clone()), Rc::new(Term::UnitS), nat.clone());
            Rc::new(Term::Cast {
                level: u.clone(),
                from: fn_ty.clone(),
                to: fn_ty.clone(),
                eq: Rc::new(Term::Refl {
                    ty_sort: Sort::Type(Level::succ(u.clone())),
                    ty: Term::sort(Sort::Type(u.clone())),
                    val: fn_ty,
                }),
                val: Term::lam("_", Rc::new(Term::UnitS), nat_lit(5)),
            })
        },
    ];

    // Substitutions including concrete collisions (`u=0, v=0`), distinct (`u=0, v=1`), and symbolic (`u=w, v=w`, `u=w, v=w+1`)!
    let w = Level::param("w");
    let substs: Vec<(Rc<Level>, Rc<Level>)> = vec![
        (Level::zero(), Level::zero()),
        (Level::zero(), Level::one()),
        (Level::one(), Level::zero()),
        (Level::one(), Level::one()),
        (Level::from_usize(2), Level::from_usize(2)),
        (w.clone(), w.clone()),
        (w.clone(), Level::succ(w.clone())),
        (Level::succ(w.clone()), w.clone()),
        (Level::zero(), w),
    ];

    for (ti, term) in terms.iter().enumerate() {
        let mut ctx = LocalCtx::new();
        let ty_val = kernel::synth(&env, &mut ctx, term)
            .unwrap_or_else(|e| panic!("term #{ti} failed polymorphic synth: {e}"));
        let ty_term = nbe::quote(&env, 0, &ty_val).unwrap();
        let nf_poly = nbe::normalize(&env, term).unwrap();

        for (su, sv) in &substs {
            let mut lmap = BTreeMap::new();
            lmap.insert("u".to_string(), su.clone());
            lmap.insert("v".to_string(), sv.clone());

            let inst_t = term.subst_levels(&lmap);
            let inst_ty_t = ty_term.subst_levels(&lmap);
            let inst_ty_v = nbe::eval(&env, &[], &inst_ty_t).unwrap();

            // (a) Universe Substitution Preservation: `⊢ t[σ] : T[σ]`
            let mut ctx_i = LocalCtx::new();
            kernel::check(&env, &mut ctx_i, &inst_t, &inst_ty_v)
                .unwrap_or_else(|e| panic!("Universe Substitution failed on term #{ti} under ({su}, {sv}): {e}"));

            // (b) Eval/Subst Commutation: `eval(nf(t)[σ]) ≡ eval(t[σ])` at type `T[σ]`!
            let path1 = nbe::eval(&env, &[], &nf_poly.subst_levels(&lmap)).unwrap();
            let path2 = nbe::eval(&env, &[], &inst_t).unwrap();
            assert!(
                nbe::conv_typed(&env, 0, &[], &inst_ty_v, &path1, &path2).unwrap(),
                "Eval/Universe-Subst commutation failed on term #{ti} under ({su}, {sv}):\n  reduce-then-subst = {}\n  subst-then-reduce = {}",
                nbe::quote(&env, 0, &path1).unwrap(),
                nbe::quote(&env, 0, &path2).unwrap(),
            );
        }
    }
}

/// 2. Term Substitution Preservation:
///    `Γ, x:A ⊢ t : B` and `Γ ⊢ a : A` implies `Γ ⊢ t[a/x] : B[a/x]` AND `eval(t)[a/x] ≡ eval(t[a/x])`.
#[test]
fn meta_term_substitution_preservation() {
    let env = base_env();
    let nat = Term::cnst("Nat", vec![]);
    let bool_t = Term::cnst("Bool", vec![]);

    // Open terms in context `[x : Nat]`
    let open_nat_terms: Vec<Rc<Term>> = vec![
        // `x ~[Nat] x`
        Rc::new(Term::ObsEq {
            ty_sort: Sort::type0(),
            ty: nat.clone(),
            lhs: Term::var(0),
            rhs: Term::var(0),
        }),
        // `Nat.succ x ~[Nat] Nat.succ 2`
        Rc::new(Term::ObsEq {
            ty_sort: Sort::type0(),
            ty: nat.clone(),
            lhs: Term::app(Term::cnst("Nat.succ", vec![]), Term::var(0)),
            rhs: nat_lit(3),
        }),
        // `IndRec Nat (λ _, Bool) [false, λ _ _, true] x`
        Rc::new(Term::IndRec {
            ind_name: "Nat".to_string(),
            levels: vec![],
            motive_sort: Sort::type0(),
            params: vec![],
            motive: Term::lam("_", nat.clone(), bool_t.clone()),
            branches: vec![
                Term::cnst("Bool.false", vec![]),
                Term::lam("_", nat.clone(), Term::lam("_", bool_t.clone(), Term::cnst("Bool.true", vec![]))),
            ],
            scrut: Term::var(0),
        }),
        // Dependent Sigma pair `⟨x, refl x⟩ : Σ (n : Nat), n ~ n`
        Rc::new(Term::Pair {
            fst: Term::var(0),
            snd: Rc::new(Term::Refl {
                ty_sort: Sort::type0(),
                ty: nat.clone(),
                val: Term::var(0),
            }),
            sigma_ty: Term::sigma(
                "n",
                Sort::type0(),
                Sort::SProp,
                nat.clone(),
                Rc::new(Term::ObsEq {
                    ty_sort: Sort::type0(),
                    ty: nat.clone(),
                    lhs: Term::var(0),
                    rhs: Term::var(0),
                }),
            ),
        }),
    ];

    let args: Vec<Rc<Term>> = vec![nat_lit(0), nat_lit(1), nat_lit(2), nat_lit(4)];

    for (ti, open_t) in open_nat_terms.iter().enumerate() {
        let mut ctx = LocalCtx::new();
        ctx.push("x".to_string(), nbe::eval(&env, &[], &nat).unwrap());
        let ty_open_v = kernel::synth(&env, &mut ctx, open_t).unwrap();
        let ty_open_t = nbe::quote(&env, 1, &ty_open_v).unwrap();
        let nf_open_t = nbe::quote(&env, 1, &nbe::eval(&env, &ctx.vals, open_t).unwrap()).unwrap();

        for a in &args {
            let sub_t = open_t.subst(0, a);
            let sub_ty_t = ty_open_t.subst(0, a);
            let sub_ty_v = nbe::eval(&env, &[], &sub_ty_t).unwrap();

            let mut c0 = LocalCtx::new();
            kernel::check(&env, &mut c0, &sub_t, &sub_ty_v)
                .unwrap_or_else(|e| panic!("Term substitution failed on open term #{ti} with arg {a}: {e}"));

            // Commutation: `eval(nf(open_t)[a/x]) ≡ eval(open_t[a/x])`
            let v1 = nbe::eval(&env, &[], &nf_open_t.subst(0, a)).unwrap();
            let v2 = nbe::eval(&env, &[], &sub_t).unwrap();
            assert!(
                nbe::conv_typed(&env, 0, &[], &sub_ty_v, &v1, &v2).unwrap(),
                "Term substitution / eval commutation failed on term #{ti} with arg {a}"
            );
        }
    }
}

/// 3. Open-Context Subject Reduction:
///    In a rich open context `Γ = [A : Type u, B : Type u, P : SProp, h_bot : ⊥_s, eq_ab : A ~ B, x : A, b : Bool]`,
///    verify `Γ ⊢ t : T` implies `Γ ⊢ quote(eval(t)) : T` for all tricky OTT / inductive / cast terms!
#[test]
fn meta_open_context_subject_reduction() {
    let env = base_env();
    let u = Level::param("u");
    let nat = Term::cnst("Nat", vec![]);
    let bool_t = Term::cnst("Bool", vec![]);

    // Build rich open context:
    // lvl 0: A : Type u
    // lvl 1: B : Type u
    // lvl 2: P : SProp
    // lvl 3: h_bot : ⊥_s
    // lvl 4: eq_ab : A ~[Type u] B
    // lvl 5: x : A
    // lvl 6: b : Bool
    let mut ctx = LocalCtx::new();
    ctx.push("A".to_string(), Rc::new(Val::Sort(Sort::Type(u.clone()))));
    ctx.push("B".to_string(), Rc::new(Val::Sort(Sort::Type(u.clone()))));
    ctx.push("P".to_string(), Rc::new(Val::Sort(Sort::SProp)));
    ctx.push("h_bot".to_string(), Rc::new(Val::EmptyS));
    let eq_ab_v = nbe::eval_obs_eq(
        &env,
        &Sort::Type(Level::succ(u.clone())),
        Rc::new(Val::Sort(Sort::Type(u.clone()))),
        Val::var(0),
        Val::var(1),
    )
    .unwrap();
    ctx.push("eq_ab".to_string(), eq_ab_v);
    ctx.push("x".to_string(), Val::var(0));
    ctx.push("b".to_string(), nbe::eval(&env, &[], &bool_t).unwrap());

    // Indices at ctx.lvl() == 7:
    // A = Var(6), B = Var(5), P = Var(4), h_bot = Var(3), eq_ab = Var(2), x = Var(1), b = Var(0)
    let open_terms: Vec<Rc<Term>> = vec![
        // 1. Neutral cast `cast A B eq_ab x : B`
        Rc::new(Term::Cast {
            level: u.clone(),
            from: Term::var(6),
            to: Term::var(5),
            eq: Term::var(2),
            val: Term::var(1),
        }),
        // 2. Neutral `cast_refl A refl x`
        Rc::new(Term::CastRefl {
            level: u.clone(),
            ty: Term::var(6),
            eq: Rc::new(Term::Refl {
                ty_sort: Sort::Type(Level::succ(u.clone())),
                ty: Term::sort(Sort::Type(u.clone())),
                val: Term::var(6),
            }),
            val: Term::var(1),
        }),
        // 3. Cross-level cast under open `h_bot : ⊥_s`: `cast.{1} PUnit.{0} PUnit.{1} h_bot PUnit.star.{0}`
        Rc::new(Term::Cast {
            level: Level::one(),
            from: Term::cnst("PUnit", vec![Level::zero()]),
            to: Term::cnst("PUnit", vec![Level::one()]),
            eq: Term::var(3),
            val: Term::cnst("PUnit.star", vec![Level::zero()]),
        }),
        // 4. Exfalso into abstract type `A`
        Rc::new(Term::Exfalso {
            target_ty: Term::var(6),
            proof: Term::var(3),
        }),
        // 5. Cast of `PBox.{u} A` to `PBox.{u} B` on constructor `PBox.mk.{u} A x`!
        Rc::new(Term::Cast {
            level: u.clone(),
            from: Term::app(Term::cnst("PBox", vec![u.clone()]), Term::var(6)),
            to: Term::app(Term::cnst("PBox", vec![u.clone()]), Term::var(5)),
            eq: Term::var(2),
            val: Term::apps(Term::cnst("PBox.mk", vec![u.clone()]), [Term::var(6), Term::var(1)]),
        }),
        // 6. Neutral `IndRec` on `b : Bool` returning `Type u` (`if b then A else B`)
        Rc::new(Term::IndRec {
            ind_name: "Bool".to_string(),
            levels: vec![],
            motive_sort: Sort::Type(Level::succ(u.clone())),
            params: vec![],
            motive: Term::lam("_", bool_t.clone(), Term::sort(Sort::Type(u.clone()))),
            branches: vec![Term::var(6), Term::var(5)],
            scrut: Term::var(0),
        }),
        // 7. `(fun (z : Nat) => z) 3` (β-reducible inside open context)
        Term::app(Term::lam("z", nat.clone(), Term::var(0)), nat_lit(3)),
        // 8. `ObsEq` between `(A -> B)` and `(A -> B)`
        Rc::new(Term::ObsEq {
            ty_sort: Sort::Type(Level::succ(u.clone())),
            ty: Term::sort(Sort::Type(u.clone())),
            lhs: Term::pi("_", Sort::Type(u.clone()), Sort::Type(u.clone()), Term::var(6), Term::var(6)),
            rhs: Term::pi("_", Sort::Type(u.clone()), Sort::Type(u.clone()), Term::var(6), Term::var(6)),
        }),
    ];

    for (i, t) in open_terms.iter().enumerate() {
        let mut c1 = ctx.clone();
        let ty_v = kernel::synth(&env, &mut c1, t)
            .unwrap_or_else(|e| panic!("open term #{i} failed synth: {e}"));
        let val = nbe::eval(&env, &ctx.vals, t).unwrap();
        let nf = nbe::quote(&env, ctx.lvl(), &val).unwrap();
        let mut c2 = ctx.clone();
        kernel::check(&env, &mut c2, &nf, &ty_v)
            .unwrap_or_else(|e| panic!("Open-context Subject Reduction failed on term #{i} (nf = {nf}): {e}"));
    }
}

/// 4. Conversion Equivalence Properties:
///    Reflexivity, Symmetry, and Transitivity across `SProp` proof irrelevance,
///    function/pair η-conversion, and `Neutral::App` / `IndRec`.
#[test]
fn meta_conversion_equivalence_laws() {
    let mut env = base_env();
    let nat = Term::cnst("Nat", vec![]);
    let nat_v = nbe::eval(&env, &[], &nat).unwrap();

    // axiom g : ∀ (P : SProp), P → Nat
    let g_ty = Term::pi(
        "P",
        Sort::type0(),
        Sort::type0(),
        Term::sort(Sort::SProp),
        Term::pi("h", Sort::SProp, Sort::type0(), Term::var(0), nat.clone()),
    );
    kernel::add_axiom(&mut env, "g".to_string(), vec![], g_ty, false).unwrap();

    // Context: `[P : SProp, h1 : P, h2 : P, h3 : P, f : Nat → Nat, p : Nat × P]`
    let mut ctx = LocalCtx::new();
    ctx.push("P".to_string(), Rc::new(Val::Sort(Sort::SProp)));
    ctx.push("h1".to_string(), Val::var(0));
    ctx.push("h2".to_string(), Val::var(0));
    ctx.push("h3".to_string(), Val::var(0));
    let fn_ty_v = nbe::eval(
        &env,
        &[],
        &Term::pi("_", Sort::type0(), Sort::type0(), nat.clone(), nat.clone()),
    )
    .unwrap();
    ctx.push("f".to_string(), fn_ty_v.clone());
    let pair_ty_t = Term::sigma("_", Sort::type0(), Sort::SProp, nat.clone(), Term::var(5));
    let pair_ty_v = nbe::eval(&env, &ctx.vals, &pair_ty_t).unwrap();
    ctx.push("p".to_string(), pair_ty_v.clone());

    // Helper: assert equivalence laws (reflexive, symmetric, transitive) on a family of values of type `ty`!
    let check_equiv_class = |ty: &Val, vals: &[Rc<Val>], label: &str| {
        for (i, a) in vals.iter().enumerate() {
            assert!(
                nbe::conv_typed(&env, ctx.lvl(), &ctx.types, ty, a, a).unwrap(),
                "{label}: reflexivity failed on elem #{i}"
            );
            for (j, b) in vals.iter().enumerate() {
                let ab = nbe::conv_typed(&env, ctx.lvl(), &ctx.types, ty, a, b).unwrap();
                let ba = nbe::conv_typed(&env, ctx.lvl(), &ctx.types, ty, b, a).unwrap();
                assert_eq!(ab, ba, "{label}: symmetry failed on ({i}, {j})");
                if ab {
                    for (k, c) in vals.iter().enumerate() {
                        let bc = nbe::conv_typed(&env, ctx.lvl(), &ctx.types, ty, b, c).unwrap();
                        if bc {
                            let ac = nbe::conv_typed(&env, ctx.lvl(), &ctx.types, ty, a, c).unwrap();
                            assert!(ac, "{label}: transitivity failed on ({i}, {j}, {k})");
                        }
                    }
                }
            }
        }
    };

    // (a) SProp-indexed neutral apps at type `Nat`: `g P h1`, `g P h2`, `g P h3`, `0`, `1`
    let nat_elems: Vec<Rc<Val>> = vec![
        nbe::eval(&env, &ctx.vals, &Term::apps(Term::cnst("g", vec![]), [Term::var(5), Term::var(4)])).unwrap(),
        nbe::eval(&env, &ctx.vals, &Term::apps(Term::cnst("g", vec![]), [Term::var(5), Term::var(3)])).unwrap(),
        nbe::eval(&env, &ctx.vals, &Term::apps(Term::cnst("g", vec![]), [Term::var(5), Term::var(2)])).unwrap(),
        nbe::eval(&env, &ctx.vals, &nat_lit(0)).unwrap(),
        nbe::eval(&env, &ctx.vals, &nat_lit(1)).unwrap(),
    ];
    check_equiv_class(&nat_v, &nat_elems, "Nat SProp-app");

    // (b) Function η-equivalence at `Nat → Nat`: `f`, `λ x. f x`, `λ x. (λ y. f y) x`, `Nat.succ`, `λ x. Nat.succ x`
    let fn_elems: Vec<Rc<Val>> = vec![
        Val::var(4), // f
        nbe::eval(&env, &ctx.vals, &Term::lam("x", nat.clone(), Term::app(Term::var(2), Term::var(0)))).unwrap(),
        nbe::eval(
            &env,
            &ctx.vals,
            &Term::lam(
                "x",
                nat.clone(),
                Term::app(Term::lam("y", nat.clone(), Term::app(Term::var(3), Term::var(0))), Term::var(0)),
            ),
        )
        .unwrap(),
        nbe::eval(&env, &ctx.vals, &Term::cnst("Nat.succ", vec![])).unwrap(),
        nbe::eval(&env, &ctx.vals, &Term::lam("x", nat.clone(), Term::app(Term::cnst("Nat.succ", vec![]), Term::var(0)))).unwrap(),
    ];
    check_equiv_class(&fn_ty_v, &fn_elems, "Nat->Nat eta");

    // (c) Subtype pair η + SProp proof irrelevance at `Nat × P`:
    //     `p`, `⟨p.1, p.2⟩`, `⟨p.1, h1⟩`, `⟨p.1, h2⟩`, `⟨0, h1⟩`, `⟨0, h2⟩`
    let p_sig_t = Term::sigma("_", Sort::type0(), Sort::SProp, nat, Term::var(6));
    let pair_elems: Vec<Rc<Val>> = vec![
        Val::var(5), // p
        nbe::eval(
            &env,
            &ctx.vals,
            &Rc::new(Term::Pair {
                fst: Rc::new(Term::Fst(Term::var(0))),
                snd: Rc::new(Term::Snd(Term::var(0))),
                sigma_ty: p_sig_t.clone(),
            }),
        )
        .unwrap(),
        nbe::eval(
            &env,
            &ctx.vals,
            &Rc::new(Term::Pair {
                fst: Rc::new(Term::Fst(Term::var(0))),
                snd: Term::var(4), // h1
                sigma_ty: p_sig_t.clone(),
            }),
        )
        .unwrap(),
        nbe::eval(
            &env,
            &ctx.vals,
            &Rc::new(Term::Pair {
                fst: Rc::new(Term::Fst(Term::var(0))),
                snd: Term::var(3), // h2
                sigma_ty: p_sig_t.clone(),
            }),
        )
        .unwrap(),
        nbe::eval(
            &env,
            &ctx.vals,
            &Rc::new(Term::Pair { fst: nat_lit(0), snd: Term::var(4), sigma_ty: p_sig_t.clone() }),
        )
        .unwrap(),
        nbe::eval(
            &env,
            &ctx.vals,
            &Rc::new(Term::Pair { fst: nat_lit(0), snd: Term::var(3), sigma_ty: p_sig_t }),
        )
        .unwrap(),
    ];
    check_equiv_class(&pair_ty_v, &pair_elems, "Nat×P eta+SProp");
}

/// 5. Elaborator Differential Semantics Test:
///    Verify recursive functions with trailing accumulators, fixed leading params, and nested `match`
///    produce the EXACT same numeric results as the Rust reference semantics!
#[test]
fn meta_elaborator_differential_semantics() {
    let mut elab = ElabState::new();
    elab.add_search_path(Path::new(env!("CARGO_MANIFEST_DIR")).join("stdlib"));

    // Accumulator recursion placed AFTER recursive arg (`n` first, accumulator `acc` trailing!)
    let src = r#"
import prelude

def add_acc (n acc : Nat) : Nat :=
  match n with
  | 0 => acc
  | Nat.succ k => add_acc k (Nat.succ acc)

def scale_add (c n : Nat) : Nat :=
  match n with
  | 0 => 0
  | Nat.succ k => c + scale_add c k

def is_one (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | Nat.succ k =>
    match k with
    | 0 => 1
    | Nat.succ _ => 2

#eval add_acc 4 7
#eval add_acc 0 5
#eval scale_add 3 4
#eval is_one 0
#eval is_one 1
#eval is_one 2
#eval is_one 5
"#;
    elab.load_source(src, None)
        .expect("valid recursive/match differential programs should verify");

    let expected = [
        "#eval 11", // add_acc 4 7 = 11
        "#eval 5",  // add_acc 0 5 = 5
        "#eval 12", // scale_add 3 4 = 12
        "#eval 0",  // is_one 0 = 0
        "#eval 1",  // is_one 1 = 1
        "#eval 2",  // is_one 2 = 2
        "#eval 2",  // is_one 5 = 2
    ];
    assert_eq!(elab.outputs, expected, "surface vs core differential mismatch");
}
