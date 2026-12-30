use aletheia_reset::DEFAULT_FUEL;
use aletheia_reset::check::{Ctx, check, check_decl, check_decls, check_type, infer, is_def_eq, whnf};
use aletheia_reset::level::{Level, LevelEq, USort};
use aletheia_reset::sexpr::{encode_decls, parse_decls};
use aletheia_reset::syntax::{Env, KernelError, RawDecl, Term};

fn ty0() -> USort {
    USort::type0()
}

fn ty1() -> USort {
    USort::Type(Level::succ(Level::Zero))
}

fn ty2() -> USort {
    USort::Type(Level::from_nat(2))
}

/// Helper: `Nat` encoded as `W 0 Bool (lam b:Bool. boolRec (Type 1) (lam _:Bool. Type 0) Unit Empty b)`.
/// `bfalse` has 0 subtrees (`Empty`), `btrue` has 1 subtree (`Unit`).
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
    // f : B bfalse (= Empty) -> Nat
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
    let b = nat_b_fam();
    let f = Term::lam("_", Term::Unit, n.shift(1, 0));
    Term::sup(Level::Zero, Term::Bool, b, Term::BTrue, f)
}

fn nat_is_zero(n: Term) -> Term {
    let b = nat_b_fam();
    let nat = nat_type();
    let motive = Term::lam("_", nat.clone(), Term::Bool);
    // step : (a : Bool) -> (f : B a -> Nat) -> (ih : (b : B a) -> Bool) -> Bool
    // a = var 2, f = var 1, ih = var 0; return not(a) = boolRec (Type 0) (lam _. Bool) bfalse btrue a
    let b_a = Term::app(b.shift(1, 0), Term::var(0));
    let f_dom = Term::pi("b", ty0(), ty0(), b_a, nat.shift(2, 0));
    let ih_dom = Term::pi(
        "b",
        ty0(),
        ty0(),
        Term::app(b.shift(2, 0), Term::var(1)),
        Term::Bool,
    );
    let step = Term::lam(
        "a",
        Term::Bool,
        Term::lam(
            "f",
            f_dom,
            Term::lam(
                "ih",
                ih_dom,
                Term::bool_rec(
                    ty0(),
                    Term::lam("_", Term::Bool, Term::Bool),
                    Term::BFalse,
                    Term::BTrue,
                    Term::var(2),
                ),
            ),
        ),
    );
    Term::w_rec(Level::Zero, Term::Bool, b, ty0(), motive, step, n)
}

/// `add : Nat -> Nat -> Nat` via `WRec`.
fn nat_add_fn() -> Term {
    let b = nat_b_fam();
    let nat = nat_type();
    let nat_to_nat = Term::pi("m", ty0(), ty0(), nat.clone(), nat.shift(1, 0));
    let motive = Term::lam("_", nat.clone(), nat_to_nat.shift(1, 0));

    // Inside step:
    // var 2 = a : Bool
    // var 1 = f : B a -> Nat
    // var 0 = ih : (x : B a) -> (Nat -> Nat)
    // We want to return a function `(m : Nat) -> Nat`:
    // Use dependent boolRec on `a` with motive `lam x:Bool. ((y : B x) -> Nat -> Nat) -> Nat -> Nat`
    let b_x = Term::app(b.shift(1, 0), Term::var(0));
    let ih_of_x = Term::pi("y", ty0(), ty0(), b_x, nat_to_nat.shift(2, 0));
    let br_motive = Term::lam(
        "x",
        Term::Bool,
        Term::pi("k", ty0(), ty0(), ih_of_x, nat_to_nat.shift(2, 0)),
    );
    // onTrue : (k : Unit -> Nat -> Nat) -> (m : Nat) -> Nat := lam k. lam m. succ (k tt m)
    let on_true = Term::lam(
        "k",
        Term::pi("y", ty0(), ty0(), Term::Unit, nat_to_nat.shift(1, 0)),
        Term::lam(
            "m",
            nat.clone(),
            nat_succ(Term::app(Term::app(Term::var(1), Term::Tt), Term::var(0))),
        ),
    );
    // onFalse : (k : Empty -> Nat -> Nat) -> (m : Nat) -> Nat := lam k. lam m. m
    let on_false = Term::lam(
        "k",
        Term::pi("y", ty0(), ty0(), Term::Empty, nat_to_nat.shift(1, 0)),
        Term::lam("m", nat.clone(), Term::var(0)),
    );
    let body = Term::app(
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
        Term::lam("f", f_dom, Term::lam("ih", ih_dom, body)),
    );
    Term::lam(
        "n",
        nat.clone(),
        Term::w_rec(Level::Zero, Term::Bool, b, ty0(), motive, step, Term::var(0)),
    )
}

#[test]
fn test_level_algebra() {
    let u = Level::param("u");
    let v = Level::param("v");
    let u1 = Level::succ(u.clone());
    let m1 = Level::max(u.clone(), v.clone());
    let m2 = Level::max(v.clone(), u.clone());

    assert!(m1.eqv(&m2));
    assert_eq!(m1.decide_eq(&m2), LevelEq::Equal);
    assert_eq!(u.decide_eq(&u1), LevelEq::Disjoint);
    assert_eq!(u1.decide_eq(&u), LevelEq::Disjoint);
    assert_eq!(u.decide_eq(&v), LevelEq::Unknown);
    assert_eq!(Level::Zero.decide_eq(&Level::succ(Level::Zero)), LevelEq::Disjoint);
    assert!(Level::Zero.leq(&u));
    assert!(!u.leq(&Level::Zero));
    assert!(Level::mk_max(u.clone(), u1.clone()).eqv(&u1));

    // Sort operations
    assert_eq!(USort::SProp.decide_eq(&USort::type0()), LevelEq::Disjoint);
    assert_eq!(USort::pi_sort(&ty1(), &USort::SProp), USort::SProp);
    assert_eq!(USort::sigma_sort(&ty1(), &USort::SProp), ty1());
}

#[test]
fn test_sprop_proof_irrelevance_and_propext() {
    let env = Env::empty();
    // Under (P : SProp) (p : P) (q : P), `p == q : P` holds by strict SProp irrelevance!
    let ctx = Ctx::empty()
        .extend(Term::sort(USort::SProp))
        .extend(Term::var(0))
        .extend(Term::var(1));
    let eq = is_def_eq(DEFAULT_FUEL, &env, &ctx, &Term::var(1), &Term::var(0), &Term::var(2))
        .expect("is_def_eq failed");
    assert!(eq, "two proofs in SProp must be definitionally equal");

    // PropExt: `ObsEq (Type 0) SProp UnitS UnitS` reduces to `(UnitS -> UnitS) /\ (UnitS -> UnitS)`
    let obs = Term::obs_eq(ty0(), Term::sort(USort::SProp), Term::UnitS, Term::UnitS);
    let w = whnf(DEFAULT_FUEL, &env, &obs).expect("whnf failed");
    let expected = Term::and_s(
        Term::imp_s(Term::UnitS, Term::UnitS),
        Term::imp_s(Term::UnitS, Term::UnitS),
    );
    assert_eq!(w, expected);

    // Proof of `ObsEq (Type 0) SProp UnitS UnitS` via pair of lambdas!
    let id_u = Term::lam("_", Term::UnitS, Term::TtS);
    let proof = Term::pair(id_u.clone(), id_u, expected);
    check(DEFAULT_FUEL, &env, &Ctx::empty(), &proof, &obs).expect("PropExt proof failed");
}

#[test]
fn test_ulift_and_no_implicit_cumulativity() {
    let env = Env::empty();
    let ctx = Ctx::empty();

    // No implicit cumulativity: Bool : Type 1 must FAIL
    let res = check(DEFAULT_FUEL, &env, &ctx, &Term::Bool, &Term::sort(ty1()));
    assert!(matches!(res, Err(KernelError::TypeMismatch { .. })));

    // Type 0 : Type 2 must FAIL
    let res2 = check(DEFAULT_FUEL, &env, &ctx, &Term::sort(ty0()), &Term::sort(ty2()));
    assert!(matches!(res2, Err(KernelError::TypeMismatch { .. })));

    // Explicit ULift succeeds
    let l1 = Level::succ(Level::Zero);
    let lifted = Term::ulift(Level::Zero, l1.clone(), Term::Bool);
    assert_eq!(check_type(DEFAULT_FUEL, &env, &ctx, &lifted), Ok(ty1()));

    let mk = Term::ulift_mk(Level::Zero, l1.clone(), Term::Bool, Term::BTrue);
    let down = Term::ulift_down(Level::Zero, l1.clone(), Term::Bool, mk);
    assert_eq!(whnf(DEFAULT_FUEL, &env, &down), Ok(Term::BTrue));

    // ULift eta: x == uliftMk (uliftDown x)
    let ctx_u = ctx.extend(lifted.clone());
    let eta_rhs = Term::ulift_mk(
        Level::Zero,
        l1.clone(),
        Term::Bool,
        Term::ulift_down(Level::Zero, l1.clone(), Term::Bool, Term::var(0)),
    );
    assert_eq!(
        is_def_eq(DEFAULT_FUEL, &env, &ctx_u, &Term::var(0), &eta_rhs, &lifted),
        Ok(true)
    );

    // Issue #1 regression: syntactically distinct but definitionally equal neutral ULift terms
    // must succeed without cycling/exhausting fuel or overflowing the stack!
    let f_ty = Term::pi("b", ty0(), ty1(), Term::Bool, lifted.clone());
    let ctx_f = ctx.extend(f_ty);
    let id_btrue = Term::app(Term::lam("x", Term::Bool, Term::var(0)), Term::BTrue);
    let lhs_neu = Term::app(Term::var(0), id_btrue);
    let rhs_neu = Term::app(Term::var(0), Term::BTrue);
    let rhs_neq = Term::app(Term::var(0), Term::BFalse);
    assert_eq!(
        is_def_eq(DEFAULT_FUEL, &env, &ctx_f, &lhs_neu, &rhs_neu, &lifted),
        Ok(true),
        "neutral ULift terms f (id btrue) and f btrue must be definitionally equal"
    );
    assert_eq!(
        is_def_eq(DEFAULT_FUEL, &env, &ctx_f, &lhs_neu, &rhs_neq, &lifted),
        Ok(false),
        "neutral ULift terms f (id btrue) and f bfalse must NOT be definitionally equal"
    );
    // Neutral vs eta-expanded neutral ULift term
    let rhs_eta = Term::ulift_mk(
        Level::Zero,
        l1.clone(),
        Term::Bool,
        Term::ulift_down(Level::Zero, l1, Term::Bool, rhs_neu),
    );
    assert_eq!(
        is_def_eq(DEFAULT_FUEL, &env, &ctx_f, &lhs_neu, &rhs_eta, &lifted),
        Ok(true),
        "neutral ULift term must equal its eta-expanded form"
    );
}

#[test]
fn test_pi_sigma_unit_empty_eta() {
    let env = Env::empty();
    let ctx = Ctx::empty();

    // Function eta: f == lam x. f x
    let fn_ty = Term::pi("x", ty0(), ty0(), Term::Bool, Term::Bool);
    let ctx_f = ctx.extend(fn_ty.clone());
    let eta_f = Term::lam("x", Term::Bool, Term::app(Term::var(1), Term::var(0)));
    assert_eq!(
        is_def_eq(DEFAULT_FUEL, &env, &ctx_f, &Term::var(0), &eta_f, &fn_ty),
        Ok(true)
    );

    // Pair eta: p == pair (fst p) (snd p) sigTy
    let sig_ty = Term::sigma("x", ty0(), ty0(), Term::Bool, Term::Bool);
    let ctx_p = ctx.extend(sig_ty.clone());
    let eta_p = Term::pair(Term::fst(Term::var(0)), Term::snd(Term::var(0)), sig_ty.clone());
    assert_eq!(
        is_def_eq(DEFAULT_FUEL, &env, &ctx_p, &Term::var(0), &eta_p, &sig_ty),
        Ok(true)
    );

    // Unit eta: u == tt
    let ctx_u = ctx.extend(Term::Unit);
    assert_eq!(
        is_def_eq(DEFAULT_FUEL, &env, &ctx_u, &Term::var(0), &Term::Tt, &Term::Unit),
        Ok(true)
    );

    // Empty eta: e1 == e2
    let ctx_e = ctx.extend(Term::Empty).extend(Term::Empty);
    assert_eq!(
        is_def_eq(
            DEFAULT_FUEL,
            &env,
            &ctx_e,
            &Term::var(0),
            &Term::var(1),
            &Term::Empty
        ),
        Ok(true)
    );
}

#[test]
fn test_w_type_nat_recursion_and_addition() {
    let env = Env::empty();
    let ctx = Ctx::empty();

    let nat = nat_type();
    assert_eq!(check_type(DEFAULT_FUEL, &env, &ctx, &nat), Ok(ty0()));

    let zero = nat_zero();
    let one = nat_succ(zero.clone());
    let two = nat_succ(one.clone());
    let three = nat_succ(two.clone());

    check(DEFAULT_FUEL, &env, &ctx, &zero, &nat).expect("zero must have type Nat");
    check(DEFAULT_FUEL, &env, &ctx, &two, &nat).expect("two must have type Nat");

    // isZero
    let iz0 = nat_is_zero(zero.clone());
    let iz1 = nat_is_zero(one.clone());
    check(DEFAULT_FUEL, &env, &ctx, &iz0, &Term::Bool).expect("isZero 0 : Bool");
    check(DEFAULT_FUEL, &env, &ctx, &iz1, &Term::Bool).expect("isZero 1 : Bool");
    assert_eq!(whnf(DEFAULT_FUEL, &env, &iz0), Ok(Term::BTrue));
    assert_eq!(whnf(DEFAULT_FUEL, &env, &iz1), Ok(Term::BFalse));

    // add : Nat -> Nat -> Nat
    let add = nat_add_fn();
    let add_ty = Term::pi(
        "n",
        ty0(),
        ty0(),
        nat.clone(),
        Term::pi("m", ty0(), ty0(), nat.shift(1, 0), nat.shift(2, 0)),
    );
    check(DEFAULT_FUEL, &env, &ctx, &add, &add_ty).expect("add : Nat -> Nat -> Nat");

    let two_plus_one = Term::app(Term::app(add.clone(), two.clone()), one.clone());
    assert_eq!(
        is_def_eq(DEFAULT_FUEL, &env, &ctx, &two_plus_one, &three, &nat),
        Ok(true),
        "add 2 1 must be definitionally equal to 3!"
    );

    let one_plus_one = Term::app(Term::app(add, one.clone()), one);
    assert_eq!(
        is_def_eq(DEFAULT_FUEL, &env, &ctx, &one_plus_one, &three, &nat),
        Ok(false),
        "add 1 1 must NOT be equal to 3!"
    );
}

#[test]
fn test_effective_quotient_and_quot_rec() {
    let env = Env::empty();
    let ctx = Ctx::empty();

    // 1. Total relation R x y = UnitS on Bool (collapses Bool to 1 point)
    let rel_total = Term::lam("x", Term::Bool, Term::lam("y", Term::Bool, Term::UnitS));
    let refl_p = Term::lam("x", Term::Bool, Term::TtS);
    let symm_p = Term::lam(
        "x",
        Term::Bool,
        Term::lam("y", Term::Bool, Term::lam("_", Term::UnitS, Term::TtS)),
    );
    let trans_p = Term::lam(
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
    );
    let equiv_ty = Term::is_equiv_type(&Level::Zero, &Term::Bool, &rel_total);
    let symm_trans_ty = match &equiv_ty {
        Term::Sigma(_, _, _, _, snd_ty) => (**snd_ty).clone(),
        _ => panic!("unexpected is_equiv_type shape"),
    };
    let equiv_total = Term::pair(
        refl_p,
        Term::pair(symm_p, trans_p, symm_trans_ty),
        equiv_ty,
    );
    let q_total = Term::quot(Level::Zero, Term::Bool, rel_total.clone(), equiv_total.clone());
    assert_eq!(check_type(DEFAULT_FUEL, &env, &ctx, &q_total), Ok(ty0()));

    let q_t = Term::quot_mk(
        Level::Zero,
        Term::Bool,
        rel_total.clone(),
        equiv_total.clone(),
        Term::BTrue,
    );
    let q_f = Term::quot_mk(
        Level::Zero,
        Term::Bool,
        rel_total.clone(),
        equiv_total.clone(),
        Term::BFalse,
    );

    // Effectiveness: `ObsEq (Type 0) q_total (quotMk btrue) (quotMk bfalse)` reduces to `UnitS`!
    let eq_tf = Term::obs_eq(ty0(), q_total.clone(), q_t.clone(), q_f.clone());
    assert_eq!(whnf(DEFAULT_FUEL, &env, &eq_tf), Ok(Term::UnitS));
    check(DEFAULT_FUEL, &env, &ctx, &Term::TtS, &eq_tf)
        .expect("ttS proves quotMk true ~ quotMk false in collapsed quotient");

    // QuotRec into Type 0 with constant function `const btrue`
    let motive = Term::lam("_", q_total.clone(), Term::Bool);
    let on_mk = Term::lam("_", Term::Bool, Term::BTrue);
    // resp : (x y : Bool) -> (r : UnitS) -> ObsEq Bool (cast ... btrue) btrue (reduces to UnitS!)
    let resp = Term::lam(
        "x",
        Term::Bool,
        Term::lam("y", Term::Bool, Term::lam("r", Term::UnitS, Term::TtS)),
    );
    let qr = Term::quot_rec(
        Level::Zero,
        Term::Bool,
        rel_total.clone(),
        equiv_total.clone(),
        ty0(),
        motive.clone(),
        on_mk,
        resp.clone(),
        q_f.clone(),
    );
    check(DEFAULT_FUEL, &env, &ctx, &qr, &Term::Bool).expect("quotRec well-typed");
    assert_eq!(whnf(DEFAULT_FUEL, &env, &qr), Ok(Term::BTrue));

    // Trying to lift identity `lam x:Bool. x` out of collapsed quotient must FAIL!
    let bad_qr = Term::quot_rec(
        Level::Zero,
        Term::Bool,
        rel_total,
        equiv_total,
        ty0(),
        motive,
        Term::lam("x", Term::Bool, Term::var(0)),
        resp,
        q_f,
    );
    assert!(
        infer(DEFAULT_FUEL, &env, &ctx, &bad_qr).is_err(),
        "non-respecting quotRec must be rejected"
    );
}

#[test]
fn test_structural_ott_funext_discrimination_and_cast() {
    let env = Env::empty();
    let ctx = Ctx::empty();

    // 1. FunExt: prove `id == lam b. boolRec b btrue bfalse` in `Bool -> Bool`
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
    let funext_ty = Term::obs_eq(ty0(), b2b, f1.clone(), f2.clone());
    // Proof by boolRec into SProp!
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
    check(DEFAULT_FUEL, &env, &ctx, &funext_proof, &funext_ty)
        .expect("FunExt proof via boolRec into SProp must succeed");

    // 2. Constructor discrimination: `ObsEq (Type 1) (Type 0) Bool Unit` reduces to `EmptyS`
    let bool_eq_unit = Term::obs_eq(ty1(), Term::sort(ty0()), Term::Bool, Term::Unit);
    assert_eq!(whnf(DEFAULT_FUEL, &env, &bool_eq_unit), Ok(Term::EmptyS));
    let not_bool_eq_unit = Term::pi("e", USort::SProp, USort::SProp, bool_eq_unit, Term::EmptyS);
    check(
        DEFAULT_FUEL,
        &env,
        &ctx,
        &Term::lam("e", Term::EmptyS, Term::var(0)),
        &not_bool_eq_unit,
    )
    .expect("proof of Bool != Unit must check");

    // 3. Pi vs Sigma discrimination
    let pi_ty = Term::pi("x", ty0(), ty0(), Term::Bool, Term::Bool);
    let sig_ty = Term::sigma("x", ty0(), ty0(), Term::Bool, Term::Bool);
    let pi_eq_sig = Term::obs_eq(ty1(), Term::sort(ty0()), pi_ty, sig_ty);
    assert_eq!(whnf(DEFAULT_FUEL, &env, &pi_eq_sig), Ok(Term::EmptyS));

    // 4. Cast & CastRefl
    let eq_bb = Term::refl(ty1(), Term::sort(ty0()), Term::Bool);
    let casted = Term::cast(Level::Zero, Term::Bool, Term::Bool, eq_bb.clone(), Term::BTrue);
    assert_eq!(whnf(DEFAULT_FUEL, &env, &casted), Ok(Term::BTrue));

    let cr = Term::cast_refl(Level::Zero, Term::Bool, eq_bb, Term::BTrue);
    let cr_ty = infer(DEFAULT_FUEL, &env, &ctx, &cr).expect("castRefl must typecheck");
    assert_eq!(whnf(DEFAULT_FUEL, &env, &cr_ty), Ok(Term::UnitS));
}

#[test]
fn test_polymorphic_sort_obs_eq_is_neutral() {
    let env = Env::empty();
    let u = Level::param("u");
    let v = Level::param("v");
    let uv = Level::max(u.clone(), v.clone());
    let uvp1 = Level::succ(uv.clone());
    let uvp2 = Level::succ(uvp1.clone());
    // Type u, Type v : Type (succ (max u v))? Actually Type u : Type (u+1).
    // Even for `ObsEq (Type (max u v + 2)) (Type (max u v + 1)) (Type u) (Type v)`:
    let obs = Term::obs_eq(
        USort::Type(uvp2),
        Term::sort(USort::Type(uvp1)),
        Term::sort(USort::Type(u)),
        Term::sort(USort::Type(v)),
    );
    let w = whnf(DEFAULT_FUEL, &env, &obs).expect("whnf must succeed");
    assert!(
        matches!(w, Term::ObsEq(..)),
        "polymorphic Type u ~ Type v MUST remain neutral, got {w:?}"
    );
}

#[test]
fn test_declaration_guards() {
    let base = vec![RawDecl::AxiomDecl {
        name: "choice".to_string(),
        univ_params: vec!["u".to_string()],
        ty: Term::sort(USort::Type(Level::param("u"))),
        is_noncomp: true,
    }];
    let env = check_decls(DEFAULT_FUEL, &base).expect("base axiom should check");

    // 1. Redefinition
    let redef = RawDecl::AxiomDecl {
        name: "choice".to_string(),
        univ_params: vec![],
        ty: Term::Bool,
        is_noncomp: false,
    };
    assert!(matches!(
        check_decl(DEFAULT_FUEL, &env, &redef),
        Err(KernelError::Redefinition(_))
    ));

    // 2. Duplicate universe param
    let dup = RawDecl::AxiomDecl {
        name: "bad_dup".to_string(),
        univ_params: vec!["u".to_string(), "u".to_string()],
        ty: Term::Bool,
        is_noncomp: false,
    };
    assert!(matches!(
        check_decl(DEFAULT_FUEL, &env, &dup),
        Err(KernelError::DuplicateUnivParam(_))
    ));

    // 3. Unbound universe param
    let unbound = RawDecl::AxiomDecl {
        name: "bad_unbound".to_string(),
        univ_params: vec![],
        ty: Term::sort(USort::Type(Level::param("u"))),
        is_noncomp: false,
    };
    assert!(matches!(
        check_decl(DEFAULT_FUEL, &env, &unbound),
        Err(KernelError::UnboundUnivParam(_))
    ));

    // 4. Theorem not in SProp
    let bad_thm = RawDecl::DefDecl {
        name: "not_a_thm".to_string(),
        univ_params: vec![],
        ty: Term::Bool,
        body: Term::BTrue,
        is_theorem: true,
        is_noncomp: false,
    };
    assert!(matches!(
        check_decl(DEFAULT_FUEL, &env, &bad_thm),
        Err(KernelError::TheoremNotSProp { .. })
    ));

    // 5. Computable def referencing noncomputable axiom
    let tainted = RawDecl::DefDecl {
        name: "tainted".to_string(),
        univ_params: vec![],
        ty: Term::sort(ty0()),
        body: Term::konst("choice", vec![Level::Zero]),
        is_theorem: false,
        is_noncomp: false,
    };
    assert!(matches!(
        check_decl(DEFAULT_FUEL, &env, &tainted),
        Err(KernelError::NoncomputableTaint { .. })
    ));

    // 6. Noncomputable def referencing noncomputable axiom IS allowed
    let ok_nc = RawDecl::DefDecl {
        name: "ok_nc".to_string(),
        univ_params: vec![],
        ty: Term::sort(ty0()),
        body: Term::konst("choice", vec![Level::Zero]),
        is_theorem: false,
        is_noncomp: true,
    };
    assert!(check_decl(DEFAULT_FUEL, &env, &ok_nc).is_ok());

    // 7. Fuel exhausted
    assert!(matches!(
        check_decl(0, &env, &ok_nc),
        Err(KernelError::FuelExhausted)
    ));
}

#[test]
fn test_sexpr_roundtrip() {
    let decls = vec![
        RawDecl::DefDecl {
            name: "nat_type".to_string(),
            univ_params: vec![],
            ty: Term::sort(ty0()),
            body: nat_type(),
            is_theorem: false,
            is_noncomp: false,
        },
        RawDecl::DefDecl {
            name: "nat_add".to_string(),
            univ_params: vec![],
            ty: Term::pi(
                "n",
                ty0(),
                ty0(),
                nat_type(),
                Term::pi("m", ty0(), ty0(), nat_type(), nat_type()),
            ),
            body: nat_add_fn(),
            is_theorem: false,
            is_noncomp: false,
        },
    ];
    let encoded = encode_decls(&decls);
    let parsed = parse_decls(&encoded).expect("round-trip parse must succeed");
    assert_eq!(parsed, decls);
    let env = check_decls(DEFAULT_FUEL, &parsed).expect("parsed decls must check");
    assert_eq!(env.len(), 2);
}
