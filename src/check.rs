use crate::level::{Level, LevelEq, USort};
use crate::syntax::{Decl, Env, KResult, KernelError, RawDecl, Term};

/// Local typing context (`0` = innermost binder, matching Lean `List Term` head-first indexing).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Ctx {
    /// Stored outermost-first so `push` extends at the end; `get(ix)` indexes from the end.
    entries: Vec<Term>,
}

impl Ctx {
    pub fn empty() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    pub fn extend(&self, ty: Term) -> Self {
        let mut next = self.entries.clone();
        next.push(ty);
        Self { entries: next }
    }

    pub fn get(&self, ix: usize) -> Option<&Term> {
        let last = self.entries.len().checked_sub(1)?;
        let pos = last.checked_sub(ix)?;
        self.entries.get(pos)
    }
}

// ==================== 1. Pure Syntactic WHNF Reducer ====================

/// Weak-head normal form reduction directly on `Term` (1-to-1 with `formal/Aletheia/Check.lean`).
pub fn whnf(fuel: usize, env: &Env, t: &Term) -> KResult<Term> {
    let Some(fuel) = fuel.checked_sub(1) else {
        return Err(KernelError::FuelExhausted);
    };
    match t {
        Term::Const(name, ls) => match env.lookup(name) {
            Some(Decl::DefDecl {
                univ_params, body, ..
            }) if univ_params.len() == ls.len() => {
                let lmap = Env::level_map(univ_params, ls);
                whnf(fuel, env, &body.subst_levels(&lmap))
            }
            _ => Ok(t.clone()),
        },
        Term::ULiftDown(u, v, a, x) => {
            let x_w = whnf(fuel, env, x)?;
            match x_w {
                Term::ULiftMk(_, _, _, val) => whnf(fuel, env, &val),
                other => Ok(Term::ulift_down(u.clone(), v.clone(), (**a).clone(), other)),
            }
        }
        Term::App(f, a) => {
            let f_w = whnf(fuel, env, f)?;
            match f_w {
                Term::Lam(_, _, body) => whnf(fuel, env, &body.subst(0, a)),
                other => Ok(Term::app(other, (**a).clone())),
            }
        }
        Term::Fst(p) => {
            let p_w = whnf(fuel, env, p)?;
            match p_w {
                Term::Pair(a, _, _) => whnf(fuel, env, &a),
                other => Ok(Term::fst(other)),
            }
        }
        Term::Snd(p) => {
            let p_w = whnf(fuel, env, p)?;
            match p_w {
                Term::Pair(_, b, _) => whnf(fuel, env, &b),
                other => Ok(Term::snd(other)),
            }
        }
        Term::UnitRec(ms, m, o, sc) => {
            let sc_w = whnf(fuel, env, sc)?;
            match sc_w {
                Term::Tt => whnf(fuel, env, o),
                other => Ok(Term::unit_rec(
                    ms.clone(),
                    (**m).clone(),
                    (**o).clone(),
                    other,
                )),
            }
        }
        Term::BoolRec(ms, m, on_t, on_f, sc) => {
            let sc_w = whnf(fuel, env, sc)?;
            match sc_w {
                Term::BTrue => whnf(fuel, env, on_t),
                Term::BFalse => whnf(fuel, env, on_f),
                other => Ok(Term::bool_rec(
                    ms.clone(),
                    (**m).clone(),
                    (**on_t).clone(),
                    (**on_f).clone(),
                    other,
                )),
            }
        }
        Term::WRec(u, a, b, ms, m, st, sc) => {
            let sc_w = whnf(fuel, env, sc)?;
            match sc_w {
                Term::Sup(_, _, _, val_a, val_f) => {
                    let rhs = Term::w_rec_sup_rhs(u, a, b, ms, m, st, &val_a, &val_f);
                    whnf(fuel, env, &rhs)
                }
                other => Ok(Term::w_rec(
                    u.clone(),
                    (**a).clone(),
                    (**b).clone(),
                    ms.clone(),
                    (**m).clone(),
                    (**st).clone(),
                    other,
                )),
            }
        }
        Term::QuotRec(u, a, r, e, ms, m, on_mk, resp, sc) => {
            let sc_w = whnf(fuel, env, sc)?;
            match sc_w {
                Term::QuotMk(_, _, _, _, val_a) => {
                    whnf(fuel, env, &Term::app((**on_mk).clone(), *val_a))
                }
                other => Ok(Term::quot_rec(
                    u.clone(),
                    (**a).clone(),
                    (**r).clone(),
                    (**e).clone(),
                    ms.clone(),
                    (**m).clone(),
                    (**on_mk).clone(),
                    (**resp).clone(),
                    other,
                )),
            }
        }
        Term::ObsEq(s, ty, l, r) => match s {
            USort::SProp => Ok(Term::UnitS),
            USort::Type(lu) => {
                let ty_w = whnf(fuel, env, ty)?;
                match &ty_w {
                    Term::Sort(USort::SProp) => {
                        if lu.eqv(&Level::Zero) {
                            let rhs = Term::and_s(
                                Term::imp_s((**l).clone(), (**r).clone()),
                                Term::imp_s((**r).clone(), (**l).clone()),
                            );
                            whnf(fuel, env, &rhs)
                        } else {
                            Ok(Term::obs_eq(
                                USort::Type(lu.clone()),
                                ty_w,
                                (**l).clone(),
                                (**r).clone(),
                            ))
                        }
                    }
                    Term::ULift(u, v, a) => {
                        let rhs = Term::obs_eq(
                            USort::Type(u.clone()),
                            (**a).clone(),
                            Term::ulift_down(u.clone(), v.clone(), (**a).clone(), (**l).clone()),
                            Term::ulift_down(u.clone(), v.clone(), (**a).clone(), (**r).clone()),
                        );
                        whnf(fuel, env, &rhs)
                    }
                    Term::Pi(nm, ds, cs, a, b) => {
                        if !cs.is_sprop() {
                            let rhs = Term::obs_eq_pi_val_rhs(nm, ds, cs, a, b, l, r);
                            whnf(fuel, env, &rhs)
                        } else {
                            Ok(Term::obs_eq(
                                USort::Type(lu.clone()),
                                ty_w,
                                (**l).clone(),
                                (**r).clone(),
                            ))
                        }
                    }
                    Term::Sigma(_, fs, ss, a, b) => {
                        if !(fs.is_sprop() && ss.is_sprop()) {
                            let rhs = Term::obs_eq_sigma_val_rhs(fs, ss, a, b, l, r);
                            whnf(fuel, env, &rhs)
                        } else {
                            Ok(Term::obs_eq(
                                USort::Type(lu.clone()),
                                ty_w,
                                (**l).clone(),
                                (**r).clone(),
                            ))
                        }
                    }
                    Term::Unit | Term::Empty => Ok(Term::UnitS),
                    Term::Bool => {
                        let l_w = whnf(fuel, env, l)?;
                        let r_w = whnf(fuel, env, r)?;
                        match (&l_w, &r_w) {
                            (Term::BTrue, Term::BTrue) | (Term::BFalse, Term::BFalse) => {
                                Ok(Term::UnitS)
                            }
                            (Term::BTrue, Term::BFalse) | (Term::BFalse, Term::BTrue) => {
                                Ok(Term::EmptyS)
                            }
                            _ => Ok(Term::obs_eq(
                                USort::Type(lu.clone()),
                                Term::Bool,
                                l_w,
                                r_w,
                            )),
                        }
                    }
                    Term::WType(u, a, b) => {
                        let l_w = whnf(fuel, env, l)?;
                        let r_w = whnf(fuel, env, r)?;
                        match (&l_w, &r_w) {
                            (Term::Sup(_, _, _, a1, f1), Term::Sup(_, _, _, a2, f2)) => {
                                let rhs = Term::obs_eq_w_val_rhs(u, a, b, a1, f1, a2, f2);
                                whnf(fuel, env, &rhs)
                            }
                            _ => Ok(Term::obs_eq(
                                USort::Type(lu.clone()),
                                Term::w_type(u.clone(), (**a).clone(), (**b).clone()),
                                l_w,
                                r_w,
                            )),
                        }
                    }
                    Term::Quot(u, a, rel, eq) => {
                        let l_w = whnf(fuel, env, l)?;
                        let r_w = whnf(fuel, env, r)?;
                        match (&l_w, &r_w) {
                            (Term::QuotMk(_, _, _, _, va), Term::QuotMk(_, _, _, _, vb)) => {
                                let rhs = Term::app(
                                    Term::app((**rel).clone(), (**va).clone()),
                                    (**vb).clone(),
                                );
                                whnf(fuel, env, &rhs)
                            }
                            _ => Ok(Term::obs_eq(
                                USort::Type(lu.clone()),
                                Term::quot(
                                    u.clone(),
                                    (**a).clone(),
                                    (**rel).clone(),
                                    (**eq).clone(),
                                ),
                                l_w,
                                r_w,
                            )),
                        }
                    }
                    Term::Sort(USort::Type(u)) => {
                        if lu.eqv(&Level::succ(u.clone())) {
                            let l_w = whnf(fuel, env, l)?;
                            let r_w = whnf(fuel, env, r)?;
                            match (&l_w, &r_w) {
                                (Term::Sort(s1), Term::Sort(s2)) => match s1.decide_eq(s2) {
                                    LevelEq::Equal => Ok(Term::UnitS),
                                    LevelEq::Disjoint => Ok(Term::EmptyS),
                                    LevelEq::Unknown => Ok(Term::obs_eq(
                                        USort::Type(lu.clone()),
                                        Term::sort(USort::Type(u.clone())),
                                        l_w,
                                        r_w,
                                    )),
                                },
                                (Term::Unit, Term::Unit)
                                | (Term::Empty, Term::Empty)
                                | (Term::Bool, Term::Bool) => Ok(Term::UnitS),
                                (Term::ULift(u1, v1, a1), Term::ULift(u2, v2, a2)) => {
                                    match (u1.decide_eq(u2), v1.decide_eq(v2)) {
                                        (LevelEq::Equal, LevelEq::Equal) => {
                                            let rhs = Term::obs_eq(
                                                USort::Type(Level::succ(u1.clone())),
                                                Term::sort(USort::Type(u1.clone())),
                                                (**a1).clone(),
                                                (**a2).clone(),
                                            );
                                            whnf(fuel, env, &rhs)
                                        }
                                        (LevelEq::Disjoint, _) | (_, LevelEq::Disjoint) => {
                                            Ok(Term::EmptyS)
                                        }
                                        _ => Ok(Term::obs_eq(
                                            USort::Type(lu.clone()),
                                            Term::sort(USort::Type(u.clone())),
                                            l_w,
                                            r_w,
                                        )),
                                    }
                                }
                                (
                                    Term::Pi(_, ds1, cs1, a1, b1),
                                    Term::Pi(_, ds2, cs2, a2, b2),
                                ) => match (ds1.decide_eq(ds2), cs1.decide_eq(cs2)) {
                                    (LevelEq::Equal, LevelEq::Equal) => {
                                        let rhs = Term::obs_eq_pi_ty_rhs(ds1, cs1, a1, b1, a2, b2);
                                        whnf(fuel, env, &rhs)
                                    }
                                    (LevelEq::Disjoint, _) | (_, LevelEq::Disjoint) => {
                                        Ok(Term::EmptyS)
                                    }
                                    _ => Ok(Term::obs_eq(
                                        USort::Type(lu.clone()),
                                        Term::sort(USort::Type(u.clone())),
                                        l_w,
                                        r_w,
                                    )),
                                },
                                (
                                    Term::Sigma(_, fs1, ss1, a1, b1),
                                    Term::Sigma(_, fs2, ss2, a2, b2),
                                ) => match (fs1.decide_eq(fs2), ss1.decide_eq(ss2)) {
                                    (LevelEq::Equal, LevelEq::Equal) => {
                                        let rhs =
                                            Term::obs_eq_sigma_ty_rhs(fs1, ss1, a1, b1, a2, b2);
                                        whnf(fuel, env, &rhs)
                                    }
                                    (LevelEq::Disjoint, _) | (_, LevelEq::Disjoint) => {
                                        Ok(Term::EmptyS)
                                    }
                                    _ => Ok(Term::obs_eq(
                                        USort::Type(lu.clone()),
                                        Term::sort(USort::Type(u.clone())),
                                        l_w,
                                        r_w,
                                    )),
                                },
                                (Term::WType(u1, a1, b1), Term::WType(u2, a2, b2)) => {
                                    match u1.decide_eq(u2) {
                                        LevelEq::Equal => {
                                            let rhs = Term::obs_eq_w_ty_rhs(u1, a1, b1, a2, b2);
                                            whnf(fuel, env, &rhs)
                                        }
                                        LevelEq::Disjoint => Ok(Term::EmptyS),
                                        LevelEq::Unknown => Ok(Term::obs_eq(
                                            USort::Type(lu.clone()),
                                            Term::sort(USort::Type(u.clone())),
                                            l_w,
                                            r_w,
                                        )),
                                    }
                                }
                                (Term::Quot(u1, a1, r1, _), Term::Quot(u2, a2, r2, _)) => {
                                    match u1.decide_eq(u2) {
                                        LevelEq::Equal => {
                                            let rhs = Term::obs_eq_quot_ty_rhs(u1, a1, r1, a2, r2);
                                            whnf(fuel, env, &rhs)
                                        }
                                        LevelEq::Disjoint => Ok(Term::EmptyS),
                                        LevelEq::Unknown => Ok(Term::obs_eq(
                                            USort::Type(lu.clone()),
                                            Term::sort(USort::Type(u.clone())),
                                            l_w,
                                            r_w,
                                        )),
                                    }
                                }
                                _ => match (l_w.type_head_tag(), r_w.type_head_tag()) {
                                    (Some(t1), Some(t2)) if t1 != t2 => Ok(Term::EmptyS),
                                    _ => Ok(Term::obs_eq(
                                        USort::Type(lu.clone()),
                                        Term::sort(USort::Type(u.clone())),
                                        l_w,
                                        r_w,
                                    )),
                                },
                            }
                        } else {
                            Ok(Term::obs_eq(
                                USort::Type(lu.clone()),
                                ty_w,
                                (**l).clone(),
                                (**r).clone(),
                            ))
                        }
                    }
                    _ => Ok(Term::obs_eq(
                        USort::Type(lu.clone()),
                        ty_w,
                        (**l).clone(),
                        (**r).clone(),
                    )),
                }
            }
        },
        Term::Cast(u, f_ty, t_ty, eq, val) => {
            let f_w = whnf(fuel, env, f_ty)?;
            let t_w = whnf(fuel, env, t_ty)?;
            match (&f_w, &t_w) {
                (Term::Sort(s1), Term::Sort(s2)) => {
                    if s1.eqv(s2) {
                        whnf(fuel, env, val)
                    } else {
                        Ok(Term::cast(
                            u.clone(),
                            f_w,
                            t_w,
                            (**eq).clone(),
                            (**val).clone(),
                        ))
                    }
                }
                (Term::Unit, Term::Unit)
                | (Term::Empty, Term::Empty)
                | (Term::Bool, Term::Bool) => whnf(fuel, env, val),
                (Term::ULift(u1, v1, a1), Term::ULift(u2, v2, a2)) => {
                    if u1.eqv(u2) && v1.eqv(v2) {
                        let rhs = Term::ulift_mk(
                            u2.clone(),
                            v2.clone(),
                            (**a2).clone(),
                            Term::cast(
                                u1.clone(),
                                (**a1).clone(),
                                (**a2).clone(),
                                (**eq).clone(),
                                Term::ulift_down(
                                    u1.clone(),
                                    v1.clone(),
                                    (**a1).clone(),
                                    (**val).clone(),
                                ),
                            ),
                        );
                        whnf(fuel, env, &rhs)
                    } else {
                        Ok(Term::cast(
                            u.clone(),
                            f_w,
                            t_w,
                            (**eq).clone(),
                            (**val).clone(),
                        ))
                    }
                }
                (Term::Pi(nm, ds1, cs1, a1, b1), Term::Pi(_, ds2, cs2, a2, b2)) => {
                    if ds1.eqv(ds2) && cs1.eqv(cs2) {
                        let rhs = Term::cast_pi_rhs(nm, ds1, cs1, a1, b1, a2, b2, eq, val);
                        whnf(fuel, env, &rhs)
                    } else {
                        Ok(Term::cast(
                            u.clone(),
                            f_w,
                            t_w,
                            (**eq).clone(),
                            (**val).clone(),
                        ))
                    }
                }
                (Term::Sigma(nm, fs1, ss1, a1, b1), Term::Sigma(_, fs2, ss2, a2, b2)) => {
                    if fs1.eqv(fs2) && ss1.eqv(ss2) {
                        let rhs = Term::cast_sigma_rhs(nm, fs1, ss1, a1, b1, a2, b2, eq, val);
                        whnf(fuel, env, &rhs)
                    } else {
                        Ok(Term::cast(
                            u.clone(),
                            f_w,
                            t_w,
                            (**eq).clone(),
                            (**val).clone(),
                        ))
                    }
                }
                (Term::WType(u1, a1, b1), Term::WType(u2, a2, b2)) => {
                    if u1.eqv(u2) {
                        let v_w = whnf(fuel, env, val)?;
                        match &v_w {
                            Term::Sup(_, _, _, val_a, val_f) => {
                                let rhs =
                                    Term::cast_w_rhs(u, u1, u2, a1, b1, a2, b2, eq, val_a, val_f);
                                whnf(fuel, env, &rhs)
                            }
                            _ => Ok(Term::cast(u.clone(), f_w, t_w, (**eq).clone(), v_w)),
                        }
                    } else {
                        Ok(Term::cast(
                            u.clone(),
                            f_w,
                            t_w,
                            (**eq).clone(),
                            (**val).clone(),
                        ))
                    }
                }
                (Term::Quot(u1, a1, _, _), Term::Quot(u2, a2, r2, e2)) => {
                    if u1.eqv(u2) {
                        let v_w = whnf(fuel, env, val)?;
                        match &v_w {
                            Term::QuotMk(_, _, _, _, val_a) => {
                                let rhs = Term::cast_quot_rhs(u1, u2, a1, a2, r2, e2, eq, val_a);
                                whnf(fuel, env, &rhs)
                            }
                            _ => Ok(Term::cast(u.clone(), f_w, t_w, (**eq).clone(), v_w)),
                        }
                    } else {
                        Ok(Term::cast(
                            u.clone(),
                            f_w,
                            t_w,
                            (**eq).clone(),
                            (**val).clone(),
                        ))
                    }
                }
                _ => Ok(Term::cast(
                    u.clone(),
                    f_w,
                    t_w,
                    (**eq).clone(),
                    (**val).clone(),
                )),
            }
        }
        other => Ok(other.clone()),
    }
}

/// Pointwise algebraic equality on level slices.
pub fn levels_eqv_bool(ls1: &[Level], ls2: &[Level]) -> bool {
    if ls1.len() != ls2.len() {
        return false;
    }
    ls1.iter().zip(ls2.iter()).all(|(a, b)| a.eqv(b))
}

// ==================== 2. Mutually Recursive Type-Directed Conversion & Bidirectional Checker ====================

fn check_neu_bool(fuel: usize, env: &Env, ctx: &Ctx, w1: &Term, w2: &Term) -> KResult<bool> {
    match is_def_eq_neu(fuel, env, ctx, w1, w2) {
        Ok(_) => Ok(true),
        Err(KernelError::FuelExhausted) => Err(KernelError::FuelExhausted),
        Err(_) => Ok(false),
    }
}

/// Type-directed definitional equality `is_def_eq(fuel, env, ctx, t1, t2, ty)`.
pub fn is_def_eq(
    fuel: usize,
    env: &Env,
    ctx: &Ctx,
    t1: &Term,
    t2: &Term,
    ty: &Term,
) -> KResult<bool> {
    let Some(fuel) = fuel.checked_sub(1) else {
        return Err(KernelError::FuelExhausted);
    };
    // Fast path: exact syntactic identity (`DecidableEq Term`)
    if t1 == t2 {
        return Ok(true);
    }
    // Strict `SProp` proof irrelevance: if `ty : SProp`, any two terms at `ty` are equal.
    if let Ok(USort::SProp) = check_type(fuel, env, ctx, ty) {
        return Ok(true);
    }
    let ty_w = whnf(fuel, env, ty)?;
    match &ty_w {
        Term::Pi(_, _, _, a, b) => {
            let ext = ctx.extend((**a).clone());
            is_def_eq(
                fuel,
                env,
                &ext,
                &Term::app(t1.shift(1, 0), Term::var(0)),
                &Term::app(t2.shift(1, 0), Term::var(0)),
                b,
            )
        }
        Term::Sigma(_, _, _, a, b) => {
            let fst1 = Term::fst(t1.clone());
            let fst2 = Term::fst(t2.clone());
            if !is_def_eq(fuel, env, ctx, &fst1, &fst2, a)? {
                return Ok(false);
            }
            is_def_eq(
                fuel,
                env,
                ctx,
                &Term::snd(t1.clone()),
                &Term::snd(t2.clone()),
                &b.subst(0, &fst1),
            )
        }
        Term::ULift(u, v, a) => is_def_eq(
            fuel,
            env,
            ctx,
            &Term::ulift_down(u.clone(), v.clone(), (**a).clone(), t1.clone()),
            &Term::ulift_down(u.clone(), v.clone(), (**a).clone(), t2.clone()),
            a,
        ),
        Term::Unit | Term::Empty => Ok(true),
        _ => {
            let w1 = whnf(fuel, env, t1)?;
            let w2 = whnf(fuel, env, t2)?;
            if w1 == w2 {
                return Ok(true);
            }
            match &ty_w {
                Term::Bool => match (&w1, &w2) {
                    (Term::BTrue, Term::BTrue) | (Term::BFalse, Term::BFalse) => Ok(true),
                    _ => check_neu_bool(fuel, env, ctx, &w1, &w2),
                },
                Term::WType(u, a, b) => match (&w1, &w2) {
                    (Term::Sup(_, _, _, a1, f1), Term::Sup(_, _, _, a2, f2)) => {
                        if !is_def_eq(fuel, env, ctx, a1, a2, a)? {
                            return Ok(false);
                        }
                        let f_ty = Term::pi(
                            "_",
                            USort::Type(u.clone()),
                            USort::Type(u.clone()),
                            Term::app((**b).clone(), (**a1).clone()),
                            Term::w_type(u.clone(), (**a).clone(), (**b).clone()).shift(1, 0),
                        );
                        is_def_eq(fuel, env, ctx, f1, f2, &f_ty)
                    }
                    _ => check_neu_bool(fuel, env, ctx, &w1, &w2),
                },
                Term::Quot(_, a, _, _) => match (&w1, &w2) {
                    (Term::QuotMk(_, _, _, _, a1), Term::QuotMk(_, _, _, _, a2)) => {
                        is_def_eq(fuel, env, ctx, a1, a2, a)
                    }
                    _ => check_neu_bool(fuel, env, ctx, &w1, &w2),
                },
                Term::Sort(_) => match (&w1, &w2) {
                    (Term::Sort(s1), Term::Sort(s2)) => Ok(s1.eqv(s2)),
                    (Term::ULift(u1, v1, a1), Term::ULift(u2, v2, a2)) => {
                        if u1.eqv(u2) && v1.eqv(v2) {
                            is_def_eq(
                                fuel,
                                env,
                                ctx,
                                a1,
                                a2,
                                &Term::sort(USort::Type(u1.clone())),
                            )
                        } else {
                            Ok(false)
                        }
                    }
                    (Term::Pi(_, ds1, cs1, a1, b1), Term::Pi(_, ds2, cs2, a2, b2)) => {
                        if ds1.eqv(ds2) && cs1.eqv(cs2) {
                            if !is_def_eq(fuel, env, ctx, a1, a2, &Term::sort(ds1.clone()))? {
                                return Ok(false);
                            }
                            let ext = ctx.extend((**a1).clone());
                            is_def_eq(fuel, env, &ext, b1, b2, &Term::sort(cs1.clone()))
                        } else {
                            Ok(false)
                        }
                    }
                    (Term::Sigma(_, fs1, ss1, a1, b1), Term::Sigma(_, fs2, ss2, a2, b2)) => {
                        if fs1.eqv(fs2) && ss1.eqv(ss2) {
                            if !is_def_eq(fuel, env, ctx, a1, a2, &Term::sort(fs1.clone()))? {
                                return Ok(false);
                            }
                            let ext = ctx.extend((**a1).clone());
                            is_def_eq(fuel, env, &ext, b1, b2, &Term::sort(ss1.clone()))
                        } else {
                            Ok(false)
                        }
                    }
                    (Term::UnitS, Term::UnitS)
                    | (Term::EmptyS, Term::EmptyS)
                    | (Term::Unit, Term::Unit)
                    | (Term::Empty, Term::Empty)
                    | (Term::Bool, Term::Bool) => Ok(true),
                    (Term::WType(u1, a1, b1), Term::WType(u2, a2, b2)) => {
                        if u1.eqv(u2) {
                            if !is_def_eq(
                                fuel,
                                env,
                                ctx,
                                a1,
                                a2,
                                &Term::sort(USort::Type(u1.clone())),
                            )? {
                                return Ok(false);
                            }
                            let b_ty = Term::pi(
                                "_",
                                USort::Type(u1.clone()),
                                USort::Type(Level::succ(u1.clone())),
                                (**a1).clone(),
                                Term::sort(USort::Type(u1.clone())),
                            );
                            is_def_eq(fuel, env, ctx, b1, b2, &b_ty)
                        } else {
                            Ok(false)
                        }
                    }
                    (Term::Quot(u1, a1, r1, _), Term::Quot(u2, a2, r2, _)) => {
                        if u1.eqv(u2) {
                            if !is_def_eq(
                                fuel,
                                env,
                                ctx,
                                a1,
                                a2,
                                &Term::sort(USort::Type(u1.clone())),
                            )? {
                                return Ok(false);
                            }
                            let r_ty = Term::pi(
                                "_",
                                USort::Type(u1.clone()),
                                USort::Type(u1.clone()),
                                (**a1).clone(),
                                Term::pi(
                                    "_",
                                    USort::Type(u1.clone()),
                                    USort::Type(Level::Zero),
                                    a1.shift(1, 0),
                                    Term::sort(USort::SProp),
                                ),
                            );
                            is_def_eq(fuel, env, ctx, r1, r2, &r_ty)
                        } else {
                            Ok(false)
                        }
                    }
                    (Term::ObsEq(s1, a1, l1, r1), Term::ObsEq(s2, a2, l2, r2)) => {
                        if s1.eqv(s2) {
                            if !is_def_eq(fuel, env, ctx, a1, a2, &Term::sort(s1.clone()))? {
                                return Ok(false);
                            }
                            if !is_def_eq(fuel, env, ctx, l1, l2, a1)? {
                                return Ok(false);
                            }
                            is_def_eq(fuel, env, ctx, r1, r2, a1)
                        } else {
                            Ok(false)
                        }
                    }
                    _ => check_neu_bool(fuel, env, ctx, &w1, &w2),
                },
                _ => check_neu_bool(fuel, env, ctx, &w1, &w2),
            }
        }
    }
}

fn type_mismatch(expected: Term, got: Term) -> KernelError {
    KernelError::TypeMismatch {
        expected: Box::new(expected),
        got: Box::new(got),
    }
}

/// Structural comparison of neutral terms, synthesizing their common type `T`.
pub fn is_def_eq_neu(
    fuel: usize,
    env: &Env,
    ctx: &Ctx,
    n1: &Term,
    n2: &Term,
) -> KResult<Term> {
    let Some(fuel) = fuel.checked_sub(1) else {
        return Err(KernelError::FuelExhausted);
    };
    match (n1, n2) {
        (Term::Var(i1), Term::Var(i2)) => {
            if i1 == i2 {
                match ctx.get(*i1) {
                    Some(a) => Ok(a.shift(i1.saturating_add(1), 0)),
                    None => Err(KernelError::UnboundVar(*i1)),
                }
            } else {
                Err(type_mismatch(n1.clone(), n2.clone()))
            }
        }
        (Term::Const(c1, ls1), Term::Const(c2, ls2)) => {
            if c1 == c2 && levels_eqv_bool(ls1, ls2) {
                match env.lookup(c1) {
                    Some(d) => {
                        let ups = Env::decl_univ_params(d);
                        if ups.len() == ls1.len() {
                            let lmap = Env::level_map(ups, ls1);
                            Ok(Env::decl_type(d).subst_levels(&lmap))
                        } else {
                            Err(KernelError::UnivArityMismatch {
                                name: c1.clone(),
                                expected: ups.len(),
                                got: ls1.len(),
                            })
                        }
                    }
                    None => Err(KernelError::UnknownConst(c1.clone())),
                }
            } else {
                Err(type_mismatch(n1.clone(), n2.clone()))
            }
        }
        (Term::App(f1, a1), Term::App(f2, a2)) => {
            let f_ty = is_def_eq_neu(fuel, env, ctx, f1, f2)?;
            let f_ty_w = whnf(fuel, env, &f_ty)?;
            match f_ty_w {
                Term::Pi(_, _, _, a, b) => {
                    if is_def_eq(fuel, env, ctx, a1, a2, &a)? {
                        Ok(b.subst(0, a1))
                    } else {
                        Err(type_mismatch((**a1).clone(), (**a2).clone()))
                    }
                }
                other => Err(KernelError::ExpectedPi(Box::new(other))),
            }
        }
        (Term::Fst(p1), Term::Fst(p2)) => {
            let p_ty = is_def_eq_neu(fuel, env, ctx, p1, p2)?;
            let p_ty_w = whnf(fuel, env, &p_ty)?;
            match p_ty_w {
                Term::Sigma(_, _, _, a, _) => Ok(*a),
                other => Err(KernelError::ExpectedSigma(Box::new(other))),
            }
        }
        (Term::Snd(p1), Term::Snd(p2)) => {
            let p_ty = is_def_eq_neu(fuel, env, ctx, p1, p2)?;
            let p_ty_w = whnf(fuel, env, &p_ty)?;
            match p_ty_w {
                Term::Sigma(_, _, _, _, b) => Ok(b.subst(0, &Term::fst((**p1).clone()))),
                other => Err(KernelError::ExpectedSigma(Box::new(other))),
            }
        }
        (Term::ULiftDown(u1, v1, a1, x1), Term::ULiftDown(u2, v2, a2, x2)) => {
            if u1.eqv(u2) && v1.eqv(v2) {
                if !is_def_eq(
                    fuel,
                    env,
                    ctx,
                    a1,
                    a2,
                    &Term::sort(USort::Type(u1.clone())),
                )? {
                    return Err(type_mismatch((**a1).clone(), (**a2).clone()));
                }
                let ul = Term::ulift(u1.clone(), v1.clone(), (**a1).clone());
                if is_def_eq(fuel, env, ctx, x1, x2, &ul)? {
                    Ok((**a1).clone())
                } else {
                    Err(type_mismatch((**x1).clone(), (**x2).clone()))
                }
            } else {
                Err(type_mismatch(n1.clone(), n2.clone()))
            }
        }
        (Term::Exfalso(a1, _), Term::Exfalso(a2, _)) => {
            let s = check_type(fuel, env, ctx, a1)?;
            if is_def_eq(fuel, env, ctx, a1, a2, &Term::sort(s))? {
                Ok((**a1).clone())
            } else {
                Err(type_mismatch((**a1).clone(), (**a2).clone()))
            }
        }
        (Term::UnitRec(ms1, m1, o1, sc1), Term::UnitRec(ms2, m2, o2, sc2)) => {
            if ms1.eqv(ms2) {
                let m_ty = Term::pi(
                    "_",
                    USort::type0(),
                    ms1.sort_of(),
                    Term::Unit,
                    Term::sort(ms1.clone()),
                );
                if !is_def_eq(fuel, env, ctx, m1, m2, &m_ty)? {
                    return Err(type_mismatch((**m1).clone(), (**m2).clone()));
                }
                if !is_def_eq(fuel, env, ctx, o1, o2, &Term::app((**m1).clone(), Term::Tt))? {
                    return Err(type_mismatch((**o1).clone(), (**o2).clone()));
                }
                if is_def_eq(fuel, env, ctx, sc1, sc2, &Term::Unit)? {
                    Ok(Term::app((**m1).clone(), (**sc1).clone()))
                } else {
                    Err(type_mismatch((**sc1).clone(), (**sc2).clone()))
                }
            } else {
                Err(type_mismatch(n1.clone(), n2.clone()))
            }
        }
        (Term::EmptyRec(ms1, m1, sc1), Term::EmptyRec(ms2, m2, sc2)) => {
            if ms1.eqv(ms2) {
                let m_ty = Term::pi(
                    "_",
                    USort::type0(),
                    ms1.sort_of(),
                    Term::Empty,
                    Term::sort(ms1.clone()),
                );
                if !is_def_eq(fuel, env, ctx, m1, m2, &m_ty)? {
                    return Err(type_mismatch((**m1).clone(), (**m2).clone()));
                }
                if is_def_eq(fuel, env, ctx, sc1, sc2, &Term::Empty)? {
                    Ok(Term::app((**m1).clone(), (**sc1).clone()))
                } else {
                    Err(type_mismatch((**sc1).clone(), (**sc2).clone()))
                }
            } else {
                Err(type_mismatch(n1.clone(), n2.clone()))
            }
        }
        (Term::BoolRec(ms1, m1, t1, f1, sc1), Term::BoolRec(ms2, m2, t2, f2, sc2)) => {
            if ms1.eqv(ms2) {
                let m_ty = Term::pi(
                    "_",
                    USort::type0(),
                    ms1.sort_of(),
                    Term::Bool,
                    Term::sort(ms1.clone()),
                );
                if !is_def_eq(fuel, env, ctx, m1, m2, &m_ty)? {
                    return Err(type_mismatch((**m1).clone(), (**m2).clone()));
                }
                if !is_def_eq(fuel, env, ctx, t1, t2, &Term::app((**m1).clone(), Term::BTrue))? {
                    return Err(type_mismatch((**t1).clone(), (**t2).clone()));
                }
                if !is_def_eq(fuel, env, ctx, f1, f2, &Term::app((**m1).clone(), Term::BFalse))? {
                    return Err(type_mismatch((**f1).clone(), (**f2).clone()));
                }
                if is_def_eq(fuel, env, ctx, sc1, sc2, &Term::Bool)? {
                    Ok(Term::app((**m1).clone(), (**sc1).clone()))
                } else {
                    Err(type_mismatch((**sc1).clone(), (**sc2).clone()))
                }
            } else {
                Err(type_mismatch(n1.clone(), n2.clone()))
            }
        }
        (
            Term::WRec(u1, a1, b1, ms1, m1, st1, sc1),
            Term::WRec(u2, a2, b2, ms2, m2, st2, sc2),
        ) => {
            if u1.eqv(u2) && ms1.eqv(ms2) {
                if !is_def_eq(
                    fuel,
                    env,
                    ctx,
                    a1,
                    a2,
                    &Term::sort(USort::Type(u1.clone())),
                )? {
                    return Err(type_mismatch((**a1).clone(), (**a2).clone()));
                }
                let b_ty = Term::pi(
                    "_",
                    USort::Type(u1.clone()),
                    USort::Type(Level::succ(u1.clone())),
                    (**a1).clone(),
                    Term::sort(USort::Type(u1.clone())),
                );
                if !is_def_eq(fuel, env, ctx, b1, b2, &b_ty)? {
                    return Err(type_mismatch((**b1).clone(), (**b2).clone()));
                }
                let w1 = Term::w_type(u1.clone(), (**a1).clone(), (**b1).clone());
                let m_ty = Term::pi(
                    "_",
                    USort::Type(u1.clone()),
                    ms1.sort_of(),
                    w1.clone(),
                    Term::sort(ms1.clone()),
                );
                if !is_def_eq(fuel, env, ctx, m1, m2, &m_ty)? {
                    return Err(type_mismatch((**m1).clone(), (**m2).clone()));
                }
                let st_ty = Term::w_step_type(u1, a1, b1, ms1, m1);
                if !is_def_eq(fuel, env, ctx, st1, st2, &st_ty)? {
                    return Err(type_mismatch((**st1).clone(), (**st2).clone()));
                }
                if is_def_eq(fuel, env, ctx, sc1, sc2, &w1)? {
                    Ok(Term::app((**m1).clone(), (**sc1).clone()))
                } else {
                    Err(type_mismatch((**sc1).clone(), (**sc2).clone()))
                }
            } else {
                Err(type_mismatch(n1.clone(), n2.clone()))
            }
        }
        (
            Term::QuotRec(u1, a1, r1, e1, ms1, m1, o1, _, sc1),
            Term::QuotRec(u2, a2, r2, _, ms2, m2, o2, _, sc2),
        ) => {
            if u1.eqv(u2) && ms1.eqv(ms2) {
                if !is_def_eq(
                    fuel,
                    env,
                    ctx,
                    a1,
                    a2,
                    &Term::sort(USort::Type(u1.clone())),
                )? {
                    return Err(type_mismatch((**a1).clone(), (**a2).clone()));
                }
                let r_ty = Term::pi(
                    "_",
                    USort::Type(u1.clone()),
                    USort::Type(u1.clone()),
                    (**a1).clone(),
                    Term::pi(
                        "_",
                        USort::Type(u1.clone()),
                        USort::Type(Level::Zero),
                        a1.shift(1, 0),
                        Term::sort(USort::SProp),
                    ),
                );
                if !is_def_eq(fuel, env, ctx, r1, r2, &r_ty)? {
                    return Err(type_mismatch((**r1).clone(), (**r2).clone()));
                }
                let q1 = Term::quot(u1.clone(), (**a1).clone(), (**r1).clone(), (**e1).clone());
                let m_ty = Term::pi(
                    "_",
                    USort::Type(u1.clone()),
                    ms1.sort_of(),
                    q1.clone(),
                    Term::sort(ms1.clone()),
                );
                if !is_def_eq(fuel, env, ctx, m1, m2, &m_ty)? {
                    return Err(type_mismatch((**m1).clone(), (**m2).clone()));
                }
                let o_ty = Term::quot_on_mk_type(u1, a1, r1, e1, ms1, m1);
                if !is_def_eq(fuel, env, ctx, o1, o2, &o_ty)? {
                    return Err(type_mismatch((**o1).clone(), (**o2).clone()));
                }
                if is_def_eq(fuel, env, ctx, sc1, sc2, &q1)? {
                    Ok(Term::app((**m1).clone(), (**sc1).clone()))
                } else {
                    Err(type_mismatch((**sc1).clone(), (**sc2).clone()))
                }
            } else {
                Err(type_mismatch(n1.clone(), n2.clone()))
            }
        }
        (Term::Cast(u1, f1, t1, _, v1), Term::Cast(u2, f2, t2, _, v2)) => {
            if u1.eqv(u2) {
                let s_ty = Term::sort(USort::Type(u1.clone()));
                if !is_def_eq(fuel, env, ctx, f1, f2, &s_ty)? {
                    return Err(type_mismatch((**f1).clone(), (**f2).clone()));
                }
                if !is_def_eq(fuel, env, ctx, t1, t2, &s_ty)? {
                    return Err(type_mismatch((**t1).clone(), (**t2).clone()));
                }
                if is_def_eq(fuel, env, ctx, v1, v2, f1)? {
                    Ok((**t1).clone())
                } else {
                    Err(type_mismatch((**v1).clone(), (**v2).clone()))
                }
            } else {
                Err(type_mismatch(n1.clone(), n2.clone()))
            }
        }
        _ => Err(type_mismatch(n1.clone(), n2.clone())),
    }
}

/// Type-checking a term as a sort.
pub fn check_type(fuel: usize, env: &Env, ctx: &Ctx, a: &Term) -> KResult<USort> {
    let Some(fuel) = fuel.checked_sub(1) else {
        return Err(KernelError::FuelExhausted);
    };
    let ty = infer(fuel, env, ctx, a)?;
    let ty_w = whnf(fuel, env, &ty)?;
    match ty_w {
        Term::Sort(s) => Ok(s),
        _ => Err(KernelError::ExpectedSort(Box::new(a.clone()))),
    }
}

/// Checking a term against an expected type.
pub fn check(fuel: usize, env: &Env, ctx: &Ctx, t: &Term, expected: &Term) -> KResult<()> {
    let Some(fuel) = fuel.checked_sub(1) else {
        return Err(KernelError::FuelExhausted);
    };
    let inferred = infer(fuel, env, ctx, t)?;
    let s = check_type(fuel, env, ctx, expected)?;
    let ok = is_def_eq(fuel, env, ctx, &inferred, expected, &Term::sort(s))?;
    if ok {
        Ok(())
    } else {
        Err(type_mismatch(expected.clone(), inferred))
    }
}

/// Bidirectional type synthesis covering all 37 fixed-arity constructors of `Term`.
pub fn infer(fuel: usize, env: &Env, ctx: &Ctx, t: &Term) -> KResult<Term> {
    let Some(fuel) = fuel.checked_sub(1) else {
        return Err(KernelError::FuelExhausted);
    };
    match t {
        Term::Var(ix) => match ctx.get(*ix) {
            Some(a) => Ok(a.shift(ix.saturating_add(1), 0)),
            None => Err(KernelError::UnboundVar(*ix)),
        },
        Term::Const(name, ls) => match env.lookup(name) {
            Some(d) => {
                let ups = Env::decl_univ_params(d);
                if ups.len() == ls.len() {
                    let lmap = Env::level_map(ups, ls);
                    Ok(Env::decl_type(d).subst_levels(&lmap))
                } else {
                    Err(KernelError::UnivArityMismatch {
                        name: name.clone(),
                        expected: ups.len(),
                        got: ls.len(),
                    })
                }
            }
            None => Err(KernelError::UnknownConst(name.clone())),
        },
        Term::Sort(s) => Ok(Term::sort(s.sort_of())),
        Term::ULift(u, v, a) => {
            check(fuel, env, ctx, a, &Term::sort(USort::Type(u.clone())))?;
            Ok(Term::sort(USort::Type(Level::mk_max(u.clone(), v.clone()))))
        }
        Term::ULiftMk(u, v, a, x) => {
            check(fuel, env, ctx, a, &Term::sort(USort::Type(u.clone())))?;
            check(fuel, env, ctx, x, a)?;
            Ok(Term::ulift(u.clone(), v.clone(), (**a).clone()))
        }
        Term::ULiftDown(u, v, a, x) => {
            check(fuel, env, ctx, a, &Term::sort(USort::Type(u.clone())))?;
            let ul = Term::ulift(u.clone(), v.clone(), (**a).clone());
            check(fuel, env, ctx, x, &ul)?;
            Ok((**a).clone())
        }
        Term::Pi(_, ds, cs, a, b) => {
            check(fuel, env, ctx, a, &Term::sort(ds.clone()))?;
            let ext = ctx.extend((**a).clone());
            check(fuel, env, &ext, b, &Term::sort(cs.clone()))?;
            Ok(Term::sort(USort::pi_sort(ds, cs)))
        }
        Term::Lam(nm, a, body) => {
            let ds = check_type(fuel, env, ctx, a)?;
            let ext = ctx.extend((**a).clone());
            let b = infer(fuel, env, &ext, body)?;
            let cs = check_type(fuel, env, &ext, &b)?;
            Ok(Term::pi(nm.clone(), ds, cs, (**a).clone(), b))
        }
        Term::App(f, a) => {
            let f_ty = infer(fuel, env, ctx, f)?;
            let f_ty_w = whnf(fuel, env, &f_ty)?;
            match f_ty_w {
                Term::Pi(_, _, _, dom, cod) => {
                    check(fuel, env, ctx, a, &dom)?;
                    Ok(cod.subst(0, a))
                }
                other => Err(KernelError::ExpectedPi(Box::new(other))),
            }
        }
        Term::Sigma(_, fs, ss, a, b) => {
            check(fuel, env, ctx, a, &Term::sort(fs.clone()))?;
            let ext = ctx.extend((**a).clone());
            check(fuel, env, &ext, b, &Term::sort(ss.clone()))?;
            Ok(Term::sort(USort::sigma_sort(fs, ss)))
        }
        Term::Pair(a, b, sig_ty) => match sig_ty.as_ref() {
            Term::Sigma(_, fs, ss, fst_ty, snd_ty) => {
                check(
                    fuel,
                    env,
                    ctx,
                    sig_ty,
                    &Term::sort(USort::sigma_sort(fs, ss)),
                )?;
                check(fuel, env, ctx, a, fst_ty)?;
                check(fuel, env, ctx, b, &snd_ty.subst(0, a))?;
                Ok((**sig_ty).clone())
            }
            other => Err(KernelError::ExpectedSigma(Box::new(other.clone()))),
        },
        Term::Fst(p) => {
            let p_ty = infer(fuel, env, ctx, p)?;
            let p_ty_w = whnf(fuel, env, &p_ty)?;
            match p_ty_w {
                Term::Sigma(_, _, _, a, _) => Ok(*a),
                other => Err(KernelError::ExpectedSigma(Box::new(other))),
            }
        }
        Term::Snd(p) => {
            let p_ty = infer(fuel, env, ctx, p)?;
            let p_ty_w = whnf(fuel, env, &p_ty)?;
            match p_ty_w {
                Term::Sigma(_, _, _, _, b) => Ok(b.subst(0, &Term::fst((**p).clone()))),
                other => Err(KernelError::ExpectedSigma(Box::new(other))),
            }
        }
        Term::UnitS | Term::EmptyS => Ok(Term::sort(USort::SProp)),
        Term::TtS => Ok(Term::UnitS),
        Term::Exfalso(a, p) => {
            let _ = check_type(fuel, env, ctx, a)?;
            check(fuel, env, ctx, p, &Term::EmptyS)?;
            Ok((**a).clone())
        }
        Term::Unit | Term::Empty | Term::Bool => Ok(Term::sort(USort::type0())),
        Term::Tt => Ok(Term::Unit),
        Term::UnitRec(ms, m, on_tt, sc) => {
            let m_ty = Term::pi(
                "_",
                USort::type0(),
                ms.sort_of(),
                Term::Unit,
                Term::sort(ms.clone()),
            );
            check(fuel, env, ctx, m, &m_ty)?;
            check(fuel, env, ctx, on_tt, &Term::app((**m).clone(), Term::Tt))?;
            check(fuel, env, ctx, sc, &Term::Unit)?;
            Ok(Term::app((**m).clone(), (**sc).clone()))
        }
        Term::EmptyRec(ms, m, sc) => {
            let m_ty = Term::pi(
                "_",
                USort::type0(),
                ms.sort_of(),
                Term::Empty,
                Term::sort(ms.clone()),
            );
            check(fuel, env, ctx, m, &m_ty)?;
            check(fuel, env, ctx, sc, &Term::Empty)?;
            Ok(Term::app((**m).clone(), (**sc).clone()))
        }
        Term::BTrue | Term::BFalse => Ok(Term::Bool),
        Term::BoolRec(ms, m, on_t, on_f, sc) => {
            let m_ty = Term::pi(
                "_",
                USort::type0(),
                ms.sort_of(),
                Term::Bool,
                Term::sort(ms.clone()),
            );
            check(fuel, env, ctx, m, &m_ty)?;
            check(fuel, env, ctx, on_t, &Term::app((**m).clone(), Term::BTrue))?;
            check(fuel, env, ctx, on_f, &Term::app((**m).clone(), Term::BFalse))?;
            check(fuel, env, ctx, sc, &Term::Bool)?;
            Ok(Term::app((**m).clone(), (**sc).clone()))
        }
        Term::WType(u, a, b) => {
            let su = USort::Type(u.clone());
            check(fuel, env, ctx, a, &Term::sort(su.clone()))?;
            let b_ty = Term::pi(
                "_",
                su.clone(),
                USort::Type(Level::succ(u.clone())),
                (**a).clone(),
                Term::sort(su.clone()),
            );
            check(fuel, env, ctx, b, &b_ty)?;
            Ok(Term::sort(su))
        }
        Term::Sup(u, a, b, val_a, val_f) => {
            let su = USort::Type(u.clone());
            let w = Term::w_type(u.clone(), (**a).clone(), (**b).clone());
            check(fuel, env, ctx, &w, &Term::sort(su.clone()))?;
            check(fuel, env, ctx, val_a, a)?;
            let f_ty = Term::pi(
                "_",
                su.clone(),
                su,
                Term::app((**b).clone(), (**val_a).clone()),
                w.shift(1, 0),
            );
            check(fuel, env, ctx, val_f, &f_ty)?;
            Ok(w)
        }
        Term::WRec(u, a, b, ms, m, step, sc) => {
            let su = USort::Type(u.clone());
            let w = Term::w_type(u.clone(), (**a).clone(), (**b).clone());
            check(fuel, env, ctx, &w, &Term::sort(su.clone()))?;
            let m_ty = Term::pi("_", su, ms.sort_of(), w.clone(), Term::sort(ms.clone()));
            check(fuel, env, ctx, m, &m_ty)?;
            let st_ty = Term::w_step_type(u, a, b, ms, m);
            check(fuel, env, ctx, step, &st_ty)?;
            check(fuel, env, ctx, sc, &w)?;
            Ok(Term::app((**m).clone(), (**sc).clone()))
        }
        Term::Quot(u, a, r, e) => {
            let su = USort::Type(u.clone());
            check(fuel, env, ctx, a, &Term::sort(su.clone()))?;
            let r_ty = Term::pi(
                "_",
                su.clone(),
                su.clone(),
                (**a).clone(),
                Term::pi(
                    "_",
                    su.clone(),
                    USort::Type(Level::Zero),
                    a.shift(1, 0),
                    Term::sort(USort::SProp),
                ),
            );
            check(fuel, env, ctx, r, &r_ty)?;
            check(fuel, env, ctx, e, &Term::is_equiv_type(u, a, r))?;
            Ok(Term::sort(su))
        }
        Term::QuotMk(u, a, r, e, val) => {
            let su = USort::Type(u.clone());
            let q = Term::quot(u.clone(), (**a).clone(), (**r).clone(), (**e).clone());
            check(fuel, env, ctx, &q, &Term::sort(su))?;
            check(fuel, env, ctx, val, a)?;
            Ok(q)
        }
        Term::QuotRec(u, a, r, e, ms, m, on_mk, resp, sc) => {
            let su = USort::Type(u.clone());
            let q = Term::quot(u.clone(), (**a).clone(), (**r).clone(), (**e).clone());
            check(fuel, env, ctx, &q, &Term::sort(su.clone()))?;
            let m_ty = Term::pi("_", su, ms.sort_of(), q.clone(), Term::sort(ms.clone()));
            check(fuel, env, ctx, m, &m_ty)?;
            let on_mk_ty = Term::quot_on_mk_type(u, a, r, e, ms, m);
            check(fuel, env, ctx, on_mk, &on_mk_ty)?;
            let resp_ty = Term::quot_resp_type(u, a, r, e, ms, m, on_mk);
            check(fuel, env, ctx, resp, &resp_ty)?;
            check(fuel, env, ctx, sc, &q)?;
            Ok(Term::app((**m).clone(), (**sc).clone()))
        }
        Term::ObsEq(s, a, l, r) => {
            check(fuel, env, ctx, a, &Term::sort(s.clone()))?;
            check(fuel, env, ctx, l, a)?;
            check(fuel, env, ctx, r, a)?;
            Ok(Term::sort(USort::SProp))
        }
        Term::Refl(s, a, val) => {
            check(fuel, env, ctx, a, &Term::sort(s.clone()))?;
            check(fuel, env, ctx, val, a)?;
            Ok(Term::obs_eq(
                s.clone(),
                (**a).clone(),
                (**val).clone(),
                (**val).clone(),
            ))
        }
        Term::SubstS(s, a, p_fam, lhs, rhs, eq, proof) => {
            check(fuel, env, ctx, a, &Term::sort(s.clone()))?;
            let p_ty = Term::pi(
                "_",
                s.clone(),
                USort::Type(Level::Zero),
                (**a).clone(),
                Term::sort(USort::SProp),
            );
            check(fuel, env, ctx, p_fam, &p_ty)?;
            check(fuel, env, ctx, lhs, a)?;
            check(fuel, env, ctx, rhs, a)?;
            let eq_ty = Term::obs_eq(s.clone(), (**a).clone(), (**lhs).clone(), (**rhs).clone());
            check(fuel, env, ctx, eq, &eq_ty)?;
            check(
                fuel,
                env,
                ctx,
                proof,
                &Term::app((**p_fam).clone(), (**lhs).clone()),
            )?;
            Ok(Term::app((**p_fam).clone(), (**rhs).clone()))
        }
        Term::Cast(u, a, b, eq, val) => {
            let su = USort::Type(u.clone());
            let su_succ = USort::Type(Level::succ(u.clone()));
            check(fuel, env, ctx, a, &Term::sort(su.clone()))?;
            check(fuel, env, ctx, b, &Term::sort(su.clone()))?;
            let eq_ty = Term::obs_eq(su_succ, Term::sort(su), (**a).clone(), (**b).clone());
            check(fuel, env, ctx, eq, &eq_ty)?;
            check(fuel, env, ctx, val, a)?;
            Ok((**b).clone())
        }
        Term::CastRefl(u, a, eq, val) => {
            let su = USort::Type(u.clone());
            let su_succ = USort::Type(Level::succ(u.clone()));
            check(fuel, env, ctx, a, &Term::sort(su.clone()))?;
            let eq_ty = Term::obs_eq(su_succ, Term::sort(su.clone()), (**a).clone(), (**a).clone());
            check(fuel, env, ctx, eq, &eq_ty)?;
            check(fuel, env, ctx, val, a)?;
            Ok(Term::obs_eq(
                su,
                (**a).clone(),
                Term::cast(
                    u.clone(),
                    (**a).clone(),
                    (**a).clone(),
                    (**eq).clone(),
                    (**val).clone(),
                ),
                (**val).clone(),
            ))
        }
    }
}

// ==================== 3. Global Declaration Checking (Append-Only `Env`) ====================

fn check_no_dup(ups: &[String]) -> KResult<()> {
    for (idx, x) in ups.iter().enumerate() {
        if let Some(rest) = ups.get(idx.saturating_add(1)..)
            && rest.iter().any(|y| y == x)
        {
            return Err(KernelError::DuplicateUnivParam(x.clone()));
        }
    }
    Ok(())
}

fn check_params_in_scope(ups: &[String], params: &[String]) -> KResult<()> {
    for p in params {
        if !ups.iter().any(|u| u == p) {
            return Err(KernelError::UnboundUnivParam(p.clone()));
        }
    }
    Ok(())
}

fn check_no_noncomp_refs(env: &Env, decl_name: &str, consts: &[String]) -> KResult<()> {
    for c in consts {
        if env.is_noncomputable(c) {
            return Err(KernelError::NoncomputableTaint {
                name: decl_name.to_string(),
                dep: c.clone(),
            });
        }
    }
    Ok(())
}

pub fn check_decl(fuel: usize, env: &Env, raw: &RawDecl) -> KResult<Env> {
    let empty_ctx = Ctx::empty();
    match raw {
        RawDecl::AxiomDecl {
            name,
            univ_params,
            ty,
            is_noncomp,
        } => {
            if env.lookup(name).is_some() {
                return Err(KernelError::Redefinition(name.clone()));
            }
            check_no_dup(univ_params)?;
            check_params_in_scope(univ_params, &ty.collect_univ_params())?;
            let _ = check_type(fuel, env, &empty_ctx, ty)?;
            let mut next = env.clone();
            next.push(
                name.clone(),
                Decl::AxiomDecl {
                    univ_params: univ_params.clone(),
                    ty: ty.clone(),
                    is_noncomp: *is_noncomp,
                },
            );
            Ok(next)
        }
        RawDecl::DefDecl {
            name,
            univ_params,
            ty,
            body,
            is_theorem,
            is_noncomp,
        } => {
            if env.lookup(name).is_some() {
                return Err(KernelError::Redefinition(name.clone()));
            }
            check_no_dup(univ_params)?;
            check_params_in_scope(univ_params, &ty.collect_univ_params())?;
            check_params_in_scope(univ_params, &body.collect_univ_params())?;
            let s = check_type(fuel, env, &empty_ctx, ty)?;
            if *is_theorem && !s.is_sprop() {
                return Err(KernelError::TheoremNotSProp {
                    name: name.clone(),
                    got: s,
                });
            }
            if !*is_noncomp && !*is_theorem {
                check_no_noncomp_refs(env, name, &body.collect_consts())?;
            }
            check(fuel, env, &empty_ctx, body, ty)?;
            let mut next = env.clone();
            next.push(
                name.clone(),
                Decl::DefDecl {
                    univ_params: univ_params.clone(),
                    ty: ty.clone(),
                    body: body.clone(),
                    is_theorem: *is_theorem,
                    is_noncomp: *is_noncomp,
                },
            );
            Ok(next)
        }
    }
}

pub fn check_decls(fuel: usize, decls: &[RawDecl]) -> KResult<Env> {
    let mut env = Env::empty();
    for d in decls {
        env = check_decl(fuel, &env, d)?;
    }
    Ok(env)
}
