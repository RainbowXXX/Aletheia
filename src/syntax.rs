use std::fmt;

use crate::level::{Level, USort};

/// De Bruijn index (`0` = innermost bound variable).
pub type Ix = usize;

/// Core calculus terms of Aletheia-Reset (37 fixed-arity constructors, 1-to-1 with `formal/Aletheia/Syntax.lean`).
/// `PartialEq`/`Eq` is exact syntactic AST equality (matching Lean `DecidableEq Term`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    // Core lambda calculus & universes
    Var(Ix),
    Const(String, Vec<Level>),
    Sort(USort),
    // Explicit universe lifting: `A : Type u |- ULift u v A : Type (max u v)`
    ULift(Level, Level, Box<Term>),
    ULiftMk(Level, Level, Box<Term>, Box<Term>),
    ULiftDown(Level, Level, Box<Term>, Box<Term>),
    // Dependent functions (Pi)
    Pi(String, USort, USort, Box<Term>, Box<Term>),
    Lam(String, Box<Term>, Box<Term>),
    App(Box<Term>, Box<Term>),
    // Dependent pairs (Sigma)
    Sigma(String, USort, USort, Box<Term>, Box<Term>),
    Pair(Box<Term>, Box<Term>, Box<Term>),
    Fst(Box<Term>),
    Snd(Box<Term>),
    // Strict proof-irrelevant propositions (`SProp`)
    UnitS,
    TtS,
    EmptyS,
    Exfalso(Box<Term>, Box<Term>),
    // Finite base types in `Type 0` (lifted to higher universes via `ULift`)
    Unit,
    Tt,
    UnitRec(USort, Box<Term>, Box<Term>, Box<Term>),
    Empty,
    EmptyRec(USort, Box<Term>, Box<Term>),
    Bool,
    BTrue,
    BFalse,
    BoolRec(USort, Box<Term>, Box<Term>, Box<Term>, Box<Term>),
    // Well-founded trees (`W`-types in `Type u`)
    WType(Level, Box<Term>, Box<Term>),
    Sup(Level, Box<Term>, Box<Term>, Box<Term>, Box<Term>),
    WRec(
        Level,
        Box<Term>,
        Box<Term>,
        USort,
        Box<Term>,
        Box<Term>,
        Box<Term>,
    ),
    // Native effective quotients (`Quot` in `Type u`)
    Quot(Level, Box<Term>, Box<Term>, Box<Term>),
    QuotMk(Level, Box<Term>, Box<Term>, Box<Term>, Box<Term>),
    QuotRec(
        Level,
        Box<Term>,
        Box<Term>,
        Box<Term>,
        USort,
        Box<Term>,
        Box<Term>,
        Box<Term>,
        Box<Term>,
    ),
    // Full structural Observational Type Theory (`ObsEq` + `Cast` + `CastRefl`)
    ObsEq(USort, Box<Term>, Box<Term>, Box<Term>),
    Refl(USort, Box<Term>, Box<Term>),
    SubstS(
        USort,
        Box<Term>,
        Box<Term>,
        Box<Term>,
        Box<Term>,
        Box<Term>,
        Box<Term>,
    ),
    Cast(Level, Box<Term>, Box<Term>, Box<Term>, Box<Term>),
    CastRefl(Level, Box<Term>, Box<Term>, Box<Term>),
}

/// Structured kernel errors (mirrored 1-to-1 with `formal/Aletheia/Syntax.lean`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KernelError {
    FuelExhausted,
    UnboundVar(usize),
    UnknownConst(String),
    Redefinition(String),
    DuplicateUnivParam(String),
    UnboundUnivParam(String),
    UnivArityMismatch {
        name: String,
        expected: usize,
        got: usize,
    },
    ExpectedSort(Box<Term>),
    ExpectedPi(Box<Term>),
    ExpectedSigma(Box<Term>),
    ExpectedULift(Box<Term>),
    ExpectedUnit(Box<Term>),
    ExpectedEmpty(Box<Term>),
    ExpectedBool(Box<Term>),
    ExpectedW(Box<Term>),
    ExpectedQuot(Box<Term>),
    ExpectedSProp(USort),
    ExpectedTypeSort(USort),
    SortMismatch {
        expected: USort,
        got: USort,
    },
    TypeMismatch {
        expected: Box<Term>,
        got: Box<Term>,
    },
    TheoremNotSProp {
        name: String,
        got: USort,
    },
    NoncomputableTaint {
        name: String,
        dep: String,
    },
    InvalidSyntax(String),
}

impl fmt::Display for KernelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

pub type KResult<T> = Result<T, KernelError>;

/// Canonical type-former tag for structural OTT type-equality discrimination in `Type u`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeHeadTag {
    Sort,
    ULift,
    Pi,
    Sigma,
    Unit,
    Empty,
    Bool,
    WType,
    Quot,
}

impl Term {
    // ==================== Ergonomic Constructors ====================

    pub fn var(ix: Ix) -> Self {
        Self::Var(ix)
    }

    pub fn konst(name: impl Into<String>, levels: Vec<Level>) -> Self {
        Self::Const(name.into(), levels)
    }

    pub fn sort(s: USort) -> Self {
        Self::Sort(s)
    }

    pub fn ulift(u: Level, v: Level, ty: Term) -> Self {
        Self::ULift(u, v, Box::new(ty))
    }

    pub fn ulift_mk(u: Level, v: Level, ty: Term, val: Term) -> Self {
        Self::ULiftMk(u, v, Box::new(ty), Box::new(val))
    }

    pub fn ulift_down(u: Level, v: Level, ty: Term, val: Term) -> Self {
        Self::ULiftDown(u, v, Box::new(ty), Box::new(val))
    }

    pub fn pi(
        name: impl Into<String>,
        dom_sort: USort,
        cod_sort: USort,
        dom: Term,
        cod: Term,
    ) -> Self {
        Self::Pi(name.into(), dom_sort, cod_sort, Box::new(dom), Box::new(cod))
    }

    pub fn lam(name: impl Into<String>, dom: Term, body: Term) -> Self {
        Self::Lam(name.into(), Box::new(dom), Box::new(body))
    }

    pub fn app(f: Term, a: Term) -> Self {
        Self::App(Box::new(f), Box::new(a))
    }

    pub fn sigma(
        name: impl Into<String>,
        fst_sort: USort,
        snd_sort: USort,
        fst: Term,
        snd: Term,
    ) -> Self {
        Self::Sigma(
            name.into(),
            fst_sort,
            snd_sort,
            Box::new(fst),
            Box::new(snd),
        )
    }

    pub fn pair(fst: Term, snd: Term, sig_ty: Term) -> Self {
        Self::Pair(Box::new(fst), Box::new(snd), Box::new(sig_ty))
    }

    pub fn fst(p: Term) -> Self {
        Self::Fst(Box::new(p))
    }

    pub fn snd(p: Term) -> Self {
        Self::Snd(Box::new(p))
    }

    pub fn exfalso(target_ty: Term, proof: Term) -> Self {
        Self::Exfalso(Box::new(target_ty), Box::new(proof))
    }

    pub fn unit_rec(ms: USort, motive: Term, on_tt: Term, scrut: Term) -> Self {
        Self::UnitRec(ms, Box::new(motive), Box::new(on_tt), Box::new(scrut))
    }

    pub fn empty_rec(ms: USort, motive: Term, scrut: Term) -> Self {
        Self::EmptyRec(ms, Box::new(motive), Box::new(scrut))
    }

    pub fn bool_rec(
        ms: USort,
        motive: Term,
        on_true: Term,
        on_false: Term,
        scrut: Term,
    ) -> Self {
        Self::BoolRec(
            ms,
            Box::new(motive),
            Box::new(on_true),
            Box::new(on_false),
            Box::new(scrut),
        )
    }

    pub fn w_type(u: Level, a_ty: Term, b_ty: Term) -> Self {
        Self::WType(u, Box::new(a_ty), Box::new(b_ty))
    }

    pub fn sup(u: Level, a_ty: Term, b_ty: Term, a: Term, f: Term) -> Self {
        Self::Sup(u, Box::new(a_ty), Box::new(b_ty), Box::new(a), Box::new(f))
    }

    pub fn w_rec(
        u: Level,
        a_ty: Term,
        b_ty: Term,
        ms: USort,
        motive: Term,
        step: Term,
        scrut: Term,
    ) -> Self {
        Self::WRec(
            u,
            Box::new(a_ty),
            Box::new(b_ty),
            ms,
            Box::new(motive),
            Box::new(step),
            Box::new(scrut),
        )
    }

    pub fn quot(u: Level, ty: Term, rel: Term, equiv: Term) -> Self {
        Self::Quot(u, Box::new(ty), Box::new(rel), Box::new(equiv))
    }

    pub fn quot_mk(u: Level, ty: Term, rel: Term, equiv: Term, val: Term) -> Self {
        Self::QuotMk(
            u,
            Box::new(ty),
            Box::new(rel),
            Box::new(equiv),
            Box::new(val),
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn quot_rec(
        u: Level,
        ty: Term,
        rel: Term,
        equiv: Term,
        ms: USort,
        motive: Term,
        on_mk: Term,
        resp: Term,
        scrut: Term,
    ) -> Self {
        Self::QuotRec(
            u,
            Box::new(ty),
            Box::new(rel),
            Box::new(equiv),
            ms,
            Box::new(motive),
            Box::new(on_mk),
            Box::new(resp),
            Box::new(scrut),
        )
    }

    pub fn obs_eq(s: USort, ty: Term, lhs: Term, rhs: Term) -> Self {
        Self::ObsEq(s, Box::new(ty), Box::new(lhs), Box::new(rhs))
    }

    pub fn refl(s: USort, ty: Term, val: Term) -> Self {
        Self::Refl(s, Box::new(ty), Box::new(val))
    }

    pub fn subst_s(
        s: USort,
        ty: Term,
        motive: Term,
        lhs: Term,
        rhs: Term,
        eq: Term,
        proof: Term,
    ) -> Self {
        Self::SubstS(
            s,
            Box::new(ty),
            Box::new(motive),
            Box::new(lhs),
            Box::new(rhs),
            Box::new(eq),
            Box::new(proof),
        )
    }

    pub fn cast(u: Level, from_ty: Term, to_ty: Term, eq: Term, val: Term) -> Self {
        Self::Cast(
            u,
            Box::new(from_ty),
            Box::new(to_ty),
            Box::new(eq),
            Box::new(val),
        )
    }

    pub fn cast_refl(u: Level, ty: Term, eq: Term, val: Term) -> Self {
        Self::CastRefl(u, Box::new(ty), Box::new(eq), Box::new(val))
    }

    // ==================== Structural Traversal & Substitutions ====================

    fn map_sort<FL>(on_level: &FL, s: &USort) -> USort
    where
        FL: Fn(&Level) -> Level,
    {
        match s {
            USort::SProp => USort::SProp,
            USort::Type(l) => USort::Type(on_level(l)),
        }
    }

    /// Single canonical binder-aware map over variables and universe levels/sorts.
    pub fn map_term<FV, FL>(&self, on_var: &FV, on_level: &FL, depth: usize) -> Term
    where
        FV: Fn(Ix, usize) -> Term,
        FL: Fn(&Level) -> Level,
    {
        match self {
            Term::Var(i) => on_var(*i, depth),
            Term::Const(n, ls) => Term::Const(n.clone(), ls.iter().map(on_level).collect()),
            Term::Sort(s) => Term::Sort(Self::map_sort(on_level, s)),
            Term::ULift(u, v, t) => Term::ulift(
                on_level(u),
                on_level(v),
                t.map_term(on_var, on_level, depth),
            ),
            Term::ULiftMk(u, v, t, x) => Term::ulift_mk(
                on_level(u),
                on_level(v),
                t.map_term(on_var, on_level, depth),
                x.map_term(on_var, on_level, depth),
            ),
            Term::ULiftDown(u, v, t, x) => Term::ulift_down(
                on_level(u),
                on_level(v),
                t.map_term(on_var, on_level, depth),
                x.map_term(on_var, on_level, depth),
            ),
            Term::Pi(n, ds, cs, d, c) => Term::pi(
                n.clone(),
                Self::map_sort(on_level, ds),
                Self::map_sort(on_level, cs),
                d.map_term(on_var, on_level, depth),
                c.map_term(on_var, on_level, depth.saturating_add(1)),
            ),
            Term::Lam(n, d, b) => Term::lam(
                n.clone(),
                d.map_term(on_var, on_level, depth),
                b.map_term(on_var, on_level, depth.saturating_add(1)),
            ),
            Term::App(f, a) => Term::app(
                f.map_term(on_var, on_level, depth),
                a.map_term(on_var, on_level, depth),
            ),
            Term::Sigma(n, fs, ss, a, b) => Term::sigma(
                n.clone(),
                Self::map_sort(on_level, fs),
                Self::map_sort(on_level, ss),
                a.map_term(on_var, on_level, depth),
                b.map_term(on_var, on_level, depth.saturating_add(1)),
            ),
            Term::Pair(a, b, s) => Term::pair(
                a.map_term(on_var, on_level, depth),
                b.map_term(on_var, on_level, depth),
                s.map_term(on_var, on_level, depth),
            ),
            Term::Fst(p) => Term::fst(p.map_term(on_var, on_level, depth)),
            Term::Snd(p) => Term::snd(p.map_term(on_var, on_level, depth)),
            Term::UnitS => Term::UnitS,
            Term::TtS => Term::TtS,
            Term::EmptyS => Term::EmptyS,
            Term::Exfalso(t, p) => Term::exfalso(
                t.map_term(on_var, on_level, depth),
                p.map_term(on_var, on_level, depth),
            ),
            Term::Unit => Term::Unit,
            Term::Tt => Term::Tt,
            Term::UnitRec(ms, m, o, sc) => Term::unit_rec(
                Self::map_sort(on_level, ms),
                m.map_term(on_var, on_level, depth),
                o.map_term(on_var, on_level, depth),
                sc.map_term(on_var, on_level, depth),
            ),
            Term::Empty => Term::Empty,
            Term::EmptyRec(ms, m, sc) => Term::empty_rec(
                Self::map_sort(on_level, ms),
                m.map_term(on_var, on_level, depth),
                sc.map_term(on_var, on_level, depth),
            ),
            Term::Bool => Term::Bool,
            Term::BTrue => Term::BTrue,
            Term::BFalse => Term::BFalse,
            Term::BoolRec(ms, m, t, fl, sc) => Term::bool_rec(
                Self::map_sort(on_level, ms),
                m.map_term(on_var, on_level, depth),
                t.map_term(on_var, on_level, depth),
                fl.map_term(on_var, on_level, depth),
                sc.map_term(on_var, on_level, depth),
            ),
            Term::WType(u, a, b) => Term::w_type(
                on_level(u),
                a.map_term(on_var, on_level, depth),
                b.map_term(on_var, on_level, depth),
            ),
            Term::Sup(u, a, b, x, f) => Term::sup(
                on_level(u),
                a.map_term(on_var, on_level, depth),
                b.map_term(on_var, on_level, depth),
                x.map_term(on_var, on_level, depth),
                f.map_term(on_var, on_level, depth),
            ),
            Term::WRec(u, a, b, ms, m, st, sc) => Term::w_rec(
                on_level(u),
                a.map_term(on_var, on_level, depth),
                b.map_term(on_var, on_level, depth),
                Self::map_sort(on_level, ms),
                m.map_term(on_var, on_level, depth),
                st.map_term(on_var, on_level, depth),
                sc.map_term(on_var, on_level, depth),
            ),
            Term::Quot(u, t, r, e) => Term::quot(
                on_level(u),
                t.map_term(on_var, on_level, depth),
                r.map_term(on_var, on_level, depth),
                e.map_term(on_var, on_level, depth),
            ),
            Term::QuotMk(u, t, r, e, v) => Term::quot_mk(
                on_level(u),
                t.map_term(on_var, on_level, depth),
                r.map_term(on_var, on_level, depth),
                e.map_term(on_var, on_level, depth),
                v.map_term(on_var, on_level, depth),
            ),
            Term::QuotRec(u, t, r, e, ms, m, o, rp, sc) => Term::quot_rec(
                on_level(u),
                t.map_term(on_var, on_level, depth),
                r.map_term(on_var, on_level, depth),
                e.map_term(on_var, on_level, depth),
                Self::map_sort(on_level, ms),
                m.map_term(on_var, on_level, depth),
                o.map_term(on_var, on_level, depth),
                rp.map_term(on_var, on_level, depth),
                sc.map_term(on_var, on_level, depth),
            ),
            Term::ObsEq(s, t, l, r) => Term::obs_eq(
                Self::map_sort(on_level, s),
                t.map_term(on_var, on_level, depth),
                l.map_term(on_var, on_level, depth),
                r.map_term(on_var, on_level, depth),
            ),
            Term::Refl(s, t, v) => Term::refl(
                Self::map_sort(on_level, s),
                t.map_term(on_var, on_level, depth),
                v.map_term(on_var, on_level, depth),
            ),
            Term::SubstS(s, t, m, l, r, e, p) => Term::subst_s(
                Self::map_sort(on_level, s),
                t.map_term(on_var, on_level, depth),
                m.map_term(on_var, on_level, depth),
                l.map_term(on_var, on_level, depth),
                r.map_term(on_var, on_level, depth),
                e.map_term(on_var, on_level, depth),
                p.map_term(on_var, on_level, depth),
            ),
            Term::Cast(u, f, t, e, v) => Term::cast(
                on_level(u),
                f.map_term(on_var, on_level, depth),
                t.map_term(on_var, on_level, depth),
                e.map_term(on_var, on_level, depth),
                v.map_term(on_var, on_level, depth),
            ),
            Term::CastRefl(u, t, e, v) => Term::cast_refl(
                on_level(u),
                t.map_term(on_var, on_level, depth),
                e.map_term(on_var, on_level, depth),
                v.map_term(on_var, on_level, depth),
            ),
        }
    }

    /// Shift free De Bruijn variables `>= cutoff` by `k` (always non-negative shift).
    pub fn shift(&self, k: usize, cutoff: usize) -> Term {
        if k == 0 {
            self.clone()
        } else {
            self.map_term(
                &|i, d| {
                    if i >= cutoff.saturating_add(d) {
                        Term::Var(i.saturating_add(k))
                    } else {
                        Term::Var(i)
                    }
                },
                &|l| l.clone(),
                0,
            )
        }
    }

    /// Substitute `val` for De Bruijn index `ix`, shifting `val` under binders and decrementing `> ix`.
    pub fn subst(&self, ix: usize, val: &Term) -> Term {
        self.map_term(
            &|i, d| {
                let target = ix.saturating_add(d);
                if i == target {
                    val.shift(d, 0)
                } else if i > target {
                    Term::Var(i.saturating_sub(1))
                } else {
                    Term::Var(i)
                }
            },
            &|l| l.clone(),
            0,
        )
    }

    /// Substitute universe parameters across the entire term.
    pub fn subst_levels(&self, env: &[(String, Level)]) -> Term {
        if env.is_empty() {
            self.clone()
        } else {
            self.map_term(&|i, _| Term::Var(i), &|l| l.subst(env), 0)
        }
    }

    /// Collect all universe parameter names appearing in a term.
    pub fn collect_univ_params(&self) -> Vec<String> {
        let mut out = Vec::new();
        self.collect_univ_params_into(&mut out);
        out
    }

    fn collect_univ_params_into(&self, out: &mut Vec<String>) {
        match self {
            Term::Var(_)
            | Term::UnitS
            | Term::TtS
            | Term::EmptyS
            | Term::Unit
            | Term::Tt
            | Term::Empty
            | Term::Bool
            | Term::BTrue
            | Term::BFalse => {}
            Term::Const(_, ls) => {
                for l in ls {
                    l.collect_params(out);
                }
            }
            Term::Sort(s) => s.collect_params(out),
            Term::ULift(u, v, t) => {
                u.collect_params(out);
                v.collect_params(out);
                t.collect_univ_params_into(out);
            }
            Term::ULiftMk(u, v, t, x) | Term::ULiftDown(u, v, t, x) => {
                u.collect_params(out);
                v.collect_params(out);
                t.collect_univ_params_into(out);
                x.collect_univ_params_into(out);
            }
            Term::Pi(_, ds, cs, d, c) => {
                ds.collect_params(out);
                cs.collect_params(out);
                d.collect_univ_params_into(out);
                c.collect_univ_params_into(out);
            }
            Term::Lam(_, d, b) => {
                d.collect_univ_params_into(out);
                b.collect_univ_params_into(out);
            }
            Term::App(f, a) => {
                f.collect_univ_params_into(out);
                a.collect_univ_params_into(out);
            }
            Term::Sigma(_, fs, ss, a, b) => {
                fs.collect_params(out);
                ss.collect_params(out);
                a.collect_univ_params_into(out);
                b.collect_univ_params_into(out);
            }
            Term::Pair(a, b, s) => {
                a.collect_univ_params_into(out);
                b.collect_univ_params_into(out);
                s.collect_univ_params_into(out);
            }
            Term::Fst(p) | Term::Snd(p) => p.collect_univ_params_into(out),
            Term::Exfalso(t, p) => {
                t.collect_univ_params_into(out);
                p.collect_univ_params_into(out);
            }
            Term::UnitRec(ms, m, o, sc) => {
                ms.collect_params(out);
                m.collect_univ_params_into(out);
                o.collect_univ_params_into(out);
                sc.collect_univ_params_into(out);
            }
            Term::EmptyRec(ms, m, sc) => {
                ms.collect_params(out);
                m.collect_univ_params_into(out);
                sc.collect_univ_params_into(out);
            }
            Term::BoolRec(ms, m, t, fl, sc) => {
                ms.collect_params(out);
                m.collect_univ_params_into(out);
                t.collect_univ_params_into(out);
                fl.collect_univ_params_into(out);
                sc.collect_univ_params_into(out);
            }
            Term::WType(u, a, b) => {
                u.collect_params(out);
                a.collect_univ_params_into(out);
                b.collect_univ_params_into(out);
            }
            Term::Sup(u, a, b, x, f) => {
                u.collect_params(out);
                a.collect_univ_params_into(out);
                b.collect_univ_params_into(out);
                x.collect_univ_params_into(out);
                f.collect_univ_params_into(out);
            }
            Term::WRec(u, a, b, ms, m, st, sc) => {
                u.collect_params(out);
                a.collect_univ_params_into(out);
                b.collect_univ_params_into(out);
                ms.collect_params(out);
                m.collect_univ_params_into(out);
                st.collect_univ_params_into(out);
                sc.collect_univ_params_into(out);
            }
            Term::Quot(u, t, r, e) => {
                u.collect_params(out);
                t.collect_univ_params_into(out);
                r.collect_univ_params_into(out);
                e.collect_univ_params_into(out);
            }
            Term::QuotMk(u, t, r, e, v) => {
                u.collect_params(out);
                t.collect_univ_params_into(out);
                r.collect_univ_params_into(out);
                e.collect_univ_params_into(out);
                v.collect_univ_params_into(out);
            }
            Term::QuotRec(u, t, r, e, ms, m, o, rp, sc) => {
                u.collect_params(out);
                t.collect_univ_params_into(out);
                r.collect_univ_params_into(out);
                e.collect_univ_params_into(out);
                ms.collect_params(out);
                m.collect_univ_params_into(out);
                o.collect_univ_params_into(out);
                rp.collect_univ_params_into(out);
                sc.collect_univ_params_into(out);
            }
            Term::ObsEq(s, t, l, r) => {
                s.collect_params(out);
                t.collect_univ_params_into(out);
                l.collect_univ_params_into(out);
                r.collect_univ_params_into(out);
            }
            Term::Refl(s, t, v) => {
                s.collect_params(out);
                t.collect_univ_params_into(out);
                v.collect_univ_params_into(out);
            }
            Term::SubstS(s, t, m, l, r, e, p) => {
                s.collect_params(out);
                t.collect_univ_params_into(out);
                m.collect_univ_params_into(out);
                l.collect_univ_params_into(out);
                r.collect_univ_params_into(out);
                e.collect_univ_params_into(out);
                p.collect_univ_params_into(out);
            }
            Term::Cast(u, f, t, e, v) => {
                u.collect_params(out);
                f.collect_univ_params_into(out);
                t.collect_univ_params_into(out);
                e.collect_univ_params_into(out);
                v.collect_univ_params_into(out);
            }
            Term::CastRefl(u, t, e, v) => {
                u.collect_params(out);
                t.collect_univ_params_into(out);
                e.collect_univ_params_into(out);
                v.collect_univ_params_into(out);
            }
        }
    }

    /// Collect all constant names referenced by a term.
    pub fn collect_consts(&self) -> Vec<String> {
        let mut out = Vec::new();
        self.collect_consts_into(&mut out);
        out
    }

    fn collect_consts_into(&self, out: &mut Vec<String>) {
        match self {
            Term::Var(_)
            | Term::Sort(_)
            | Term::UnitS
            | Term::TtS
            | Term::EmptyS
            | Term::Unit
            | Term::Tt
            | Term::Empty
            | Term::Bool
            | Term::BTrue
            | Term::BFalse => {}
            Term::Const(n, _) => out.push(n.clone()),
            Term::ULift(_, _, t) => t.collect_consts_into(out),
            Term::ULiftMk(_, _, t, x) | Term::ULiftDown(_, _, t, x) => {
                t.collect_consts_into(out);
                x.collect_consts_into(out);
            }
            Term::Pi(_, _, _, d, c) => {
                d.collect_consts_into(out);
                c.collect_consts_into(out);
            }
            Term::Lam(_, d, b) => {
                d.collect_consts_into(out);
                b.collect_consts_into(out);
            }
            Term::App(f, a) => {
                f.collect_consts_into(out);
                a.collect_consts_into(out);
            }
            Term::Sigma(_, _, _, a, b) => {
                a.collect_consts_into(out);
                b.collect_consts_into(out);
            }
            Term::Pair(a, b, s) => {
                a.collect_consts_into(out);
                b.collect_consts_into(out);
                s.collect_consts_into(out);
            }
            Term::Fst(p) | Term::Snd(p) => p.collect_consts_into(out),
            Term::Exfalso(t, p) => {
                t.collect_consts_into(out);
                p.collect_consts_into(out);
            }
            Term::UnitRec(_, m, o, sc) => {
                m.collect_consts_into(out);
                o.collect_consts_into(out);
                sc.collect_consts_into(out);
            }
            Term::EmptyRec(_, m, sc) => {
                m.collect_consts_into(out);
                sc.collect_consts_into(out);
            }
            Term::BoolRec(_, m, t, fl, sc) => {
                m.collect_consts_into(out);
                t.collect_consts_into(out);
                fl.collect_consts_into(out);
                sc.collect_consts_into(out);
            }
            Term::WType(_, a, b) => {
                a.collect_consts_into(out);
                b.collect_consts_into(out);
            }
            Term::Sup(_, a, b, x, f) => {
                a.collect_consts_into(out);
                b.collect_consts_into(out);
                x.collect_consts_into(out);
                f.collect_consts_into(out);
            }
            Term::WRec(_, a, b, _, m, st, sc) => {
                a.collect_consts_into(out);
                b.collect_consts_into(out);
                m.collect_consts_into(out);
                st.collect_consts_into(out);
                sc.collect_consts_into(out);
            }
            Term::Quot(_, t, r, e) => {
                t.collect_consts_into(out);
                r.collect_consts_into(out);
                e.collect_consts_into(out);
            }
            Term::QuotMk(_, t, r, e, v) => {
                t.collect_consts_into(out);
                r.collect_consts_into(out);
                e.collect_consts_into(out);
                v.collect_consts_into(out);
            }
            Term::QuotRec(_, t, r, e, _, m, o, rp, sc) => {
                t.collect_consts_into(out);
                r.collect_consts_into(out);
                e.collect_consts_into(out);
                m.collect_consts_into(out);
                o.collect_consts_into(out);
                rp.collect_consts_into(out);
                sc.collect_consts_into(out);
            }
            Term::ObsEq(_, t, l, r) => {
                t.collect_consts_into(out);
                l.collect_consts_into(out);
                r.collect_consts_into(out);
            }
            Term::Refl(_, t, v) => {
                t.collect_consts_into(out);
                v.collect_consts_into(out);
            }
            Term::SubstS(_, t, m, l, r, e, p) => {
                t.collect_consts_into(out);
                m.collect_consts_into(out);
                l.collect_consts_into(out);
                r.collect_consts_into(out);
                e.collect_consts_into(out);
                p.collect_consts_into(out);
            }
            Term::Cast(_, f, t, e, v) => {
                f.collect_consts_into(out);
                t.collect_consts_into(out);
                e.collect_consts_into(out);
                v.collect_consts_into(out);
            }
            Term::CastRefl(_, t, e, v) => {
                t.collect_consts_into(out);
                e.collect_consts_into(out);
                v.collect_consts_into(out);
            }
        }
    }

    // ==================== Canonical Derived Term Macros (1-to-1 with `Syntax.lean`) ====================

    /// Non-dependent `SProp` conjunction: `P /\_S Q := Sigma (_ : P), Q` in `SProp`.
    pub fn and_s(p: Term, q: Term) -> Term {
        Term::sigma("_", USort::SProp, USort::SProp, p, q.shift(1, 0))
    }

    /// Non-dependent `SProp` implication: `P ->_S Q := Pi (_ : P), Q` in `SProp`.
    pub fn imp_s(p: Term, q: Term) -> Term {
        Term::pi("_", USort::SProp, USort::SProp, p, q.shift(1, 0))
    }

    /// Observational symmetry macro.
    pub fn obs_symm(s: &USort, ty: &Term, lhs: &Term, rhs: &Term, eq: Term) -> Term {
        let motive = Term::lam(
            "z",
            ty.clone(),
            Term::obs_eq(s.clone(), ty.shift(1, 0), Term::var(0), lhs.shift(1, 0)),
        );
        Term::subst_s(
            s.clone(),
            ty.clone(),
            motive,
            lhs.clone(),
            rhs.clone(),
            eq,
            Term::refl(s.clone(), ty.clone(), lhs.clone()),
        )
    }

    /// Observational transitivity macro.
    pub fn obs_trans(s: &USort, ty: &Term, a: &Term, b: &Term, c: &Term, e1: Term, e2: Term) -> Term {
        let motive = Term::lam(
            "z",
            ty.clone(),
            Term::obs_eq(s.clone(), ty.shift(1, 0), a.shift(1, 0), Term::var(0)),
        );
        Term::subst_s(s.clone(), ty.clone(), motive, b.clone(), c.clone(), e2, e1)
    }

    /// Dependent congruence (`ap`) for a type family `b` open in variable `0 : a`.
    pub fn obs_cong_fam(
        ds: &USort,
        cs: &USort,
        a: &Term,
        b: &Term,
        a1: &Term,
        a2: &Term,
        e: Term,
    ) -> Term {
        let sort_cs = Term::sort(cs.clone());
        let sort_of_cs = cs.sort_of();
        let b1 = b.subst(0, a1);
        let motive = Term::lam(
            "z",
            a.clone(),
            Term::obs_eq(
                sort_of_cs.clone(),
                sort_cs.clone(),
                b1.shift(1, 0),
                b.clone(),
            ),
        );
        Term::subst_s(
            ds.clone(),
            a.clone(),
            motive,
            a1.clone(),
            a2.clone(),
            e,
            Term::refl(sort_of_cs, sort_cs, b1),
        )
    }

    /// Transport along `eq : a1 ~ a2` where `s` is the sort of `a1, a2`.
    pub fn transport_sort(s: &USort, from_ty: Term, to_ty: Term, eq: Term, val: Term) -> Term {
        match s {
            USort::SProp => Term::app(Term::fst(eq), val),
            USort::Type(u) => Term::cast(u.clone(), from_ty, to_ty, eq, val),
        }
    }

    pub fn type_head_tag(&self) -> Option<TypeHeadTag> {
        match self {
            Term::Sort(_) => Some(TypeHeadTag::Sort),
            Term::ULift(_, _, _) => Some(TypeHeadTag::ULift),
            Term::Pi(_, _, _, _, _) => Some(TypeHeadTag::Pi),
            Term::Sigma(_, _, _, _, _) => Some(TypeHeadTag::Sigma),
            Term::Unit => Some(TypeHeadTag::Unit),
            Term::Empty => Some(TypeHeadTag::Empty),
            Term::Bool => Some(TypeHeadTag::Bool),
            Term::WType(_, _, _) => Some(TypeHeadTag::WType),
            Term::Quot(_, _, _, _) => Some(TypeHeadTag::Quot),
            _ => None,
        }
    }

    // ==================== Canonical OTT Reduction RHS Builders ====================

    /// RHS of `ObsEq (.type lu) (.pi nm ds cs A B) f g` (FunExt).
    pub fn obs_eq_pi_val_rhs(
        nm: &str,
        ds: &USort,
        cs: &USort,
        a: &Term,
        b: &Term,
        f: &Term,
        g: &Term,
    ) -> Term {
        Term::pi(
            nm,
            ds.clone(),
            USort::SProp,
            a.clone(),
            Term::obs_eq(
                cs.clone(),
                b.clone(),
                Term::app(f.shift(1, 0), Term::var(0)),
                Term::app(g.shift(1, 0), Term::var(0)),
            ),
        )
    }

    /// RHS of `ObsEq (.type lu) (.sigma nm fs ss A B) p q`.
    pub fn obs_eq_sigma_val_rhs(
        fs: &USort,
        ss: &USort,
        a: &Term,
        b: &Term,
        p: &Term,
        q: &Term,
    ) -> Term {
        let fst_p = Term::fst(p.clone());
        let fst_q = Term::fst(q.clone());
        let e1 = Term::obs_eq(fs.clone(), a.clone(), fst_p.clone(), fst_q.clone());
        match ss {
            USort::SProp => e1,
            USort::Type(su) => {
                let b1 = b.subst(0, &fst_p);
                let b2 = b.subst(0, &fst_q);
                let ty_eq = Self::obs_cong_fam(
                    fs,
                    &USort::Type(su.clone()),
                    &a.shift(1, 0),
                    &b.shift(1, 1),
                    &fst_p.shift(1, 0),
                    &fst_q.shift(1, 0),
                    Term::var(0),
                );
                let e2 = Term::obs_eq(
                    USort::Type(su.clone()),
                    b2.shift(1, 0),
                    Term::cast(
                        su.clone(),
                        b1.shift(1, 0),
                        b2.shift(1, 0),
                        ty_eq,
                        Term::snd(p.clone()).shift(1, 0),
                    ),
                    Term::snd(q.clone()).shift(1, 0),
                );
                Term::sigma("e", USort::SProp, USort::SProp, e1, e2)
            }
        }
    }

    /// RHS of `ObsEq (.type lu) (.wType u A B) (.sup _ _ _ a1 f1) (.sup _ _ _ a2 f2)`.
    pub fn obs_eq_w_val_rhs(
        u: &Level,
        a: &Term,
        b: &Term,
        a1: &Term,
        f1: &Term,
        a2: &Term,
        f2: &Term,
    ) -> Term {
        let su = USort::Type(u.clone());
        let e_a = Term::obs_eq(su.clone(), a.clone(), a1.clone(), a2.clone());
        let ty_eq = Self::obs_cong_fam(
            &su,
            &su,
            &a.shift(1, 0),
            &Term::app(b.shift(2, 0), Term::var(0)),
            &a1.shift(1, 0),
            &a2.shift(1, 0),
            Term::var(0),
        );
        let w_sh = Term::w_type(u.clone(), a.clone(), b.clone()).shift(2, 0);
        let f_eq = Term::pi(
            "b1",
            su.clone(),
            USort::SProp,
            Term::app(b.shift(1, 0), a1.shift(1, 0)),
            Term::obs_eq(
                su,
                w_sh,
                Term::app(f1.shift(2, 0), Term::var(0)),
                Term::app(
                    f2.shift(2, 0),
                    Term::cast(
                        u.clone(),
                        Term::app(b.shift(2, 0), a1.shift(2, 0)),
                        Term::app(b.shift(2, 0), a2.shift(2, 0)),
                        ty_eq.shift(1, 0),
                        Term::var(0),
                    ),
                ),
            ),
        );
        Term::sigma("e", USort::SProp, USort::SProp, e_a, f_eq)
    }

    /// RHS of `ObsEq (Type (u+1)) (Type u) (Pi ds cs A1 B1) (Pi ds cs A2 B2)`.
    pub fn obs_eq_pi_ty_rhs(
        ds: &USort,
        cs: &USort,
        a1: &Term,
        b1: &Term,
        a2: &Term,
        b2: &Term,
    ) -> Term {
        let e_a = Term::obs_eq(ds.sort_of(), Term::sort(ds.clone()), a2.clone(), a1.clone());
        let x1 = Self::transport_sort(ds, a2.shift(2, 0), a1.shift(2, 0), Term::var(1), Term::var(0));
        let e_b = Term::pi(
            "x2",
            ds.clone(),
            USort::SProp,
            a2.shift(1, 0),
            Term::obs_eq(
                cs.sort_of(),
                Term::sort(cs.clone()),
                b1.shift(2, 1).subst(0, &x1),
                b2.shift(1, 1),
            ),
        );
        Term::sigma("e", USort::SProp, USort::SProp, e_a, e_b)
    }

    /// RHS of `ObsEq (Type (u+1)) (Type u) (Sigma fs ss A1 B1) (Sigma fs ss A2 B2)`.
    pub fn obs_eq_sigma_ty_rhs(
        fs: &USort,
        ss: &USort,
        a1: &Term,
        b1: &Term,
        a2: &Term,
        b2: &Term,
    ) -> Term {
        let e_a = Term::obs_eq(fs.sort_of(), Term::sort(fs.clone()), a1.clone(), a2.clone());
        let x2 = Self::transport_sort(fs, a1.shift(2, 0), a2.shift(2, 0), Term::var(1), Term::var(0));
        let e_b = Term::pi(
            "x1",
            fs.clone(),
            USort::SProp,
            a1.shift(1, 0),
            Term::obs_eq(
                ss.sort_of(),
                Term::sort(ss.clone()),
                b1.shift(1, 1),
                b2.shift(2, 1).subst(0, &x2),
            ),
        );
        Term::sigma("e", USort::SProp, USort::SProp, e_a, e_b)
    }

    /// RHS of `ObsEq (Type (u+1)) (Type u) (W u1 A1 B1) (W u1 A2 B2)`.
    pub fn obs_eq_w_ty_rhs(u1: &Level, a1: &Term, b1: &Term, a2: &Term, b2: &Term) -> Term {
        let s1 = USort::Type(u1.clone());
        let s1_succ = USort::Type(Level::succ(u1.clone()));
        let e_a = Term::obs_eq(s1_succ.clone(), Term::sort(s1.clone()), a1.clone(), a2.clone());
        let a2_val = Term::cast(u1.clone(), a1.shift(2, 0), a2.shift(2, 0), Term::var(1), Term::var(0));
        let e_b = Term::pi(
            "a1",
            s1.clone(),
            USort::SProp,
            a1.shift(1, 0),
            Term::obs_eq(
                s1_succ,
                Term::sort(s1),
                Term::app(b2.shift(2, 0), a2_val),
                Term::app(b1.shift(2, 0), Term::var(0)),
            ),
        );
        Term::sigma("e", USort::SProp, USort::SProp, e_a, e_b)
    }

    /// RHS of `ObsEq (Type (u+1)) (Type u) (Quot u1 A1 R1 E1) (Quot u1 A2 R2 E2)`.
    pub fn obs_eq_quot_ty_rhs(u1: &Level, a1: &Term, r1: &Term, a2: &Term, r2: &Term) -> Term {
        let s1 = USort::Type(u1.clone());
        let s1_succ = USort::Type(Level::succ(u1.clone()));
        let e_a = Term::obs_eq(s1_succ, Term::sort(s1.clone()), a1.clone(), a2.clone());
        let x2 = Term::cast(u1.clone(), a1.shift(3, 0), a2.shift(3, 0), Term::var(2), Term::var(1));
        let y2 = Term::cast(u1.clone(), a1.shift(3, 0), a2.shift(3, 0), Term::var(2), Term::var(0));
        let e_r = Term::pi(
            "x1",
            s1.clone(),
            USort::SProp,
            a1.shift(1, 0),
            Term::pi(
                "y1",
                s1,
                USort::SProp,
                a1.shift(2, 0),
                Term::obs_eq(
                    USort::Type(Level::Zero),
                    Term::sort(USort::SProp),
                    Term::app(Term::app(r1.shift(3, 0), Term::var(1)), Term::var(0)),
                    Term::app(Term::app(r2.shift(3, 0), x2), y2),
                ),
            ),
        );
        Term::sigma("e", USort::SProp, USort::SProp, e_a, e_r)
    }

    /// RHS of `Cast u (Pi nm ds cs A1 B1) (Pi _ ds cs A2 B2) eq f`.
    #[allow(clippy::too_many_arguments)]
    pub fn cast_pi_rhs(
        nm: &str,
        ds: &USort,
        cs: &USort,
        a1: &Term,
        b1: &Term,
        a2: &Term,
        b2: &Term,
        eq: &Term,
        f: &Term,
    ) -> Term {
        let x1 = Self::transport_sort(
            ds,
            a2.shift(1, 0),
            a1.shift(1, 0),
            Term::fst(eq.shift(1, 0)),
            Term::var(0),
        );
        let b1_x1 = b1.shift(1, 1).subst(0, &x1);
        let e_bx = Term::app(Term::snd(eq.shift(1, 0)), Term::var(0));
        Term::lam(
            nm,
            a2.clone(),
            Self::transport_sort(cs, b1_x1, b2.clone(), e_bx, Term::app(f.shift(1, 0), x1)),
        )
    }

    /// RHS of `Cast u (Sigma nm fs ss A1 B1) (Sigma _ fs ss A2 B2) eq p`.
    #[allow(clippy::too_many_arguments)]
    pub fn cast_sigma_rhs(
        nm: &str,
        fs: &USort,
        ss: &USort,
        a1: &Term,
        b1: &Term,
        a2: &Term,
        b2: &Term,
        eq: &Term,
        p: &Term,
    ) -> Term {
        let fst_p = Term::fst(p.clone());
        let a2_val = Self::transport_sort(fs, a1.clone(), a2.clone(), Term::fst(eq.clone()), fst_p.clone());
        let b1_a1 = b1.subst(0, &fst_p);
        let b2_a2 = b2.subst(0, &a2_val);
        let e_ba = Term::app(Term::snd(eq.clone()), fst_p);
        let b2_val = Self::transport_sort(ss, b1_a1, b2_a2, e_ba, Term::snd(p.clone()));
        Term::pair(
            a2_val,
            b2_val,
            Term::sigma(nm, fs.clone(), ss.clone(), a2.clone(), b2.clone()),
        )
    }

    /// RHS of `Cast u (W u1 A1 B1) (W u2 A2 B2) eq (sup u3 A3 B3 a f)`.
    #[allow(clippy::too_many_arguments)]
    pub fn cast_w_rhs(
        u: &Level,
        u1: &Level,
        u2: &Level,
        a1: &Term,
        b1: &Term,
        a2: &Term,
        b2: &Term,
        eq: &Term,
        a: &Term,
        f: &Term,
    ) -> Term {
        let a2_val = Term::cast(u1.clone(), a1.clone(), a2.clone(), Term::fst(eq.clone()), a.clone());
        let b1_val = Term::cast(
            u1.clone(),
            Term::app(b2.shift(1, 0), a2_val.shift(1, 0)),
            Term::app(b1.shift(1, 0), a.shift(1, 0)),
            Term::app(Term::snd(eq.shift(1, 0)), a.shift(1, 0)),
            Term::var(0),
        );
        let rec_val = Term::cast(
            u.clone(),
            Term::w_type(u1.clone(), a1.shift(1, 0), b1.shift(1, 0)),
            Term::w_type(u2.clone(), a2.shift(1, 0), b2.shift(1, 0)),
            eq.shift(1, 0),
            Term::app(f.shift(1, 0), b1_val),
        );
        Term::sup(
            u2.clone(),
            a2.clone(),
            b2.clone(),
            a2_val.clone(),
            Term::lam("b2", Term::app(b2.clone(), a2_val), rec_val),
        )
    }

    /// RHS of `Cast u (Quot u1 A1 R1 E1) (Quot u2 A2 R2 E2) eq (quotMk _ _ _ _ a)`.
    #[allow(clippy::too_many_arguments)]
    pub fn cast_quot_rhs(
        u1: &Level,
        u2: &Level,
        a1: &Term,
        a2: &Term,
        r2: &Term,
        e2: &Term,
        eq: &Term,
        a: &Term,
    ) -> Term {
        Term::quot_mk(
            u2.clone(),
            a2.clone(),
            r2.clone(),
            e2.clone(),
            Term::cast(u1.clone(), a1.clone(), a2.clone(), Term::fst(eq.clone()), a.clone()),
        )
    }

    /// RHS of `wRec u A B ms motive step (sup _ _ _ a f)`.
    #[allow(clippy::too_many_arguments)]
    pub fn w_rec_sup_rhs(
        u: &Level,
        a_ty: &Term,
        b_ty: &Term,
        ms: &USort,
        motive: &Term,
        step: &Term,
        a: &Term,
        f: &Term,
    ) -> Term {
        let ih = Term::lam(
            "b",
            Term::app(b_ty.clone(), a.clone()),
            Term::w_rec(
                u.clone(),
                a_ty.shift(1, 0),
                b_ty.shift(1, 0),
                ms.clone(),
                motive.shift(1, 0),
                step.shift(1, 0),
                Term::app(f.shift(1, 0), Term::var(0)),
            ),
        );
        Term::app(Term::app(Term::app(step.clone(), a.clone()), f.clone()), ih)
    }

    /// Type of equivalence-relation witness `IsEquiv u A R : SProp`.
    pub fn is_equiv_type(u: &Level, a: &Term, r: &Term) -> Term {
        let su = USort::Type(u.clone());
        let refl_p = Term::pi(
            "x",
            su.clone(),
            USort::SProp,
            a.clone(),
            Term::app(Term::app(r.shift(1, 0), Term::var(0)), Term::var(0)),
        );
        let symm_p = Term::pi(
            "x",
            su.clone(),
            USort::SProp,
            a.clone(),
            Term::pi(
                "y",
                su.clone(),
                USort::SProp,
                a.shift(1, 0),
                Term::pi(
                    "_",
                    USort::SProp,
                    USort::SProp,
                    Term::app(Term::app(r.shift(2, 0), Term::var(1)), Term::var(0)),
                    Term::app(Term::app(r.shift(3, 0), Term::var(1)), Term::var(2)),
                ),
            ),
        );
        let trans_p = Term::pi(
            "x",
            su.clone(),
            USort::SProp,
            a.clone(),
            Term::pi(
                "y",
                su.clone(),
                USort::SProp,
                a.shift(1, 0),
                Term::pi(
                    "z",
                    su,
                    USort::SProp,
                    a.shift(2, 0),
                    Term::pi(
                        "_",
                        USort::SProp,
                        USort::SProp,
                        Term::app(Term::app(r.shift(3, 0), Term::var(2)), Term::var(1)),
                        Term::pi(
                            "_",
                            USort::SProp,
                            USort::SProp,
                            Term::app(Term::app(r.shift(4, 0), Term::var(2)), Term::var(1)),
                            Term::app(Term::app(r.shift(5, 0), Term::var(4)), Term::var(2)),
                        ),
                    ),
                ),
            ),
        );
        Self::and_s(refl_p, Self::and_s(symm_p, trans_p))
    }

    /// Type of `W`-recursor step function (with formally verified `var(1)` in `ih_dom`).
    pub fn w_step_type(u: &Level, a: &Term, b: &Term, ms: &USort, motive: &Term) -> Term {
        let su = USort::Type(u.clone());
        let w0 = Term::w_type(u.clone(), a.clone(), b.clone());
        let w1 = w0.shift(1, 0);
        let f_dom = Term::pi(
            "b",
            su.clone(),
            su.clone(),
            Term::app(b.shift(1, 0), Term::var(0)),
            w1.shift(1, 0),
        );
        let ih_dom = Term::pi(
            "b",
            su.clone(),
            ms.clone(),
            Term::app(b.shift(2, 0), Term::var(1)),
            Term::app(motive.shift(3, 0), Term::app(Term::var(1), Term::var(0))),
        );
        let ret = Term::app(
            motive.shift(3, 0),
            Term::sup(u.clone(), a.shift(3, 0), b.shift(3, 0), Term::var(2), Term::var(1)),
        );
        let ih_sort = USort::pi_sort(&su, ms);
        let f_cod_sort = USort::pi_sort(&ih_sort, ms);
        let a_cod_sort = USort::pi_sort(&su, &f_cod_sort);
        Term::pi(
            "a",
            su.clone(),
            a_cod_sort,
            a.clone(),
            Term::pi(
                "f",
                su,
                f_cod_sort,
                f_dom,
                Term::pi("ih", ih_sort, ms.clone(), ih_dom, ret),
            ),
        )
    }

    /// Type of `QuotRec` `onMk` branch: `forall (x : A), motive (quotMk u A R E x)`.
    pub fn quot_on_mk_type(
        u: &Level,
        a: &Term,
        r: &Term,
        e: &Term,
        ms: &USort,
        motive: &Term,
    ) -> Term {
        Term::pi(
            "x",
            USort::Type(u.clone()),
            ms.clone(),
            a.clone(),
            Term::app(
                motive.shift(1, 0),
                Term::quot_mk(
                    u.clone(),
                    a.shift(1, 0),
                    r.shift(1, 0),
                    e.shift(1, 0),
                    Term::var(0),
                ),
            ),
        )
    }

    /// Type of `QuotRec` `resp` proof.
    pub fn quot_resp_type(
        u: &Level,
        a: &Term,
        r: &Term,
        e: &Term,
        ms: &USort,
        motive: &Term,
        on_mk: &Term,
    ) -> Term {
        match ms {
            USort::SProp => Term::UnitS,
            USort::Type(ml) => {
                let su = USort::Type(u.clone());
                let q3 = Term::quot(u.clone(), a.shift(3, 0), r.shift(3, 0), e.shift(3, 0));
                let qx = Term::quot_mk(
                    u.clone(),
                    a.shift(3, 0),
                    r.shift(3, 0),
                    e.shift(3, 0),
                    Term::var(2),
                );
                let qy = Term::quot_mk(
                    u.clone(),
                    a.shift(3, 0),
                    r.shift(3, 0),
                    e.shift(3, 0),
                    Term::var(1),
                );
                let mx = Term::app(motive.shift(3, 0), qx.clone());
                let my = Term::app(motive.shift(3, 0), qy.clone());
                let eq_ty_motive = Term::lam(
                    "q",
                    q3.clone(),
                    Term::obs_eq(
                        USort::Type(Level::succ(ml.clone())),
                        Term::sort(USort::Type(ml.clone())),
                        mx.shift(1, 0),
                        Term::app(motive.shift(4, 0), Term::var(0)),
                    ),
                );
                let ty_eq = Term::subst_s(
                    su.clone(),
                    q3,
                    eq_ty_motive,
                    qx,
                    qy,
                    Term::var(0),
                    Term::refl(
                        USort::Type(Level::succ(ml.clone())),
                        Term::sort(USort::Type(ml.clone())),
                        mx.clone(),
                    ),
                );
                let body = Term::obs_eq(
                    USort::Type(ml.clone()),
                    my.clone(),
                    Term::cast(
                        ml.clone(),
                        mx,
                        my,
                        ty_eq,
                        Term::app(on_mk.shift(3, 0), Term::var(2)),
                    ),
                    Term::app(on_mk.shift(3, 0), Term::var(1)),
                );
                Term::pi(
                    "x",
                    su.clone(),
                    USort::SProp,
                    a.clone(),
                    Term::pi(
                        "y",
                        su,
                        USort::SProp,
                        a.shift(1, 0),
                        Term::pi(
                            "r",
                            USort::SProp,
                            USort::SProp,
                            Term::app(Term::app(r.shift(2, 0), Term::var(1)), Term::var(0)),
                            body,
                        ),
                    ),
                )
            }
        }
    }
}

// ==================== Global Environment (Minimal Append-Only: Axioms + Defs/Theorems) ====================

/// A validated top-level declaration in `Env`. No `InductiveDecl` in kernel.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Decl {
    AxiomDecl {
        univ_params: Vec<String>,
        ty: Term,
        is_noncomp: bool,
    },
    DefDecl {
        univ_params: Vec<String>,
        ty: Term,
        body: Term,
        is_theorem: bool,
        is_noncomp: bool,
    },
}

/// Raw top-level declaration before validation (parsed from `.alecore`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RawDecl {
    AxiomDecl {
        name: String,
        univ_params: Vec<String>,
        ty: Term,
        is_noncomp: bool,
    },
    DefDecl {
        name: String,
        univ_params: Vec<String>,
        ty: Term,
        body: Term,
        is_theorem: bool,
        is_noncomp: bool,
    },
}

/// Append-only environment backed by an ordered `Vec` (zero `HashMap`/`HashSet`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Env {
    entries: Vec<(String, Decl)>,
}

impl Env {
    pub fn empty() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn push(&mut self, name: String, decl: Decl) {
        self.entries.push((name, decl));
    }

    pub fn lookup(&self, name: &str) -> Option<&Decl> {
        for (k, d) in self.entries.iter().rev() {
            if k == name {
                return Some(d);
            }
        }
        None
    }

    pub fn is_noncomputable(&self, name: &str) -> bool {
        match self.lookup(name) {
            Some(Decl::AxiomDecl { is_noncomp, .. }) => *is_noncomp,
            Some(Decl::DefDecl { is_noncomp, .. }) => *is_noncomp,
            None => false,
        }
    }

    pub fn decl_univ_params(d: &Decl) -> &[String] {
        match d {
            Decl::AxiomDecl { univ_params, .. } => univ_params,
            Decl::DefDecl { univ_params, .. } => univ_params,
        }
    }

    pub fn decl_type(d: &Decl) -> &Term {
        match d {
            Decl::AxiomDecl { ty, .. } => ty,
            Decl::DefDecl { ty, .. } => ty,
        }
    }

    pub fn level_map(ups: &[String], ls: &[Level]) -> Vec<(String, Level)> {
        ups.iter()
            .cloned()
            .zip(ls.iter().cloned())
            .collect()
    }
}
