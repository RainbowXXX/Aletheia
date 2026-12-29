use std::collections::BTreeMap;
use std::fmt;
use std::rc::Rc;

use crate::level::{Level, Sort};

/// De Bruijn index (0 = innermost bound variable).
pub type Ix = usize;

/// Core calculus terms of Aletheia (strictly minimal trusted representation).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    /// Bound variable (de Bruijn index).
    Var(Ix),
    /// Global constant (definition, axiom, inductive type, or constructor) with universe levels.
    Const(String, Vec<Rc<Level>>),
    /// Sort (`SProp` or `Type u`).
    Sort(Sort),

    /// Dependent product `Π (x : A), B`, tagged with domain & codomain sorts for NbE/OTT.
    Pi {
        name: String,
        dom_sort: Sort,
        cod_sort: Sort,
        dom: Rc<Term>,
        cod: Rc<Term>,
    },
    /// Function abstraction `λ (x : A), body`.
    Lam {
        name: String,
        dom: Rc<Term>,
        body: Rc<Term>,
    },
    /// Function application `f a`.
    App(Rc<Term>, Rc<Term>),

    /// Dependent pair `Σ (x : A), B`, tagged with component sorts.
    Sigma {
        name: String,
        fst_sort: Sort,
        snd_sort: Sort,
        fst: Rc<Term>,
        snd: Rc<Term>,
    },
    /// Pair introduction `(a, b)` with explicit Sigma type for bidirectional synthesis.
    Pair {
        fst: Rc<Term>,
        snd: Rc<Term>,
        sigma_ty: Rc<Term>,
    },
    /// First projection `p.1`.
    Fst(Rc<Term>),
    /// Second projection `p.2`.
    Snd(Rc<Term>),

    /// Strict truth `⊤_s : SProp` and its inhabitant `tt_s : ⊤_s`.
    UnitS,
    TtS,
    /// Strict falsity `⊥_s : SProp` and elimination `exfalso A e : A`.
    EmptyS,
    Exfalso {
        target_ty: Rc<Term>,
        proof: Rc<Term>,
    },

    /// Observational equality `lhs ~[ty] rhs : SProp` (where `ty : ty_sort`).
    ObsEq {
        ty_sort: Sort,
        ty: Rc<Term>,
        lhs: Rc<Term>,
        rhs: Rc<Term>,
    },
    /// Reflexivity `refl ty val : val ~[ty] val`.
    Refl {
        ty_sort: Sort,
        ty: Rc<Term>,
        val: Rc<Term>,
    },
    /// Strict proposition transport `subst_s motive eq proof : motive rhs`.
    /// Requires no β-reduction because the result lives in proof-irrelevant `SProp`!
    SubstS {
        ty_sort: Sort,
        ty: Rc<Term>,
        motive: Rc<Term>,
        lhs: Rc<Term>,
        rhs: Rc<Term>,
        eq: Rc<Term>,
        proof: Rc<Term>,
    },
    /// Type-directed coercion `cast from to eq val : to`.
    /// Never inspects `eq`; reduces strictly on the head structure of `from` and `to`.
    Cast {
        level: Rc<Level>,
        from: Rc<Term>,
        to: Rc<Term>,
        eq: Rc<Term>,
        val: Rc<Term>,
    },
    /// Propositional coherence `cast_refl : cast A A e a ~[A] a` (lives in `SProp`).
    CastRefl {
        level: Rc<Level>,
        ty: Rc<Term>,
        eq: Rc<Term>,
        val: Rc<Term>,
    },

    /// Native quotient type `Quot A R equiv : Type u`.
    Quot {
        level: Rc<Level>,
        ty: Rc<Term>,
        rel: Rc<Term>,
        equiv: Rc<Term>,
    },
    /// Quotient introduction `⟦val⟧ : Quot A R equiv`.
    QuotMk {
        level: Rc<Level>,
        ty: Rc<Term>,
        rel: Rc<Term>,
        equiv: Rc<Term>,
        val: Rc<Term>,
    },
    /// Quotient eliminator `Quot.rec motive on_mk resp scrut : motive scrut`.
    QuotRec {
        level: Rc<Level>,
        ty: Rc<Term>,
        rel: Rc<Term>,
        equiv: Rc<Term>,
        motive_sort: Sort,
        motive: Rc<Term>,
        on_mk: Rc<Term>,
        resp: Rc<Term>,
        scrut: Rc<Term>,
    },

    /// General inductive recursor `Ind.rec`.
    IndRec {
        ind_name: String,
        levels: Vec<Rc<Level>>,
        motive_sort: Sort,
        params: Vec<Rc<Term>>,
        motive: Rc<Term>,
        branches: Vec<Rc<Term>>,
        scrut: Rc<Term>,
    },
}

impl Term {
    pub fn var(i: Ix) -> Rc<Self> {
        Rc::new(Term::Var(i))
    }

    pub fn cnst(name: impl Into<String>, levels: Vec<Rc<Level>>) -> Rc<Self> {
        Rc::new(Term::Const(name.into(), levels))
    }

    pub fn sort(s: Sort) -> Rc<Self> {
        Rc::new(Term::Sort(s))
    }

    pub fn pi(
        name: impl Into<String>,
        dom_sort: Sort,
        cod_sort: Sort,
        dom: Rc<Self>,
        cod: Rc<Self>,
    ) -> Rc<Self> {
        Rc::new(Term::Pi {
            name: name.into(),
            dom_sort,
            cod_sort,
            dom,
            cod,
        })
    }

    pub fn lam(name: impl Into<String>, dom: Rc<Self>, body: Rc<Self>) -> Rc<Self> {
        Rc::new(Term::Lam {
            name: name.into(),
            dom,
            body,
        })
    }

    pub fn app(f: Rc<Self>, a: Rc<Self>) -> Rc<Self> {
        Rc::new(Term::App(f, a))
    }

    pub fn apps(mut f: Rc<Self>, args: impl IntoIterator<Item = Rc<Self>>) -> Rc<Self> {
        for a in args {
            f = Self::app(f, a);
        }
        f
    }

    pub fn sigma(
        name: impl Into<String>,
        fst_sort: Sort,
        snd_sort: Sort,
        fst: Rc<Self>,
        snd: Rc<Self>,
    ) -> Rc<Self> {
        Rc::new(Term::Sigma {
            name: name.into(),
            fst_sort,
            snd_sort,
            fst,
            snd,
        })
    }

    pub fn and_s(a: Rc<Self>, b: Rc<Self>) -> Rc<Self> {
        Self::sigma("_", Sort::SProp, Sort::SProp, a, b.shift(1, 0))
    }

    /// Shift free variables (de Bruijn index >= cutoff) by `delta` (can be negative when strengthening).
    pub fn shift(&self, delta: isize, cutoff: usize) -> Rc<Self> {
        if delta == 0 {
            return Rc::new(self.clone());
        }
        match self {
            Term::Var(i) => {
                if *i >= cutoff {
                    Rc::new(Term::Var((*i as isize + delta) as usize))
                } else {
                    Rc::new(Term::Var(*i))
                }
            }
            Term::Const(n, ls) => Rc::new(Term::Const(n.clone(), ls.clone())),
            Term::Sort(s) => Rc::new(Term::Sort(s.clone())),
            Term::Pi {
                name,
                dom_sort,
                cod_sort,
                dom,
                cod,
            } => Rc::new(Term::Pi {
                name: name.clone(),
                dom_sort: dom_sort.clone(),
                cod_sort: cod_sort.clone(),
                dom: dom.shift(delta, cutoff),
                cod: cod.shift(delta, cutoff + 1),
            }),
            Term::Lam { name, dom, body } => Rc::new(Term::Lam {
                name: name.clone(),
                dom: dom.shift(delta, cutoff),
                body: body.shift(delta, cutoff + 1),
            }),
            Term::App(f, a) => Rc::new(Term::App(f.shift(delta, cutoff), a.shift(delta, cutoff))),
            Term::Sigma {
                name,
                fst_sort,
                snd_sort,
                fst,
                snd,
            } => Rc::new(Term::Sigma {
                name: name.clone(),
                fst_sort: fst_sort.clone(),
                snd_sort: snd_sort.clone(),
                fst: fst.shift(delta, cutoff),
                snd: snd.shift(delta, cutoff + 1),
            }),
            Term::Pair { fst, snd, sigma_ty } => Rc::new(Term::Pair {
                fst: fst.shift(delta, cutoff),
                snd: snd.shift(delta, cutoff),
                sigma_ty: sigma_ty.shift(delta, cutoff),
            }),
            Term::Fst(p) => Rc::new(Term::Fst(p.shift(delta, cutoff))),
            Term::Snd(p) => Rc::new(Term::Snd(p.shift(delta, cutoff))),
            Term::UnitS => Rc::new(Term::UnitS),
            Term::TtS => Rc::new(Term::TtS),
            Term::EmptyS => Rc::new(Term::EmptyS),
            Term::Exfalso { target_ty, proof } => Rc::new(Term::Exfalso {
                target_ty: target_ty.shift(delta, cutoff),
                proof: proof.shift(delta, cutoff),
            }),
            Term::ObsEq {
                ty_sort,
                ty,
                lhs,
                rhs,
            } => Rc::new(Term::ObsEq {
                ty_sort: ty_sort.clone(),
                ty: ty.shift(delta, cutoff),
                lhs: lhs.shift(delta, cutoff),
                rhs: rhs.shift(delta, cutoff),
            }),
            Term::Refl { ty_sort, ty, val } => Rc::new(Term::Refl {
                ty_sort: ty_sort.clone(),
                ty: ty.shift(delta, cutoff),
                val: val.shift(delta, cutoff),
            }),
            Term::SubstS {
                ty_sort,
                ty,
                motive,
                lhs,
                rhs,
                eq,
                proof,
            } => Rc::new(Term::SubstS {
                ty_sort: ty_sort.clone(),
                ty: ty.shift(delta, cutoff),
                motive: motive.shift(delta, cutoff),
                lhs: lhs.shift(delta, cutoff),
                rhs: rhs.shift(delta, cutoff),
                eq: eq.shift(delta, cutoff),
                proof: proof.shift(delta, cutoff),
            }),
            Term::Cast {
                level,
                from,
                to,
                eq,
                val,
            } => Rc::new(Term::Cast {
                level: level.clone(),
                from: from.shift(delta, cutoff),
                to: to.shift(delta, cutoff),
                eq: eq.shift(delta, cutoff),
                val: val.shift(delta, cutoff),
            }),
            Term::CastRefl {
                level,
                ty,
                eq,
                val,
            } => Rc::new(Term::CastRefl {
                level: level.clone(),
                ty: ty.shift(delta, cutoff),
                eq: eq.shift(delta, cutoff),
                val: val.shift(delta, cutoff),
            }),
            Term::Quot {
                level,
                ty,
                rel,
                equiv,
            } => Rc::new(Term::Quot {
                level: level.clone(),
                ty: ty.shift(delta, cutoff),
                rel: rel.shift(delta, cutoff),
                equiv: equiv.shift(delta, cutoff),
            }),
            Term::QuotMk {
                level,
                ty,
                rel,
                equiv,
                val,
            } => Rc::new(Term::QuotMk {
                level: level.clone(),
                ty: ty.shift(delta, cutoff),
                rel: rel.shift(delta, cutoff),
                equiv: equiv.shift(delta, cutoff),
                val: val.shift(delta, cutoff),
            }),
            Term::QuotRec {
                level,
                ty,
                rel,
                equiv,
                motive_sort,
                motive,
                on_mk,
                resp,
                scrut,
            } => Rc::new(Term::QuotRec {
                level: level.clone(),
                ty: ty.shift(delta, cutoff),
                rel: rel.shift(delta, cutoff),
                equiv: equiv.shift(delta, cutoff),
                motive_sort: motive_sort.clone(),
                motive: motive.shift(delta, cutoff),
                on_mk: on_mk.shift(delta, cutoff),
                resp: resp.shift(delta, cutoff),
                scrut: scrut.shift(delta, cutoff),
            }),
            Term::IndRec {
                ind_name,
                levels,
                motive_sort,
                params,
                motive,
                branches,
                scrut,
            } => Rc::new(Term::IndRec {
                ind_name: ind_name.clone(),
                levels: levels.clone(),
                motive_sort: motive_sort.clone(),
                params: params.iter().map(|p| p.shift(delta, cutoff)).collect(),
                motive: motive.shift(delta, cutoff),
                branches: branches.iter().map(|b| b.shift(delta, cutoff)).collect(),
                scrut: scrut.shift(delta, cutoff),
            }),
        }
    }

    /// Substitute `arg` for de Bruijn index `target`, shifting down free variables above `target`.
    pub fn subst(&self, target: usize, arg: &Term) -> Rc<Self> {
        match self {
            Term::Var(i) => {
                if *i == target {
                    arg.shift(target as isize, 0)
                } else if *i > target {
                    Rc::new(Term::Var(*i - 1))
                } else {
                    Rc::new(Term::Var(*i))
                }
            }
            Term::Const(n, ls) => Rc::new(Term::Const(n.clone(), ls.clone())),
            Term::Sort(s) => Rc::new(Term::Sort(s.clone())),
            Term::Pi {
                name,
                dom_sort,
                cod_sort,
                dom,
                cod,
            } => Rc::new(Term::Pi {
                name: name.clone(),
                dom_sort: dom_sort.clone(),
                cod_sort: cod_sort.clone(),
                dom: dom.subst(target, arg),
                cod: cod.subst(target + 1, arg),
            }),
            Term::Lam { name, dom, body } => Rc::new(Term::Lam {
                name: name.clone(),
                dom: dom.subst(target, arg),
                body: body.subst(target + 1, arg),
            }),
            Term::App(f, a) => Rc::new(Term::App(f.subst(target, arg), a.subst(target, arg))),
            Term::Sigma {
                name,
                fst_sort,
                snd_sort,
                fst,
                snd,
            } => Rc::new(Term::Sigma {
                name: name.clone(),
                fst_sort: fst_sort.clone(),
                snd_sort: snd_sort.clone(),
                fst: fst.subst(target, arg),
                snd: snd.subst(target + 1, arg),
            }),
            Term::Pair { fst, snd, sigma_ty } => Rc::new(Term::Pair {
                fst: fst.subst(target, arg),
                snd: snd.subst(target, arg),
                sigma_ty: sigma_ty.subst(target, arg),
            }),
            Term::Fst(p) => Rc::new(Term::Fst(p.subst(target, arg))),
            Term::Snd(p) => Rc::new(Term::Snd(p.subst(target, arg))),
            Term::UnitS => Rc::new(Term::UnitS),
            Term::TtS => Rc::new(Term::TtS),
            Term::EmptyS => Rc::new(Term::EmptyS),
            Term::Exfalso { target_ty, proof } => Rc::new(Term::Exfalso {
                target_ty: target_ty.subst(target, arg),
                proof: proof.subst(target, arg),
            }),
            Term::ObsEq {
                ty_sort,
                ty,
                lhs,
                rhs,
            } => Rc::new(Term::ObsEq {
                ty_sort: ty_sort.clone(),
                ty: ty.subst(target, arg),
                lhs: lhs.subst(target, arg),
                rhs: rhs.subst(target, arg),
            }),
            Term::Refl { ty_sort, ty, val } => Rc::new(Term::Refl {
                ty_sort: ty_sort.clone(),
                ty: ty.subst(target, arg),
                val: val.subst(target, arg),
            }),
            Term::SubstS {
                ty_sort,
                ty,
                motive,
                lhs,
                rhs,
                eq,
                proof,
            } => Rc::new(Term::SubstS {
                ty_sort: ty_sort.clone(),
                ty: ty.subst(target, arg),
                motive: motive.subst(target, arg),
                lhs: lhs.subst(target, arg),
                rhs: rhs.subst(target, arg),
                eq: eq.subst(target, arg),
                proof: proof.subst(target, arg),
            }),
            Term::Cast {
                level,
                from,
                to,
                eq,
                val,
            } => Rc::new(Term::Cast {
                level: level.clone(),
                from: from.subst(target, arg),
                to: to.subst(target, arg),
                eq: eq.subst(target, arg),
                val: val.subst(target, arg),
            }),
            Term::CastRefl {
                level,
                ty,
                eq,
                val,
            } => Rc::new(Term::CastRefl {
                level: level.clone(),
                ty: ty.subst(target, arg),
                eq: eq.subst(target, arg),
                val: val.subst(target, arg),
            }),
            Term::Quot {
                level,
                ty,
                rel,
                equiv,
            } => Rc::new(Term::Quot {
                level: level.clone(),
                ty: ty.subst(target, arg),
                rel: rel.subst(target, arg),
                equiv: equiv.subst(target, arg),
            }),
            Term::QuotMk {
                level,
                ty,
                rel,
                equiv,
                val,
            } => Rc::new(Term::QuotMk {
                level: level.clone(),
                ty: ty.subst(target, arg),
                rel: rel.subst(target, arg),
                equiv: equiv.subst(target, arg),
                val: val.subst(target, arg),
            }),
            Term::QuotRec {
                level,
                ty,
                rel,
                equiv,
                motive_sort,
                motive,
                on_mk,
                resp,
                scrut,
            } => Rc::new(Term::QuotRec {
                level: level.clone(),
                ty: ty.subst(target, arg),
                rel: rel.subst(target, arg),
                equiv: equiv.subst(target, arg),
                motive_sort: motive_sort.clone(),
                motive: motive.subst(target, arg),
                on_mk: on_mk.subst(target, arg),
                resp: resp.subst(target, arg),
                scrut: scrut.subst(target, arg),
            }),
            Term::IndRec {
                ind_name,
                levels,
                motive_sort,
                params,
                motive,
                branches,
                scrut,
            } => Rc::new(Term::IndRec {
                ind_name: ind_name.clone(),
                levels: levels.clone(),
                motive_sort: motive_sort.clone(),
                params: params.iter().map(|p| p.subst(target, arg)).collect(),
                motive: motive.subst(target, arg),
                branches: branches.iter().map(|b| b.subst(target, arg)).collect(),
                scrut: scrut.subst(target, arg),
            }),
        }
    }

    /// Substitute universe parameters in a term.
    pub fn subst_levels(&self, env: &BTreeMap<String, Rc<Level>>) -> Rc<Self> {
        if env.is_empty() {
            return Rc::new(self.clone());
        }
        match self {
            Term::Var(i) => Rc::new(Term::Var(*i)),
            Term::Const(n, ls) => Rc::new(Term::Const(
                n.clone(),
                ls.iter().map(|l| l.subst(env)).collect(),
            )),
            Term::Sort(s) => Rc::new(Term::Sort(s.subst(env))),
            Term::Pi {
                name,
                dom_sort,
                cod_sort,
                dom,
                cod,
            } => Rc::new(Term::Pi {
                name: name.clone(),
                dom_sort: dom_sort.subst(env),
                cod_sort: cod_sort.subst(env),
                dom: dom.subst_levels(env),
                cod: cod.subst_levels(env),
            }),
            Term::Lam { name, dom, body } => Rc::new(Term::Lam {
                name: name.clone(),
                dom: dom.subst_levels(env),
                body: body.subst_levels(env),
            }),
            Term::App(f, a) => Rc::new(Term::App(f.subst_levels(env), a.subst_levels(env))),
            Term::Sigma {
                name,
                fst_sort,
                snd_sort,
                fst,
                snd,
            } => Rc::new(Term::Sigma {
                name: name.clone(),
                fst_sort: fst_sort.subst(env),
                snd_sort: snd_sort.subst(env),
                fst: fst.subst_levels(env),
                snd: snd.subst_levels(env),
            }),
            Term::Pair { fst, snd, sigma_ty } => Rc::new(Term::Pair {
                fst: fst.subst_levels(env),
                snd: snd.subst_levels(env),
                sigma_ty: sigma_ty.subst_levels(env),
            }),
            Term::Fst(p) => Rc::new(Term::Fst(p.subst_levels(env))),
            Term::Snd(p) => Rc::new(Term::Snd(p.subst_levels(env))),
            Term::UnitS => Rc::new(Term::UnitS),
            Term::TtS => Rc::new(Term::TtS),
            Term::EmptyS => Rc::new(Term::EmptyS),
            Term::Exfalso { target_ty, proof } => Rc::new(Term::Exfalso {
                target_ty: target_ty.subst_levels(env),
                proof: proof.subst_levels(env),
            }),
            Term::ObsEq {
                ty_sort,
                ty,
                lhs,
                rhs,
            } => Rc::new(Term::ObsEq {
                ty_sort: ty_sort.subst(env),
                ty: ty.subst_levels(env),
                lhs: lhs.subst_levels(env),
                rhs: rhs.subst_levels(env),
            }),
            Term::Refl { ty_sort, ty, val } => Rc::new(Term::Refl {
                ty_sort: ty_sort.subst(env),
                ty: ty.subst_levels(env),
                val: val.subst_levels(env),
            }),
            Term::SubstS {
                ty_sort,
                ty,
                motive,
                lhs,
                rhs,
                eq,
                proof,
            } => Rc::new(Term::SubstS {
                ty_sort: ty_sort.subst(env),
                ty: ty.subst_levels(env),
                motive: motive.subst_levels(env),
                lhs: lhs.subst_levels(env),
                rhs: rhs.subst_levels(env),
                eq: eq.subst_levels(env),
                proof: proof.subst_levels(env),
            }),
            Term::Cast {
                level,
                from,
                to,
                eq,
                val,
            } => Rc::new(Term::Cast {
                level: level.subst(env),
                from: from.subst_levels(env),
                to: to.subst_levels(env),
                eq: eq.subst_levels(env),
                val: val.subst_levels(env),
            }),
            Term::CastRefl {
                level,
                ty,
                eq,
                val,
            } => Rc::new(Term::CastRefl {
                level: level.subst(env),
                ty: ty.subst_levels(env),
                eq: eq.subst_levels(env),
                val: val.subst_levels(env),
            }),
            Term::Quot {
                level,
                ty,
                rel,
                equiv,
            } => Rc::new(Term::Quot {
                level: level.subst(env),
                ty: ty.subst_levels(env),
                rel: rel.subst_levels(env),
                equiv: equiv.subst_levels(env),
            }),
            Term::QuotMk {
                level,
                ty,
                rel,
                equiv,
                val,
            } => Rc::new(Term::QuotMk {
                level: level.subst(env),
                ty: ty.subst_levels(env),
                rel: rel.subst_levels(env),
                equiv: equiv.subst_levels(env),
                val: val.subst_levels(env),
            }),
            Term::QuotRec {
                level,
                ty,
                rel,
                equiv,
                motive_sort,
                motive,
                on_mk,
                resp,
                scrut,
            } => Rc::new(Term::QuotRec {
                level: level.subst(env),
                ty: ty.subst_levels(env),
                rel: rel.subst_levels(env),
                equiv: equiv.subst_levels(env),
                motive_sort: motive_sort.subst(env),
                motive: motive.subst_levels(env),
                on_mk: on_mk.subst_levels(env),
                resp: resp.subst_levels(env),
                scrut: scrut.subst_levels(env),
            }),
            Term::IndRec {
                ind_name,
                levels,
                motive_sort,
                params,
                motive,
                branches,
                scrut,
            } => Rc::new(Term::IndRec {
                ind_name: ind_name.clone(),
                levels: levels.iter().map(|l| l.subst(env)).collect(),
                motive_sort: motive_sort.subst(env),
                params: params.iter().map(|p| p.subst_levels(env)).collect(),
                motive: motive.subst_levels(env),
                branches: branches.iter().map(|b| b.subst_levels(env)).collect(),
                scrut: scrut.subst_levels(env),
            }),
        }
    }

    /// Check whether variable `var_ix` occurs free in `self`.
    pub fn mentions(&self, var_ix: usize) -> bool {
        match self {
            Term::Var(i) => *i == var_ix,
            Term::Const(_, _) | Term::Sort(_) | Term::UnitS | Term::TtS | Term::EmptyS => false,
            Term::Pi { dom, cod, .. } => dom.mentions(var_ix) || cod.mentions(var_ix + 1),
            Term::Lam { dom, body, .. } => dom.mentions(var_ix) || body.mentions(var_ix + 1),
            Term::App(f, a) => f.mentions(var_ix) || a.mentions(var_ix),
            Term::Sigma { fst, snd, .. } => fst.mentions(var_ix) || snd.mentions(var_ix + 1),
            Term::Pair { fst, snd, sigma_ty } => {
                fst.mentions(var_ix) || snd.mentions(var_ix) || sigma_ty.mentions(var_ix)
            }
            Term::Fst(p) | Term::Snd(p) => p.mentions(var_ix),
            Term::Exfalso { target_ty, proof } => {
                target_ty.mentions(var_ix) || proof.mentions(var_ix)
            }
            Term::ObsEq { ty, lhs, rhs, .. } => {
                ty.mentions(var_ix) || lhs.mentions(var_ix) || rhs.mentions(var_ix)
            }
            Term::Refl { ty, val, .. } => ty.mentions(var_ix) || val.mentions(var_ix),
            Term::SubstS {
                ty,
                motive,
                lhs,
                rhs,
                eq,
                proof,
                ..
            } => {
                ty.mentions(var_ix)
                    || motive.mentions(var_ix)
                    || lhs.mentions(var_ix)
                    || rhs.mentions(var_ix)
                    || eq.mentions(var_ix)
                    || proof.mentions(var_ix)
            }
            Term::Cast {
                from, to, eq, val, ..
            } => {
                from.mentions(var_ix)
                    || to.mentions(var_ix)
                    || eq.mentions(var_ix)
                    || val.mentions(var_ix)
            }
            Term::CastRefl { ty, eq, val, .. } => {
                ty.mentions(var_ix) || eq.mentions(var_ix) || val.mentions(var_ix)
            }
            Term::Quot { ty, rel, equiv, .. } => {
                ty.mentions(var_ix) || rel.mentions(var_ix) || equiv.mentions(var_ix)
            }
            Term::QuotMk {
                ty,
                rel,
                equiv,
                val,
                ..
            } => {
                ty.mentions(var_ix)
                    || rel.mentions(var_ix)
                    || equiv.mentions(var_ix)
                    || val.mentions(var_ix)
            }
            Term::QuotRec {
                ty,
                rel,
                equiv,
                motive,
                on_mk,
                resp,
                scrut,
                ..
            } => {
                ty.mentions(var_ix)
                    || rel.mentions(var_ix)
                    || equiv.mentions(var_ix)
                    || motive.mentions(var_ix)
                    || on_mk.mentions(var_ix)
                    || resp.mentions(var_ix)
                    || scrut.mentions(var_ix)
            }
            Term::IndRec {
                params,
                motive,
                branches,
                scrut,
                ..
            } => {
                params.iter().any(|p| p.mentions(var_ix))
                    || motive.mentions(var_ix)
                    || branches.iter().any(|b| b.mentions(var_ix))
                    || scrut.mentions(var_ix)
            }
        }
    }

    /// Collect all constant names referenced in this term (for `noncomputable` taint tracking).
    pub fn collect_consts(&self, out: &mut Vec<String>) {
        match self {
            Term::Var(_) | Term::Sort(_) | Term::UnitS | Term::TtS | Term::EmptyS => {}
            Term::Const(n, _) => out.push(n.clone()),
            Term::Pi { dom, cod, .. } | Term::Sigma { fst: dom, snd: cod, .. } => {
                dom.collect_consts(out);
                cod.collect_consts(out);
            }
            Term::Lam { dom, body, .. } => {
                dom.collect_consts(out);
                body.collect_consts(out);
            }
            Term::App(f, a) => {
                f.collect_consts(out);
                a.collect_consts(out);
            }
            Term::Pair { fst, snd, sigma_ty } => {
                fst.collect_consts(out);
                snd.collect_consts(out);
                sigma_ty.collect_consts(out);
            }
            Term::Fst(p) | Term::Snd(p) => p.collect_consts(out),
            Term::Exfalso { target_ty, proof } => {
                target_ty.collect_consts(out);
                proof.collect_consts(out);
            }
            Term::ObsEq { ty, lhs, rhs, .. } => {
                ty.collect_consts(out);
                lhs.collect_consts(out);
                rhs.collect_consts(out);
            }
            Term::Refl { ty, val, .. } => {
                ty.collect_consts(out);
                val.collect_consts(out);
            }
            Term::SubstS {
                ty,
                motive,
                lhs,
                rhs,
                eq,
                proof,
                ..
            } => {
                ty.collect_consts(out);
                motive.collect_consts(out);
                lhs.collect_consts(out);
                rhs.collect_consts(out);
                eq.collect_consts(out);
                proof.collect_consts(out);
            }
            Term::Cast {
                from, to, eq, val, ..
            } => {
                from.collect_consts(out);
                to.collect_consts(out);
                eq.collect_consts(out);
                val.collect_consts(out);
            }
            Term::CastRefl { ty, eq, val, .. } => {
                ty.collect_consts(out);
                eq.collect_consts(out);
                val.collect_consts(out);
            }
            Term::Quot { ty, rel, equiv, .. } => {
                ty.collect_consts(out);
                rel.collect_consts(out);
                equiv.collect_consts(out);
            }
            Term::QuotMk {
                ty,
                rel,
                equiv,
                val,
                ..
            } => {
                ty.collect_consts(out);
                rel.collect_consts(out);
                equiv.collect_consts(out);
                val.collect_consts(out);
            }
            Term::QuotRec {
                ty,
                rel,
                equiv,
                motive,
                on_mk,
                resp,
                scrut,
                ..
            } => {
                ty.collect_consts(out);
                rel.collect_consts(out);
                equiv.collect_consts(out);
                motive.collect_consts(out);
                on_mk.collect_consts(out);
                resp.collect_consts(out);
                scrut.collect_consts(out);
            }
            Term::IndRec {
                ind_name,
                params,
                motive,
                branches,
                scrut,
                ..
            } => {
                out.push(ind_name.clone());
                for p in params {
                    p.collect_consts(out);
                }
                motive.collect_consts(out);
                for b in branches {
                    b.collect_consts(out);
                }
                scrut.collect_consts(out);
            }
        }
    }

    /// Collect all universe parameter names occurring anywhere in this term (for kernel scope check).
    pub fn collect_level_params(&self, out: &mut Vec<String>) {
        match self {
            Term::Var(_) | Term::UnitS | Term::TtS | Term::EmptyS => {}
            Term::Const(_, ls) => {
                for l in ls {
                    l.collect_params(out);
                }
            }
            Term::Sort(s) => s.collect_params(out),
            Term::Pi {
                dom_sort,
                cod_sort,
                dom,
                cod,
                ..
            } => {
                dom_sort.collect_params(out);
                cod_sort.collect_params(out);
                dom.collect_level_params(out);
                cod.collect_level_params(out);
            }
            Term::Lam { dom, body, .. } => {
                dom.collect_level_params(out);
                body.collect_level_params(out);
            }
            Term::App(f, a) => {
                f.collect_level_params(out);
                a.collect_level_params(out);
            }
            Term::Sigma {
                fst_sort,
                snd_sort,
                fst,
                snd,
                ..
            } => {
                fst_sort.collect_params(out);
                snd_sort.collect_params(out);
                fst.collect_level_params(out);
                snd.collect_level_params(out);
            }
            Term::Pair { fst, snd, sigma_ty } => {
                fst.collect_level_params(out);
                snd.collect_level_params(out);
                sigma_ty.collect_level_params(out);
            }
            Term::Fst(p) | Term::Snd(p) => p.collect_level_params(out),
            Term::Exfalso { target_ty, proof } => {
                target_ty.collect_level_params(out);
                proof.collect_level_params(out);
            }
            Term::ObsEq {
                ty_sort,
                ty,
                lhs,
                rhs,
            } => {
                ty_sort.collect_params(out);
                ty.collect_level_params(out);
                lhs.collect_level_params(out);
                rhs.collect_level_params(out);
            }
            Term::Refl { ty_sort, ty, val } => {
                ty_sort.collect_params(out);
                ty.collect_level_params(out);
                val.collect_level_params(out);
            }
            Term::SubstS {
                ty_sort,
                ty,
                motive,
                lhs,
                rhs,
                eq,
                proof,
            } => {
                ty_sort.collect_params(out);
                ty.collect_level_params(out);
                motive.collect_level_params(out);
                lhs.collect_level_params(out);
                rhs.collect_level_params(out);
                eq.collect_level_params(out);
                proof.collect_level_params(out);
            }
            Term::Cast {
                level,
                from,
                to,
                eq,
                val,
            } => {
                level.collect_params(out);
                from.collect_level_params(out);
                to.collect_level_params(out);
                eq.collect_level_params(out);
                val.collect_level_params(out);
            }
            Term::CastRefl {
                level,
                ty,
                eq,
                val,
            } => {
                level.collect_params(out);
                ty.collect_level_params(out);
                eq.collect_level_params(out);
                val.collect_level_params(out);
            }
            Term::Quot {
                level,
                ty,
                rel,
                equiv,
            } => {
                level.collect_params(out);
                ty.collect_level_params(out);
                rel.collect_level_params(out);
                equiv.collect_level_params(out);
            }
            Term::QuotMk {
                level,
                ty,
                rel,
                equiv,
                val,
            } => {
                level.collect_params(out);
                ty.collect_level_params(out);
                rel.collect_level_params(out);
                equiv.collect_level_params(out);
                val.collect_level_params(out);
            }
            Term::QuotRec {
                level,
                ty,
                rel,
                equiv,
                motive_sort,
                motive,
                on_mk,
                resp,
                scrut,
            } => {
                level.collect_params(out);
                ty.collect_level_params(out);
                rel.collect_level_params(out);
                equiv.collect_level_params(out);
                motive_sort.collect_params(out);
                motive.collect_level_params(out);
                on_mk.collect_level_params(out);
                resp.collect_level_params(out);
                scrut.collect_level_params(out);
            }
            Term::IndRec {
                levels,
                motive_sort,
                params,
                motive,
                branches,
                scrut,
                ..
            } => {
                for l in levels {
                    l.collect_params(out);
                }
                motive_sort.collect_params(out);
                for p in params {
                    p.collect_level_params(out);
                }
                motive.collect_level_params(out);
                for b in branches {
                    b.collect_level_params(out);
                }
                scrut.collect_level_params(out);
            }
        }
    }

    /// Pretty-print a core term given a stack of binder names (outermost first).
    pub fn pretty(&self, names: &[String]) -> String {
        // Special pretty-printing for Nat numerals!
        if let Some(n) = self.try_as_nat_literal() {
            return n.to_string();
        }
        match self {
            Term::Var(i) => {
                if *i < names.len() {
                    names[names.len() - 1 - *i].clone()
                } else {
                    format!("#{i}")
                }
            }
            Term::Const(n, ls) => {
                if ls.is_empty() {
                    n.clone()
                } else {
                    let ls_s: Vec<String> = ls.iter().map(|l| l.to_string()).collect();
                    format!("{n}.{{{}}}", ls_s.join(", "))
                }
            }
            Term::Sort(s) => s.to_string(),
            Term::Pi {
                name, dom, cod, ..
            } => {
                if !cod.mentions(0) {
                    let lhs = match dom.as_ref() {
                        Term::Pi { .. } | Term::Lam { .. } => format!("({})", dom.pretty(names)),
                        _ => dom.pretty(names),
                    };
                    let mut next = names.to_vec();
                    next.push("_".to_string());
                    format!("{lhs} → {}", cod.pretty(&next))
                } else {
                    let mut next = names.to_vec();
                    next.push(name.clone());
                    format!("∀ ({name} : {}), {}", dom.pretty(names), cod.pretty(&next))
                }
            }
            Term::Lam { name, dom, body } => {
                let mut next = names.to_vec();
                next.push(name.clone());
                format!(
                    "fun ({name} : {}) => {}",
                    dom.pretty(names),
                    body.pretty(&next)
                )
            }
            Term::App(f, a) => {
                let fs = match f.as_ref() {
                    Term::Pi { .. } | Term::Lam { .. } => format!("({})", f.pretty(names)),
                    _ => f.pretty(names),
                };
                let as_ = match a.as_ref() {
                    Term::Var(_)
                    | Term::Const(_, _)
                    | Term::Sort(_)
                    | Term::UnitS
                    | Term::TtS
                    | Term::EmptyS
                    | Term::QuotMk { .. }
                    | Term::Pair { .. } => a.pretty(names),
                    _ if a.try_as_nat_literal().is_some() => a.pretty(names),
                    _ => format!("({})", a.pretty(names)),
                };
                format!("{fs} {as_}")
            }
            Term::Sigma {
                name,
                fst_sort,
                snd_sort,
                fst,
                snd,
            } => {
                if !snd.mentions(0) {
                    let op = if *fst_sort == Sort::SProp && *snd_sort == Sort::SProp {
                        "∧"
                    } else {
                        "×"
                    };
                    let mut next = names.to_vec();
                    next.push("_".to_string());
                    format!("({} {op} {})", fst.pretty(names), snd.pretty(&next))
                } else {
                    let mut next = names.to_vec();
                    next.push(name.clone());
                    format!("Σ ({name} : {}), {}", fst.pretty(names), snd.pretty(&next))
                }
            }
            Term::Pair { fst, snd, .. } => {
                format!("⟨{}, {}⟩", fst.pretty(names), snd.pretty(names))
            }
            Term::Fst(p) => format!("{}.1", p.pretty(names)),
            Term::Snd(p) => format!("{}.2", p.pretty(names)),
            Term::UnitS => "⊤".to_string(),
            Term::TtS => "tt".to_string(),
            Term::EmptyS => "⊥".to_string(),
            Term::Exfalso { target_ty, proof } => {
                format!("exfalso ({}) ({})", target_ty.pretty(names), proof.pretty(names))
            }
            Term::ObsEq { lhs, rhs, .. } => {
                format!("{} ~ {}", lhs.pretty(names), rhs.pretty(names))
            }
            Term::Refl { .. } => "refl".to_string(),
            Term::SubstS {
                motive, eq, proof, ..
            } => format!(
                "subst_s ({}) ({}) ({})",
                motive.pretty(names),
                eq.pretty(names),
                proof.pretty(names)
            ),
            Term::Cast { from, to, val, .. } => format!(
                "cast ({}) ({}) ({})",
                from.pretty(names),
                to.pretty(names),
                val.pretty(names)
            ),
            Term::CastRefl { .. } => "cast_refl".to_string(),
            Term::Quot { ty, rel, .. } => {
                format!("Quot ({}) ({})", ty.pretty(names), rel.pretty(names))
            }
            Term::QuotMk { val, .. } => format!("⟦{}⟧", val.pretty(names)),
            Term::QuotRec { scrut, .. } => format!("Quot.rec ... ({})", scrut.pretty(names)),
            Term::IndRec {
                ind_name, scrut, ..
            } => format!("{ind_name}.rec ... ({})", scrut.pretty(names)),
        }
    }

    pub fn try_as_nat_literal(&self) -> Option<usize> {
        let mut cur = self;
        let mut n = 0usize;
        loop {
            match cur {
                Term::Const(name, _) if name == "Nat.zero" => return Some(n),
                Term::App(f, arg) => match f.as_ref() {
                    Term::Const(name, _) if name == "Nat.succ" => {
                        n += 1;
                        cur = arg.as_ref();
                    }
                    _ => return None,
                },
                _ => return None,
            }
        }
    }
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.pretty(&[]))
    }
}

/// Recursion shape of an inductive constructor field:
/// - `NonRec`: does not mention the inductive type.
/// - `Rec(doms)`: strictly positive recursive field `Π (z₁ : D₁) ... (zₖ : Dₖ), Ind params`.
///   When `doms` is empty, this is direct recursion (e.g. `Nat.succ`);
///   when non-empty, this is higher-order recursion (e.g. `W.sup (a : A) (f : B a → W A B)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RecShape {
    NonRec,
    Rec(Vec<(String, Sort, Rc<Term>)>),
}

impl RecShape {
    pub fn is_rec(&self) -> bool {
        matches!(self, RecShape::Rec(_))
    }

    pub fn arity(&self) -> usize {
        match self {
            RecShape::NonRec => 0,
            RecShape::Rec(doms) => doms.len(),
        }
    }
}

/// A field in a constructor telescope of an inductive type.
#[derive(Clone, Debug)]
pub struct FieldDecl {
    pub name: String,
    /// Type of this field in context `[params..., prev_fields...]`.
    pub ty: Rc<Term>,
    /// Sort of `ty`.
    pub sort: Sort,
    /// Strictly positive recursion shape (none, direct, or higher-order `Π doms, Ind params`).
    pub rec_shape: RecShape,
}

/// A constructor of an inductive type.
#[derive(Clone, Debug)]
pub struct CtorDecl {
    pub name: String,
    pub fields: Vec<FieldDecl>,
}

/// A parameter in an inductive type declaration.
#[derive(Clone, Debug)]
pub struct ParamDecl {
    pub name: String,
    pub ty: Rc<Term>,
    pub sort: Sort,
}

/// Parameterized inductive type declaration.
#[derive(Clone, Debug)]
pub struct InductiveDecl {
    pub name: String,
    pub univ_params: Vec<String>,
    pub params: Vec<ParamDecl>,
    pub sort: Sort,
    pub ctors: Vec<CtorDecl>,
}

/// Entries stored in the verified kernel environment.
#[derive(Clone, Debug)]
pub enum DeclEntry {
    Def {
        univ_params: Vec<String>,
        ty: Rc<Term>,
        ty_sort: Sort,
        body: Rc<Term>,
        is_theorem: bool,
        noncomputable: bool,
    },
    Axiom {
        univ_params: Vec<String>,
        ty: Rc<Term>,
        ty_sort: Sort,
        /// Classical axioms that live in `Type` (like `Classical.choice`) taint dependents as `noncomputable`.
        noncomputable: bool,
    },
    Inductive(Rc<InductiveDecl>),
    Ctor {
        ind_name: String,
        ctor_idx: usize,
        univ_params: Vec<String>,
        ty: Rc<Term>,
        ty_sort: Sort,
    },
}

/// The verified global environment (owned by the kernel; external code has read-only access).
/// Backed by `BTreeMap` for 100% deterministic iteration and easy formal modeling.
#[derive(Clone, Debug, Default)]
pub struct Environment {
    decls: BTreeMap<String, DeclEntry>,
    order: Vec<String>,
}

impl Environment {
    pub fn new() -> Self {
        Self::default()
    }

    /// Kernel-internal registration of a verified declaration.
    pub(crate) fn insert_verified(&mut self, name: String, entry: DeclEntry) {
        if !self.decls.contains_key(&name) {
            self.order.push(name.clone());
        }
        self.decls.insert(name, entry);
    }

    /// Create an isolated temporary clone containing an unverified inductive header
    /// (used while checking/elaborating constructor fields without mutating the verified env).
    pub(crate) fn clone_with_temp_inductive(&self, ind: InductiveDecl) -> Self {
        let mut copy = self.clone();
        let name = ind.name.clone();
        copy.insert_verified(name, DeclEntry::Inductive(Rc::new(ind)));
        copy
    }

    pub fn get(&self, name: &str) -> Option<&DeclEntry> {
        self.decls.get(name)
    }

    pub fn len(&self) -> usize {
        self.decls.len()
    }

    pub fn is_empty(&self) -> bool {
        self.decls.is_empty()
    }

    pub fn names(&self) -> &[String] {
        &self.order
    }

    pub fn get_inductive(&self, name: &str) -> Option<Rc<InductiveDecl>> {
        match self.decls.get(name) {
            Some(DeclEntry::Inductive(ind)) => Some(ind.clone()),
            _ => None,
        }
    }

    pub fn is_noncomputable(&self, name: &str) -> bool {
        match self.decls.get(name) {
            Some(DeclEntry::Def { noncomputable, .. }) => *noncomputable,
            Some(DeclEntry::Axiom { noncomputable, .. }) => *noncomputable,
            _ => false,
        }
    }

    /// Build the full type of an inductive type `Π params, Sort s`.
    pub fn ind_type(ind: &InductiveDecl) -> (Rc<Term>, Sort) {
        let mut ty = Term::sort(ind.sort.clone());
        let mut cur_sort = ind.sort.sort_of();
        for p in ind.params.iter().rev() {
            let next_sort = Sort::pi_sort(&p.sort, &cur_sort);
            ty = Term::pi(p.name.clone(), p.sort.clone(), cur_sort, p.ty.clone(), ty);
            cur_sort = next_sort;
        }
        (ty, cur_sort)
    }

    /// Build the full type of constructor `ctor_idx` of `ind`:
    /// `Π params, Π fields, Ind params`.
    pub(crate) fn ctor_type(ind: &InductiveDecl, ctor_idx: usize) -> (Rc<Term>, Sort) {
        let ctor = &ind.ctors[ctor_idx];
        let univ_levels: Vec<Rc<Level>> = ind.univ_params.iter().map(Level::param).collect();
        let n_params = ind.params.len();
        let n_fields = ctor.fields.len();

        // In context `[params..., fields...]`, param `i` has de Bruijn index `(n_params - 1 - i) + n_fields`.
        let mut ret = Term::cnst(ind.name.clone(), univ_levels);
        for i in 0..n_params {
            let ix = (n_params - 1 - i) + n_fields;
            ret = Term::app(ret, Term::var(ix));
        }

        let mut ty = ret;
        let mut cur_sort = ind.sort.clone();
        for f in ctor.fields.iter().rev() {
            let next_sort = Sort::pi_sort(&f.sort, &cur_sort);
            ty = Term::pi(f.name.clone(), f.sort.clone(), cur_sort, f.ty.clone(), ty);
            cur_sort = next_sort;
        }
        for p in ind.params.iter().rev() {
            let next_sort = Sort::pi_sort(&p.sort, &cur_sort);
            ty = Term::pi(p.name.clone(), p.sort.clone(), cur_sort, p.ty.clone(), ty);
            cur_sort = next_sort;
        }
        (ty, cur_sort)
    }

    /// Build the expected type of `branch[ctor_idx]` in `IndRec`.
    /// Given `ind` (already instantiated with `levels`), `params` (in outer context), `motive` (in outer context).
    pub(crate) fn ind_branch_type(
        ind: &InductiveDecl,
        levels: &[Rc<Level>],
        params: &[Rc<Term>],
        motive_sort: &Sort,
        motive: &Rc<Term>,
        ctor_idx: usize,
    ) -> Rc<Term> {
        let level_map: BTreeMap<String, Rc<Level>> = ind
            .univ_params
            .iter()
            .cloned()
            .zip(levels.iter().cloned())
            .collect();
        let ctor = &ind.ctors[ctor_idx];
        let n_params = ind.params.len();

        // Build telescope of binders for this branch:
        // For each field `j`: binder `(f_j : field_ty_j)`, and if `is_rec`, binder `(ih_j : motive f_j)`.
        // We track how many binders have been pushed so far, and map original field index `j` to binder offset.
        let mut binders: Vec<(String, Sort, Rc<Term>)> = Vec::new();
        let mut field_binder_pos: Vec<usize> = Vec::new();

        for (j, field) in ctor.fields.iter().enumerate() {
            // `field.ty` is in context `[param_0, ..., param_{m-1}, field_0, ..., field_{j-1}]`.
            // Substitute params and remap previous field variables to their actual binder positions!
            let ty_lvl = field.ty.subst_levels(&level_map);
            let f_ty = remap_ind_field_ty(&ty_lvl, n_params, j, params, &field_binder_pos, binders.len());
            let f_sort = field.sort.subst(&level_map);

            let this_pos = binders.len();
            field_binder_pos.push(this_pos);
            binders.push((field.name.clone(), f_sort, f_ty));

            if let RecShape::Rec(ref doms) = field.rec_shape {
                // `ih_j : Π (z₁ : D₁') ... (zₖ : Dₖ'), motive (f_j z₁ ... zₖ)`
                let depth = binders.len();
                let k = doms.len();
                let mut remapped_doms = Vec::with_capacity(k);
                for (r, (z_name, z_sort, z_ty)) in doms.iter().enumerate() {
                    let z_ty_lvl = z_ty.subst_levels(&level_map);
                    let z_ty_remapped = remap_ind_field_ty_with_inner(
                        &z_ty_lvl,
                        r,
                        n_params,
                        j,
                        params,
                        &field_binder_pos,
                        depth,
                    );
                    remapped_doms.push((z_name.clone(), z_sort.subst(&level_map), z_ty_remapped));
                }
                let mut f_app = Term::var(k); // `f_j` was pushed right before `z_0..z_{k-1}`
                for r in 0..k {
                    f_app = Term::app(f_app, Term::var(k - 1 - r));
                }
                let mut ih_ty = Term::app(motive.shift((depth + k) as isize, 0), f_app);
                let mut ih_sort = motive_sort.clone();
                for (z_name, z_sort, z_ty) in remapped_doms.into_iter().rev() {
                    let next_sort = Sort::pi_sort(&z_sort, &ih_sort);
                    ih_ty = Term::pi(z_name, z_sort, ih_sort, z_ty, ih_ty);
                    ih_sort = next_sort;
                }
                binders.push((format!("ih_{}", field.name), ih_sort, ih_ty));
            }
        }

        // Return type: `motive (Ctor params f_0 ... f_{k-1})` in context of all `binders`.
        let depth = binders.len();
        let mut ctor_app = Term::cnst(ctor.name.clone(), levels.to_vec());
        for p in params {
            ctor_app = Term::app(ctor_app, p.shift(depth as isize, 0));
        }
        for &pos in &field_binder_pos {
            let ix = depth - 1 - pos;
            ctor_app = Term::app(ctor_app, Term::var(ix));
        }
        let mut result = Term::app(motive.shift(depth as isize, 0), ctor_app);
        let mut cur_sort = motive_sort.clone();
        for (name, b_sort, b_ty) in binders.into_iter().rev() {
            let next_sort = Sort::pi_sort(&b_sort, &cur_sort);
            result = Term::pi(name, b_sort, cur_sort, b_ty, result);
            cur_sort = next_sort;
        }
        result
    }
}

/// Remap variables in `ty` which lives in `[param_0..param_{n_params-1}, field_0..field_{n_prev_fields-1}]`
/// into an outer context extended with `current_depth` binders, where `field_k` lives at binder position `field_binder_pos[k]`.
fn remap_ind_field_ty(
    ty: &Term,
    n_params: usize,
    n_prev_fields: usize,
    params: &[Rc<Term>],
    field_binder_pos: &[usize],
    current_depth: usize,
) -> Rc<Term> {
    remap_ind_field_ty_with_inner(
        ty,
        0,
        n_params,
        n_prev_fields,
        params,
        field_binder_pos,
        current_depth,
    )
}

fn remap_ind_field_ty_with_inner(
    ty: &Term,
    initial_inner: usize,
    n_params: usize,
    n_prev_fields: usize,
    params: &[Rc<Term>],
    field_binder_pos: &[usize],
    current_depth: usize,
) -> Rc<Term> {
    fn go(
        t: &Term,
        inner_binders: usize,
        n_params: usize,
        n_prev_fields: usize,
        params: &[Rc<Term>],
        field_binder_pos: &[usize],
        current_depth: usize,
    ) -> Rc<Term> {
        match t {
            Term::Var(i) => {
                if *i < inner_binders {
                    Term::var(*i)
                } else {
                    let rel = *i - inner_binders;
                    if rel < n_prev_fields {
                        let field_idx = n_prev_fields - 1 - rel;
                        let pos = field_binder_pos[field_idx];
                        let new_ix = inner_binders + (current_depth - 1 - pos);
                        Term::var(new_ix)
                    } else if rel < n_prev_fields + n_params {
                        let param_idx = n_params - 1 - (rel - n_prev_fields);
                        params[param_idx].shift((current_depth + inner_binders) as isize, 0)
                    } else {
                        // Should not happen in closed inductive field types, keep shifted
                        Term::var(*i)
                    }
                }
            }
            Term::Const(n, ls) => Rc::new(Term::Const(n.clone(), ls.clone())),
            Term::Sort(s) => Rc::new(Term::Sort(s.clone())),
            Term::Pi {
                name,
                dom_sort,
                cod_sort,
                dom,
                cod,
            } => Rc::new(Term::Pi {
                name: name.clone(),
                dom_sort: dom_sort.clone(),
                cod_sort: cod_sort.clone(),
                dom: go(dom, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                cod: go(cod, inner_binders + 1, n_params, n_prev_fields, params, field_binder_pos, current_depth),
            }),
            Term::Lam { name, dom, body } => Rc::new(Term::Lam {
                name: name.clone(),
                dom: go(dom, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                body: go(body, inner_binders + 1, n_params, n_prev_fields, params, field_binder_pos, current_depth),
            }),
            Term::App(f, a) => Rc::new(Term::App(
                go(f, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                go(a, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
            )),
            Term::Sigma {
                name,
                fst_sort,
                snd_sort,
                fst,
                snd,
            } => Rc::new(Term::Sigma {
                name: name.clone(),
                fst_sort: fst_sort.clone(),
                snd_sort: snd_sort.clone(),
                fst: go(fst, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                snd: go(snd, inner_binders + 1, n_params, n_prev_fields, params, field_binder_pos, current_depth),
            }),
            Term::Pair { fst, snd, sigma_ty } => Rc::new(Term::Pair {
                fst: go(fst, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                snd: go(snd, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                sigma_ty: go(sigma_ty, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
            }),
            Term::Fst(p) => Rc::new(Term::Fst(go(p, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth))),
            Term::Snd(p) => Rc::new(Term::Snd(go(p, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth))),
            Term::UnitS => Rc::new(Term::UnitS),
            Term::TtS => Rc::new(Term::TtS),
            Term::EmptyS => Rc::new(Term::EmptyS),
            Term::Exfalso { target_ty, proof } => Rc::new(Term::Exfalso {
                target_ty: go(target_ty, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                proof: go(proof, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
            }),
            Term::ObsEq { ty_sort, ty, lhs, rhs } => Rc::new(Term::ObsEq {
                ty_sort: ty_sort.clone(),
                ty: go(ty, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                lhs: go(lhs, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                rhs: go(rhs, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
            }),
            Term::Refl { ty_sort, ty, val } => Rc::new(Term::Refl {
                ty_sort: ty_sort.clone(),
                ty: go(ty, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                val: go(val, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
            }),
            Term::SubstS { ty_sort, ty, motive, lhs, rhs, eq, proof } => Rc::new(Term::SubstS {
                ty_sort: ty_sort.clone(),
                ty: go(ty, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                motive: go(motive, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                lhs: go(lhs, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                rhs: go(rhs, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                eq: go(eq, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                proof: go(proof, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
            }),
            Term::Cast { level, from, to, eq, val } => Rc::new(Term::Cast {
                level: level.clone(),
                from: go(from, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                to: go(to, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                eq: go(eq, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                val: go(val, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
            }),
            Term::CastRefl { level, ty, eq, val } => Rc::new(Term::CastRefl {
                level: level.clone(),
                ty: go(ty, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                eq: go(eq, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                val: go(val, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
            }),
            Term::Quot { level, ty, rel, equiv } => Rc::new(Term::Quot {
                level: level.clone(),
                ty: go(ty, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                rel: go(rel, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                equiv: go(equiv, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
            }),
            Term::QuotMk { level, ty, rel, equiv, val } => Rc::new(Term::QuotMk {
                level: level.clone(),
                ty: go(ty, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                rel: go(rel, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                equiv: go(equiv, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                val: go(val, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
            }),
            Term::QuotRec { level, ty, rel, equiv, motive_sort, motive, on_mk, resp, scrut } => Rc::new(Term::QuotRec {
                level: level.clone(),
                ty: go(ty, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                rel: go(rel, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                equiv: go(equiv, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                motive_sort: motive_sort.clone(),
                motive: go(motive, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                on_mk: go(on_mk, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                resp: go(resp, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                scrut: go(scrut, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
            }),
            Term::IndRec { ind_name, levels, motive_sort, params: ps, motive, branches, scrut } => Rc::new(Term::IndRec {
                ind_name: ind_name.clone(),
                levels: levels.clone(),
                motive_sort: motive_sort.clone(),
                params: ps.iter().map(|p| go(p, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth)).collect(),
                motive: go(motive, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
                branches: branches.iter().map(|b| go(b, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth)).collect(),
                scrut: go(scrut, inner_binders, n_params, n_prev_fields, params, field_binder_pos, current_depth),
            }),
        }
    }
    go(
        ty,
        initial_inner,
        n_params,
        n_prev_fields,
        params,
        field_binder_pos,
        current_depth,
    )
}
