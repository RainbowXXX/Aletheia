use std::collections::BTreeMap;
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

    /// Single canonical structure-preserving map over variables and universe levels/sorts.
    /// All binder-aware term transformations (`shift`, `subst`, `subst_levels`, inductive field remapping)
    /// share this one traversal so binder depth accounting can never drift across variants!
    fn map_term<FV, FL>(&self, depth: usize, on_var: &mut FV, on_level: &mut FL) -> Rc<Self>
    where
        FV: FnMut(usize, usize) -> Rc<Term>,
        FL: FnMut(&Rc<Level>) -> Rc<Level>,
    {
        let map_sort = |s: &Sort, on_level: &mut FL| match s {
            Sort::SProp => Sort::SProp,
            Sort::Type(l) => Sort::Type(on_level(l)),
        };
        match self {
            Term::Var(i) => on_var(*i, depth),
            Term::Const(n, ls) => Rc::new(Term::Const(
                n.clone(),
                ls.iter().map(&mut *on_level).collect(),
            )),
            Term::Sort(s) => Rc::new(Term::Sort(map_sort(s, on_level))),
            Term::Pi { name, dom_sort, cod_sort, dom, cod } => Rc::new(Term::Pi {
                name: name.clone(),
                dom_sort: map_sort(dom_sort, on_level),
                cod_sort: map_sort(cod_sort, on_level),
                dom: dom.map_term(depth, on_var, on_level),
                cod: cod.map_term(depth + 1, on_var, on_level),
            }),
            Term::Lam { name, dom, body } => Rc::new(Term::Lam {
                name: name.clone(),
                dom: dom.map_term(depth, on_var, on_level),
                body: body.map_term(depth + 1, on_var, on_level),
            }),
            Term::App(f, a) => Rc::new(Term::App(
                f.map_term(depth, on_var, on_level),
                a.map_term(depth, on_var, on_level),
            )),
            Term::Sigma { name, fst_sort, snd_sort, fst, snd } => Rc::new(Term::Sigma {
                name: name.clone(),
                fst_sort: map_sort(fst_sort, on_level),
                snd_sort: map_sort(snd_sort, on_level),
                fst: fst.map_term(depth, on_var, on_level),
                snd: snd.map_term(depth + 1, on_var, on_level),
            }),
            Term::Pair { fst, snd, sigma_ty } => Rc::new(Term::Pair {
                fst: fst.map_term(depth, on_var, on_level),
                snd: snd.map_term(depth, on_var, on_level),
                sigma_ty: sigma_ty.map_term(depth, on_var, on_level),
            }),
            Term::Fst(p) => Rc::new(Term::Fst(p.map_term(depth, on_var, on_level))),
            Term::Snd(p) => Rc::new(Term::Snd(p.map_term(depth, on_var, on_level))),
            Term::UnitS => Rc::new(Term::UnitS),
            Term::TtS => Rc::new(Term::TtS),
            Term::EmptyS => Rc::new(Term::EmptyS),
            Term::Exfalso { target_ty, proof } => Rc::new(Term::Exfalso {
                target_ty: target_ty.map_term(depth, on_var, on_level),
                proof: proof.map_term(depth, on_var, on_level),
            }),
            Term::ObsEq { ty_sort, ty, lhs, rhs } => Rc::new(Term::ObsEq {
                ty_sort: map_sort(ty_sort, on_level),
                ty: ty.map_term(depth, on_var, on_level),
                lhs: lhs.map_term(depth, on_var, on_level),
                rhs: rhs.map_term(depth, on_var, on_level),
            }),
            Term::Refl { ty_sort, ty, val } => Rc::new(Term::Refl {
                ty_sort: map_sort(ty_sort, on_level),
                ty: ty.map_term(depth, on_var, on_level),
                val: val.map_term(depth, on_var, on_level),
            }),
            Term::SubstS { ty_sort, ty, motive, lhs, rhs, eq, proof } => Rc::new(Term::SubstS {
                ty_sort: map_sort(ty_sort, on_level),
                ty: ty.map_term(depth, on_var, on_level),
                motive: motive.map_term(depth, on_var, on_level),
                lhs: lhs.map_term(depth, on_var, on_level),
                rhs: rhs.map_term(depth, on_var, on_level),
                eq: eq.map_term(depth, on_var, on_level),
                proof: proof.map_term(depth, on_var, on_level),
            }),
            Term::Cast { level, from, to, eq, val } => Rc::new(Term::Cast {
                level: on_level(level),
                from: from.map_term(depth, on_var, on_level),
                to: to.map_term(depth, on_var, on_level),
                eq: eq.map_term(depth, on_var, on_level),
                val: val.map_term(depth, on_var, on_level),
            }),
            Term::CastRefl { level, ty, eq, val } => Rc::new(Term::CastRefl {
                level: on_level(level),
                ty: ty.map_term(depth, on_var, on_level),
                eq: eq.map_term(depth, on_var, on_level),
                val: val.map_term(depth, on_var, on_level),
            }),
            Term::Quot { level, ty, rel, equiv } => Rc::new(Term::Quot {
                level: on_level(level),
                ty: ty.map_term(depth, on_var, on_level),
                rel: rel.map_term(depth, on_var, on_level),
                equiv: equiv.map_term(depth, on_var, on_level),
            }),
            Term::QuotMk { level, ty, rel, equiv, val } => Rc::new(Term::QuotMk {
                level: on_level(level),
                ty: ty.map_term(depth, on_var, on_level),
                rel: rel.map_term(depth, on_var, on_level),
                equiv: equiv.map_term(depth, on_var, on_level),
                val: val.map_term(depth, on_var, on_level),
            }),
            Term::QuotRec { level, ty, rel, equiv, motive_sort, motive, on_mk, resp, scrut } => {
                Rc::new(Term::QuotRec {
                    level: on_level(level),
                    ty: ty.map_term(depth, on_var, on_level),
                    rel: rel.map_term(depth, on_var, on_level),
                    equiv: equiv.map_term(depth, on_var, on_level),
                    motive_sort: map_sort(motive_sort, on_level),
                    motive: motive.map_term(depth, on_var, on_level),
                    on_mk: on_mk.map_term(depth, on_var, on_level),
                    resp: resp.map_term(depth, on_var, on_level),
                    scrut: scrut.map_term(depth, on_var, on_level),
                })
            }
            Term::IndRec { ind_name, levels, motive_sort, params, motive, branches, scrut } => {
                Rc::new(Term::IndRec {
                    ind_name: ind_name.clone(),
                    levels: levels.iter().map(&mut *on_level).collect(),
                    motive_sort: map_sort(motive_sort, on_level),
                    params: params.iter().map(|p| p.map_term(depth, on_var, on_level)).collect(),
                    motive: motive.map_term(depth, on_var, on_level),
                    branches: branches.iter().map(|b| b.map_term(depth, on_var, on_level)).collect(),
                    scrut: scrut.map_term(depth, on_var, on_level),
                })
            }
        }
    }

    /// Single canonical read-only visitor over variables, constant names, and universe levels/sorts.
    fn visit_term<FV, FC, FL>(
        &self,
        depth: usize,
        on_var: &mut FV,
        on_const: &mut FC,
        on_level: &mut FL,
    ) where
        FV: FnMut(usize, usize),
        FC: FnMut(&str),
        FL: FnMut(&Rc<Level>),
    {
        let visit_sort = |s: &Sort, on_level: &mut FL| {
            if let Sort::Type(l) = s {
                on_level(l);
            }
        };
        match self {
            Term::Var(i) => on_var(*i, depth),
            Term::Const(n, ls) => {
                on_const(n);
                for l in ls {
                    on_level(l);
                }
            }
            Term::Sort(s) => visit_sort(s, on_level),
            Term::Pi { dom_sort, cod_sort, dom, cod, .. } => {
                visit_sort(dom_sort, on_level);
                visit_sort(cod_sort, on_level);
                dom.visit_term(depth, on_var, on_const, on_level);
                cod.visit_term(depth + 1, on_var, on_const, on_level);
            }
            Term::Lam { dom, body, .. } => {
                dom.visit_term(depth, on_var, on_const, on_level);
                body.visit_term(depth + 1, on_var, on_const, on_level);
            }
            Term::App(f, a) => {
                f.visit_term(depth, on_var, on_const, on_level);
                a.visit_term(depth, on_var, on_const, on_level);
            }
            Term::Sigma { fst_sort, snd_sort, fst, snd, .. } => {
                visit_sort(fst_sort, on_level);
                visit_sort(snd_sort, on_level);
                fst.visit_term(depth, on_var, on_const, on_level);
                snd.visit_term(depth + 1, on_var, on_const, on_level);
            }
            Term::Pair { fst, snd, sigma_ty } => {
                fst.visit_term(depth, on_var, on_const, on_level);
                snd.visit_term(depth, on_var, on_const, on_level);
                sigma_ty.visit_term(depth, on_var, on_const, on_level);
            }
            Term::Fst(p) | Term::Snd(p) => p.visit_term(depth, on_var, on_const, on_level),
            Term::UnitS | Term::TtS | Term::EmptyS => {}
            Term::Exfalso { target_ty, proof } => {
                target_ty.visit_term(depth, on_var, on_const, on_level);
                proof.visit_term(depth, on_var, on_const, on_level);
            }
            Term::ObsEq { ty_sort, ty, lhs, rhs } => {
                visit_sort(ty_sort, on_level);
                ty.visit_term(depth, on_var, on_const, on_level);
                lhs.visit_term(depth, on_var, on_const, on_level);
                rhs.visit_term(depth, on_var, on_const, on_level);
            }
            Term::Refl { ty_sort, ty, val } => {
                visit_sort(ty_sort, on_level);
                ty.visit_term(depth, on_var, on_const, on_level);
                val.visit_term(depth, on_var, on_const, on_level);
            }
            Term::SubstS { ty_sort, ty, motive, lhs, rhs, eq, proof } => {
                visit_sort(ty_sort, on_level);
                ty.visit_term(depth, on_var, on_const, on_level);
                motive.visit_term(depth, on_var, on_const, on_level);
                lhs.visit_term(depth, on_var, on_const, on_level);
                rhs.visit_term(depth, on_var, on_const, on_level);
                eq.visit_term(depth, on_var, on_const, on_level);
                proof.visit_term(depth, on_var, on_const, on_level);
            }
            Term::Cast { level, from, to, eq, val } => {
                on_level(level);
                from.visit_term(depth, on_var, on_const, on_level);
                to.visit_term(depth, on_var, on_const, on_level);
                eq.visit_term(depth, on_var, on_const, on_level);
                val.visit_term(depth, on_var, on_const, on_level);
            }
            Term::CastRefl { level, ty, eq, val } => {
                on_level(level);
                ty.visit_term(depth, on_var, on_const, on_level);
                eq.visit_term(depth, on_var, on_const, on_level);
                val.visit_term(depth, on_var, on_const, on_level);
            }
            Term::Quot { level, ty, rel, equiv } => {
                on_level(level);
                ty.visit_term(depth, on_var, on_const, on_level);
                rel.visit_term(depth, on_var, on_const, on_level);
                equiv.visit_term(depth, on_var, on_const, on_level);
            }
            Term::QuotMk { level, ty, rel, equiv, val } => {
                on_level(level);
                ty.visit_term(depth, on_var, on_const, on_level);
                rel.visit_term(depth, on_var, on_const, on_level);
                equiv.visit_term(depth, on_var, on_const, on_level);
                val.visit_term(depth, on_var, on_const, on_level);
            }
            Term::QuotRec { level, ty, rel, equiv, motive_sort, motive, on_mk, resp, scrut } => {
                on_level(level);
                visit_sort(motive_sort, on_level);
                ty.visit_term(depth, on_var, on_const, on_level);
                rel.visit_term(depth, on_var, on_const, on_level);
                equiv.visit_term(depth, on_var, on_const, on_level);
                motive.visit_term(depth, on_var, on_const, on_level);
                on_mk.visit_term(depth, on_var, on_const, on_level);
                resp.visit_term(depth, on_var, on_const, on_level);
                scrut.visit_term(depth, on_var, on_const, on_level);
            }
            Term::IndRec { ind_name, levels, motive_sort, params, motive, branches, scrut } => {
                on_const(ind_name);
                for l in levels {
                    on_level(l);
                }
                visit_sort(motive_sort, on_level);
                for p in params {
                    p.visit_term(depth, on_var, on_const, on_level);
                }
                motive.visit_term(depth, on_var, on_const, on_level);
                for b in branches {
                    b.visit_term(depth, on_var, on_const, on_level);
                }
                scrut.visit_term(depth, on_var, on_const, on_level);
            }
        }
    }

    /// Shift free variables (de Bruijn index >= cutoff) by `delta`.
    pub fn shift(&self, delta: isize, cutoff: usize) -> Rc<Self> {
        if delta == 0 {
            return Rc::new(self.clone());
        }
        self.map_term(
            cutoff,
            &mut |i, c| {
                if i >= c {
                    Term::var((i as isize + delta) as usize)
                } else {
                    Term::var(i)
                }
            },
            &mut |l| l.clone(),
        )
    }

    /// Substitute `arg` for de Bruijn index `target`, shifting down free variables above `target`.
    pub fn subst(&self, target: usize, arg: &Term) -> Rc<Self> {
        self.map_term(
            target,
            &mut |i, t| {
                if i == t {
                    arg.shift(t as isize, 0)
                } else if i > t {
                    Term::var(i - 1)
                } else {
                    Term::var(i)
                }
            },
            &mut |l| l.clone(),
        )
    }

    /// Substitute universe parameters throughout this term.
    pub fn subst_levels(&self, env: &BTreeMap<String, Rc<Level>>) -> Rc<Self> {
        if env.is_empty() {
            return Rc::new(self.clone());
        }
        self.map_term(0, &mut |i, _| Term::var(i), &mut |l| l.subst(env))
    }

    /// Check whether variable `var_ix` occurs free in `self`.
    pub fn mentions(&self, var_ix: usize) -> bool {
        let mut found = false;
        self.visit_term(
            var_ix,
            &mut |i, target| {
                if i == target {
                    found = true;
                }
            },
            &mut |_| {},
            &mut |_| {},
        );
        found
    }

    /// Collect all constant names referenced in this term (for `noncomputable` taint tracking & positivity).
    pub fn collect_consts(&self, out: &mut Vec<String>) {
        self.visit_term(
            0,
            &mut |_, _| {},
            &mut |n| out.push(n.to_string()),
            &mut |_| {},
        );
    }

    /// Collect all universe parameter names occurring anywhere in this term (for kernel scope check).
    pub fn collect_level_params(&self, out: &mut Vec<String>) {
        self.visit_term(
            0,
            &mut |_, _| {},
            &mut |_| {},
            &mut |l| l.collect_params(out),
        );
    }
}

/// Recursion shape of an inductive constructor field:
/// - `NonRec`: does not mention the inductive type.
/// - `Rec(doms)`: strictly positive recursive field `Π (z₁ : D₁) ... (zₖ : Dₖ), Ind params`.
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
    /// Strictly positive recursion shape.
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

impl InductiveDecl {
    /// Build a deterministic substitution map from `self.univ_params` to concrete `levels`.
    pub fn level_map(&self, levels: &[Rc<Level>]) -> BTreeMap<String, Rc<Level>> {
        self.univ_params
            .iter()
            .cloned()
            .zip(levels.iter().cloned())
            .collect()
    }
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

/// The verified global kernel environment (append-only, deterministic `BTreeMap`).
#[derive(Clone, Default)]
pub struct Environment {
    decls: BTreeMap<String, DeclEntry>,
    order: Vec<String>,
}

impl Environment {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn get(&self, name: &str) -> Option<&DeclEntry> {
        self.decls.get(name)
    }

    pub fn len(&self) -> usize {
        self.order.len()
    }

    pub fn is_empty(&self) -> bool {
        self.order.is_empty()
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
            Some(DeclEntry::Def { noncomputable, .. })
            | Some(DeclEntry::Axiom { noncomputable, .. }) => *noncomputable,
            _ => false,
        }
    }

    /// Restricted to crate-internal verified kernel entry points (`kernel::add_*`).
    pub(crate) fn insert_verified(&mut self, name: String, entry: DeclEntry) {
        if !self.decls.contains_key(&name) {
            self.order.push(name.clone());
        }
        self.decls.insert(name, entry);
    }

    /// Create an isolated working clone with a temporary inductive header for validation/elaboration.
    pub(crate) fn clone_with_temp_inductive(&self, ind: InductiveDecl) -> Self {
        let mut temp = self.clone();
        temp.insert_verified(ind.name.clone(), DeclEntry::Inductive(Rc::new(ind)));
        temp
    }

    /// Build the full type of an inductive type former: `Π params, ind.sort`.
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

    /// Build the full type of constructor `ctor_idx` of `ind`: `Π params, Π fields, Ind params`.
    pub(crate) fn ctor_type(ind: &InductiveDecl, ctor_idx: usize) -> (Rc<Term>, Sort) {
        let ctor = &ind.ctors[ctor_idx];
        let univ_levels: Vec<Rc<Level>> = ind.univ_params.iter().map(Level::param).collect();
        let n_params = ind.params.len();
        let n_fields = ctor.fields.len();

        let mut ret = Term::cnst(ind.name.clone(), univ_levels);
        for i in 0..n_params {
            ret = Term::app(ret, Term::var((n_params - 1 - i) + n_fields));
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
    pub(crate) fn ind_branch_type(
        ind: &InductiveDecl,
        levels: &[Rc<Level>],
        params: &[Rc<Term>],
        motive_sort: &Sort,
        motive: &Rc<Term>,
        ctor_idx: usize,
    ) -> Rc<Term> {
        let level_map = ind.level_map(levels);
        let ctor = &ind.ctors[ctor_idx];
        let n_params = ind.params.len();

        let mut binders: Vec<(String, Sort, Rc<Term>)> = Vec::new();
        let mut field_binder_pos: Vec<usize> = Vec::new();

        for (j, field) in ctor.fields.iter().enumerate() {
            let ty_lvl = field.ty.subst_levels(&level_map);
            let f_ty = remap_ind_field_ty(&ty_lvl, 0, n_params, j, params, &field_binder_pos, binders.len());
            let f_sort = field.sort.subst(&level_map);

            let this_pos = binders.len();
            field_binder_pos.push(this_pos);
            binders.push((field.name.clone(), f_sort, f_ty));

            if let RecShape::Rec(ref doms) = field.rec_shape {
                let depth = binders.len();
                let k = doms.len();
                let mut remapped_doms = Vec::with_capacity(k);
                for (r, (z_name, z_sort, z_ty)) in doms.iter().enumerate() {
                    let z_ty_lvl = z_ty.subst_levels(&level_map);
                    let z_ty_remapped = remap_ind_field_ty(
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
                let mut f_app = Term::var(k);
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

        let depth = binders.len();
        let mut ctor_app = Term::cnst(ctor.name.clone(), levels.to_vec());
        for p in params {
            ctor_app = Term::app(ctor_app, p.shift(depth as isize, 0));
        }
        for &pos in &field_binder_pos {
            ctor_app = Term::app(ctor_app, Term::var(depth - 1 - pos));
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

/// Remap variables in `ty` (living in `[params..., prev_fields..., inner...]`)
/// into an outer context extended with `current_depth` binders, where `field_k` sits at `field_binder_pos[k]`.
fn remap_ind_field_ty(
    ty: &Term,
    initial_inner: usize,
    n_params: usize,
    n_prev_fields: usize,
    params: &[Rc<Term>],
    field_binder_pos: &[usize],
    current_depth: usize,
) -> Rc<Term> {
    ty.map_term(
        initial_inner,
        &mut |i, inner| {
            if i < inner {
                Term::var(i)
            } else {
                let rel = i - inner;
                if rel < n_prev_fields {
                    let pos = field_binder_pos[n_prev_fields - 1 - rel];
                    Term::var(inner + (current_depth - 1 - pos))
                } else if rel < n_prev_fields + n_params {
                    let param_idx = n_params - 1 - (rel - n_prev_fields);
                    params[param_idx].shift((current_depth + inner) as isize, 0)
                } else {
                    Term::var(i)
                }
            }
        },
        &mut |l| l.clone(),
    )
}
