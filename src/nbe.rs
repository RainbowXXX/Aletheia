use std::collections::BTreeMap;
use std::rc::Rc;

use crate::core::{DeclEntry, Environment, RecShape, Term};
use crate::kernel::KernelError;
use crate::level::{Level, LevelEq, Sort};

/// De Bruijn level (0 = outermost variable in scope).
pub type Lvl = usize;

/// Default step budget for NbE evaluation, quotation, and conversion checking.
pub const DEFAULT_FUEL: usize = 10_000_000;

/// Explicit fuel counter preventing DoS and enabling trivial well-founded termination proofs.
#[derive(Clone, Debug)]
pub struct Fuel {
    pub remaining: usize,
}

impl Fuel {
    pub fn new(limit: usize) -> Self {
        Self { remaining: limit }
    }

    pub fn default_budget() -> Self {
        Self {
            remaining: DEFAULT_FUEL,
        }
    }

    #[inline]
    pub fn tick(&mut self) -> Result<(), KernelError> {
        if self.remaining == 0 {
            return Err(KernelError("evaluation fuel exhausted".to_string()));
        }
        self.remaining -= 1;
        Ok(())
    }
}

/// Semantic closures for NbE.
#[derive(Clone, Debug)]
pub enum Closure {
    /// Standard closure: captured value environment + core body term.
    Term(Vec<Rc<Val>>, Rc<Term>),
    /// Constant closure ignoring its argument.
    Const(Rc<Val>),
    /// Codomain of observational equality on `Pi`: `λ x. (lhs x) ~[cod x] (rhs x)`.
    ObsEqPi {
        cod_sort: Sort,
        cod: Box<Closure>,
        lhs: Rc<Val>,
        rhs: Rc<Val>,
    },
    /// Second component of observational equality on `Sigma`:
    /// `λ e. cast (cod lhs.1) (cod rhs.1) (cong cod e) lhs.2 ~[cod rhs.1] rhs.2`.
    ObsEqSigma {
        fst_sort: Sort,
        snd_sort: Sort,
        dom: Rc<Val>,
        cod: Box<Closure>,
        lhs1: Rc<Val>,
        rhs1: Rc<Val>,
        lhs2: Rc<Val>,
        rhs2: Rc<Val>,
    },
    /// Second component of type equality on `Pi`:
    /// `λ eA. ∀ (x' : dom2), cod1 (cast dom2 dom1 eA x') ~[Type] cod2 x'`.
    ObsEqTypePiOuter {
        dom_level: Rc<Level>,
        cod_sort: Sort,
        dom1: Rc<Val>,
        cod1: Box<Closure>,
        dom2: Rc<Val>,
        cod2: Box<Closure>,
    },
    ObsEqTypePiInner {
        dom_level: Rc<Level>,
        cod_sort: Sort,
        dom1: Rc<Val>,
        cod1: Box<Closure>,
        dom2: Rc<Val>,
        cod2: Box<Closure>,
        eq_dom: Rc<Val>,
    },
    /// Second component of type equality on `Sigma`:
    /// `λ eA. ∀ (x : fst1), snd1 x ~[Type] snd2 (cast fst1 fst2 eA x)`.
    ObsEqTypeSigmaOuter {
        fst_level: Rc<Level>,
        snd_sort: Sort,
        fst1: Rc<Val>,
        snd1: Box<Closure>,
        fst2: Rc<Val>,
        snd2: Box<Closure>,
    },
    ObsEqTypeSigmaInner {
        fst_level: Rc<Level>,
        snd_sort: Sort,
        fst1: Rc<Val>,
        snd1: Box<Closure>,
        fst2: Rc<Val>,
        snd2: Box<Closure>,
        eq_fst: Rc<Val>,
    },
    /// Second component of type equality on `Quot`:
    /// `λ eA. ∀ (x y : ty1), rel1 x y ~[SProp] rel2 (cast ty1 ty2 eA x) (cast ty1 ty2 eA y)`.
    ObsEqTypeQuotOuter {
        level: Rc<Level>,
        ty1: Rc<Val>,
        rel1: Rc<Val>,
        ty2: Rc<Val>,
        rel2: Rc<Val>,
    },
    ObsEqTypeQuotX {
        level: Rc<Level>,
        ty1: Rc<Val>,
        rel1: Rc<Val>,
        ty2: Rc<Val>,
        rel2: Rc<Val>,
        eq_ty: Rc<Val>,
    },
    ObsEqTypeQuotY {
        level: Rc<Level>,
        ty1: Rc<Val>,
        rel1: Rc<Val>,
        ty2: Rc<Val>,
        rel2: Rc<Val>,
        eq_ty: Rc<Val>,
        x: Rc<Val>,
    },
    /// Second component of type equality on `Pi` when `dom_sort == SProp`:
    /// `λ eA. ∀ (x' : dom2), cod1 (eA.1 x') ~[cod_sort] cod2 x'`.
    ObsEqTypePiSPropOuter {
        cod_sort: Sort,
        cod1: Box<Closure>,
        dom2: Rc<Val>,
        cod2: Box<Closure>,
    },
    ObsEqTypePiSPropInner {
        cod_sort: Sort,
        cod1: Box<Closure>,
        cod2: Box<Closure>,
        eq_dom: Rc<Val>,
    },
    /// Second component of type equality on `Sigma` when `fst_sort == SProp`:
    /// `λ eA. ∀ (x : fst1), snd1 x ~[snd_sort] snd2 (eA.1 x)`.
    ObsEqTypeSigmaSPropOuter {
        snd_sort: Sort,
        fst1: Rc<Val>,
        snd1: Box<Closure>,
        snd2: Box<Closure>,
    },
    ObsEqTypeSigmaSPropInner {
        snd_sort: Sort,
        snd1: Box<Closure>,
        snd2: Box<Closure>,
        eq_fst: Rc<Val>,
    },
    /// Lambda created by `cast` on `Pi` types (`Type → Type`):
    /// `λ x'. let x = cast dom2 dom1 e.1 x' in cast (cod1 x) (cod2 x') (e.2 x') (fun x)`.
    CastPi {
        dom_level: Rc<Level>,
        cod_level: Rc<Level>,
        dom1: Rc<Val>,
        cod1: Box<Closure>,
        dom2: Rc<Val>,
        cod2: Box<Closure>,
        eq: Rc<Val>,
        fun: Rc<Val>,
    },
    /// Lambda created by `cast` on `Pi` types (`SProp → Type`):
    /// `λ x'. let x = e.1.1 x' in cast (cod1 x) (cod2 x') (e.2 x') (fun x)`.
    CastPiSProp {
        cod_level: Rc<Level>,
        cod1: Box<Closure>,
        cod2: Box<Closure>,
        eq: Rc<Val>,
        fun: Rc<Val>,
    },
    /// Higher-order induction hypothesis closure for `RecShape::Rec(doms)` (`W`-types, Brouwer ordinals, etc.).
    IndRecIH {
        ind_name: String,
        levels: Vec<Rc<Level>>,
        motive_sort: Sort,
        params: Vec<Rc<Val>>,
        motive: Rc<Val>,
        branches: Vec<Rc<Val>>,
        field_fn: Rc<Val>,
        remaining_doms: Vec<(String, Rc<Term>)>,
        dom_env: Vec<Rc<Val>>,
    },
    /// Closure unpacking a left-associated nested Sigma tuple `((v_0, v_1), ...)` of length `arity`
    /// and evaluating `body` in `prefix_env ++ [v_0, ..., v_{arity-1}]`.
    UnpackTupleEval {
        prefix_env: Vec<Rc<Val>>,
        arity: usize,
        body: Rc<Term>,
    },
    /// Congruence motive `λ z. f lhs ~[cod_ty] f z`.
    CongMotive {
        cod_sort: Sort,
        cod_ty: Rc<Val>,
        fun_lhs: Rc<Val>,
        fun: Box<Closure>,
    },
}

/// Neutral semantic values (stuck on a free variable, axiom, or abstract type).
#[derive(Clone, Debug)]
pub enum Neutral {
    Var(Lvl),
    Const(String, Vec<Rc<Level>>),
    App(Rc<Neutral>, Rc<Val>),
    Fst(Rc<Neutral>),
    Snd(Rc<Neutral>),
    Exfalso {
        target_ty: Rc<Val>,
        proof: Rc<Val>,
    },
    ObsEq {
        ty_sort: Sort,
        ty: Rc<Val>,
        lhs: Rc<Val>,
        rhs: Rc<Val>,
    },
    Refl {
        ty_sort: Sort,
        ty: Rc<Val>,
        val: Rc<Val>,
    },
    SubstS {
        ty_sort: Sort,
        ty: Rc<Val>,
        motive: Rc<Val>,
        lhs: Rc<Val>,
        rhs: Rc<Val>,
        eq: Rc<Val>,
        proof: Rc<Val>,
    },
    Cast {
        level: Rc<Level>,
        from: Rc<Val>,
        to: Rc<Val>,
        eq: Rc<Val>,
        val: Rc<Val>,
    },
    CastRefl {
        level: Rc<Level>,
        ty: Rc<Val>,
        eq: Rc<Val>,
        val: Rc<Val>,
    },
    QuotRec {
        level: Rc<Level>,
        ty: Rc<Val>,
        rel: Rc<Val>,
        equiv: Rc<Val>,
        motive_sort: Sort,
        motive: Rc<Val>,
        on_mk: Rc<Val>,
        resp: Rc<Val>,
        scrut: Rc<Neutral>,
    },
    IndRec {
        ind_name: String,
        levels: Vec<Rc<Level>>,
        motive_sort: Sort,
        params: Vec<Rc<Val>>,
        motive: Rc<Val>,
        branches: Vec<Rc<Val>>,
        scrut: Rc<Neutral>,
    },
}

/// Semantic values in NbE.
#[derive(Clone, Debug)]
pub enum Val {
    Neutral(Rc<Neutral>),
    Sort(Sort),
    Pi {
        name: String,
        dom_sort: Sort,
        cod_sort: Sort,
        dom: Rc<Val>,
        cod: Closure,
    },
    Lam {
        name: String,
        dom: Rc<Val>,
        body: Closure,
    },
    Sigma {
        name: String,
        fst_sort: Sort,
        snd_sort: Sort,
        fst: Rc<Val>,
        snd: Closure,
    },
    Pair {
        fst: Rc<Val>,
        snd: Rc<Val>,
        sigma_ty: Rc<Val>,
    },
    UnitS,
    TtS,
    EmptyS,
    Quot {
        level: Rc<Level>,
        ty: Rc<Val>,
        rel: Rc<Val>,
        equiv: Rc<Val>,
    },
    QuotMk {
        level: Rc<Level>,
        ty: Rc<Val>,
        rel: Rc<Val>,
        equiv: Rc<Val>,
        val: Rc<Val>,
    },
    Ind {
        name: String,
        levels: Vec<Rc<Level>>,
        params: Vec<Rc<Val>>,
    },
    PartialInd {
        name: String,
        levels: Vec<Rc<Level>>,
        arity: usize,
        args: Vec<Rc<Val>>,
    },
    Ctor {
        ind_name: String,
        ctor_idx: usize,
        levels: Vec<Rc<Level>>,
        params: Vec<Rc<Val>>,
        fields: Vec<Rc<Val>>,
    },
    PartialCtor {
        ind_name: String,
        ctor_idx: usize,
        levels: Vec<Rc<Level>>,
        n_params: usize,
        total_arity: usize,
        args: Vec<Rc<Val>>,
    },
}

impl Val {
    pub fn var(lvl: Lvl) -> Rc<Self> {
        Rc::new(Val::Neutral(Rc::new(Neutral::Var(lvl))))
    }

    pub fn neu(n: Neutral) -> Rc<Self> {
        Rc::new(Val::Neutral(Rc::new(n)))
    }

    pub fn and_s(a: Rc<Val>, b: Rc<Val>) -> Rc<Val> {
        Rc::new(Val::Sigma {
            name: "_".to_string(),
            fst_sort: Sort::SProp,
            snd_sort: Sort::SProp,
            fst: a,
            snd: Closure::Const(b),
        })
    }
}

// ==================== Convenience Default-Fuel Wrappers ====================

pub fn eval(genv: &Environment, venv: &[Rc<Val>], term: &Term) -> Result<Rc<Val>, KernelError> {
    let mut fuel = Fuel::default_budget();
    eval_with_fuel(genv, venv, term, &mut fuel)
}

pub fn apply(genv: &Environment, f: Rc<Val>, a: Rc<Val>) -> Result<Rc<Val>, KernelError> {
    let mut fuel = Fuel::default_budget();
    apply_with_fuel(genv, f, a, &mut fuel)
}

pub fn apply_closure(
    genv: &Environment,
    cl: &Closure,
    arg: Rc<Val>,
) -> Result<Rc<Val>, KernelError> {
    let mut fuel = Fuel::default_budget();
    apply_closure_with_fuel(genv, cl, arg, &mut fuel)
}

pub fn eval_obs_eq(
    genv: &Environment,
    ty_sort: &Sort,
    ty: Rc<Val>,
    lhs: Rc<Val>,
    rhs: Rc<Val>,
) -> Result<Rc<Val>, KernelError> {
    let mut fuel = Fuel::default_budget();
    eval_obs_eq_with_fuel(genv, ty_sort, ty, lhs, rhs, &mut fuel)
}

pub fn eval_cast(
    genv: &Environment,
    level: &Rc<Level>,
    from: Rc<Val>,
    to: Rc<Val>,
    eq: Rc<Val>,
    val: Rc<Val>,
) -> Result<Rc<Val>, KernelError> {
    let mut fuel = Fuel::default_budget();
    eval_cast_with_fuel(genv, level, from, to, eq, val, &mut fuel)
}

pub fn quote(genv: &Environment, lvl: Lvl, val: &Val) -> Result<Rc<Term>, KernelError> {
    let mut fuel = Fuel::default_budget();
    quote_with_fuel(genv, lvl, val, &mut fuel)
}

pub fn is_sprop_type(
    genv: &Environment,
    var_types: &[Rc<Val>],
    ty: &Val,
) -> Result<bool, KernelError> {
    let mut fuel = Fuel::default_budget();
    is_sprop_type_with_fuel(genv, var_types, ty, &mut fuel)
}

pub fn conv_typed(
    genv: &Environment,
    lvl: Lvl,
    var_types: &[Rc<Val>],
    ty: &Val,
    v1: &Val,
    v2: &Val,
) -> Result<bool, KernelError> {
    let mut fuel = Fuel::default_budget();
    conv_typed_with_fuel(genv, lvl, var_types, ty, v1, v2, &mut fuel)
}

pub fn conv_subtype(
    genv: &Environment,
    lvl: Lvl,
    var_types: &[Rc<Val>],
    v1: &Val,
    v2: &Val,
) -> Result<bool, KernelError> {
    let mut fuel = Fuel::default_budget();
    conv_subtype_with_fuel(genv, lvl, var_types, v1, v2, &mut fuel)
}

pub fn conv_val(
    genv: &Environment,
    lvl: Lvl,
    var_types: &[Rc<Val>],
    v1: &Val,
    v2: &Val,
    allow_cumul: bool,
) -> Result<bool, KernelError> {
    let mut fuel = Fuel::default_budget();
    conv_val_with_fuel(genv, lvl, var_types, v1, v2, allow_cumul, &mut fuel)
}

pub fn normalize(genv: &Environment, term: &Term) -> Result<Rc<Term>, KernelError> {
    let mut fuel = Fuel::default_budget();
    normalize_with_fuel(genv, term, &mut fuel)
}

pub fn normalize_with_fuel(
    genv: &Environment,
    term: &Term,
    fuel: &mut Fuel,
) -> Result<Rc<Term>, KernelError> {
    let val = eval_with_fuel(genv, &[], term, fuel)?;
    quote_with_fuel(genv, 0, &val, fuel)
}

// ==================== Fuel-Bounded, Panic-Free NbE Evaluator ====================

/// Evaluate a core `Term` in `venv` (de Bruijn level order: index 0 = last element of `venv`).
pub fn eval_with_fuel(
    genv: &Environment,
    venv: &[Rc<Val>],
    term: &Term,
    fuel: &mut Fuel,
) -> Result<Rc<Val>, KernelError> {
    fuel.tick()?;
    match term {
        Term::Var(ix) => {
            if *ix >= venv.len() {
                return Err(KernelError(format!(
                    "NbE eval: de Bruijn index #{ix} out of scope (env len {})",
                    venv.len()
                )));
            }
            Ok(venv[venv.len() - 1 - *ix].clone())
        }
        Term::Const(name, levels) => eval_const(genv, name, levels, fuel),
        Term::Sort(s) => Ok(Rc::new(Val::Sort(s.clone()))),
        Term::Pi {
            name,
            dom_sort,
            cod_sort,
            dom,
            cod,
        } => Ok(Rc::new(Val::Pi {
            name: name.clone(),
            dom_sort: dom_sort.clone(),
            cod_sort: cod_sort.clone(),
            dom: eval_with_fuel(genv, venv, dom, fuel)?,
            cod: Closure::Term(venv.to_vec(), cod.clone()),
        })),
        Term::Lam { name, dom, body } => Ok(Rc::new(Val::Lam {
            name: name.clone(),
            dom: eval_with_fuel(genv, venv, dom, fuel)?,
            body: Closure::Term(venv.to_vec(), body.clone()),
        })),
        Term::App(f, a) => {
            let fv = eval_with_fuel(genv, venv, f, fuel)?;
            let av = eval_with_fuel(genv, venv, a, fuel)?;
            apply_with_fuel(genv, fv, av, fuel)
        }
        Term::Sigma {
            name,
            fst_sort,
            snd_sort,
            fst,
            snd,
        } => Ok(Rc::new(Val::Sigma {
            name: name.clone(),
            fst_sort: fst_sort.clone(),
            snd_sort: snd_sort.clone(),
            fst: eval_with_fuel(genv, venv, fst, fuel)?,
            snd: Closure::Term(venv.to_vec(), snd.clone()),
        })),
        Term::Pair { fst, snd, sigma_ty } => Ok(Rc::new(Val::Pair {
            fst: eval_with_fuel(genv, venv, fst, fuel)?,
            snd: eval_with_fuel(genv, venv, snd, fuel)?,
            sigma_ty: eval_with_fuel(genv, venv, sigma_ty, fuel)?,
        })),
        Term::Fst(p) => {
            let pv = eval_with_fuel(genv, venv, p, fuel)?;
            proj_fst(pv)
        }
        Term::Snd(p) => {
            let pv = eval_with_fuel(genv, venv, p, fuel)?;
            proj_snd(pv)
        }
        Term::UnitS => Ok(Rc::new(Val::UnitS)),
        Term::TtS => Ok(Rc::new(Val::TtS)),
        Term::EmptyS => Ok(Rc::new(Val::EmptyS)),
        Term::Exfalso { target_ty, proof } => Ok(Val::neu(Neutral::Exfalso {
            target_ty: eval_with_fuel(genv, venv, target_ty, fuel)?,
            proof: eval_with_fuel(genv, venv, proof, fuel)?,
        })),
        Term::ObsEq {
            ty_sort,
            ty,
            lhs,
            rhs,
        } => {
            let ty_v = eval_with_fuel(genv, venv, ty, fuel)?;
            let lhs_v = eval_with_fuel(genv, venv, lhs, fuel)?;
            let rhs_v = eval_with_fuel(genv, venv, rhs, fuel)?;
            eval_obs_eq_with_fuel(genv, ty_sort, ty_v, lhs_v, rhs_v, fuel)
        }
        Term::Refl { ty_sort, ty, val } => Ok(Val::neu(Neutral::Refl {
            ty_sort: ty_sort.clone(),
            ty: eval_with_fuel(genv, venv, ty, fuel)?,
            val: eval_with_fuel(genv, venv, val, fuel)?,
        })),
        Term::SubstS {
            ty_sort,
            ty,
            motive,
            lhs,
            rhs,
            eq,
            proof,
        } => eval_subst_s_term(genv, venv, ty_sort, ty, motive, lhs, rhs, eq, proof, fuel),
        Term::Cast {
            level,
            from,
            to,
            eq,
            val,
        } => eval_cast_term(genv, venv, level, from, to, eq, val, fuel),
        Term::CastRefl {
            level,
            ty,
            eq,
            val,
        } => Ok(Val::neu(Neutral::CastRefl {
            level: level.clone(),
            ty: eval_with_fuel(genv, venv, ty, fuel)?,
            eq: eval_with_fuel(genv, venv, eq, fuel)?,
            val: eval_with_fuel(genv, venv, val, fuel)?,
        })),
        Term::Quot {
            level,
            ty,
            rel,
            equiv,
        } => Ok(Rc::new(Val::Quot {
            level: level.clone(),
            ty: eval_with_fuel(genv, venv, ty, fuel)?,
            rel: eval_with_fuel(genv, venv, rel, fuel)?,
            equiv: eval_with_fuel(genv, venv, equiv, fuel)?,
        })),
        Term::QuotMk {
            level,
            ty,
            rel,
            equiv,
            val,
        } => Ok(Rc::new(Val::QuotMk {
            level: level.clone(),
            ty: eval_with_fuel(genv, venv, ty, fuel)?,
            rel: eval_with_fuel(genv, venv, rel, fuel)?,
            equiv: eval_with_fuel(genv, venv, equiv, fuel)?,
            val: eval_with_fuel(genv, venv, val, fuel)?,
        })),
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
        } => eval_quot_rec_term(
            genv,
            venv,
            level,
            ty,
            rel,
            equiv,
            motive_sort,
            motive,
            on_mk,
            resp,
            scrut,
            fuel,
        ),
        Term::IndRec {
            ind_name,
            levels,
            motive_sort,
            params,
            motive,
            branches,
            scrut,
        } => eval_ind_rec_term(
            genv,
            venv,
            ind_name,
            levels,
            motive_sort,
            params,
            motive,
            branches,
            scrut,
            fuel,
        ),
    }
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn eval_subst_s_term(
    genv: &Environment,
    venv: &[Rc<Val>],
    ty_sort: &Sort,
    ty: &Term,
    motive: &Term,
    lhs: &Term,
    rhs: &Term,
    eq: &Term,
    proof: &Term,
    fuel: &mut Fuel,
) -> Result<Rc<Val>, KernelError> {
    Ok(Val::neu(Neutral::SubstS {
        ty_sort: ty_sort.clone(),
        ty: eval_with_fuel(genv, venv, ty, fuel)?,
        motive: eval_with_fuel(genv, venv, motive, fuel)?,
        lhs: eval_with_fuel(genv, venv, lhs, fuel)?,
        rhs: eval_with_fuel(genv, venv, rhs, fuel)?,
        eq: eval_with_fuel(genv, venv, eq, fuel)?,
        proof: eval_with_fuel(genv, venv, proof, fuel)?,
    }))
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn eval_cast_term(
    genv: &Environment,
    venv: &[Rc<Val>],
    level: &Rc<Level>,
    from: &Term,
    to: &Term,
    eq: &Term,
    val: &Term,
    fuel: &mut Fuel,
) -> Result<Rc<Val>, KernelError> {
    let from_v = eval_with_fuel(genv, venv, from, fuel)?;
    let to_v = eval_with_fuel(genv, venv, to, fuel)?;
    let eq_v = eval_with_fuel(genv, venv, eq, fuel)?;
    let val_v = eval_with_fuel(genv, venv, val, fuel)?;
    eval_cast_with_fuel(genv, level, from_v, to_v, eq_v, val_v, fuel)
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn eval_quot_rec_term(
    genv: &Environment,
    venv: &[Rc<Val>],
    level: &Rc<Level>,
    ty: &Term,
    rel: &Term,
    equiv: &Term,
    motive_sort: &Sort,
    motive: &Term,
    on_mk: &Term,
    resp: &Term,
    scrut: &Term,
    fuel: &mut Fuel,
) -> Result<Rc<Val>, KernelError> {
    let ty_v = eval_with_fuel(genv, venv, ty, fuel)?;
    let rel_v = eval_with_fuel(genv, venv, rel, fuel)?;
    let equiv_v = eval_with_fuel(genv, venv, equiv, fuel)?;
    let motive_v = eval_with_fuel(genv, venv, motive, fuel)?;
    let on_mk_v = eval_with_fuel(genv, venv, on_mk, fuel)?;
    let resp_v = eval_with_fuel(genv, venv, resp, fuel)?;
    let scrut_v = eval_with_fuel(genv, venv, scrut, fuel)?;
    eval_quot_rec(
        genv,
        level,
        ty_v,
        rel_v,
        equiv_v,
        motive_sort,
        motive_v,
        on_mk_v,
        resp_v,
        scrut_v,
        fuel,
    )
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn eval_ind_rec_term(
    genv: &Environment,
    venv: &[Rc<Val>],
    ind_name: &str,
    levels: &[Rc<Level>],
    motive_sort: &Sort,
    params: &[Rc<Term>],
    motive: &Term,
    branches: &[Rc<Term>],
    scrut: &Term,
    fuel: &mut Fuel,
) -> Result<Rc<Val>, KernelError> {
    let mut param_vs = Vec::with_capacity(params.len());
    for p in params {
        param_vs.push(eval_with_fuel(genv, venv, p, fuel)?);
    }
    let motive_v = eval_with_fuel(genv, venv, motive, fuel)?;
    let mut branch_vs = Vec::with_capacity(branches.len());
    for b in branches {
        branch_vs.push(eval_with_fuel(genv, venv, b, fuel)?);
    }
    let scrut_v = eval_with_fuel(genv, venv, scrut, fuel)?;
    eval_ind_rec(
        genv,
        ind_name,
        levels,
        motive_sort,
        param_vs,
        motive_v,
        branch_vs,
        scrut_v,
        fuel,
    )
}

fn eval_const(
    genv: &Environment,
    name: &str,
    levels: &[Rc<Level>],
    fuel: &mut Fuel,
) -> Result<Rc<Val>, KernelError> {
    match genv.get(name) {
        Some(DeclEntry::Def {
            univ_params,
            body,
            is_theorem,
            ..
        }) => {
            if *is_theorem {
                // Theorems inhabit `SProp` — keep opaque (zero-cost proof irrelevance!)
                Ok(Val::neu(Neutral::Const(name.to_string(), levels.to_vec())))
            } else {
                let lmap: BTreeMap<String, Rc<Level>> = univ_params
                    .iter()
                    .cloned()
                    .zip(levels.iter().cloned())
                    .collect();
                let inst = body.subst_levels(&lmap);
                eval_with_fuel(genv, &[], &inst, fuel)
            }
        }
        Some(DeclEntry::Inductive(ind)) => {
            if ind.params.is_empty() {
                Ok(Rc::new(Val::Ind {
                    name: ind.name.clone(),
                    levels: levels.to_vec(),
                    params: Vec::new(),
                }))
            } else {
                Ok(Rc::new(Val::PartialInd {
                    name: ind.name.clone(),
                    levels: levels.to_vec(),
                    arity: ind.params.len(),
                    args: Vec::new(),
                }))
            }
        }
        Some(DeclEntry::Ctor {
            ind_name,
            ctor_idx,
            ..
        }) => {
            if let Some(ind) = genv.get_inductive(ind_name) {
                let ctor = ind.ctors.get(*ctor_idx).ok_or_else(|| {
                    KernelError(format!(
                        "constructor index {ctor_idx} out of range for `{ind_name}`"
                    ))
                })?;
                let n_params = ind.params.len();
                let n_fields = ctor.fields.len();
                let total = n_params + n_fields;
                if total == 0 {
                    Ok(Rc::new(Val::Ctor {
                        ind_name: ind_name.clone(),
                        ctor_idx: *ctor_idx,
                        levels: levels.to_vec(),
                        params: Vec::new(),
                        fields: Vec::new(),
                    }))
                } else {
                    Ok(Rc::new(Val::PartialCtor {
                        ind_name: ind_name.clone(),
                        ctor_idx: *ctor_idx,
                        levels: levels.to_vec(),
                        n_params,
                        total_arity: total,
                        args: Vec::new(),
                    }))
                }
            } else {
                Ok(Val::neu(Neutral::Const(name.to_string(), levels.to_vec())))
            }
        }
        _ => Ok(Val::neu(Neutral::Const(name.to_string(), levels.to_vec()))),
    }
}

pub fn apply_closure_with_fuel(
    genv: &Environment,
    cl: &Closure,
    arg: Rc<Val>,
    fuel: &mut Fuel,
) -> Result<Rc<Val>, KernelError> {
    fuel.tick()?;
    match cl {
        Closure::Term(env, body) => {
            let mut next = env.clone();
            next.push(arg);
            eval_with_fuel(genv, &next, body, fuel)
        }
        Closure::Const(v) => Ok(v.clone()),
        Closure::ObsEqPi {
            cod_sort,
            cod,
            lhs,
            rhs,
        } => {
            let cod_x = apply_closure_with_fuel(genv, cod, arg.clone(), fuel)?;
            let lx = apply_with_fuel(genv, lhs.clone(), arg.clone(), fuel)?;
            let rx = apply_with_fuel(genv, rhs.clone(), arg, fuel)?;
            eval_obs_eq_with_fuel(genv, cod_sort, cod_x, lx, rx, fuel)
        }
        Closure::ObsEqSigma {
            fst_sort,
            snd_sort,
            dom,
            cod,
            lhs1,
            rhs1,
            lhs2,
            rhs2,
        } => match snd_sort {
            Sort::SProp => Ok(Rc::new(Val::UnitS)),
            Sort::Type(snd_lvl) => {
                let b_lhs = apply_closure_with_fuel(genv, cod, lhs1.clone(), fuel)?;
                let b_rhs = apply_closure_with_fuel(genv, cod, rhs1.clone(), fuel)?;
                let cong_e = make_cong_val(
                    fst_sort.clone(),
                    dom.clone(),
                    Sort::Type(Level::succ(snd_lvl.clone())),
                    Rc::new(Val::Sort(Sort::Type(snd_lvl.clone()))),
                    cod.as_ref().clone(),
                    lhs1.clone(),
                    rhs1.clone(),
                    b_lhs.clone(),
                    arg,
                );
                let casted =
                    eval_cast_with_fuel(genv, snd_lvl, b_lhs, b_rhs.clone(), cong_e, lhs2.clone(), fuel)?;
                eval_obs_eq_with_fuel(genv, snd_sort, b_rhs, casted, rhs2.clone(), fuel)
            }
        },
        Closure::ObsEqTypePiOuter {
            dom_level,
            cod_sort,
            dom1,
            cod1,
            dom2,
            cod2,
        } => Ok(Rc::new(Val::Pi {
            name: "x".to_string(),
            dom_sort: Sort::Type(dom_level.clone()),
            cod_sort: Sort::SProp,
            dom: dom2.clone(),
            cod: Closure::ObsEqTypePiInner {
                dom_level: dom_level.clone(),
                cod_sort: cod_sort.clone(),
                dom1: dom1.clone(),
                cod1: cod1.clone(),
                dom2: dom2.clone(),
                cod2: cod2.clone(),
                eq_dom: arg,
            },
        })),
        Closure::ObsEqTypePiInner {
            dom_level,
            cod_sort,
            dom1,
            cod1,
            dom2,
            cod2,
            eq_dom,
        } => {
            let x1 = eval_cast_with_fuel(
                genv,
                dom_level,
                dom2.clone(),
                dom1.clone(),
                eq_dom.clone(),
                arg.clone(),
                fuel,
            )?;
            let c1 = apply_closure_with_fuel(genv, cod1, x1, fuel)?;
            let c2 = apply_closure_with_fuel(genv, cod2, arg, fuel)?;
            eval_obs_eq_with_fuel(
                genv,
                &cod_sort.sort_of(),
                Rc::new(Val::Sort(cod_sort.clone())),
                c1,
                c2,
                fuel,
            )
        }
        Closure::ObsEqTypeSigmaOuter {
            fst_level,
            snd_sort,
            fst1,
            snd1,
            fst2,
            snd2,
        } => Ok(Rc::new(Val::Pi {
            name: "x".to_string(),
            dom_sort: Sort::Type(fst_level.clone()),
            cod_sort: Sort::SProp,
            dom: fst1.clone(),
            cod: Closure::ObsEqTypeSigmaInner {
                fst_level: fst_level.clone(),
                snd_sort: snd_sort.clone(),
                fst1: fst1.clone(),
                snd1: snd1.clone(),
                fst2: fst2.clone(),
                snd2: snd2.clone(),
                eq_fst: arg,
            },
        })),
        Closure::ObsEqTypeSigmaInner {
            fst_level,
            snd_sort,
            fst1,
            snd1,
            fst2,
            snd2,
            eq_fst,
        } => {
            let x2 = eval_cast_with_fuel(
                genv,
                fst_level,
                fst1.clone(),
                fst2.clone(),
                eq_fst.clone(),
                arg.clone(),
                fuel,
            )?;
            let s1 = apply_closure_with_fuel(genv, snd1, arg, fuel)?;
            let s2 = apply_closure_with_fuel(genv, snd2, x2, fuel)?;
            eval_obs_eq_with_fuel(
                genv,
                &snd_sort.sort_of(),
                Rc::new(Val::Sort(snd_sort.clone())),
                s1,
                s2,
                fuel,
            )
        }
        Closure::ObsEqTypeQuotOuter {
            level,
            ty1,
            rel1,
            ty2,
            rel2,
        } => Ok(Rc::new(Val::Pi {
            name: "x".to_string(),
            dom_sort: Sort::Type(level.clone()),
            cod_sort: Sort::SProp,
            dom: ty1.clone(),
            cod: Closure::ObsEqTypeQuotX {
                level: level.clone(),
                ty1: ty1.clone(),
                rel1: rel1.clone(),
                ty2: ty2.clone(),
                rel2: rel2.clone(),
                eq_ty: arg,
            },
        })),
        Closure::ObsEqTypeQuotX {
            level,
            ty1,
            rel1,
            ty2,
            rel2,
            eq_ty,
        } => Ok(Rc::new(Val::Pi {
            name: "y".to_string(),
            dom_sort: Sort::Type(level.clone()),
            cod_sort: Sort::SProp,
            dom: ty1.clone(),
            cod: Closure::ObsEqTypeQuotY {
                level: level.clone(),
                ty1: ty1.clone(),
                rel1: rel1.clone(),
                ty2: ty2.clone(),
                rel2: rel2.clone(),
                eq_ty: eq_ty.clone(),
                x: arg,
            },
        })),
        Closure::ObsEqTypeQuotY {
            level,
            ty1,
            rel1,
            ty2,
            rel2,
            eq_ty,
            x,
        } => {
            let r1x = apply_with_fuel(genv, rel1.clone(), x.clone(), fuel)?;
            let lhs = apply_with_fuel(genv, r1x, arg.clone(), fuel)?;
            let x2 = eval_cast_with_fuel(
                genv,
                level,
                ty1.clone(),
                ty2.clone(),
                eq_ty.clone(),
                x.clone(),
                fuel,
            )?;
            let y2 = eval_cast_with_fuel(
                genv,
                level,
                ty1.clone(),
                ty2.clone(),
                eq_ty.clone(),
                arg,
                fuel,
            )?;
            let r2x = apply_with_fuel(genv, rel2.clone(), x2, fuel)?;
            let rhs = apply_with_fuel(genv, r2x, y2, fuel)?;
            eval_obs_eq_with_fuel(
                genv,
                &Sort::type0(),
                Rc::new(Val::Sort(Sort::SProp)),
                lhs,
                rhs,
                fuel,
            )
        }
        Closure::ObsEqTypePiSPropOuter {
            cod_sort,
            cod1,
            dom2,
            cod2,
        } => Ok(Rc::new(Val::Pi {
            name: "x".to_string(),
            dom_sort: Sort::SProp,
            cod_sort: Sort::SProp,
            dom: dom2.clone(),
            cod: Closure::ObsEqTypePiSPropInner {
                cod_sort: cod_sort.clone(),
                cod1: cod1.clone(),
                cod2: cod2.clone(),
                eq_dom: arg,
            },
        })),
        Closure::ObsEqTypePiSPropInner {
            cod_sort,
            cod1,
            cod2,
            eq_dom,
        } => {
            let fwd = proj_fst(eq_dom.clone())?;
            let x1 = apply_with_fuel(genv, fwd, arg.clone(), fuel)?;
            let c1 = apply_closure_with_fuel(genv, cod1, x1, fuel)?;
            let c2 = apply_closure_with_fuel(genv, cod2, arg, fuel)?;
            eval_obs_eq_with_fuel(
                genv,
                &cod_sort.sort_of(),
                Rc::new(Val::Sort(cod_sort.clone())),
                c1,
                c2,
                fuel,
            )
        }
        Closure::ObsEqTypeSigmaSPropOuter {
            snd_sort,
            fst1,
            snd1,
            snd2,
        } => Ok(Rc::new(Val::Pi {
            name: "x".to_string(),
            dom_sort: Sort::SProp,
            cod_sort: Sort::SProp,
            dom: fst1.clone(),
            cod: Closure::ObsEqTypeSigmaSPropInner {
                snd_sort: snd_sort.clone(),
                snd1: snd1.clone(),
                snd2: snd2.clone(),
                eq_fst: arg,
            },
        })),
        Closure::ObsEqTypeSigmaSPropInner {
            snd_sort,
            snd1,
            snd2,
            eq_fst,
        } => {
            let fwd = proj_fst(eq_fst.clone())?;
            let x2 = apply_with_fuel(genv, fwd, arg.clone(), fuel)?;
            let s1 = apply_closure_with_fuel(genv, snd1, arg, fuel)?;
            let s2 = apply_closure_with_fuel(genv, snd2, x2, fuel)?;
            eval_obs_eq_with_fuel(
                genv,
                &snd_sort.sort_of(),
                Rc::new(Val::Sort(snd_sort.clone())),
                s1,
                s2,
                fuel,
            )
        }
        Closure::CastPi {
            dom_level,
            cod_level,
            dom1,
            cod1,
            dom2,
            cod2,
            eq,
            fun,
        } => {
            let eq_dom = proj_fst(eq.clone())?;
            let eq_cod_fn = proj_snd(eq.clone())?;
            let x1 = eval_cast_with_fuel(
                genv,
                dom_level,
                dom2.clone(),
                dom1.clone(),
                eq_dom,
                arg.clone(),
                fuel,
            )?;
            let c1 = apply_closure_with_fuel(genv, cod1, x1.clone(), fuel)?;
            let c2 = apply_closure_with_fuel(genv, cod2, arg.clone(), fuel)?;
            let eq_cod = apply_with_fuel(genv, eq_cod_fn, arg, fuel)?;
            let fx = apply_with_fuel(genv, fun.clone(), x1, fuel)?;
            eval_cast_with_fuel(genv, cod_level, c1, c2, eq_cod, fx, fuel)
        }
        Closure::CastPiSProp {
            cod_level,
            cod1,
            cod2,
            eq,
            fun,
        } => {
            let eq_dom = proj_fst(eq.clone())?;
            let eq_cod_fn = proj_snd(eq.clone())?;
            let eq_dom_fwd = proj_fst(eq_dom)?;
            let x1 = apply_with_fuel(genv, eq_dom_fwd, arg.clone(), fuel)?;
            let c1 = apply_closure_with_fuel(genv, cod1, x1.clone(), fuel)?;
            let c2 = apply_closure_with_fuel(genv, cod2, arg.clone(), fuel)?;
            let eq_cod = apply_with_fuel(genv, eq_cod_fn, arg, fuel)?;
            let fx = apply_with_fuel(genv, fun.clone(), x1, fuel)?;
            eval_cast_with_fuel(genv, cod_level, c1, c2, eq_cod, fx, fuel)
        }
        Closure::IndRecIH {
            ind_name,
            levels,
            motive_sort,
            params,
            motive,
            branches,
            field_fn,
            remaining_doms,
            dom_env,
        } => {
            let next_fn = apply_with_fuel(genv, field_fn.clone(), arg.clone(), fuel)?;
            if remaining_doms.is_empty() {
                eval_ind_rec(
                    genv,
                    ind_name,
                    levels,
                    motive_sort,
                    params.clone(),
                    motive.clone(),
                    branches.clone(),
                    next_fn,
                    fuel,
                )
            } else {
                let mut next_env = dom_env.clone();
                next_env.push(arg);
                let (next_name, next_dom_t) = &remaining_doms[0];
                let next_dom_v = eval_with_fuel(genv, &next_env, next_dom_t, fuel)?;
                Ok(Rc::new(Val::Lam {
                    name: next_name.clone(),
                    dom: next_dom_v,
                    body: Closure::IndRecIH {
                        ind_name: ind_name.clone(),
                        levels: levels.clone(),
                        motive_sort: motive_sort.clone(),
                        params: params.clone(),
                        motive: motive.clone(),
                        branches: branches.clone(),
                        field_fn: next_fn,
                        remaining_doms: remaining_doms[1..].to_vec(),
                        dom_env: next_env,
                    },
                }))
            }
        }
        Closure::UnpackTupleEval {
            prefix_env,
            arity,
            body,
        } => {
            let mut env = prefix_env.clone();
            let unpacked = unpack_left_tuple(arg, *arity)?;
            env.extend(unpacked);
            eval_with_fuel(genv, &env, body, fuel)
        }
        Closure::CongMotive {
            cod_sort,
            cod_ty,
            fun_lhs,
            fun,
        } => {
            let fz = apply_closure_with_fuel(genv, fun, arg, fuel)?;
            eval_obs_eq_with_fuel(genv, cod_sort, cod_ty.clone(), fun_lhs.clone(), fz, fuel)
        }
    }
}

/// Pack values `[v_0, ..., v_{n-1}]` into a left-associated nested Pair `((v_0, v_1), ...)`.
fn pack_left_tuple(vals: &[Rc<Val>], sigma_types: &[Rc<Val>]) -> Result<Rc<Val>, KernelError> {
    if vals.is_empty() || vals.len() != sigma_types.len() {
        return Err(KernelError(
            "internal NbE error: empty or mismatched telescope tuple".to_string(),
        ));
    }
    let mut acc = vals[0].clone();
    for i in 1..vals.len() {
        acc = Rc::new(Val::Pair {
            fst: acc,
            snd: vals[i].clone(),
            sigma_ty: sigma_types[i].clone(),
        });
    }
    Ok(acc)
}

/// Unpack a left-associated nested Pair of length `arity` back into `[v_0, ..., v_{arity-1}]`.
fn unpack_left_tuple(val: Rc<Val>, arity: usize) -> Result<Vec<Rc<Val>>, KernelError> {
    if arity == 0 {
        return Ok(Vec::new());
    }
    if arity == 1 {
        return Ok(vec![val]);
    }
    let mut out = Vec::with_capacity(arity);
    let mut cur = val;
    for _ in (1..arity).rev() {
        out.push(proj_snd(cur.clone())?);
        cur = proj_fst(cur)?;
    }
    out.push(cur);
    out.reverse();
    Ok(out)
}

/// Compute intermediate packed Sigma types `[T_0, Σ T_0 T_1, ...]` for `pack_left_tuple`.
fn pack_telescope_stages(
    genv: &Environment,
    prefix_env: &[Rc<Val>],
    specs: &[(String, Sort, Rc<Term>)],
    fuel: &mut Fuel,
) -> Result<(Vec<Sort>, Vec<Rc<Val>>), KernelError> {
    if specs.is_empty() {
        return Err(KernelError(
            "internal NbE error: empty telescope specs".to_string(),
        ));
    }
    let mut sorts = Vec::with_capacity(specs.len());
    let mut tys = Vec::with_capacity(specs.len());
    let mut cur_sort = specs[0].1.clone();
    let mut cur_ty = eval_with_fuel(genv, prefix_env, &specs[0].2, fuel)?;
    sorts.push(cur_sort.clone());
    tys.push(cur_ty.clone());
    for k in 1..specs.len() {
        let next_sort = Sort::sigma_sort(&cur_sort, &specs[k].1);
        cur_ty = Rc::new(Val::Sigma {
            name: format!("_p{k}"),
            fst_sort: cur_sort,
            snd_sort: specs[k].1.clone(),
            fst: cur_ty,
            snd: Closure::UnpackTupleEval {
                prefix_env: prefix_env.to_vec(),
                arity: k,
                body: specs[k].2.clone(),
            },
        });
        cur_sort = next_sort;
        sorts.push(cur_sort.clone());
        tys.push(cur_ty.clone());
    }
    Ok((sorts, tys))
}

/// Build semantic `cong fun eq : fun lhs ~[cod_ty] fun rhs` using `SubstS`.
#[allow(clippy::too_many_arguments)]
fn make_cong_val(
    dom_sort: Sort,
    dom_ty: Rc<Val>,
    cod_sort: Sort,
    cod_ty: Rc<Val>,
    fun: Closure,
    lhs: Rc<Val>,
    rhs: Rc<Val>,
    fun_lhs: Rc<Val>,
    eq: Rc<Val>,
) -> Rc<Val> {
    let motive = Rc::new(Val::Lam {
        name: "z".to_string(),
        dom: dom_ty.clone(),
        body: Closure::CongMotive {
            cod_sort: cod_sort.clone(),
            cod_ty: cod_ty.clone(),
            fun_lhs: fun_lhs.clone(),
            fun: Box::new(fun),
        },
    });
    let refl = Val::neu(Neutral::Refl {
        ty_sort: cod_sort,
        ty: cod_ty,
        val: fun_lhs,
    });
    Val::neu(Neutral::SubstS {
        ty_sort: dom_sort,
        ty: dom_ty,
        motive,
        lhs,
        rhs,
        eq,
        proof: refl,
    })
}

pub fn apply_with_fuel(
    genv: &Environment,
    f: Rc<Val>,
    a: Rc<Val>,
    fuel: &mut Fuel,
) -> Result<Rc<Val>, KernelError> {
    fuel.tick()?;
    match f.as_ref() {
        Val::Lam { body, .. } => apply_closure_with_fuel(genv, body, a, fuel),
        Val::PartialInd {
            name,
            levels,
            arity,
            args,
        } => {
            if args.len() >= *arity {
                return Err(KernelError(
                    "NbE apply: malformed PartialInd arity".to_string(),
                ));
            }
            let mut next = args.clone();
            next.push(a);
            if next.len() == *arity {
                Ok(Rc::new(Val::Ind {
                    name: name.clone(),
                    levels: levels.clone(),
                    params: next,
                }))
            } else {
                Ok(Rc::new(Val::PartialInd {
                    name: name.clone(),
                    levels: levels.clone(),
                    arity: *arity,
                    args: next,
                }))
            }
        }
        Val::PartialCtor {
            ind_name,
            ctor_idx,
            levels,
            n_params,
            total_arity,
            args,
        } => {
            if *n_params > *total_arity || args.len() >= *total_arity {
                return Err(KernelError(
                    "NbE apply: malformed PartialCtor arity".to_string(),
                ));
            }
            let mut next = args.clone();
            next.push(a);
            if next.len() == *total_arity {
                let params = next[..*n_params].to_vec();
                let fields = next[*n_params..].to_vec();
                Ok(Rc::new(Val::Ctor {
                    ind_name: ind_name.clone(),
                    ctor_idx: *ctor_idx,
                    levels: levels.clone(),
                    params,
                    fields,
                }))
            } else {
                Ok(Rc::new(Val::PartialCtor {
                    ind_name: ind_name.clone(),
                    ctor_idx: *ctor_idx,
                    levels: levels.clone(),
                    n_params: *n_params,
                    total_arity: *total_arity,
                    args: next,
                }))
            }
        }
        Val::Neutral(n) => Ok(Val::neu(Neutral::App(n.clone(), a))),
        _ => Err(KernelError(
            "NbE apply: attempted to apply a non-function value".to_string(),
        )),
    }
}

pub fn proj_fst(v: Rc<Val>) -> Result<Rc<Val>, KernelError> {
    match v.as_ref() {
        Val::Pair { fst, .. } => Ok(fst.clone()),
        Val::Neutral(n) => Ok(Val::neu(Neutral::Fst(n.clone()))),
        _ => Err(KernelError(
            "NbE proj_fst: attempted `.1` on a non-pair value".to_string(),
        )),
    }
}

pub fn proj_snd(v: Rc<Val>) -> Result<Rc<Val>, KernelError> {
    match v.as_ref() {
        Val::Pair { snd, .. } => Ok(snd.clone()),
        Val::Neutral(n) => Ok(Val::neu(Neutral::Snd(n.clone()))),
        _ => Err(KernelError(
            "NbE proj_snd: attempted `.2` on a non-pair value".to_string(),
        )),
    }
}

/// OTT Structural Evaluation of Observational Equality `lhs ~[ty] rhs : SProp`.
pub fn eval_obs_eq_with_fuel(
    genv: &Environment,
    ty_sort: &Sort,
    ty: Rc<Val>,
    lhs: Rc<Val>,
    rhs: Rc<Val>,
    fuel: &mut Fuel,
) -> Result<Rc<Val>, KernelError> {
    fuel.tick()?;
    // 1. Elements of any `SProp` are trivially observationally equal!
    if ty_sort.is_sprop() {
        return Ok(Rc::new(Val::UnitS));
    }

    match ty.as_ref() {
        // 2. Propositional extensionality (`propext`): `P ~[SProp] Q  ≡  (P → Q) ∧ (Q → P)`
        Val::Sort(Sort::SProp) => {
            let fwd = Rc::new(Val::Pi {
                name: "_".to_string(),
                dom_sort: Sort::SProp,
                cod_sort: Sort::SProp,
                dom: lhs.clone(),
                cod: Closure::Const(rhs.clone()),
            });
            let bwd = Rc::new(Val::Pi {
                name: "_".to_string(),
                dom_sort: Sort::SProp,
                cod_sort: Sort::SProp,
                dom: rhs,
                cod: Closure::Const(lhs),
            });
            Ok(Val::and_s(fwd, bwd))
        }

        // 3. Function extensionality (`funext`): `f ~[Π x:A. B] g  ≡  ∀ x:A, f x ~[B x] g x`
        Val::Pi {
            name,
            dom_sort,
            cod_sort,
            dom,
            cod,
        } => Ok(Rc::new(Val::Pi {
            name: name.clone(),
            dom_sort: dom_sort.clone(),
            cod_sort: Sort::SProp,
            dom: dom.clone(),
            cod: Closure::ObsEqPi {
                cod_sort: cod_sort.clone(),
                cod: Box::new(cod.clone()),
                lhs,
                rhs,
            },
        })),

        // 4. Pair equality on `Σ x:A. B`
        Val::Sigma {
            fst_sort,
            snd_sort,
            fst,
            snd,
            ..
        } => {
            let lhs1 = proj_fst(lhs.clone())?;
            let rhs1 = proj_fst(rhs.clone())?;
            let lhs2 = proj_snd(lhs)?;
            let rhs2 = proj_snd(rhs)?;
            let eq1 = eval_obs_eq_with_fuel(
                genv,
                fst_sort,
                fst.clone(),
                lhs1.clone(),
                rhs1.clone(),
                fuel,
            )?;
            Ok(Rc::new(Val::Sigma {
                name: "e".to_string(),
                fst_sort: Sort::SProp,
                snd_sort: Sort::SProp,
                fst: eq1,
                snd: Closure::ObsEqSigma {
                    fst_sort: fst_sort.clone(),
                    snd_sort: snd_sort.clone(),
                    dom: fst.clone(),
                    cod: Box::new(snd.clone()),
                    lhs1,
                    rhs1,
                    lhs2,
                    rhs2,
                },
            }))
        }

        // 5. Native Quotient equality: `⟦a⟧ ~[Quot A R] ⟦b⟧  ≡  R a b`
        Val::Quot { rel, .. } => {
            if let (Val::QuotMk { val: a, .. }, Val::QuotMk { val: b, .. }) =
                (lhs.as_ref(), rhs.as_ref())
            {
                let ra = apply_with_fuel(genv, rel.clone(), a.clone(), fuel)?;
                apply_with_fuel(genv, ra, b.clone(), fuel)
            } else {
                Ok(Val::neu(Neutral::ObsEq {
                    ty_sort: ty_sort.clone(),
                    ty,
                    lhs,
                    rhs,
                }))
            }
        }

        // 6. Inductive constructor equality (injectivity + disjointness + dependent fields)
        Val::Ind {
            name,
            levels,
            params,
        } => {
            if let (
                Val::Ctor {
                    ind_name: n1,
                    ctor_idx: ci,
                    fields: f1,
                    ..
                },
                Val::Ctor {
                    ind_name: n2,
                    ctor_idx: cj,
                    fields: f2,
                    ..
                },
            ) = (lhs.as_ref(), rhs.as_ref())
            {
                if n1 == name && n2 == name {
                    if ci != cj {
                        return Ok(Rc::new(Val::EmptyS));
                    }
                    if let Some(ind) = genv.get_inductive(name) {
                        let ctor = ind.ctors.get(*ci).ok_or_else(|| {
                            KernelError(format!("invalid constructor index {ci} for `{name}`"))
                        })?;
                        if ctor.fields.is_empty() {
                            return Ok(Rc::new(Val::UnitS));
                        }
                        let lmap: BTreeMap<String, Rc<Level>> = ind
                            .univ_params
                            .iter()
                            .cloned()
                            .zip(levels.iter().cloned())
                            .collect();
                        let specs: Vec<(String, Sort, Rc<Term>)> = ctor
                            .fields
                            .iter()
                            .map(|f| {
                                (
                                    f.name.clone(),
                                    f.sort.subst(&lmap),
                                    f.ty.subst_levels(&lmap),
                                )
                            })
                            .collect();
                        let (sorts, stages) = pack_telescope_stages(genv, params, &specs, fuel)?;
                        let pack_sort = sorts
                            .last()
                            .ok_or_else(|| KernelError("empty constructor telescope".to_string()))?;
                        let pack_ty = stages
                            .last()
                            .ok_or_else(|| KernelError("empty constructor telescope".to_string()))?
                            .clone();
                        let lhs_pack = pack_left_tuple(f1, &stages)?;
                        let rhs_pack = pack_left_tuple(f2, &stages)?;
                        return eval_obs_eq_with_fuel(
                            genv, pack_sort, pack_ty, lhs_pack, rhs_pack, fuel,
                        );
                    }
                }
            }
            Ok(Val::neu(Neutral::ObsEq {
                ty_sort: ty_sort.clone(),
                ty,
                lhs,
                rhs,
            }))
        }

        // 7. Structural equality on `Type u`
        Val::Sort(Sort::Type(u)) => eval_obs_eq_type(genv, u, lhs, rhs, fuel),

        // 8. Stuck on neutral type
        _ => Ok(Val::neu(Neutral::ObsEq {
            ty_sort: ty_sort.clone(),
            ty,
            lhs,
            rhs,
        })),
    }
}

/// Join two sorts under universe cumulativity:
/// - `(SProp, SProp) => Some(SProp)`
/// - `(Type u, Type v) => Some(Type (max u v))`
/// - `SProp` vs `Type _` => `None` (strictly disjoint!)
fn join_sorts(s1: &Sort, s2: &Sort) -> Option<Sort> {
    match (s1, s2) {
        (Sort::SProp, Sort::SProp) => Some(Sort::SProp),
        (Sort::Type(u), Sort::Type(v)) => Some(Sort::Type(Level::max(u.clone(), v.clone()))),
        _ => None,
    }
}

fn eval_obs_eq_type(
    genv: &Environment,
    level: &Rc<Level>,
    lhs: Rc<Val>,
    rhs: Rc<Val>,
    fuel: &mut Fuel,
) -> Result<Rc<Val>, KernelError> {
    fuel.tick()?;
    match (lhs.as_ref(), rhs.as_ref()) {
        (Val::Sort(s1), Val::Sort(s2)) => match s1.decide_eq(s2) {
            LevelEq::Equal => Ok(Rc::new(Val::UnitS)),
            LevelEq::Disjoint => Ok(Rc::new(Val::EmptyS)),
            LevelEq::Unknown => Ok(Val::neu(Neutral::ObsEq {
                ty_sort: Sort::Type(Level::succ(level.clone())),
                ty: Rc::new(Val::Sort(Sort::Type(level.clone()))),
                lhs,
                rhs,
            })),
        },
        (Val::UnitS, Val::UnitS) | (Val::EmptyS, Val::EmptyS) => Ok(Rc::new(Val::UnitS)),
        (
            Val::Pi {
                dom_sort: ds1,
                cod_sort: cs1,
                dom: dom1,
                cod: cod1,
                ..
            },
            Val::Pi {
                dom_sort: ds2,
                cod_sort: cs2,
                dom: dom2,
                cod: cod2,
                ..
            },
        ) => {
            let (Some(ds), Some(cs)) = (join_sorts(ds1, ds2), join_sorts(cs1, cs2)) else {
                return Ok(Rc::new(Val::EmptyS));
            };
            match ds {
                Sort::SProp => {
                    let eq_dom = eval_obs_eq_with_fuel(
                        genv,
                        &Sort::type0(),
                        Rc::new(Val::Sort(Sort::SProp)),
                        dom2.clone(),
                        dom1.clone(),
                        fuel,
                    )?;
                    Ok(Rc::new(Val::Sigma {
                        name: "eA".to_string(),
                        fst_sort: Sort::SProp,
                        snd_sort: Sort::SProp,
                        fst: eq_dom,
                        snd: Closure::ObsEqTypePiSPropOuter {
                            cod_sort: cs,
                            cod1: Box::new(cod1.clone()),
                            dom2: dom2.clone(),
                            cod2: Box::new(cod2.clone()),
                        },
                    }))
                }
                Sort::Type(dom_lvl) => {
                    let eq_dom = eval_obs_eq_with_fuel(
                        genv,
                        &Sort::Type(Level::succ(dom_lvl.clone())),
                        Rc::new(Val::Sort(Sort::Type(dom_lvl.clone()))),
                        dom2.clone(),
                        dom1.clone(),
                        fuel,
                    )?;
                    Ok(Rc::new(Val::Sigma {
                        name: "eA".to_string(),
                        fst_sort: Sort::SProp,
                        snd_sort: Sort::SProp,
                        fst: eq_dom,
                        snd: Closure::ObsEqTypePiOuter {
                            dom_level: dom_lvl,
                            cod_sort: cs,
                            dom1: dom1.clone(),
                            cod1: Box::new(cod1.clone()),
                            dom2: dom2.clone(),
                            cod2: Box::new(cod2.clone()),
                        },
                    }))
                }
            }
        }
        (
            Val::Sigma {
                fst_sort: fs1,
                snd_sort: ss1,
                fst: fst1,
                snd: snd1,
                ..
            },
            Val::Sigma {
                fst_sort: fs2,
                snd_sort: ss2,
                fst: fst2,
                snd: snd2,
                ..
            },
        ) => {
            let (Some(fs), Some(ss)) = (join_sorts(fs1, fs2), join_sorts(ss1, ss2)) else {
                return Ok(Rc::new(Val::EmptyS));
            };
            match fs {
                Sort::SProp => {
                    let eq_fst = eval_obs_eq_with_fuel(
                        genv,
                        &Sort::type0(),
                        Rc::new(Val::Sort(Sort::SProp)),
                        fst1.clone(),
                        fst2.clone(),
                        fuel,
                    )?;
                    Ok(Rc::new(Val::Sigma {
                        name: "eA".to_string(),
                        fst_sort: Sort::SProp,
                        snd_sort: Sort::SProp,
                        fst: eq_fst,
                        snd: Closure::ObsEqTypeSigmaSPropOuter {
                            snd_sort: ss,
                            fst1: fst1.clone(),
                            snd1: Box::new(snd1.clone()),
                            snd2: Box::new(snd2.clone()),
                        },
                    }))
                }
                Sort::Type(fst_lvl) => {
                    let eq_fst = eval_obs_eq_with_fuel(
                        genv,
                        &Sort::Type(Level::succ(fst_lvl.clone())),
                        Rc::new(Val::Sort(Sort::Type(fst_lvl.clone()))),
                        fst1.clone(),
                        fst2.clone(),
                        fuel,
                    )?;
                    Ok(Rc::new(Val::Sigma {
                        name: "eA".to_string(),
                        fst_sort: Sort::SProp,
                        snd_sort: Sort::SProp,
                        fst: eq_fst,
                        snd: Closure::ObsEqTypeSigmaOuter {
                            fst_level: fst_lvl,
                            snd_sort: ss,
                            fst1: fst1.clone(),
                            snd1: Box::new(snd1.clone()),
                            fst2: fst2.clone(),
                            snd2: Box::new(snd2.clone()),
                        },
                    }))
                }
            }
        }
        (
            Val::Quot {
                level: l1,
                ty: ty1,
                rel: rel1,
                ..
            },
            Val::Quot {
                level: l2,
                ty: ty2,
                rel: rel2,
                ..
            },
        ) => {
            let ql = Level::max(l1.clone(), l2.clone());
            let eq_ty = eval_obs_eq_with_fuel(
                genv,
                &Sort::Type(Level::succ(ql.clone())),
                Rc::new(Val::Sort(Sort::Type(ql.clone()))),
                ty1.clone(),
                ty2.clone(),
                fuel,
            )?;
            Ok(Rc::new(Val::Sigma {
                name: "eA".to_string(),
                fst_sort: Sort::SProp,
                snd_sort: Sort::SProp,
                fst: eq_ty,
                snd: Closure::ObsEqTypeQuotOuter {
                    level: ql,
                    ty1: ty1.clone(),
                    rel1: rel1.clone(),
                    ty2: ty2.clone(),
                    rel2: rel2.clone(),
                },
            }))
        }
        (
            Val::Ind {
                name: n1,
                levels: ls1,
                params: p1,
            },
            Val::Ind {
                name: n2,
                levels: ls2,
                params: p2,
            },
        ) => {
            if n1 != n2 || ls1.len() != ls2.len() || p1.len() != p2.len() {
                return Ok(Rc::new(Val::EmptyS));
            }
            let mut has_unknown_level = false;
            for (l1, l2) in ls1.iter().zip(ls2.iter()) {
                match Level::decide_eq(l1, l2) {
                    LevelEq::Equal => {}
                    LevelEq::Disjoint => return Ok(Rc::new(Val::EmptyS)),
                    LevelEq::Unknown => has_unknown_level = true,
                }
            }
            if has_unknown_level {
                return Ok(Val::neu(Neutral::ObsEq {
                    ty_sort: Sort::Type(Level::succ(level.clone())),
                    ty: Rc::new(Val::Sort(Sort::Type(level.clone()))),
                    lhs,
                    rhs,
                }));
            }
            if p1.is_empty() {
                return Ok(Rc::new(Val::UnitS));
            }
            if let Some(ind) = genv.get_inductive(n1) {
                let lmap: BTreeMap<String, Rc<Level>> = ind
                    .univ_params
                    .iter()
                    .cloned()
                    .zip(ls1.iter().cloned())
                    .collect();
                let specs: Vec<(String, Sort, Rc<Term>)> = ind
                    .params
                    .iter()
                    .map(|p| {
                        (
                            p.name.clone(),
                            p.sort.subst(&lmap),
                            p.ty.subst_levels(&lmap),
                        )
                    })
                    .collect();
                let (sorts, stages) = pack_telescope_stages(genv, &[], &specs, fuel)?;
                let pack_sort = sorts
                    .last()
                    .ok_or_else(|| KernelError("empty parameter telescope".to_string()))?;
                let pack_ty = stages
                    .last()
                    .ok_or_else(|| KernelError("empty parameter telescope".to_string()))?
                    .clone();
                let lhs_pack = pack_left_tuple(p1, &stages)?;
                let rhs_pack = pack_left_tuple(p2, &stages)?;
                return eval_obs_eq_with_fuel(genv, pack_sort, pack_ty, lhs_pack, rhs_pack, fuel);
            }
            Ok(Rc::new(Val::UnitS))
        }
        // Any neutral side stays neutral
        (Val::Neutral(_), _) | (_, Val::Neutral(_)) => Ok(Val::neu(Neutral::ObsEq {
            ty_sort: Sort::Type(Level::succ(level.clone())),
            ty: Rc::new(Val::Sort(Sort::Type(level.clone()))),
            lhs,
            rhs,
        })),
        // Distinct canonical type formers are disjoint (`⊥_s`)
        _ => Ok(Rc::new(Val::EmptyS)),
    }
}

/// OTT Type-Directed `cast`: computes purely on the structure of `from` and `to`, never inspecting `eq`!
pub fn eval_cast_with_fuel(
    genv: &Environment,
    level: &Rc<Level>,
    from: Rc<Val>,
    to: Rc<Val>,
    eq: Rc<Val>,
    val: Rc<Val>,
    fuel: &mut Fuel,
) -> Result<Rc<Val>, KernelError> {
    fuel.tick()?;
    match (from.as_ref(), to.as_ref()) {
        // Sorts cast as identity
        (Val::Sort(s1), Val::Sort(s2)) if s1 == s2 => Ok(val),

        // Parameterless inductives (e.g. Nat, Bool, Unit) cast directly as identity when universe levels match!
        (
            Val::Ind {
                name: n1,
                levels: ls1,
                params: p1,
            },
            Val::Ind {
                name: n2,
                levels: ls2,
                params: p2,
            },
        ) if n1 == n2 && ls1 == ls2 && p1.is_empty() && p2.is_empty() => Ok(val),

        // Parameterized inductives cast constructor-by-constructor when val is a constructor,
        // deriving genuine `SubstS` congruence proofs for every field type from `eq : Ind p1 ~ Ind p2`!
        (
            Val::Ind {
                name: n1,
                levels: ls1,
                params: p1,
            },
            Val::Ind {
                name: n2,
                levels: ls2,
                params: p2,
            },
        ) if n1 == n2 && ls1 == ls2 => {
            if let Some(res) = eval_cast_ind_ctor(genv, n1, ls1, ls2, p1, p2, &eq, &val, fuel)? {
                return Ok(res);
            }
            Ok(Val::neu(Neutral::Cast {
                level: level.clone(),
                from,
                to,
                eq,
                val,
            }))
        }

        // Functions (`Type → Type`)
        (
            Val::Pi {
                name,
                dom_sort: Sort::Type(dom_lvl1),
                cod_sort: Sort::Type(cod_lvl1),
                dom: dom1,
                cod: cod1,
            },
            Val::Pi {
                dom_sort: Sort::Type(dom_lvl2),
                cod_sort: Sort::Type(cod_lvl2),
                dom: dom2,
                cod: cod2,
                ..
            },
        ) => Ok(Rc::new(Val::Lam {
            name: name.clone(),
            dom: dom2.clone(),
            body: Closure::CastPi {
                dom_level: Level::max(dom_lvl1.clone(), dom_lvl2.clone()),
                cod_level: Level::max(cod_lvl1.clone(), cod_lvl2.clone()),
                dom1: dom1.clone(),
                cod1: Box::new(cod1.clone()),
                dom2: dom2.clone(),
                cod2: Box::new(cod2.clone()),
                eq,
                fun: val,
            },
        })),

        // Functions (`SProp → Type`)
        (
            Val::Pi {
                name,
                dom_sort: Sort::SProp,
                cod_sort: Sort::Type(cod_lvl1),
                cod: cod1,
                ..
            },
            Val::Pi {
                dom_sort: Sort::SProp,
                cod_sort: Sort::Type(cod_lvl2),
                dom: dom2,
                cod: cod2,
                ..
            },
        ) => Ok(Rc::new(Val::Lam {
            name: name.clone(),
            dom: dom2.clone(),
            body: Closure::CastPiSProp {
                cod_level: Level::max(cod_lvl1.clone(), cod_lvl2.clone()),
                cod1: Box::new(cod1.clone()),
                cod2: Box::new(cod2.clone()),
                eq,
                fun: val,
            },
        })),

        // Pairs (`Type × Type`)
        (
            Val::Sigma {
                fst_sort: Sort::Type(fst_lvl1),
                snd_sort: Sort::Type(snd_lvl1),
                fst: fst1,
                snd: snd1,
                ..
            },
            Val::Sigma {
                fst_sort: Sort::Type(fst_lvl2),
                snd_sort: Sort::Type(snd_lvl2),
                fst: fst2,
                snd: snd2,
                ..
            },
        ) => {
            let fst_lvl = Level::max(fst_lvl1.clone(), fst_lvl2.clone());
            let snd_lvl = Level::max(snd_lvl1.clone(), snd_lvl2.clone());
            let p1 = proj_fst(val.clone())?;
            let p2 = proj_snd(val)?;
            let eq1 = proj_fst(eq.clone())?;
            let eq2_fn = proj_snd(eq)?;
            let new_p1 = eval_cast_with_fuel(
                genv,
                &fst_lvl,
                fst1.clone(),
                fst2.clone(),
                eq1,
                p1.clone(),
                fuel,
            )?;
            let b1 = apply_closure_with_fuel(genv, snd1, p1.clone(), fuel)?;
            let b2 = apply_closure_with_fuel(genv, snd2, new_p1.clone(), fuel)?;
            let eq2 = apply_with_fuel(genv, eq2_fn, p1, fuel)?;
            let new_p2 = eval_cast_with_fuel(genv, &snd_lvl, b1, b2, eq2, p2, fuel)?;
            Ok(Rc::new(Val::Pair {
                fst: new_p1,
                snd: new_p2,
                sigma_ty: to,
            }))
        }

        // Subtypes (`Type × SProp`, i.e. `{x : A // P x}`)
        (
            Val::Sigma {
                fst_sort: Sort::Type(fst_lvl1),
                snd_sort: Sort::SProp,
                fst: fst1,
                ..
            },
            Val::Sigma {
                fst_sort: Sort::Type(fst_lvl2),
                snd_sort: Sort::SProp,
                fst: fst2,
                ..
            },
        ) => {
            let fst_lvl = Level::max(fst_lvl1.clone(), fst_lvl2.clone());
            let p1 = proj_fst(val.clone())?;
            let p2 = proj_snd(val)?;
            let eq1 = proj_fst(eq.clone())?;
            let eq2_fn = proj_snd(eq)?;
            let new_p1 = eval_cast_with_fuel(
                genv,
                &fst_lvl,
                fst1.clone(),
                fst2.clone(),
                eq1,
                p1.clone(),
                fuel,
            )?;
            let eq2 = apply_with_fuel(genv, eq2_fn, p1, fuel)?;
            let eq2_fwd = proj_fst(eq2)?;
            let new_p2 = apply_with_fuel(genv, eq2_fwd, p2, fuel)?;
            Ok(Rc::new(Val::Pair {
                fst: new_p1,
                snd: new_p2,
                sigma_ty: to,
            }))
        }

        // Pairs (`SProp × Type`)
        (
            Val::Sigma {
                fst_sort: Sort::SProp,
                snd_sort: Sort::Type(snd_lvl1),
                snd: snd1,
                ..
            },
            Val::Sigma {
                fst_sort: Sort::SProp,
                snd_sort: Sort::Type(snd_lvl2),
                snd: snd2,
                ..
            },
        ) => {
            let snd_lvl = Level::max(snd_lvl1.clone(), snd_lvl2.clone());
            let p1 = proj_fst(val.clone())?;
            let p2 = proj_snd(val)?;
            let eq1 = proj_fst(eq.clone())?;
            let eq2_fn = proj_snd(eq)?;
            let eq1_fwd = proj_fst(eq1)?;
            let new_p1 = apply_with_fuel(genv, eq1_fwd, p1.clone(), fuel)?;
            let b1 = apply_closure_with_fuel(genv, snd1, p1.clone(), fuel)?;
            let b2 = apply_closure_with_fuel(genv, snd2, new_p1.clone(), fuel)?;
            let eq2 = apply_with_fuel(genv, eq2_fn, p1, fuel)?;
            let new_p2 = eval_cast_with_fuel(genv, &snd_lvl, b1, b2, eq2, p2, fuel)?;
            Ok(Rc::new(Val::Pair {
                fst: new_p1,
                snd: new_p2,
                sigma_ty: to,
            }))
        }

        // Quotients: `cast (Quot A R) (Quot A' R') e ⟦a⟧  ⟶  ⟦cast A A' e.1 a⟧`
        (
            Val::Quot {
                level: ql1, ty: ty1, ..
            },
            Val::Quot {
                level: ql2,
                ty: ty2,
                rel: rel2,
                equiv: equiv2,
            },
        ) => {
            if let Val::QuotMk { val: a, .. } = val.as_ref() {
                let ql = Level::max(ql1.clone(), ql2.clone());
                let eq_ty = proj_fst(eq)?;
                let new_a =
                    eval_cast_with_fuel(genv, &ql, ty1.clone(), ty2.clone(), eq_ty, a.clone(), fuel)?;
                return Ok(Rc::new(Val::QuotMk {
                    level: ql2.clone(),
                    ty: ty2.clone(),
                    rel: rel2.clone(),
                    equiv: equiv2.clone(),
                    val: new_a,
                }));
            }
            Ok(Val::neu(Neutral::Cast {
                level: level.clone(),
                from,
                to,
                eq,
                val,
            }))
        }

        // Neutral / abstract types remain neutral
        _ => Ok(Val::neu(Neutral::Cast {
            level: level.clone(),
            from,
            to,
            eq,
            val,
        })),
    }
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn eval_cast_ind_ctor(
    genv: &Environment,
    n1: &str,
    ls1: &[Rc<Level>],
    ls2: &[Rc<Level>],
    p1: &[Rc<Val>],
    p2: &[Rc<Val>],
    eq: &Rc<Val>,
    val: &Rc<Val>,
    fuel: &mut Fuel,
) -> Result<Option<Rc<Val>>, KernelError> {
    let Val::Ctor {
        ind_name,
        ctor_idx,
        fields,
        ..
    } = val.as_ref()
    else {
        return Ok(None);
    };
    if ind_name != n1 {
        return Ok(None);
    }
    let Some(ind) = genv.get_inductive(n1) else {
        return Ok(None);
    };
    let ctor = ind.ctors.get(*ctor_idx).ok_or_else(|| {
        KernelError(format!("invalid ctor_idx {ctor_idx} for `{n1}`"))
    })?;
    let lmap: BTreeMap<String, Rc<Level>> = ind
        .univ_params
        .iter()
        .cloned()
        .zip(ls1.iter().cloned())
        .collect();

    let mut specs: Vec<(String, Sort, Rc<Term>)> = ind
        .params
        .iter()
        .map(|p| {
            (
                p.name.clone(),
                p.sort.subst(&lmap),
                p.ty.subst_levels(&lmap),
            )
        })
        .collect();
    let (mut stage_sorts, mut stage_tys) = pack_telescope_stages(genv, &[], &specs, fuel)?;
    let mut pack1 = pack_left_tuple(p1, &stage_tys)?;
    let mut pack2 = pack_left_tuple(p2, &stage_tys)?;
    let mut cur_eq = eq.clone();

    let mut new_fields = Vec::with_capacity(fields.len());
    let mut env1 = p1.to_vec();
    let mut env2 = p2.to_vec();

    for (i, field) in ctor.fields.iter().enumerate() {
        let fval = fields.get(i).ok_or_else(|| {
            KernelError(format!("constructor `{}` arity mismatch", ctor.name))
        })?;
        let fty_t = field.ty.subst_levels(&lmap);
        let fty1 = eval_with_fuel(genv, &env1, &fty_t, fuel)?;
        let fty2 = eval_with_fuel(genv, &env2, &fty_t, fuel)?;
        let fsort = field.sort.subst(&lmap);

        let pack_sort = stage_sorts
            .last()
            .ok_or_else(|| KernelError("empty stage sorts".to_string()))?
            .clone();
        let pack_ty = stage_tys
            .last()
            .ok_or_else(|| KernelError("empty stage types".to_string()))?
            .clone();
        let fty_cl = Closure::UnpackTupleEval {
            prefix_env: Vec::new(),
            arity: specs.len(),
            body: fty_t.clone(),
        };
        let field_eq = make_cong_val(
            pack_sort.clone(),
            pack_ty.clone(),
            fsort.sort_of(),
            Rc::new(Val::Sort(fsort.clone())),
            fty_cl,
            pack1.clone(),
            pack2.clone(),
            fty1.clone(),
            cur_eq.clone(),
        );

        let new_f = match &fsort {
            Sort::SProp => {
                let fwd = proj_fst(field_eq)?;
                apply_with_fuel(genv, fwd, fval.clone(), fuel)?
            }
            Sort::Type(flvl) => {
                eval_cast_with_fuel(genv, flvl, fty1, fty2.clone(), field_eq, fval.clone(), fuel)?
            }
        };

        if i + 1 < ctor.fields.len() {
            let next_sort = Sort::sigma_sort(&pack_sort, &fsort);
            let next_ty = Rc::new(Val::Sigma {
                name: format!("_f{i}"),
                fst_sort: pack_sort.clone(),
                snd_sort: fsort.clone(),
                fst: pack_ty.clone(),
                snd: Closure::UnpackTupleEval {
                    prefix_env: Vec::new(),
                    arity: specs.len(),
                    body: fty_t.clone(),
                },
            });
            specs.push((field.name.clone(), fsort.clone(), fty_t));
            stage_sorts.push(next_sort.clone());
            stage_tys.push(next_ty.clone());

            pack1 = Rc::new(Val::Pair {
                fst: pack1,
                snd: fval.clone(),
                sigma_ty: next_ty.clone(),
            });
            pack2 = Rc::new(Val::Pair {
                fst: pack2,
                snd: new_f.clone(),
                sigma_ty: next_ty.clone(),
            });
            let snd_eq = if fsort.is_sprop() {
                Rc::new(Val::TtS)
            } else {
                Val::neu(Neutral::Refl {
                    ty_sort: fsort,
                    ty: fty2,
                    val: new_f.clone(),
                })
            };
            let eq_sig_ty = eval_obs_eq_with_fuel(
                genv,
                &next_sort,
                next_ty,
                pack1.clone(),
                pack2.clone(),
                fuel,
            )?;
            cur_eq = Rc::new(Val::Pair {
                fst: cur_eq,
                snd: snd_eq,
                sigma_ty: eq_sig_ty,
            });
        }

        env1.push(fval.clone());
        env2.push(new_f.clone());
        new_fields.push(new_f);
    }
    Ok(Some(Rc::new(Val::Ctor {
        ind_name: ind_name.clone(),
        ctor_idx: *ctor_idx,
        levels: ls2.to_vec(),
        params: p2.to_vec(),
        fields: new_fields,
    })))
}

#[allow(clippy::too_many_arguments)]
fn eval_quot_rec(
    genv: &Environment,
    level: &Rc<Level>,
    ty: Rc<Val>,
    rel: Rc<Val>,
    equiv: Rc<Val>,
    motive_sort: &Sort,
    motive: Rc<Val>,
    on_mk: Rc<Val>,
    resp: Rc<Val>,
    scrut: Rc<Val>,
    fuel: &mut Fuel,
) -> Result<Rc<Val>, KernelError> {
    fuel.tick()?;
    match scrut.as_ref() {
        Val::QuotMk { val, .. } => apply_with_fuel(genv, on_mk, val.clone(), fuel),
        Val::Neutral(n) => Ok(Val::neu(Neutral::QuotRec {
            level: level.clone(),
            ty,
            rel,
            equiv,
            motive_sort: motive_sort.clone(),
            motive,
            on_mk,
            resp,
            scrut: n.clone(),
        })),
        _ => Err(KernelError(
            "NbE QuotRec: scrutinee is neither a quotient element nor neutral".to_string(),
        )),
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_ind_rec(
    genv: &Environment,
    ind_name: &str,
    levels: &[Rc<Level>],
    motive_sort: &Sort,
    params: Vec<Rc<Val>>,
    motive: Rc<Val>,
    branches: Vec<Rc<Val>>,
    scrut: Rc<Val>,
    fuel: &mut Fuel,
) -> Result<Rc<Val>, KernelError> {
    fuel.tick()?;
    match scrut.as_ref() {
        Val::Ctor {
            ind_name: cn,
            ctor_idx,
            fields,
            ..
        } if cn == ind_name => {
            let ind = genv
                .get_inductive(ind_name)
                .ok_or_else(|| KernelError(format!("unknown inductive `{ind_name}` in IndRec")))?;
            let ctor = ind.ctors.get(*ctor_idx).ok_or_else(|| {
                KernelError(format!("invalid constructor index {ctor_idx} for `{ind_name}`"))
            })?;
            let lmap: BTreeMap<String, Rc<Level>> = ind
                .univ_params
                .iter()
                .cloned()
                .zip(levels.iter().cloned())
                .collect();
            let mut acc = branches
                .get(*ctor_idx)
                .ok_or_else(|| KernelError(format!("missing branch {ctor_idx} for `{ind_name}`")))?
                .clone();
            let mut fenv = params.clone();
            for (i, field) in ctor.fields.iter().enumerate() {
                let fv = fields
                    .get(i)
                    .ok_or_else(|| {
                        KernelError(format!("constructor `{}` field count mismatch", ctor.name))
                    })?
                    .clone();
                acc = apply_with_fuel(genv, acc, fv.clone(), fuel)?;
                match &field.rec_shape {
                    RecShape::NonRec => {}
                    RecShape::Rec(doms) if doms.is_empty() => {
                        let ih = eval_ind_rec(
                            genv,
                            ind_name,
                            levels,
                            motive_sort,
                            params.clone(),
                            motive.clone(),
                            branches.clone(),
                            fv.clone(),
                            fuel,
                        )?;
                        acc = apply_with_fuel(genv, acc, ih, fuel)?;
                    }
                    RecShape::Rec(doms) => {
                        let inst_doms: Vec<(String, Rc<Term>)> = doms
                            .iter()
                            .map(|(zn, _, zt)| (zn.clone(), zt.subst_levels(&lmap)))
                            .collect();
                        let (first_name, first_dom_t) = &inst_doms[0];
                        let first_dom_v = eval_with_fuel(genv, &fenv, first_dom_t, fuel)?;
                        let ih = Rc::new(Val::Lam {
                            name: first_name.clone(),
                            dom: first_dom_v,
                            body: Closure::IndRecIH {
                                ind_name: ind_name.to_string(),
                                levels: levels.to_vec(),
                                motive_sort: motive_sort.clone(),
                                params: params.clone(),
                                motive: motive.clone(),
                                branches: branches.clone(),
                                field_fn: fv.clone(),
                                remaining_doms: inst_doms[1..].to_vec(),
                                dom_env: fenv.clone(),
                            },
                        });
                        acc = apply_with_fuel(genv, acc, ih, fuel)?;
                    }
                }
                fenv.push(fv);
            }
            Ok(acc)
        }
        Val::Neutral(n) => Ok(Val::neu(Neutral::IndRec {
            ind_name: ind_name.to_string(),
            levels: levels.to_vec(),
            motive_sort: motive_sort.clone(),
            params,
            motive,
            branches,
            scrut: n.clone(),
        })),
        _ => Err(KernelError(format!(
            "NbE IndRec (`{ind_name}`): scrutinee is neither a matching constructor nor neutral"
        ))),
    }
}

// ==================== Quotation (Panic-Free & Fuel-Bounded) ====================

/// Quote a semantic `Val` back to a core `Term` at de Bruijn level `lvl`.
pub fn quote_with_fuel(
    genv: &Environment,
    lvl: Lvl,
    val: &Val,
    fuel: &mut Fuel,
) -> Result<Rc<Term>, KernelError> {
    fuel.tick()?;
    match val {
        Val::Neutral(n) => quote_neutral(genv, lvl, n, fuel),
        Val::Sort(s) => Ok(Term::sort(s.clone())),
        Val::Pi {
            name,
            dom_sort,
            cod_sort,
            dom,
            cod,
        } => {
            let dom_t = quote_with_fuel(genv, lvl, dom, fuel)?;
            let cod_v = apply_closure_with_fuel(genv, cod, Val::var(lvl), fuel)?;
            let cod_t = quote_with_fuel(genv, lvl + 1, &cod_v, fuel)?;
            Ok(Term::pi(
                name.clone(),
                dom_sort.clone(),
                cod_sort.clone(),
                dom_t,
                cod_t,
            ))
        }
        Val::Lam { name, dom, body } => {
            let dom_t = quote_with_fuel(genv, lvl, dom, fuel)?;
            let body_v = apply_closure_with_fuel(genv, body, Val::var(lvl), fuel)?;
            let body_t = quote_with_fuel(genv, lvl + 1, &body_v, fuel)?;
            Ok(Term::lam(name.clone(), dom_t, body_t))
        }
        Val::Sigma {
            name,
            fst_sort,
            snd_sort,
            fst,
            snd,
        } => {
            let fst_t = quote_with_fuel(genv, lvl, fst, fuel)?;
            let snd_v = apply_closure_with_fuel(genv, snd, Val::var(lvl), fuel)?;
            let snd_t = quote_with_fuel(genv, lvl + 1, &snd_v, fuel)?;
            Ok(Term::sigma(
                name.clone(),
                fst_sort.clone(),
                snd_sort.clone(),
                fst_t,
                snd_t,
            ))
        }
        Val::Pair { fst, snd, sigma_ty } => Ok(Rc::new(Term::Pair {
            fst: quote_with_fuel(genv, lvl, fst, fuel)?,
            snd: quote_with_fuel(genv, lvl, snd, fuel)?,
            sigma_ty: quote_with_fuel(genv, lvl, sigma_ty, fuel)?,
        })),
        Val::UnitS => Ok(Rc::new(Term::UnitS)),
        Val::TtS => Ok(Rc::new(Term::TtS)),
        Val::EmptyS => Ok(Rc::new(Term::EmptyS)),
        Val::Quot {
            level,
            ty,
            rel,
            equiv,
        } => Ok(Rc::new(Term::Quot {
            level: level.clone(),
            ty: quote_with_fuel(genv, lvl, ty, fuel)?,
            rel: quote_with_fuel(genv, lvl, rel, fuel)?,
            equiv: quote_with_fuel(genv, lvl, equiv, fuel)?,
        })),
        Val::QuotMk {
            level,
            ty,
            rel,
            equiv,
            val,
        } => Ok(Rc::new(Term::QuotMk {
            level: level.clone(),
            ty: quote_with_fuel(genv, lvl, ty, fuel)?,
            rel: quote_with_fuel(genv, lvl, rel, fuel)?,
            equiv: quote_with_fuel(genv, lvl, equiv, fuel)?,
            val: quote_with_fuel(genv, lvl, val, fuel)?,
        })),
        Val::Ind {
            name,
            levels,
            params,
        } => {
            let mut t = Term::cnst(name.clone(), levels.clone());
            for p in params {
                t = Term::app(t, quote_with_fuel(genv, lvl, p, fuel)?);
            }
            Ok(t)
        }
        Val::PartialInd {
            name, levels, args, ..
        } => {
            let mut t = Term::cnst(name.clone(), levels.clone());
            for a in args {
                t = Term::app(t, quote_with_fuel(genv, lvl, a, fuel)?);
            }
            Ok(t)
        }
        Val::Ctor {
            ind_name,
            ctor_idx,
            levels,
            params,
            fields,
        } => {
            let ctor_name = genv
                .get_inductive(ind_name)
                .and_then(|ind| ind.ctors.get(*ctor_idx).map(|c| c.name.clone()))
                .unwrap_or_else(|| format!("{ind_name}.ctor{ctor_idx}"));
            let mut t = Term::cnst(ctor_name, levels.clone());
            for p in params {
                t = Term::app(t, quote_with_fuel(genv, lvl, p, fuel)?);
            }
            for f in fields {
                t = Term::app(t, quote_with_fuel(genv, lvl, f, fuel)?);
            }
            Ok(t)
        }
        Val::PartialCtor {
            ind_name,
            ctor_idx,
            levels,
            args,
            ..
        } => {
            let ctor_name = genv
                .get_inductive(ind_name)
                .and_then(|ind| ind.ctors.get(*ctor_idx).map(|c| c.name.clone()))
                .unwrap_or_else(|| format!("{ind_name}.ctor{ctor_idx}"));
            let mut t = Term::cnst(ctor_name, levels.clone());
            for a in args {
                t = Term::app(t, quote_with_fuel(genv, lvl, a, fuel)?);
            }
            Ok(t)
        }
    }
}

fn quote_neutral(
    genv: &Environment,
    lvl: Lvl,
    neu: &Neutral,
    fuel: &mut Fuel,
) -> Result<Rc<Term>, KernelError> {
    fuel.tick()?;
    match neu {
        Neutral::Var(l) => {
            if lvl <= *l {
                return Err(KernelError(format!(
                    "NbE quote: de Bruijn level {l} out of scope (current lvl {lvl})"
                )));
            }
            Ok(Term::var(lvl - *l - 1))
        }
        Neutral::Const(n, ls) => Ok(Term::cnst(n.clone(), ls.clone())),
        Neutral::App(f, a) => Ok(Term::app(
            quote_neutral(genv, lvl, f, fuel)?,
            quote_with_fuel(genv, lvl, a, fuel)?,
        )),
        Neutral::Fst(p) => Ok(Rc::new(Term::Fst(quote_neutral(genv, lvl, p, fuel)?))),
        Neutral::Snd(p) => Ok(Rc::new(Term::Snd(quote_neutral(genv, lvl, p, fuel)?))),
        Neutral::Exfalso { target_ty, proof } => Ok(Rc::new(Term::Exfalso {
            target_ty: quote_with_fuel(genv, lvl, target_ty, fuel)?,
            proof: quote_with_fuel(genv, lvl, proof, fuel)?,
        })),
        Neutral::ObsEq {
            ty_sort,
            ty,
            lhs,
            rhs,
        } => Ok(Rc::new(Term::ObsEq {
            ty_sort: ty_sort.clone(),
            ty: quote_with_fuel(genv, lvl, ty, fuel)?,
            lhs: quote_with_fuel(genv, lvl, lhs, fuel)?,
            rhs: quote_with_fuel(genv, lvl, rhs, fuel)?,
        })),
        Neutral::Refl { ty_sort, ty, val } => Ok(Rc::new(Term::Refl {
            ty_sort: ty_sort.clone(),
            ty: quote_with_fuel(genv, lvl, ty, fuel)?,
            val: quote_with_fuel(genv, lvl, val, fuel)?,
        })),
        Neutral::SubstS {
            ty_sort,
            ty,
            motive,
            lhs,
            rhs,
            eq,
            proof,
        } => Ok(Rc::new(Term::SubstS {
            ty_sort: ty_sort.clone(),
            ty: quote_with_fuel(genv, lvl, ty, fuel)?,
            motive: quote_with_fuel(genv, lvl, motive, fuel)?,
            lhs: quote_with_fuel(genv, lvl, lhs, fuel)?,
            rhs: quote_with_fuel(genv, lvl, rhs, fuel)?,
            eq: quote_with_fuel(genv, lvl, eq, fuel)?,
            proof: quote_with_fuel(genv, lvl, proof, fuel)?,
        })),
        Neutral::Cast {
            level,
            from,
            to,
            eq,
            val,
        } => Ok(Rc::new(Term::Cast {
            level: level.clone(),
            from: quote_with_fuel(genv, lvl, from, fuel)?,
            to: quote_with_fuel(genv, lvl, to, fuel)?,
            eq: quote_with_fuel(genv, lvl, eq, fuel)?,
            val: quote_with_fuel(genv, lvl, val, fuel)?,
        })),
        Neutral::CastRefl {
            level,
            ty,
            eq,
            val,
        } => Ok(Rc::new(Term::CastRefl {
            level: level.clone(),
            ty: quote_with_fuel(genv, lvl, ty, fuel)?,
            eq: quote_with_fuel(genv, lvl, eq, fuel)?,
            val: quote_with_fuel(genv, lvl, val, fuel)?,
        })),
        Neutral::QuotRec {
            level,
            ty,
            rel,
            equiv,
            motive_sort,
            motive,
            on_mk,
            resp,
            scrut,
        } => Ok(Rc::new(Term::QuotRec {
            level: level.clone(),
            ty: quote_with_fuel(genv, lvl, ty, fuel)?,
            rel: quote_with_fuel(genv, lvl, rel, fuel)?,
            equiv: quote_with_fuel(genv, lvl, equiv, fuel)?,
            motive_sort: motive_sort.clone(),
            motive: quote_with_fuel(genv, lvl, motive, fuel)?,
            on_mk: quote_with_fuel(genv, lvl, on_mk, fuel)?,
            resp: quote_with_fuel(genv, lvl, resp, fuel)?,
            scrut: quote_neutral(genv, lvl, scrut, fuel)?,
        })),
        Neutral::IndRec {
            ind_name,
            levels,
            motive_sort,
            params,
            motive,
            branches,
            scrut,
        } => {
            let mut qparams = Vec::with_capacity(params.len());
            for p in params {
                qparams.push(quote_with_fuel(genv, lvl, p, fuel)?);
            }
            let mut qbranches = Vec::with_capacity(branches.len());
            for b in branches {
                qbranches.push(quote_with_fuel(genv, lvl, b, fuel)?);
            }
            Ok(Rc::new(Term::IndRec {
                ind_name: ind_name.clone(),
                levels: levels.clone(),
                motive_sort: motive_sort.clone(),
                params: qparams,
                motive: quote_with_fuel(genv, lvl, motive, fuel)?,
                branches: qbranches,
                scrut: quote_neutral(genv, lvl, scrut, fuel)?,
            }))
        }
    }
}

// ==================== Neutral Type Inference & Conversion Checking ====================

/// Infer the exact semantic type of ANY neutral value `n` in `var_types`.
pub fn infer_neutral_ty_with_fuel(
    genv: &Environment,
    var_types: &[Rc<Val>],
    n: &Neutral,
    fuel: &mut Fuel,
) -> Result<Option<Rc<Val>>, KernelError> {
    fuel.tick()?;
    match n {
        Neutral::Var(lvl) => Ok(var_types.get(*lvl).cloned()),
        Neutral::Const(name, levels) => {
            let Some(entry) = genv.get(name) else {
                return Ok(None);
            };
            let (univ_params, ty) = match entry {
                DeclEntry::Def {
                    univ_params, ty, ..
                } => (univ_params.clone(), ty.clone()),
                DeclEntry::Axiom {
                    univ_params, ty, ..
                } => (univ_params.clone(), ty.clone()),
                DeclEntry::Inductive(ind) => {
                    let (t, _) = Environment::ind_type(ind);
                    (ind.univ_params.clone(), t)
                }
                DeclEntry::Ctor {
                    univ_params, ty, ..
                } => (univ_params.clone(), ty.clone()),
            };
            if univ_params.len() != levels.len() {
                return Ok(None);
            }
            let lmap: BTreeMap<String, Rc<Level>> = univ_params
                .into_iter()
                .zip(levels.iter().cloned())
                .collect();
            Ok(Some(eval_with_fuel(
                genv,
                &[],
                &ty.subst_levels(&lmap),
                fuel,
            )?))
        }
        Neutral::App(f, a) => {
            let Some(f_ty) = infer_neutral_ty_with_fuel(genv, var_types, f, fuel)? else {
                return Ok(None);
            };
            match f_ty.as_ref() {
                Val::Pi { cod, .. } => Ok(Some(apply_closure_with_fuel(
                    genv,
                    cod,
                    a.clone(),
                    fuel,
                )?)),
                _ => Ok(None),
            }
        }
        Neutral::Fst(p) => {
            let Some(p_ty) = infer_neutral_ty_with_fuel(genv, var_types, p, fuel)? else {
                return Ok(None);
            };
            match p_ty.as_ref() {
                Val::Sigma { fst, .. } => Ok(Some(fst.clone())),
                _ => Ok(None),
            }
        }
        Neutral::Snd(p) => {
            let Some(p_ty) = infer_neutral_ty_with_fuel(genv, var_types, p, fuel)? else {
                return Ok(None);
            };
            match p_ty.as_ref() {
                Val::Sigma { snd, .. } => {
                    let p1 = Val::neu(Neutral::Fst(p.clone()));
                    Ok(Some(apply_closure_with_fuel(genv, snd, p1, fuel)?))
                }
                _ => Ok(None),
            }
        }
        Neutral::Exfalso { target_ty, .. } => Ok(Some(target_ty.clone())),
        Neutral::ObsEq { .. } => Ok(Some(Rc::new(Val::Sort(Sort::SProp)))),
        Neutral::Refl { ty_sort, ty, val } => Ok(Some(eval_obs_eq_with_fuel(
            genv,
            ty_sort,
            ty.clone(),
            val.clone(),
            val.clone(),
            fuel,
        )?)),
        Neutral::SubstS { motive, rhs, .. } => Ok(Some(apply_with_fuel(
            genv,
            motive.clone(),
            rhs.clone(),
            fuel,
        )?)),
        Neutral::Cast { to, .. } => Ok(Some(to.clone())),
        Neutral::CastRefl {
            level,
            ty,
            eq,
            val,
        } => {
            let casted = eval_cast_with_fuel(
                genv,
                level,
                ty.clone(),
                ty.clone(),
                eq.clone(),
                val.clone(),
                fuel,
            )?;
            Ok(Some(eval_obs_eq_with_fuel(
                genv,
                &Sort::Type(level.clone()),
                ty.clone(),
                casted,
                val.clone(),
                fuel,
            )?))
        }
        Neutral::QuotRec { motive, scrut, .. } | Neutral::IndRec { motive, scrut, .. } => {
            Ok(Some(apply_with_fuel(
                genv,
                motive.clone(),
                Rc::new(Val::Neutral(scrut.clone())),
                fuel,
            )?))
        }
    }
}

/// Determine whether a semantic type `ty` lives in `SProp`.
pub fn is_sprop_type_with_fuel(
    genv: &Environment,
    var_types: &[Rc<Val>],
    ty: &Val,
    fuel: &mut Fuel,
) -> Result<bool, KernelError> {
    fuel.tick()?;
    match ty {
        Val::UnitS | Val::EmptyS => Ok(true),
        Val::Pi { cod_sort, .. } => Ok(cod_sort.is_sprop()),
        Val::Sigma {
            fst_sort, snd_sort, ..
        } => Ok(fst_sort.is_sprop() && snd_sort.is_sprop()),
        Val::Ind { name, .. } => Ok(genv
            .get_inductive(name)
            .map(|ind| ind.sort.is_sprop())
            .unwrap_or(false)),
        Val::Neutral(n) => Ok(matches!(
            infer_neutral_ty_with_fuel(genv, var_types, n, fuel)?.as_deref(),
            Some(Val::Sort(Sort::SProp))
        )),
        _ => Ok(false),
    }
}

/// Type-directed conversion checking with **definitional `SProp` proof irrelevance** and **η-conversion**.
pub fn conv_typed_with_fuel(
    genv: &Environment,
    lvl: Lvl,
    var_types: &[Rc<Val>],
    ty: &Val,
    v1: &Val,
    v2: &Val,
    fuel: &mut Fuel,
) -> Result<bool, KernelError> {
    fuel.tick()?;
    // DEFINITIONAL PROOF IRRELEVANCE: any two inhabitants of an `SProp` are equal!
    if is_sprop_type_with_fuel(genv, var_types, ty, fuel)? {
        return Ok(true);
    }

    match ty {
        // η-conversion for functions
        Val::Pi { dom, cod, .. } => {
            let x = Val::var(lvl);
            let cod_x = apply_closure_with_fuel(genv, cod, x.clone(), fuel)?;
            let app1 = apply_with_fuel(genv, Rc::new(v1.clone()), x.clone(), fuel)?;
            let app2 = apply_with_fuel(genv, Rc::new(v2.clone()), x, fuel)?;
            let mut next_types = var_types.to_vec();
            next_types.push(dom.clone());
            conv_typed_with_fuel(genv, lvl + 1, &next_types, &cod_x, &app1, &app2, fuel)
        }
        // η-conversion for pairs (including subtypes `{x : A // P x}`!)
        Val::Sigma { fst, snd, .. } => {
            let a1 = proj_fst(Rc::new(v1.clone()))?;
            let a2 = proj_fst(Rc::new(v2.clone()))?;
            if !conv_typed_with_fuel(genv, lvl, var_types, fst, &a1, &a2, fuel)? {
                return Ok(false);
            }
            let b_ty = apply_closure_with_fuel(genv, snd, a1, fuel)?;
            let b1 = proj_snd(Rc::new(v1.clone()))?;
            let b2 = proj_snd(Rc::new(v2.clone()))?;
            conv_typed_with_fuel(genv, lvl, var_types, &b_ty, &b1, &b2, fuel)
        }
        _ => conv_val_with_fuel(genv, lvl, var_types, v1, v2, false, fuel),
    }
}

/// Check subtyping / cumulativity between two types (`v1 <= v2`).
pub fn conv_subtype_with_fuel(
    genv: &Environment,
    lvl: Lvl,
    var_types: &[Rc<Val>],
    v1: &Val,
    v2: &Val,
    fuel: &mut Fuel,
) -> Result<bool, KernelError> {
    conv_val_with_fuel(genv, lvl, var_types, v1, v2, true, fuel)
}

/// Structural conversion (with optional cumulativity for sorts, Pi, Sigma, and Quot).
pub fn conv_val_with_fuel(
    genv: &Environment,
    lvl: Lvl,
    var_types: &[Rc<Val>],
    v1: &Val,
    v2: &Val,
    allow_cumul: bool,
    fuel: &mut Fuel,
) -> Result<bool, KernelError> {
    fuel.tick()?;
    match (v1, v2) {
        (Val::Sort(s1), Val::Sort(s2)) => Ok(if allow_cumul { s1.leq(s2) } else { s1 == s2 }),
        (Val::UnitS, Val::UnitS) | (Val::TtS, Val::TtS) | (Val::EmptyS, Val::EmptyS) => Ok(true),
        (
            Val::Pi {
                dom_sort: ds1,
                cod_sort: cs1,
                dom: d1,
                cod: c1,
                ..
            },
            Val::Pi {
                dom_sort: ds2,
                cod_sort: cs2,
                dom: d2,
                cod: c2,
                ..
            },
        ) => {
            if ds1.is_sprop() != ds2.is_sprop() || cs1.is_sprop() != cs2.is_sprop() {
                return Ok(false);
            }
            if !conv_val_with_fuel(genv, lvl, var_types, d1, d2, false, fuel)? {
                return Ok(false);
            }
            let x = Val::var(lvl);
            let b1 = apply_closure_with_fuel(genv, c1, x.clone(), fuel)?;
            let b2 = apply_closure_with_fuel(genv, c2, x, fuel)?;
            let mut next_types = var_types.to_vec();
            next_types.push(d1.clone());
            conv_val_with_fuel(genv, lvl + 1, &next_types, &b1, &b2, allow_cumul, fuel)
        }
        (Val::Lam { dom, body: b1, .. }, Val::Lam { body: b2, .. }) => {
            let x = Val::var(lvl);
            let r1 = apply_closure_with_fuel(genv, b1, x.clone(), fuel)?;
            let r2 = apply_closure_with_fuel(genv, b2, x, fuel)?;
            let mut next_types = var_types.to_vec();
            next_types.push(dom.clone());
            conv_val_with_fuel(genv, lvl + 1, &next_types, &r1, &r2, false, fuel)
        }
        // Guarded one-sided η-conversion: ONLY apply when `other` is actually callable!
        (Val::Lam { dom, body, .. }, other) | (other, Val::Lam { dom, body, .. })
            if matches!(
                other,
                Val::Neutral(_) | Val::PartialInd { .. } | Val::PartialCtor { .. }
            ) =>
        {
            let x = Val::var(lvl);
            let r1 = apply_closure_with_fuel(genv, body, x.clone(), fuel)?;
            let r2 = apply_with_fuel(genv, Rc::new(other.clone()), x, fuel)?;
            let mut next_types = var_types.to_vec();
            next_types.push(dom.clone());
            conv_val_with_fuel(genv, lvl + 1, &next_types, &r1, &r2, false, fuel)
        }
        (
            Val::Sigma {
                fst_sort: fs1,
                snd_sort: ss1,
                fst: f1,
                snd: s1,
                ..
            },
            Val::Sigma {
                fst_sort: fs2,
                snd_sort: ss2,
                fst: f2,
                snd: s2,
                ..
            },
        ) => {
            if fs1.is_sprop() != fs2.is_sprop() || ss1.is_sprop() != ss2.is_sprop() {
                return Ok(false);
            }
            if !conv_val_with_fuel(genv, lvl, var_types, f1, f2, allow_cumul, fuel)? {
                return Ok(false);
            }
            let x = Val::var(lvl);
            let b1 = apply_closure_with_fuel(genv, s1, x.clone(), fuel)?;
            let b2 = apply_closure_with_fuel(genv, s2, x, fuel)?;
            let mut next_types = var_types.to_vec();
            next_types.push(f1.clone());
            conv_val_with_fuel(genv, lvl + 1, &next_types, &b1, &b2, allow_cumul, fuel)
        }
        (
            Val::Pair {
                fst: a1,
                snd: b1,
                sigma_ty,
            },
            Val::Pair {
                fst: a2, snd: b2, ..
            },
        ) => {
            if let Val::Sigma { fst, snd, .. } = sigma_ty.as_ref() {
                if !conv_typed_with_fuel(genv, lvl, var_types, fst, a1, a2, fuel)? {
                    return Ok(false);
                }
                let b_ty = apply_closure_with_fuel(genv, snd, a1.clone(), fuel)?;
                conv_typed_with_fuel(genv, lvl, var_types, &b_ty, b1, b2, fuel)
            } else {
                Ok(
                    conv_val_with_fuel(genv, lvl, var_types, a1, a2, false, fuel)?
                        && conv_val_with_fuel(genv, lvl, var_types, b1, b2, false, fuel)?,
                )
            }
        }
        (
            Val::Quot {
                level: l1,
                ty: t1,
                rel: r1,
                ..
            },
            Val::Quot {
                level: l2,
                ty: t2,
                rel: r2,
                ..
            },
        ) => {
            let lvl_ok = if allow_cumul { l1.leq(l2) } else { l1 == l2 };
            Ok(lvl_ok
                && conv_val_with_fuel(genv, lvl, var_types, t1, t2, allow_cumul, fuel)?
                && conv_val_with_fuel(genv, lvl, var_types, r1, r2, false, fuel)?)
        }
        (
            Val::QuotMk {
                ty: t1,
                rel: r1,
                val: v1,
                ..
            },
            Val::QuotMk {
                ty: t2,
                rel: r2,
                val: v2,
                ..
            },
        ) => Ok(conv_val_with_fuel(genv, lvl, var_types, t1, t2, false, fuel)?
            && conv_val_with_fuel(genv, lvl, var_types, r1, r2, false, fuel)?
            && conv_typed_with_fuel(genv, lvl, var_types, t1, v1, v2, fuel)?),
        (
            Val::Ind {
                name: n1,
                levels: ls1,
                params: p1,
            },
            Val::Ind {
                name: n2,
                levels: ls2,
                params: p2,
            },
        ) => {
            if n1 != n2 || ls1 != ls2 {
                return Ok(false);
            }
            conv_ind_params(genv, lvl, var_types, n1, ls1, p1, p2, fuel)
        }
        (
            Val::PartialInd {
                name: n1,
                levels: ls1,
                args: a1,
                ..
            },
            Val::PartialInd {
                name: n2,
                levels: ls2,
                args: a2,
                ..
            },
        ) => {
            if n1 != n2 || ls1 != ls2 {
                return Ok(false);
            }
            conv_ind_params(genv, lvl, var_types, n1, ls1, a1, a2, fuel)
        }
        (
            Val::Ctor {
                ind_name: n1,
                ctor_idx: c1,
                levels: ls1,
                params: p1,
                fields: f1,
            },
            Val::Ctor {
                ind_name: n2,
                ctor_idx: c2,
                levels: ls2,
                params: p2,
                fields: f2,
            },
        ) => {
            if n1 != n2 || c1 != c2 || ls1 != ls2 || p1.len() != p2.len() || f1.len() != f2.len() {
                return Ok(false);
            }
            if !conv_ind_params(genv, lvl, var_types, n1, ls1, p1, p2, fuel)? {
                return Ok(false);
            }
            if let Some(ind) = genv.get_inductive(n1) {
                let Some(ctor) = ind.ctors.get(*c1) else {
                    return Ok(false);
                };
                if f1.len() != ctor.fields.len() {
                    return Ok(false);
                }
                let lmap: BTreeMap<String, Rc<Level>> = ind
                    .univ_params
                    .iter()
                    .cloned()
                    .zip(ls1.iter().cloned())
                    .collect();
                let mut fenv = p1.clone();
                for (i, field) in ctor.fields.iter().enumerate() {
                    if field.sort.subst(&lmap).is_sprop() {
                        fenv.push(f1[i].clone());
                        continue;
                    }
                    let fty = eval_with_fuel(genv, &fenv, &field.ty.subst_levels(&lmap), fuel)?;
                    if !conv_typed_with_fuel(genv, lvl, var_types, &fty, &f1[i], &f2[i], fuel)? {
                        return Ok(false);
                    }
                    fenv.push(f1[i].clone());
                }
                Ok(true)
            } else {
                for (a, b) in f1.iter().zip(f2.iter()) {
                    if !conv_val_with_fuel(genv, lvl, var_types, a, b, false, fuel)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
        }
        (
            Val::PartialCtor {
                ind_name: n1,
                ctor_idx: c1,
                levels: ls1,
                n_params,
                args: a1,
                ..
            },
            Val::PartialCtor {
                ind_name: n2,
                ctor_idx: c2,
                levels: ls2,
                args: a2,
                ..
            },
        ) => {
            if n1 != n2 || c1 != c2 || ls1 != ls2 || a1.len() != a2.len() {
                return Ok(false);
            }
            let p_len = (*n_params).min(a1.len());
            if !conv_ind_params(
                genv,
                lvl,
                var_types,
                n1,
                ls1,
                &a1[..p_len],
                &a2[..p_len],
                fuel,
            )? {
                return Ok(false);
            }
            if a1.len() <= p_len {
                return Ok(true);
            }
            if let Some(ind) = genv.get_inductive(n1) {
                let Some(ctor) = ind.ctors.get(*c1) else {
                    return Ok(false);
                };
                let lmap: BTreeMap<String, Rc<Level>> = ind
                    .univ_params
                    .iter()
                    .cloned()
                    .zip(ls1.iter().cloned())
                    .collect();
                let mut fenv = a1[..p_len].to_vec();
                for (fi, (x, y)) in a1[p_len..].iter().zip(a2[p_len..].iter()).enumerate() {
                    let Some(field) = ctor.fields.get(fi) else {
                        return Ok(false);
                    };
                    if field.sort.subst(&lmap).is_sprop() {
                        fenv.push(x.clone());
                        continue;
                    }
                    let fty = eval_with_fuel(genv, &fenv, &field.ty.subst_levels(&lmap), fuel)?;
                    if !conv_typed_with_fuel(genv, lvl, var_types, &fty, x, y, fuel)? {
                        return Ok(false);
                    }
                    fenv.push(x.clone());
                }
                Ok(true)
            } else {
                for (a, b) in a1[p_len..].iter().zip(a2[p_len..].iter()) {
                    if !conv_val_with_fuel(genv, lvl, var_types, a, b, false, fuel)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
        }
        (Val::Neutral(n1), Val::Neutral(n2)) => conv_neutral(genv, lvl, var_types, n1, n2, fuel),
        _ => Ok(false),
    }
}

/// Type-directed comparison of inductive type parameters (respects `SProp` parameter proof irrelevance!).
#[allow(clippy::too_many_arguments)]
fn conv_ind_params(
    genv: &Environment,
    lvl: Lvl,
    var_types: &[Rc<Val>],
    ind_name: &str,
    levels: &[Rc<Level>],
    p1: &[Rc<Val>],
    p2: &[Rc<Val>],
    fuel: &mut Fuel,
) -> Result<bool, KernelError> {
    if p1.len() != p2.len() {
        return Ok(false);
    }
    if let Some(ind) = genv.get_inductive(ind_name) {
        let lmap: BTreeMap<String, Rc<Level>> = ind
            .univ_params
            .iter()
            .cloned()
            .zip(levels.iter().cloned())
            .collect();
        let mut penv = Vec::with_capacity(p1.len());
        for (i, param) in ind.params.iter().enumerate().take(p1.len()) {
            if param.sort.subst(&lmap).is_sprop() {
                penv.push(p1[i].clone());
                continue;
            }
            let pty = eval_with_fuel(genv, &penv, &param.ty.subst_levels(&lmap), fuel)?;
            if !conv_typed_with_fuel(genv, lvl, var_types, &pty, &p1[i], &p2[i], fuel)? {
                return Ok(false);
            }
            penv.push(p1[i].clone());
        }
        Ok(true)
    } else {
        for (a, b) in p1.iter().zip(p2.iter()) {
            if !conv_val_with_fuel(genv, lvl, var_types, a, b, false, fuel)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

fn conv_neutral(
    genv: &Environment,
    lvl: Lvl,
    var_types: &[Rc<Val>],
    n1: &Neutral,
    n2: &Neutral,
    fuel: &mut Fuel,
) -> Result<bool, KernelError> {
    fuel.tick()?;
    match (n1, n2) {
        (Neutral::Var(l1), Neutral::Var(l2)) => Ok(l1 == l2),
        (Neutral::Const(c1, ls1), Neutral::Const(c2, ls2)) => Ok(c1 == c2 && ls1 == ls2),
        (Neutral::App(f1, a1), Neutral::App(f2, a2)) => {
            if !conv_neutral(genv, lvl, var_types, f1, f2, fuel)? {
                return Ok(false);
            }
            if let Some(f_ty) = infer_neutral_ty_with_fuel(genv, var_types, f1, fuel)? {
                if let Val::Pi { dom, .. } = f_ty.as_ref() {
                    return conv_typed_with_fuel(genv, lvl, var_types, dom, a1, a2, fuel);
                }
            }
            conv_val_with_fuel(genv, lvl, var_types, a1, a2, false, fuel)
        }
        (Neutral::Fst(p1), Neutral::Fst(p2)) | (Neutral::Snd(p1), Neutral::Snd(p2)) => {
            conv_neutral(genv, lvl, var_types, p1, p2, fuel)
        }
        (
            Neutral::Exfalso { target_ty: t1, .. },
            Neutral::Exfalso { target_ty: t2, .. },
        ) => conv_val_with_fuel(genv, lvl, var_types, t1, t2, false, fuel),
        (
            Neutral::ObsEq {
                ty_sort: s1,
                ty: t1,
                lhs: l1,
                rhs: r1,
            },
            Neutral::ObsEq {
                ty_sort: s2,
                ty: t2,
                lhs: l2,
                rhs: r2,
            },
        ) => Ok(s1.is_sprop() == s2.is_sprop()
            && conv_val_with_fuel(genv, lvl, var_types, t1, t2, false, fuel)?
            && conv_typed_with_fuel(genv, lvl, var_types, t1, l1, l2, fuel)?
            && conv_typed_with_fuel(genv, lvl, var_types, t1, r1, r2, fuel)?),
        (
            Neutral::Cast {
                level: l1,
                from: f1,
                to: t1,
                val: v1,
                ..
            },
            Neutral::Cast {
                level: l2,
                from: f2,
                to: t2,
                val: v2,
                ..
            },
        ) => Ok(l1 == l2
            && conv_val_with_fuel(genv, lvl, var_types, f1, f2, false, fuel)?
            && conv_val_with_fuel(genv, lvl, var_types, t1, t2, false, fuel)?
            && conv_typed_with_fuel(genv, lvl, var_types, f1, v1, v2, fuel)?),
        (
            Neutral::QuotRec {
                ty: t1,
                rel: r1,
                motive_sort: ms1,
                motive: m1,
                on_mk: f1,
                scrut: s1,
                ..
            },
            Neutral::QuotRec {
                ty: t2,
                rel: r2,
                motive_sort: ms2,
                motive: m2,
                on_mk: f2,
                scrut: s2,
                ..
            },
        ) => {
            if ms1.is_sprop() != ms2.is_sprop() {
                return Ok(false);
            }
            // `equiv` and `resp` are in `SProp` -> proof-irrelevant!
            if !conv_val_with_fuel(genv, lvl, var_types, t1, t2, false, fuel)?
                || !conv_val_with_fuel(genv, lvl, var_types, r1, r2, false, fuel)?
                || !conv_val_with_fuel(genv, lvl, var_types, m1, m2, false, fuel)?
                || !conv_neutral(genv, lvl, var_types, s1, s2, fuel)?
            {
                return Ok(false);
            }
            // Symmetric with `IndRec`: if motive lands in `SProp`, `on_mk` returns `SProp` -> proof-irrelevant!
            if ms1.is_sprop() {
                return Ok(true);
            }
            conv_val_with_fuel(genv, lvl, var_types, f1, f2, false, fuel)
        }
        (
            Neutral::IndRec {
                ind_name: i1,
                levels: ls1,
                motive_sort: ms1,
                params: p1,
                motive: m1,
                branches: b1,
                scrut: s1,
            },
            Neutral::IndRec {
                ind_name: i2,
                levels: ls2,
                motive_sort: ms2,
                params: p2,
                motive: m2,
                branches: b2,
                scrut: s2,
            },
        ) => {
            if i1 != i2 || ls1 != ls2 || b1.len() != b2.len() || ms1.is_sprop() != ms2.is_sprop() {
                return Ok(false);
            }
            if !conv_ind_params(genv, lvl, var_types, i1, ls1, p1, p2, fuel)? {
                return Ok(false);
            }
            if !conv_val_with_fuel(genv, lvl, var_types, m1, m2, false, fuel)?
                || !conv_neutral(genv, lvl, var_types, s1, s2, fuel)?
            {
                return Ok(false);
            }
            if ms1.is_sprop() {
                return Ok(true);
            }
            for (a, b) in b1.iter().zip(b2.iter()) {
                if !conv_val_with_fuel(genv, lvl, var_types, a, b, false, fuel)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        // Strict structural comparison for proof neutrals when compared untyped
        (
            Neutral::Refl {
                ty_sort: s1,
                ty: t1,
                val: v1,
            },
            Neutral::Refl {
                ty_sort: s2,
                ty: t2,
                val: v2,
            },
        ) => Ok(s1.is_sprop() == s2.is_sprop()
            && conv_val_with_fuel(genv, lvl, var_types, t1, t2, false, fuel)?
            && conv_typed_with_fuel(genv, lvl, var_types, t1, v1, v2, fuel)?),
        (
            Neutral::SubstS {
                ty_sort: s1,
                ty: t1,
                motive: m1,
                lhs: l1,
                rhs: r1,
                ..
            },
            Neutral::SubstS {
                ty_sort: s2,
                ty: t2,
                motive: m2,
                lhs: l2,
                rhs: r2,
                ..
            },
        ) => Ok(s1.is_sprop() == s2.is_sprop()
            && conv_val_with_fuel(genv, lvl, var_types, t1, t2, false, fuel)?
            && conv_val_with_fuel(genv, lvl, var_types, m1, m2, false, fuel)?
            && conv_typed_with_fuel(genv, lvl, var_types, t1, l1, l2, fuel)?
            && conv_typed_with_fuel(genv, lvl, var_types, t1, r1, r2, fuel)?),
        (
            Neutral::CastRefl {
                level: l1,
                ty: t1,
                val: v1,
                ..
            },
            Neutral::CastRefl {
                level: l2,
                ty: t2,
                val: v2,
                ..
            },
        ) => Ok(l1 == l2
            && conv_val_with_fuel(genv, lvl, var_types, t1, t2, false, fuel)?
            && conv_typed_with_fuel(genv, lvl, var_types, t1, v1, v2, fuel)?),
        _ => Ok(false),
    }
}
