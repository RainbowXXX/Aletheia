use std::collections::BTreeMap;
use std::rc::Rc;

use crate::core::{DeclEntry, Environment, RecShape, Term};
use crate::level::{Level, Sort};

/// De Bruijn level (0 = outermost variable in scope).
pub type Lvl = usize;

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
    /// Higher-order induction hypothesis closure for `RecShape::Rec(doms)` (`W`-types, Brouwer ordinals, etc.):
    /// Collects `remaining_doms` arguments, applies `field_fn` to them, then invokes `eval_ind_rec`.
    IndRecIH {
        ind_name: String,
        levels: Vec<Rc<Level>>,
        motive_sort: Sort,
        params: Vec<Rc<Val>>,
        motive: Rc<Val>,
        branches: Vec<Rc<Val>>,
        field_fn: Rc<Val>,
        /// Remaining domain types `(name, term)` evaluated in `dom_env`!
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

/// Evaluate a core `Term` in `venv` (de Bruijn level order: index 0 = last element of `venv`).
pub fn eval(genv: &Environment, venv: &[Rc<Val>], term: &Term) -> Rc<Val> {
    match term {
        Term::Var(ix) => {
            assert!(
                *ix < venv.len(),
                "NbE eval: de Bruijn index #{ix} out of scope (env len {})",
                venv.len()
            );
            venv[venv.len() - 1 - *ix].clone()
        }
        Term::Const(name, levels) => eval_const(genv, name, levels),
        Term::Sort(s) => Rc::new(Val::Sort(s.clone())),
        Term::Pi {
            name,
            dom_sort,
            cod_sort,
            dom,
            cod,
        } => Rc::new(Val::Pi {
            name: name.clone(),
            dom_sort: dom_sort.clone(),
            cod_sort: cod_sort.clone(),
            dom: eval(genv, venv, dom),
            cod: Closure::Term(venv.to_vec(), cod.clone()),
        }),
        Term::Lam { name, dom, body } => Rc::new(Val::Lam {
            name: name.clone(),
            dom: eval(genv, venv, dom),
            body: Closure::Term(venv.to_vec(), body.clone()),
        }),
        Term::App(f, a) => {
            let fv = eval(genv, venv, f);
            let av = eval(genv, venv, a);
            apply(genv, fv, av)
        }
        Term::Sigma {
            name,
            fst_sort,
            snd_sort,
            fst,
            snd,
        } => Rc::new(Val::Sigma {
            name: name.clone(),
            fst_sort: fst_sort.clone(),
            snd_sort: snd_sort.clone(),
            fst: eval(genv, venv, fst),
            snd: Closure::Term(venv.to_vec(), snd.clone()),
        }),
        Term::Pair { fst, snd, sigma_ty } => Rc::new(Val::Pair {
            fst: eval(genv, venv, fst),
            snd: eval(genv, venv, snd),
            sigma_ty: eval(genv, venv, sigma_ty),
        }),
        Term::Fst(p) => {
            let pv = eval(genv, venv, p);
            proj_fst(pv)
        }
        Term::Snd(p) => {
            let pv = eval(genv, venv, p);
            proj_snd(pv)
        }
        Term::UnitS => Rc::new(Val::UnitS),
        Term::TtS => Rc::new(Val::TtS),
        Term::EmptyS => Rc::new(Val::EmptyS),
        Term::Exfalso { target_ty, proof } => Val::neu(Neutral::Exfalso {
            target_ty: eval(genv, venv, target_ty),
            proof: eval(genv, venv, proof),
        }),
        Term::ObsEq {
            ty_sort,
            ty,
            lhs,
            rhs,
        } => {
            let ty_v = eval(genv, venv, ty);
            let lhs_v = eval(genv, venv, lhs);
            let rhs_v = eval(genv, venv, rhs);
            eval_obs_eq(genv, ty_sort, ty_v, lhs_v, rhs_v)
        }
        Term::Refl { ty_sort, ty, val } => Val::neu(Neutral::Refl {
            ty_sort: ty_sort.clone(),
            ty: eval(genv, venv, ty),
            val: eval(genv, venv, val),
        }),
        Term::SubstS {
            ty_sort,
            ty,
            motive,
            lhs,
            rhs,
            eq,
            proof,
        } => Val::neu(Neutral::SubstS {
            ty_sort: ty_sort.clone(),
            ty: eval(genv, venv, ty),
            motive: eval(genv, venv, motive),
            lhs: eval(genv, venv, lhs),
            rhs: eval(genv, venv, rhs),
            eq: eval(genv, venv, eq),
            proof: eval(genv, venv, proof),
        }),
        Term::Cast {
            level,
            from,
            to,
            eq,
            val,
        } => {
            let from_v = eval(genv, venv, from);
            let to_v = eval(genv, venv, to);
            let eq_v = eval(genv, venv, eq);
            let val_v = eval(genv, venv, val);
            eval_cast(genv, level, from_v, to_v, eq_v, val_v)
        }
        Term::CastRefl {
            level,
            ty,
            eq,
            val,
        } => Val::neu(Neutral::CastRefl {
            level: level.clone(),
            ty: eval(genv, venv, ty),
            eq: eval(genv, venv, eq),
            val: eval(genv, venv, val),
        }),
        Term::Quot {
            level,
            ty,
            rel,
            equiv,
        } => Rc::new(Val::Quot {
            level: level.clone(),
            ty: eval(genv, venv, ty),
            rel: eval(genv, venv, rel),
            equiv: eval(genv, venv, equiv),
        }),
        Term::QuotMk {
            level,
            ty,
            rel,
            equiv,
            val,
        } => Rc::new(Val::QuotMk {
            level: level.clone(),
            ty: eval(genv, venv, ty),
            rel: eval(genv, venv, rel),
            equiv: eval(genv, venv, equiv),
            val: eval(genv, venv, val),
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
        } => {
            let ty_v = eval(genv, venv, ty);
            let rel_v = eval(genv, venv, rel);
            let equiv_v = eval(genv, venv, equiv);
            let motive_v = eval(genv, venv, motive);
            let on_mk_v = eval(genv, venv, on_mk);
            let resp_v = eval(genv, venv, resp);
            let scrut_v = eval(genv, venv, scrut);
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
            )
        }
        Term::IndRec {
            ind_name,
            levels,
            motive_sort,
            params,
            motive,
            branches,
            scrut,
        } => {
            let param_vs: Vec<Rc<Val>> = params.iter().map(|p| eval(genv, venv, p)).collect();
            let motive_v = eval(genv, venv, motive);
            let branch_vs: Vec<Rc<Val>> = branches.iter().map(|b| eval(genv, venv, b)).collect();
            let scrut_v = eval(genv, venv, scrut);
            eval_ind_rec(
                genv,
                ind_name,
                levels,
                motive_sort,
                param_vs,
                motive_v,
                branch_vs,
                scrut_v,
            )
        }
    }
}

fn eval_const(genv: &Environment, name: &str, levels: &[Rc<Level>]) -> Rc<Val> {
    match genv.get(name) {
        Some(DeclEntry::Def {
            univ_params,
            body,
            is_theorem,
            ..
        }) => {
            if *is_theorem {
                // Theorems inhabit `SProp` — keep opaque (zero-cost proof irrelevance!)
                Val::neu(Neutral::Const(name.to_string(), levels.to_vec()))
            } else {
                let lmap: BTreeMap<String, Rc<Level>> = univ_params
                    .iter()
                    .cloned()
                    .zip(levels.iter().cloned())
                    .collect();
                let inst = body.subst_levels(&lmap);
                eval(genv, &[], &inst)
            }
        }
        Some(DeclEntry::Inductive(ind)) => {
            if ind.params.is_empty() {
                Rc::new(Val::Ind {
                    name: ind.name.clone(),
                    levels: levels.to_vec(),
                    params: Vec::new(),
                })
            } else {
                Rc::new(Val::PartialInd {
                    name: ind.name.clone(),
                    levels: levels.to_vec(),
                    arity: ind.params.len(),
                    args: Vec::new(),
                })
            }
        }
        Some(DeclEntry::Ctor {
            ind_name,
            ctor_idx,
            ..
        }) => {
            if let Some(ind) = genv.get_inductive(ind_name) {
                let n_params = ind.params.len();
                let n_fields = ind.ctors[*ctor_idx].fields.len();
                let total = n_params + n_fields;
                if total == 0 {
                    Rc::new(Val::Ctor {
                        ind_name: ind_name.clone(),
                        ctor_idx: *ctor_idx,
                        levels: levels.to_vec(),
                        params: Vec::new(),
                        fields: Vec::new(),
                    })
                } else {
                    Rc::new(Val::PartialCtor {
                        ind_name: ind_name.clone(),
                        ctor_idx: *ctor_idx,
                        levels: levels.to_vec(),
                        n_params,
                        total_arity: total,
                        args: Vec::new(),
                    })
                }
            } else {
                Val::neu(Neutral::Const(name.to_string(), levels.to_vec()))
            }
        }
        _ => Val::neu(Neutral::Const(name.to_string(), levels.to_vec())),
    }
}

pub fn apply_closure(genv: &Environment, cl: &Closure, arg: Rc<Val>) -> Rc<Val> {
    match cl {
        Closure::Term(env, body) => {
            let mut next = env.clone();
            next.push(arg);
            eval(genv, &next, body)
        }
        Closure::Const(v) => v.clone(),
        Closure::ObsEqPi {
            cod_sort,
            cod,
            lhs,
            rhs,
        } => {
            let cod_x = apply_closure(genv, cod, arg.clone());
            let lx = apply(genv, lhs.clone(), arg.clone());
            let rx = apply(genv, rhs.clone(), arg);
            eval_obs_eq(genv, cod_sort, cod_x, lx, rx)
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
        } => {
            if *snd_sort == Sort::SProp {
                return Rc::new(Val::UnitS);
            }
            let Sort::Type(snd_lvl) = snd_sort else {
                unreachable!()
            };
            let b_lhs = apply_closure(genv, cod, lhs1.clone());
            let b_rhs = apply_closure(genv, cod, rhs1.clone());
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
            let casted = eval_cast(genv, snd_lvl, b_lhs, b_rhs.clone(), cong_e, lhs2.clone());
            eval_obs_eq(genv, snd_sort, b_rhs, casted, rhs2.clone())
        }
        Closure::ObsEqTypePiOuter {
            dom_level,
            cod_sort,
            dom1,
            cod1,
            dom2,
            cod2,
        } => Rc::new(Val::Pi {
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
        }),
        Closure::ObsEqTypePiInner {
            dom_level,
            cod_sort,
            dom1,
            cod1,
            dom2,
            cod2,
            eq_dom,
        } => {
            let x1 = eval_cast(genv, dom_level, dom2.clone(), dom1.clone(), eq_dom.clone(), arg.clone());
            let c1 = apply_closure(genv, cod1, x1);
            let c2 = apply_closure(genv, cod2, arg);
            eval_obs_eq(
                genv,
                &cod_sort.sort_of(),
                Rc::new(Val::Sort(cod_sort.clone())),
                c1,
                c2,
            )
        }
        Closure::ObsEqTypeSigmaOuter {
            fst_level,
            snd_sort,
            fst1,
            snd1,
            fst2,
            snd2,
        } => Rc::new(Val::Pi {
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
        }),
        Closure::ObsEqTypeSigmaInner {
            fst_level,
            snd_sort,
            fst1,
            snd1,
            fst2,
            snd2,
            eq_fst,
        } => {
            let x2 = eval_cast(genv, fst_level, fst1.clone(), fst2.clone(), eq_fst.clone(), arg.clone());
            let s1 = apply_closure(genv, snd1, arg);
            let s2 = apply_closure(genv, snd2, x2);
            eval_obs_eq(
                genv,
                &snd_sort.sort_of(),
                Rc::new(Val::Sort(snd_sort.clone())),
                s1,
                s2,
            )
        }
        Closure::ObsEqTypeQuotOuter {
            level,
            ty1,
            rel1,
            ty2,
            rel2,
        } => Rc::new(Val::Pi {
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
        }),
        Closure::ObsEqTypeQuotX {
            level,
            ty1,
            rel1,
            ty2,
            rel2,
            eq_ty,
        } => Rc::new(Val::Pi {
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
        }),
        Closure::ObsEqTypeQuotY {
            level,
            ty1,
            rel1,
            ty2,
            rel2,
            eq_ty,
            x,
        } => {
            let lhs = apply(genv, apply(genv, rel1.clone(), x.clone()), arg.clone());
            let x2 = eval_cast(genv, level, ty1.clone(), ty2.clone(), eq_ty.clone(), x.clone());
            let y2 = eval_cast(genv, level, ty1.clone(), ty2.clone(), eq_ty.clone(), arg);
            let rhs = apply(genv, apply(genv, rel2.clone(), x2), y2);
            eval_obs_eq(genv, &Sort::type0(), Rc::new(Val::Sort(Sort::SProp)), lhs, rhs)
        }
        Closure::ObsEqTypePiSPropOuter {
            cod_sort,
            cod1,
            dom2,
            cod2,
        } => Rc::new(Val::Pi {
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
        }),
        Closure::ObsEqTypePiSPropInner {
            cod_sort,
            cod1,
            cod2,
            eq_dom,
        } => {
            let x1 = apply(genv, proj_fst(eq_dom.clone()), arg.clone());
            let c1 = apply_closure(genv, cod1, x1);
            let c2 = apply_closure(genv, cod2, arg);
            eval_obs_eq(
                genv,
                &cod_sort.sort_of(),
                Rc::new(Val::Sort(cod_sort.clone())),
                c1,
                c2,
            )
        }
        Closure::ObsEqTypeSigmaSPropOuter {
            snd_sort,
            fst1,
            snd1,
            snd2,
        } => Rc::new(Val::Pi {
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
        }),
        Closure::ObsEqTypeSigmaSPropInner {
            snd_sort,
            snd1,
            snd2,
            eq_fst,
        } => {
            let x2 = apply(genv, proj_fst(eq_fst.clone()), arg.clone());
            let s1 = apply_closure(genv, snd1, arg);
            let s2 = apply_closure(genv, snd2, x2);
            eval_obs_eq(
                genv,
                &snd_sort.sort_of(),
                Rc::new(Val::Sort(snd_sort.clone())),
                s1,
                s2,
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
            let eq_dom = proj_fst(eq.clone());
            let eq_cod_fn = proj_snd(eq.clone());
            let x1 = eval_cast(genv, dom_level, dom2.clone(), dom1.clone(), eq_dom, arg.clone());
            let c1 = apply_closure(genv, cod1, x1.clone());
            let c2 = apply_closure(genv, cod2, arg.clone());
            let eq_cod = apply(genv, eq_cod_fn, arg);
            let fx = apply(genv, fun.clone(), x1);
            eval_cast(genv, cod_level, c1, c2, eq_cod, fx)
        }
        Closure::CastPiSProp {
            cod_level,
            cod1,
            cod2,
            eq,
            fun,
        } => {
            let eq_dom = proj_fst(eq.clone());
            let eq_cod_fn = proj_snd(eq.clone());
            let x1 = apply(genv, proj_fst(eq_dom), arg.clone());
            let c1 = apply_closure(genv, cod1, x1.clone());
            let c2 = apply_closure(genv, cod2, arg.clone());
            let eq_cod = apply(genv, eq_cod_fn, arg);
            let fx = apply(genv, fun.clone(), x1);
            eval_cast(genv, cod_level, c1, c2, eq_cod, fx)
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
            let next_fn = apply(genv, field_fn.clone(), arg.clone());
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
                )
            } else {
                let mut next_env = dom_env.clone();
                next_env.push(arg);
                let (next_name, next_dom_t) = &remaining_doms[0];
                let next_dom_v = eval(genv, &next_env, next_dom_t);
                Rc::new(Val::Lam {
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
                })
            }
        }
        Closure::UnpackTupleEval {
            prefix_env,
            arity,
            body,
        } => {
            let mut env = prefix_env.clone();
            let unpacked = unpack_left_tuple(arg, *arity);
            env.extend(unpacked);
            eval(genv, &env, body)
        }
        Closure::CongMotive {
            cod_sort,
            cod_ty,
            fun_lhs,
            fun,
        } => {
            let fz = apply_closure(genv, fun, arg);
            eval_obs_eq(genv, cod_sort, cod_ty.clone(), fun_lhs.clone(), fz)
        }
    }
}

/// Pack values `[v_0, ..., v_{n-1}]` into a left-associated nested Pair `((v_0, v_1), ...)`.
fn pack_left_tuple(vals: &[Rc<Val>], sigma_types: &[Rc<Val>]) -> Rc<Val> {
    assert!(!vals.is_empty());
    let mut acc = vals[0].clone();
    for i in 1..vals.len() {
        acc = Rc::new(Val::Pair {
            fst: acc,
            snd: vals[i].clone(),
            sigma_ty: sigma_types[i].clone(),
        });
    }
    acc
}

/// Unpack a left-associated nested Pair of length `arity` back into `[v_0, ..., v_{arity-1}]`.
fn unpack_left_tuple(val: Rc<Val>, arity: usize) -> Vec<Rc<Val>> {
    if arity == 0 {
        return Vec::new();
    }
    if arity == 1 {
        return vec![val];
    }
    let mut out = Vec::with_capacity(arity);
    let mut cur = val;
    for _ in (1..arity).rev() {
        out.push(proj_snd(cur.clone()));
        cur = proj_fst(cur);
    }
    out.push(cur);
    out.reverse();
    out
}

/// Compute intermediate packed Sigma types `[T_0, Σ T_0 T_1, ...]` for `pack_left_tuple`.
fn pack_telescope_stages(
    genv: &Environment,
    prefix_env: &[Rc<Val>],
    specs: &[(String, Sort, Rc<Term>)],
) -> (Vec<Sort>, Vec<Rc<Val>>) {
    let mut sorts = Vec::with_capacity(specs.len());
    let mut tys = Vec::with_capacity(specs.len());
    let mut cur_sort = specs[0].1.clone();
    let mut cur_ty = eval(genv, prefix_env, &specs[0].2);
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
    (sorts, tys)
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

pub fn apply(genv: &Environment, f: Rc<Val>, a: Rc<Val>) -> Rc<Val> {
    match f.as_ref() {
        Val::Lam { body, .. } => apply_closure(genv, body, a),
        Val::PartialInd {
            name,
            levels,
            arity,
            args,
        } => {
            let mut next = args.clone();
            next.push(a);
            if next.len() == *arity {
                Rc::new(Val::Ind {
                    name: name.clone(),
                    levels: levels.clone(),
                    params: next,
                })
            } else {
                Rc::new(Val::PartialInd {
                    name: name.clone(),
                    levels: levels.clone(),
                    arity: *arity,
                    args: next,
                })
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
            let mut next = args.clone();
            next.push(a);
            if next.len() == *total_arity {
                let params = next[..*n_params].to_vec();
                let fields = next[*n_params..].to_vec();
                Rc::new(Val::Ctor {
                    ind_name: ind_name.clone(),
                    ctor_idx: *ctor_idx,
                    levels: levels.clone(),
                    params,
                    fields,
                })
            } else {
                Rc::new(Val::PartialCtor {
                    ind_name: ind_name.clone(),
                    ctor_idx: *ctor_idx,
                    levels: levels.clone(),
                    n_params: *n_params,
                    total_arity: *total_arity,
                    args: next,
                })
            }
        }
        Val::Neutral(n) => Val::neu(Neutral::App(n.clone(), a)),
        _ => panic!("NbE apply to non-function value: {f:?}"),
    }
}

pub fn proj_fst(v: Rc<Val>) -> Rc<Val> {
    match v.as_ref() {
        Val::Pair { fst, .. } => fst.clone(),
        Val::Neutral(n) => Val::neu(Neutral::Fst(n.clone())),
        _ => panic!("NbE fst of non-pair value: {v:?}"),
    }
}

pub fn proj_snd(v: Rc<Val>) -> Rc<Val> {
    match v.as_ref() {
        Val::Pair { snd, .. } => snd.clone(),
        Val::Neutral(n) => Val::neu(Neutral::Snd(n.clone())),
        _ => panic!("NbE snd of non-pair value: {v:?}"),
    }
}

/// OTT Structural Evaluation of Observational Equality `lhs ~[ty] rhs : SProp`.
pub fn eval_obs_eq(
    genv: &Environment,
    ty_sort: &Sort,
    ty: Rc<Val>,
    lhs: Rc<Val>,
    rhs: Rc<Val>,
) -> Rc<Val> {
    // 1. Elements of any `SProp` are trivially observationally equal!
    if ty_sort.is_sprop() {
        return Rc::new(Val::UnitS);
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
            Val::and_s(fwd, bwd)
        }

        // 3. Function extensionality (`funext`): `f ~[Π x:A. B] g  ≡  ∀ x:A, f x ~[B x] g x`
        Val::Pi {
            name,
            dom_sort,
            cod_sort,
            dom,
            cod,
        } => Rc::new(Val::Pi {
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
        }),

        // 4. Pair equality on `Σ x:A. B`
        Val::Sigma {
            fst_sort,
            snd_sort,
            fst,
            snd,
            ..
        } => {
            let lhs1 = proj_fst(lhs.clone());
            let rhs1 = proj_fst(rhs.clone());
            let lhs2 = proj_snd(lhs);
            let rhs2 = proj_snd(rhs);
            let eq1 = eval_obs_eq(genv, fst_sort, fst.clone(), lhs1.clone(), rhs1.clone());
            Rc::new(Val::Sigma {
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
            })
        }

        // 5. Native Quotient equality: `⟦a⟧ ~[Quot A R] ⟦b⟧  ≡  R a b`
        Val::Quot { rel, .. } => {
            if let (Val::QuotMk { val: a, .. }, Val::QuotMk { val: b, .. }) =
                (lhs.as_ref(), rhs.as_ref())
            {
                apply(genv, apply(genv, rel.clone(), a.clone()), b.clone())
            } else {
                Val::neu(Neutral::ObsEq {
                    ty_sort: ty_sort.clone(),
                    ty,
                    lhs,
                    rhs,
                })
            }
        }

        // 6. Inductive constructor equality (injectivity + disjointness)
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
                        return Rc::new(Val::EmptyS);
                    }
                    if let Some(ind) = genv.get_inductive(name) {
                        let ctor = &ind.ctors[*ci];
                        if ctor.fields.is_empty() {
                            return Rc::new(Val::UnitS);
                        }
                        let lmap: BTreeMap<String, Rc<Level>> = ind
                            .univ_params
                            .iter()
                            .cloned()
                            .zip(levels.iter().cloned())
                            .collect();
                        // Pack constructor fields into a dependent Sigma telescope so dependent fields
                        // (e.g. `W.sup (a : A) (f : B a → W A B)`) get exact cast-mediated equality!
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
                        let (sorts, stages) = pack_telescope_stages(genv, params, &specs);
                        let pack_sort = sorts.last().unwrap();
                        let pack_ty = stages.last().unwrap().clone();
                        let lhs_pack = pack_left_tuple(f1, &stages);
                        let rhs_pack = pack_left_tuple(f2, &stages);
                        return eval_obs_eq(genv, pack_sort, pack_ty, lhs_pack, rhs_pack);
                    }
                }
            }
            Val::neu(Neutral::ObsEq {
                ty_sort: ty_sort.clone(),
                ty,
                lhs,
                rhs,
            })
        }

        // 7. Structural equality on `Type u`
        Val::Sort(Sort::Type(u)) => eval_obs_eq_type(genv, u, lhs, rhs),

        // 8. Stuck on neutral type
        _ => Val::neu(Neutral::ObsEq {
            ty_sort: ty_sort.clone(),
            ty,
            lhs,
            rhs,
        }),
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
) -> Rc<Val> {
    match (lhs.as_ref(), rhs.as_ref()) {
        (Val::Sort(s1), Val::Sort(s2)) => {
            if s1 == s2 {
                Rc::new(Val::UnitS)
            } else {
                Rc::new(Val::EmptyS)
            }
        }
        (Val::UnitS, Val::UnitS) | (Val::EmptyS, Val::EmptyS) => Rc::new(Val::UnitS),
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
                return Rc::new(Val::EmptyS);
            };
            match ds {
                Sort::SProp => {
                    let eq_dom = eval_obs_eq(
                        genv,
                        &Sort::type0(),
                        Rc::new(Val::Sort(Sort::SProp)),
                        dom2.clone(),
                        dom1.clone(),
                    );
                    Rc::new(Val::Sigma {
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
                    })
                }
                Sort::Type(dom_lvl) => {
                    let eq_dom = eval_obs_eq(
                        genv,
                        &Sort::Type(Level::succ(dom_lvl.clone())),
                        Rc::new(Val::Sort(Sort::Type(dom_lvl.clone()))),
                        dom2.clone(),
                        dom1.clone(),
                    );
                    Rc::new(Val::Sigma {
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
                    })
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
                return Rc::new(Val::EmptyS);
            };
            match fs {
                Sort::SProp => {
                    let eq_fst = eval_obs_eq(
                        genv,
                        &Sort::type0(),
                        Rc::new(Val::Sort(Sort::SProp)),
                        fst1.clone(),
                        fst2.clone(),
                    );
                    Rc::new(Val::Sigma {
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
                    })
                }
                Sort::Type(fst_lvl) => {
                    let eq_fst = eval_obs_eq(
                        genv,
                        &Sort::Type(Level::succ(fst_lvl.clone())),
                        Rc::new(Val::Sort(Sort::Type(fst_lvl.clone()))),
                        fst1.clone(),
                        fst2.clone(),
                    );
                    Rc::new(Val::Sigma {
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
                    })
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
            let eq_ty = eval_obs_eq(
                genv,
                &Sort::Type(Level::succ(ql.clone())),
                Rc::new(Val::Sort(Sort::Type(ql.clone()))),
                ty1.clone(),
                ty2.clone(),
            );
            Rc::new(Val::Sigma {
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
            })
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
            if n1 != n2 || ls1 != ls2 {
                return Rc::new(Val::EmptyS);
            }
            if p1.is_empty() {
                return Rc::new(Val::UnitS);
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
                let (sorts, stages) = pack_telescope_stages(genv, &[], &specs);
                let pack_sort = sorts.last().unwrap();
                let pack_ty = stages.last().unwrap().clone();
                let lhs_pack = pack_left_tuple(p1, &stages);
                let rhs_pack = pack_left_tuple(p2, &stages);
                return eval_obs_eq(genv, pack_sort, pack_ty, lhs_pack, rhs_pack);
            }
            Rc::new(Val::UnitS)
        }
        // Any neutral side stays neutral
        (Val::Neutral(_), _) | (_, Val::Neutral(_)) => Val::neu(Neutral::ObsEq {
            ty_sort: Sort::Type(Level::succ(level.clone())),
            ty: Rc::new(Val::Sort(Sort::Type(level.clone()))),
            lhs,
            rhs,
        }),
        // Distinct canonical type formers are disjoint (`⊥_s`)
        _ => Rc::new(Val::EmptyS),
    }
}

/// OTT Type-Directed `cast`: computes purely on the structure of `from` and `to`, never inspecting `eq`!
pub fn eval_cast(
    genv: &Environment,
    level: &Rc<Level>,
    from: Rc<Val>,
    to: Rc<Val>,
    eq: Rc<Val>,
    val: Rc<Val>,
) -> Rc<Val> {
    match (from.as_ref(), to.as_ref()) {
        // Sorts cast as identity
        (Val::Sort(s1), Val::Sort(s2)) if s1 == s2 => val,

        // Parameterless inductives (e.g. Nat, Bool, Unit) cast directly as identity!
        (
            Val::Ind {
                name: n1,
                params: p1,
                ..
            },
            Val::Ind {
                name: n2,
                params: p2,
                ..
            },
        ) if n1 == n2 && p1.is_empty() && p2.is_empty() => val,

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
            if let Val::Ctor {
                ind_name,
                ctor_idx,
                fields,
                ..
            } = val.as_ref()
            {
                if ind_name == n1 {
                    if let Some(ind) = genv.get_inductive(n1) {
                        let ctor = &ind.ctors[*ctor_idx];
                        let lmap: BTreeMap<String, Rc<Level>> = ind
                            .univ_params
                            .iter()
                            .cloned()
                            .zip(ls1.iter().cloned())
                            .collect();

                        // Start with the packed parameter telescope `[param_0, ..., param_{m-1}]`
                        // and `cur_eq : pack(p1) ~[Sig_params] pack(p2)` (which IS `eq`!).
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
                        let (mut stage_sorts, mut stage_tys) =
                            pack_telescope_stages(genv, &[], &specs);
                        let mut pack1 = pack_left_tuple(p1, &stage_tys);
                        let mut pack2 = pack_left_tuple(p2, &stage_tys);
                        let mut cur_eq = eq;

                        let mut new_fields = Vec::with_capacity(fields.len());
                        let mut env1 = p1.clone();
                        let mut env2 = p2.clone();

                        for (i, field) in ctor.fields.iter().enumerate() {
                            let fty_t = field.ty.subst_levels(&lmap);
                            let fty1 = eval(genv, &env1, &fty_t);
                            let fty2 = eval(genv, &env2, &fty_t);
                            let fsort = field.sort.subst(&lmap);

                            // Genuine OTT congruence proof `field_eq : fty1 ~[fsort] fty2`
                            // via `SubstS` over the current packed telescope!
                            let pack_sort = stage_sorts.last().unwrap().clone();
                            let pack_ty = stage_tys.last().unwrap().clone();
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
                                    // `field_eq : fty1 ~[SProp] fty2 ≡ (fty1 → fty2) ∧ (fty2 → fty1)`
                                    apply(genv, proj_fst(field_eq), fields[i].clone())
                                }
                                Sort::Type(flvl) => {
                                    eval_cast(genv, flvl, fty1, fty2.clone(), field_eq, fields[i].clone())
                                }
                            };

                            // Extend packed telescope for subsequent dependent fields (e.g. `W.sup`)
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
                                    snd: fields[i].clone(),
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
                                    // `cast fty1 fty2 field_eq fields[i] ~[fty2] new_f` holds by `refl new_f`!
                                    Val::neu(Neutral::Refl {
                                        ty_sort: fsort,
                                        ty: fty2,
                                        val: new_f.clone(),
                                    })
                                };
                                let eq_sig_ty = eval_obs_eq(
                                    genv,
                                    &next_sort,
                                    next_ty,
                                    pack1.clone(),
                                    pack2.clone(),
                                );
                                cur_eq = Rc::new(Val::Pair {
                                    fst: cur_eq,
                                    snd: snd_eq,
                                    sigma_ty: eq_sig_ty,
                                });
                            }

                            env1.push(fields[i].clone());
                            env2.push(new_f.clone());
                            new_fields.push(new_f);
                        }
                        return Rc::new(Val::Ctor {
                            ind_name: ind_name.clone(),
                            ctor_idx: *ctor_idx,
                            levels: ls2.clone(),
                            params: p2.clone(),
                            fields: new_fields,
                        });
                    }
                }
            }
            Val::neu(Neutral::Cast {
                level: level.clone(),
                from,
                to,
                eq,
                val,
            })
        }

        // Functions (`Type → Type`): `cast (Π A B) (Π A' B') e f  ⟶  λ x'. cast ... (f (cast ... x'))`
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
        ) => Rc::new(Val::Lam {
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
        }),

        // Functions (`SProp → Type`): `cast (P → B) (Q → B') e f  ⟶  λ q. cast ... (f (e.1.1 q))`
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
        ) => Rc::new(Val::Lam {
            name: name.clone(),
            dom: dom2.clone(),
            body: Closure::CastPiSProp {
                cod_level: Level::max(cod_lvl1.clone(), cod_lvl2.clone()),
                cod1: Box::new(cod1.clone()),
                cod2: Box::new(cod2.clone()),
                eq,
                fun: val,
            },
        }),

        // Pairs (`Type × Type`): `cast (Σ A B) (Σ A' B') e p  ⟶  (cast A A' e.1 p.1, cast B B' (e.2 p.1) p.2)`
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
            let p1 = proj_fst(val.clone());
            let p2 = proj_snd(val);
            let eq1 = proj_fst(eq.clone());
            let eq2_fn = proj_snd(eq);
            let new_p1 = eval_cast(genv, &fst_lvl, fst1.clone(), fst2.clone(), eq1, p1.clone());
            let b1 = apply_closure(genv, snd1, p1.clone());
            let b2 = apply_closure(genv, snd2, new_p1.clone());
            let eq2 = apply(genv, eq2_fn, p1);
            let new_p2 = eval_cast(genv, &snd_lvl, b1, b2, eq2, p2);
            Rc::new(Val::Pair {
                fst: new_p1,
                snd: new_p2,
                sigma_ty: to,
            })
        }

        // Subtypes (`Type × SProp`, i.e. `{x : A // P x}`):
        // `cast {x:A // P x} {x:B // Q x} e p  ⟶  ⟨cast A B e.1 p.1, (e.2 p.1).1 p.2⟩`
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
            let p1 = proj_fst(val.clone());
            let p2 = proj_snd(val);
            let eq1 = proj_fst(eq.clone());
            let eq2_fn = proj_snd(eq);
            let new_p1 = eval_cast(genv, &fst_lvl, fst1.clone(), fst2.clone(), eq1, p1.clone());
            let eq2 = apply(genv, eq2_fn, p1);
            let new_p2 = apply(genv, proj_fst(eq2), p2);
            Rc::new(Val::Pair {
                fst: new_p1,
                snd: new_p2,
                sigma_ty: to,
            })
        }

        // Pairs (`SProp × Type`):
        // `cast (Σ h:P, B h) (Σ h:Q, B' h) e p  ⟶  ⟨e.1.1 p.1, cast (B p.1) (B' p1') (e.2 p.1) p.2⟩`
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
            let p1 = proj_fst(val.clone());
            let p2 = proj_snd(val);
            let eq1 = proj_fst(eq.clone());
            let eq2_fn = proj_snd(eq);
            let new_p1 = apply(genv, proj_fst(eq1), p1.clone());
            let b1 = apply_closure(genv, snd1, p1.clone());
            let b2 = apply_closure(genv, snd2, new_p1.clone());
            let eq2 = apply(genv, eq2_fn, p1);
            let new_p2 = eval_cast(genv, &snd_lvl, b1, b2, eq2, p2);
            Rc::new(Val::Pair {
                fst: new_p1,
                snd: new_p2,
                sigma_ty: to,
            })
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
                let eq_ty = proj_fst(eq);
                let new_a = eval_cast(genv, &ql, ty1.clone(), ty2.clone(), eq_ty, a.clone());
                return Rc::new(Val::QuotMk {
                    level: ql2.clone(),
                    ty: ty2.clone(),
                    rel: rel2.clone(),
                    equiv: equiv2.clone(),
                    val: new_a,
                });
            }
            Val::neu(Neutral::Cast {
                level: level.clone(),
                from,
                to,
                eq,
                val,
            })
        }

        // Neutral / abstract types remain neutral
        _ => Val::neu(Neutral::Cast {
            level: level.clone(),
            from,
            to,
            eq,
            val,
        }),
    }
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
) -> Rc<Val> {
    match scrut.as_ref() {
        // β-reduction: `Quot.rec P f resp ⟦a⟧ ⟶ f a`
        Val::QuotMk { val, .. } => apply(genv, on_mk, val.clone()),
        Val::Neutral(n) => Val::neu(Neutral::QuotRec {
            level: level.clone(),
            ty,
            rel,
            equiv,
            motive_sort: motive_sort.clone(),
            motive,
            on_mk,
            resp,
            scrut: n.clone(),
        }),
        _ => panic!("NbE QuotRec on non-quotient value: {scrut:?}"),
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
) -> Rc<Val> {
    match scrut.as_ref() {
        // ι-reduction: apply `branches[ctor_idx]` to fields and recursive calls
        Val::Ctor {
            ind_name: cn,
            ctor_idx,
            fields,
            ..
        } if cn == ind_name => {
            let ind = genv
                .get_inductive(ind_name)
                .expect("Inductive missing in env");
            let lmap: BTreeMap<String, Rc<Level>> = ind
                .univ_params
                .iter()
                .cloned()
                .zip(levels.iter().cloned())
                .collect();
            let ctor = &ind.ctors[*ctor_idx];
            let mut acc = branches[*ctor_idx].clone();
            let mut fenv = params.clone();
            for (i, field) in ctor.fields.iter().enumerate() {
                let fv = fields[i].clone();
                acc = apply(genv, acc, fv.clone());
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
                        );
                        acc = apply(genv, acc, ih);
                    }
                    RecShape::Rec(doms) => {
                        // Higher-order IH: `λ (z_1 : D_1) ... (z_k : D_k), eval_ind_rec(..., fv z_1 ... z_k)`
                        let inst_doms: Vec<(String, Rc<Term>)> = doms
                            .iter()
                            .map(|(zn, _, zt)| (zn.clone(), zt.subst_levels(&lmap)))
                            .collect();
                        let (first_name, first_dom_t) = &inst_doms[0];
                        let first_dom_v = eval(genv, &fenv, first_dom_t);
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
                        acc = apply(genv, acc, ih);
                    }
                }
                fenv.push(fv);
            }
            acc
        }
        Val::Neutral(n) => Val::neu(Neutral::IndRec {
            ind_name: ind_name.to_string(),
            levels: levels.to_vec(),
            motive_sort: motive_sort.clone(),
            params,
            motive,
            branches,
            scrut: n.clone(),
        }),
        _ => panic!("NbE IndRec ({ind_name}) on non-constructor value: {scrut:?}"),
    }
}

/// Quote a semantic `Val` back to a core `Term` at de Bruijn level `lvl`.
pub fn quote(genv: &Environment, lvl: Lvl, val: &Val) -> Rc<Term> {
    match val {
        Val::Neutral(n) => quote_neutral(genv, lvl, n),
        Val::Sort(s) => Term::sort(s.clone()),
        Val::Pi {
            name,
            dom_sort,
            cod_sort,
            dom,
            cod,
        } => {
            let dom_t = quote(genv, lvl, dom);
            let cod_v = apply_closure(genv, cod, Val::var(lvl));
            let cod_t = quote(genv, lvl + 1, &cod_v);
            Term::pi(name.clone(), dom_sort.clone(), cod_sort.clone(), dom_t, cod_t)
        }
        Val::Lam { name, dom, body } => {
            let dom_t = quote(genv, lvl, dom);
            let body_v = apply_closure(genv, body, Val::var(lvl));
            let body_t = quote(genv, lvl + 1, &body_v);
            Term::lam(name.clone(), dom_t, body_t)
        }
        Val::Sigma {
            name,
            fst_sort,
            snd_sort,
            fst,
            snd,
        } => {
            let fst_t = quote(genv, lvl, fst);
            let snd_v = apply_closure(genv, snd, Val::var(lvl));
            let snd_t = quote(genv, lvl + 1, &snd_v);
            Term::sigma(
                name.clone(),
                fst_sort.clone(),
                snd_sort.clone(),
                fst_t,
                snd_t,
            )
        }
        Val::Pair { fst, snd, sigma_ty } => Rc::new(Term::Pair {
            fst: quote(genv, lvl, fst),
            snd: quote(genv, lvl, snd),
            sigma_ty: quote(genv, lvl, sigma_ty),
        }),
        Val::UnitS => Rc::new(Term::UnitS),
        Val::TtS => Rc::new(Term::TtS),
        Val::EmptyS => Rc::new(Term::EmptyS),
        Val::Quot {
            level,
            ty,
            rel,
            equiv,
        } => Rc::new(Term::Quot {
            level: level.clone(),
            ty: quote(genv, lvl, ty),
            rel: quote(genv, lvl, rel),
            equiv: quote(genv, lvl, equiv),
        }),
        Val::QuotMk {
            level,
            ty,
            rel,
            equiv,
            val,
        } => Rc::new(Term::QuotMk {
            level: level.clone(),
            ty: quote(genv, lvl, ty),
            rel: quote(genv, lvl, rel),
            equiv: quote(genv, lvl, equiv),
            val: quote(genv, lvl, val),
        }),
        Val::Ind {
            name,
            levels,
            params,
        } => {
            let mut t = Term::cnst(name.clone(), levels.clone());
            for p in params {
                t = Term::app(t, quote(genv, lvl, p));
            }
            t
        }
        Val::PartialInd {
            name, levels, args, ..
        } => {
            let mut t = Term::cnst(name.clone(), levels.clone());
            for a in args {
                t = Term::app(t, quote(genv, lvl, a));
            }
            t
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
                .map(|ind| ind.ctors[*ctor_idx].name.clone())
                .unwrap_or_else(|| format!("{ind_name}.ctor{ctor_idx}"));
            let mut t = Term::cnst(ctor_name, levels.clone());
            for p in params {
                t = Term::app(t, quote(genv, lvl, p));
            }
            for f in fields {
                t = Term::app(t, quote(genv, lvl, f));
            }
            t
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
                .map(|ind| ind.ctors[*ctor_idx].name.clone())
                .unwrap_or_else(|| format!("{ind_name}.ctor{ctor_idx}"));
            let mut t = Term::cnst(ctor_name, levels.clone());
            for a in args {
                t = Term::app(t, quote(genv, lvl, a));
            }
            t
        }
    }
}

fn quote_neutral(genv: &Environment, lvl: Lvl, neu: &Neutral) -> Rc<Term> {
    match neu {
        Neutral::Var(l) => {
            assert!(
                lvl > *l,
                "NbE quote: de Bruijn level {l} out of scope (current lvl {lvl})"
            );
            Term::var(lvl - *l - 1)
        }
        Neutral::Const(n, ls) => Term::cnst(n.clone(), ls.clone()),
        Neutral::App(f, a) => Term::app(quote_neutral(genv, lvl, f), quote(genv, lvl, a)),
        Neutral::Fst(p) => Rc::new(Term::Fst(quote_neutral(genv, lvl, p))),
        Neutral::Snd(p) => Rc::new(Term::Snd(quote_neutral(genv, lvl, p))),
        Neutral::Exfalso { target_ty, proof } => Rc::new(Term::Exfalso {
            target_ty: quote(genv, lvl, target_ty),
            proof: quote(genv, lvl, proof),
        }),
        Neutral::ObsEq {
            ty_sort,
            ty,
            lhs,
            rhs,
        } => Rc::new(Term::ObsEq {
            ty_sort: ty_sort.clone(),
            ty: quote(genv, lvl, ty),
            lhs: quote(genv, lvl, lhs),
            rhs: quote(genv, lvl, rhs),
        }),
        Neutral::Refl { ty_sort, ty, val } => Rc::new(Term::Refl {
            ty_sort: ty_sort.clone(),
            ty: quote(genv, lvl, ty),
            val: quote(genv, lvl, val),
        }),
        Neutral::SubstS {
            ty_sort,
            ty,
            motive,
            lhs,
            rhs,
            eq,
            proof,
        } => Rc::new(Term::SubstS {
            ty_sort: ty_sort.clone(),
            ty: quote(genv, lvl, ty),
            motive: quote(genv, lvl, motive),
            lhs: quote(genv, lvl, lhs),
            rhs: quote(genv, lvl, rhs),
            eq: quote(genv, lvl, eq),
            proof: quote(genv, lvl, proof),
        }),
        Neutral::Cast {
            level,
            from,
            to,
            eq,
            val,
        } => Rc::new(Term::Cast {
            level: level.clone(),
            from: quote(genv, lvl, from),
            to: quote(genv, lvl, to),
            eq: quote(genv, lvl, eq),
            val: quote(genv, lvl, val),
        }),
        Neutral::CastRefl {
            level,
            ty,
            eq,
            val,
        } => Rc::new(Term::CastRefl {
            level: level.clone(),
            ty: quote(genv, lvl, ty),
            eq: quote(genv, lvl, eq),
            val: quote(genv, lvl, val),
        }),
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
        } => Rc::new(Term::QuotRec {
            level: level.clone(),
            ty: quote(genv, lvl, ty),
            rel: quote(genv, lvl, rel),
            equiv: quote(genv, lvl, equiv),
            motive_sort: motive_sort.clone(),
            motive: quote(genv, lvl, motive),
            on_mk: quote(genv, lvl, on_mk),
            resp: quote(genv, lvl, resp),
            scrut: quote_neutral(genv, lvl, scrut),
        }),
        Neutral::IndRec {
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
            params: params.iter().map(|p| quote(genv, lvl, p)).collect(),
            motive: quote(genv, lvl, motive),
            branches: branches.iter().map(|b| quote(genv, lvl, b)).collect(),
            scrut: quote_neutral(genv, lvl, scrut),
        }),
    }
}

/// Determine whether a semantic type `ty` lives in `SProp`.
pub fn is_sprop_type(genv: &Environment, var_types: &[Rc<Val>], ty: &Val) -> bool {
    match ty {
        Val::UnitS | Val::EmptyS => true,
        Val::Pi { cod_sort, .. } => cod_sort.is_sprop(),
        Val::Sigma {
            fst_sort, snd_sort, ..
        } => fst_sort.is_sprop() && snd_sort.is_sprop(),
        Val::Ind { name, .. } => genv
            .get_inductive(name)
            .map(|ind| ind.sort.is_sprop())
            .unwrap_or(false),
        Val::Neutral(n) => neutral_is_sprop_type(genv, var_types, n),
        _ => false,
    }
}

/// Infer the exact semantic type of ANY neutral value `n` in `var_types`.
/// Covers all 13 `Neutral` variants (including `Fst`, `Snd`, `IndRec`, `QuotRec`, `Cast`, and
/// dependent `App` using the REAL argument `a`!).
pub fn infer_neutral_ty(
    genv: &Environment,
    var_types: &[Rc<Val>],
    n: &Neutral,
) -> Option<Rc<Val>> {
    match n {
        Neutral::Var(lvl) => var_types.get(*lvl).cloned(),
        Neutral::Const(name, levels) => {
            let entry = genv.get(name)?;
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
                return None;
            }
            let lmap: BTreeMap<String, Rc<Level>> = univ_params
                .into_iter()
                .zip(levels.iter().cloned())
                .collect();
            Some(eval(genv, &[], &ty.subst_levels(&lmap)))
        }
        Neutral::App(f, a) => {
            let f_ty = infer_neutral_ty(genv, var_types, f)?;
            match f_ty.as_ref() {
                Val::Pi { cod, .. } => Some(apply_closure(genv, cod, a.clone())),
                _ => None,
            }
        }
        Neutral::Fst(p) => {
            let p_ty = infer_neutral_ty(genv, var_types, p)?;
            match p_ty.as_ref() {
                Val::Sigma { fst, .. } => Some(fst.clone()),
                _ => None,
            }
        }
        Neutral::Snd(p) => {
            let p_ty = infer_neutral_ty(genv, var_types, p)?;
            match p_ty.as_ref() {
                Val::Sigma { snd, .. } => {
                    let p1 = Val::neu(Neutral::Fst(p.clone()));
                    Some(apply_closure(genv, snd, p1))
                }
                _ => None,
            }
        }
        Neutral::Exfalso { target_ty, .. } => Some(target_ty.clone()),
        Neutral::ObsEq { .. } => Some(Rc::new(Val::Sort(Sort::SProp))),
        Neutral::Refl { ty_sort, ty, val } => Some(eval_obs_eq(
            genv,
            ty_sort,
            ty.clone(),
            val.clone(),
            val.clone(),
        )),
        Neutral::SubstS { motive, rhs, .. } => Some(apply(genv, motive.clone(), rhs.clone())),
        Neutral::Cast { to, .. } => Some(to.clone()),
        Neutral::CastRefl {
            level,
            ty,
            eq,
            val,
        } => {
            let casted = eval_cast(genv, level, ty.clone(), ty.clone(), eq.clone(), val.clone());
            Some(eval_obs_eq(
                genv,
                &Sort::Type(level.clone()),
                ty.clone(),
                casted,
                val.clone(),
            ))
        }
        Neutral::QuotRec { motive, scrut, .. } | Neutral::IndRec { motive, scrut, .. } => {
            Some(apply(genv, motive.clone(), Rc::new(Val::Neutral(scrut.clone()))))
        }
    }
}

fn neutral_is_sprop_type(genv: &Environment, var_types: &[Rc<Val>], n: &Neutral) -> bool {
    matches!(
        infer_neutral_ty(genv, var_types, n).as_deref(),
        Some(Val::Sort(Sort::SProp))
    )
}

/// Type-directed conversion checking with **definitional `SProp` proof irrelevance** and **η-conversion**.
pub fn conv_typed(
    genv: &Environment,
    lvl: Lvl,
    var_types: &[Rc<Val>],
    ty: &Val,
    v1: &Val,
    v2: &Val,
) -> bool {
    // DEFINITIONAL PROOF IRRELEVANCE: any two inhabitants of an `SProp` are equal!
    if is_sprop_type(genv, var_types, ty) {
        return true;
    }

    match ty {
        // η-conversion for functions
        Val::Pi { dom, cod, .. } => {
            let x = Val::var(lvl);
            let cod_x = apply_closure(genv, cod, x.clone());
            let app1 = apply(genv, Rc::new(v1.clone()), x.clone());
            let app2 = apply(genv, Rc::new(v2.clone()), x);
            let mut next_types = var_types.to_vec();
            next_types.push(dom.clone());
            conv_typed(genv, lvl + 1, &next_types, &cod_x, &app1, &app2)
        }
        // η-conversion for pairs (including subtypes `{x : A // P x}`!)
        Val::Sigma { fst, snd, .. } => {
            let a1 = proj_fst(Rc::new(v1.clone()));
            let a2 = proj_fst(Rc::new(v2.clone()));
            if !conv_typed(genv, lvl, var_types, fst, &a1, &a2) {
                return false;
            }
            let b_ty = apply_closure(genv, snd, a1);
            let b1 = proj_snd(Rc::new(v1.clone()));
            let b2 = proj_snd(Rc::new(v2.clone()));
            conv_typed(genv, lvl, var_types, &b_ty, &b1, &b2)
        }
        _ => conv_val(genv, lvl, var_types, v1, v2, false),
    }
}

/// Check subtyping / cumulativity between two types (`v1 <= v2`).
pub fn conv_subtype(
    genv: &Environment,
    lvl: Lvl,
    var_types: &[Rc<Val>],
    v1: &Val,
    v2: &Val,
) -> bool {
    conv_val(genv, lvl, var_types, v1, v2, true)
}

/// Structural conversion (with optional cumulativity for sorts/Pi codomains).
pub fn conv_val(
    genv: &Environment,
    lvl: Lvl,
    var_types: &[Rc<Val>],
    v1: &Val,
    v2: &Val,
    allow_cumul: bool,
) -> bool {
    match (v1, v2) {
        (Val::Sort(s1), Val::Sort(s2)) => {
            if allow_cumul {
                s1.leq(s2)
            } else {
                s1 == s2
            }
        }
        (Val::UnitS, Val::UnitS) | (Val::TtS, Val::TtS) | (Val::EmptyS, Val::EmptyS) => true,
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
            // `SProp` vs `Type` is strictly disjoint; `Type u` vs `Type v` is governed by
            // conversion/cumulativity on the actual domain & codomain types `d1/d2`, `b1/b2`!
            if ds1.is_sprop() != ds2.is_sprop() || cs1.is_sprop() != cs2.is_sprop() {
                return false;
            }
            if !conv_val(genv, lvl, var_types, d1, d2, false) {
                return false;
            }
            let x = Val::var(lvl);
            let b1 = apply_closure(genv, c1, x.clone());
            let b2 = apply_closure(genv, c2, x);
            let mut next_types = var_types.to_vec();
            next_types.push(d1.clone());
            conv_val(genv, lvl + 1, &next_types, &b1, &b2, allow_cumul)
        }
        (Val::Lam { dom, body: b1, .. }, Val::Lam { body: b2, .. }) => {
            let x = Val::var(lvl);
            let r1 = apply_closure(genv, b1, x.clone());
            let r2 = apply_closure(genv, b2, x);
            let mut next_types = var_types.to_vec();
            next_types.push(dom.clone());
            conv_val(genv, lvl + 1, &next_types, &r1, &r2, false)
        }
        // η on one-sided lambda
        (Val::Lam { dom, body, .. }, other) | (other, Val::Lam { dom, body, .. }) => {
            let x = Val::var(lvl);
            let r1 = apply_closure(genv, body, x.clone());
            let r2 = apply(genv, Rc::new(other.clone()), x);
            let mut next_types = var_types.to_vec();
            next_types.push(dom.clone());
            conv_val(genv, lvl + 1, &next_types, &r1, &r2, false)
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
                return false;
            }
            if !conv_val(genv, lvl, var_types, f1, f2, allow_cumul) {
                return false;
            }
            let x = Val::var(lvl);
            let b1 = apply_closure(genv, s1, x.clone());
            let b2 = apply_closure(genv, s2, x);
            let mut next_types = var_types.to_vec();
            next_types.push(f1.clone());
            conv_val(genv, lvl + 1, &next_types, &b1, &b2, allow_cumul)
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
                if !conv_typed(genv, lvl, var_types, fst, a1, a2) {
                    return false;
                }
                let b_ty = apply_closure(genv, snd, a1.clone());
                conv_typed(genv, lvl, var_types, &b_ty, b1, b2)
            } else {
                conv_val(genv, lvl, var_types, a1, a2, false)
                    && conv_val(genv, lvl, var_types, b1, b2, false)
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
            // Note: `equiv` lives in `SProp`, so it is proof-irrelevant!
            let lvl_ok = if allow_cumul { l1.leq(l2) } else { l1 == l2 };
            lvl_ok
                && conv_val(genv, lvl, var_types, t1, t2, allow_cumul)
                && conv_val(genv, lvl, var_types, r1, r2, false)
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
        ) => {
            conv_val(genv, lvl, var_types, t1, t2, false)
                && conv_val(genv, lvl, var_types, r1, r2, false)
                && conv_typed(genv, lvl, var_types, t1, v1, v2)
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
        ) => n1 == n2 && ls1 == ls2 && conv_ind_params(genv, lvl, var_types, n1, ls1, p1, p2),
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
        ) => n1 == n2 && ls1 == ls2 && conv_ind_params(genv, lvl, var_types, n1, ls1, a1, a2),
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
                return false;
            }
            if !conv_ind_params(genv, lvl, var_types, n1, ls1, p1, p2) {
                return false;
            }
            // Check fields with SProp proof irrelevance for proposition fields!
            if let Some(ind) = genv.get_inductive(n1) {
                let ctor = &ind.ctors[*c1];
                let lmap: BTreeMap<String, Rc<Level>> = ind
                    .univ_params
                    .iter()
                    .cloned()
                    .zip(ls1.iter().cloned())
                    .collect();
                let mut fenv = p1.clone();
                for (i, field) in ctor.fields.iter().enumerate() {
                    if field.sort.subst(&lmap).is_sprop() {
                        // Proof-irrelevant field in a structure/constructor!
                        fenv.push(f1[i].clone());
                        continue;
                    }
                    let fty = eval(genv, &fenv, &field.ty.subst_levels(&lmap));
                    if !conv_typed(genv, lvl, var_types, &fty, &f1[i], &f2[i]) {
                        return false;
                    }
                    fenv.push(f1[i].clone());
                }
                true
            } else {
                f1.iter()
                    .zip(f2.iter())
                    .all(|(a, b)| conv_val(genv, lvl, var_types, a, b, false))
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
                return false;
            }
            let p_len = (*n_params).min(a1.len());
            if !conv_ind_params(genv, lvl, var_types, n1, ls1, &a1[..p_len], &a2[..p_len]) {
                return false;
            }
            if a1.len() <= p_len {
                return true;
            }
            if let Some(ind) = genv.get_inductive(n1) {
                let ctor = &ind.ctors[*c1];
                let lmap: BTreeMap<String, Rc<Level>> = ind
                    .univ_params
                    .iter()
                    .cloned()
                    .zip(ls1.iter().cloned())
                    .collect();
                let mut fenv = a1[..p_len].to_vec();
                for (fi, (x, y)) in a1[p_len..].iter().zip(a2[p_len..].iter()).enumerate() {
                    let field = &ctor.fields[fi];
                    if field.sort.subst(&lmap).is_sprop() {
                        fenv.push(x.clone());
                        continue;
                    }
                    let fty = eval(genv, &fenv, &field.ty.subst_levels(&lmap));
                    if !conv_typed(genv, lvl, var_types, &fty, x, y) {
                        return false;
                    }
                    fenv.push(x.clone());
                }
                true
            } else {
                a1[p_len..]
                    .iter()
                    .zip(a2[p_len..].iter())
                    .all(|(a, b)| conv_val(genv, lvl, var_types, a, b, false))
            }
        }
        (Val::Neutral(n1), Val::Neutral(n2)) => conv_neutral(genv, lvl, var_types, n1, n2),
        _ => false,
    }
}

/// Type-directed comparison of inductive type parameters (respects `SProp` parameter proof irrelevance!).
fn conv_ind_params(
    genv: &Environment,
    lvl: Lvl,
    var_types: &[Rc<Val>],
    ind_name: &str,
    levels: &[Rc<Level>],
    p1: &[Rc<Val>],
    p2: &[Rc<Val>],
) -> bool {
    if p1.len() != p2.len() {
        return false;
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
            let pty = eval(genv, &penv, &param.ty.subst_levels(&lmap));
            if !conv_typed(genv, lvl, var_types, &pty, &p1[i], &p2[i]) {
                return false;
            }
            penv.push(p1[i].clone());
        }
        true
    } else {
        p1.iter()
            .zip(p2.iter())
            .all(|(a, b)| conv_val(genv, lvl, var_types, a, b, false))
    }
}

fn conv_neutral(
    genv: &Environment,
    lvl: Lvl,
    var_types: &[Rc<Val>],
    n1: &Neutral,
    n2: &Neutral,
) -> bool {
    match (n1, n2) {
        (Neutral::Var(l1), Neutral::Var(l2)) => l1 == l2,
        (Neutral::Const(c1, ls1), Neutral::Const(c2, ls2)) => c1 == c2 && ls1 == ls2,
        (Neutral::App(f1, a1), Neutral::App(f2, a2)) => {
            if !conv_neutral(genv, lvl, var_types, f1, f2) {
                return false;
            }
            // Type-directed argument comparison: if the domain is `SProp`, proof irrelevance applies!
            if let Some(f_ty) = infer_neutral_ty(genv, var_types, f1) {
                if let Val::Pi { dom, .. } = f_ty.as_ref() {
                    return conv_typed(genv, lvl, var_types, dom, a1, a2);
                }
            }
            conv_val(genv, lvl, var_types, a1, a2, false)
        }
        (Neutral::Fst(p1), Neutral::Fst(p2)) | (Neutral::Snd(p1), Neutral::Snd(p2)) => {
            conv_neutral(genv, lvl, var_types, p1, p2)
        }
        (
            Neutral::Exfalso { target_ty: t1, .. },
            Neutral::Exfalso { target_ty: t2, .. },
        ) => {
            // Proof of ⊥_s is proof-irrelevant!
            conv_val(genv, lvl, var_types, t1, t2, false)
        }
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
        ) => {
            s1.is_sprop() == s2.is_sprop()
                && conv_val(genv, lvl, var_types, t1, t2, false)
                && conv_typed(genv, lvl, var_types, t1, l1, l2)
                && conv_typed(genv, lvl, var_types, t1, r1, r2)
        }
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
        ) => {
            // `eq` is in `SProp` -> proof-irrelevant!
            l1 == l2
                && conv_val(genv, lvl, var_types, f1, f2, false)
                && conv_val(genv, lvl, var_types, t1, t2, false)
                && conv_typed(genv, lvl, var_types, f1, v1, v2)
        }
        (
            Neutral::QuotRec {
                ty: t1,
                rel: r1,
                motive: m1,
                on_mk: f1,
                scrut: s1,
                ..
            },
            Neutral::QuotRec {
                ty: t2,
                rel: r2,
                motive: m2,
                on_mk: f2,
                scrut: s2,
                ..
            },
        ) => {
            // `equiv` and `resp` are in `SProp` -> proof-irrelevant!
            conv_val(genv, lvl, var_types, t1, t2, false)
                && conv_val(genv, lvl, var_types, r1, r2, false)
                && conv_val(genv, lvl, var_types, m1, m2, false)
                && conv_val(genv, lvl, var_types, f1, f2, false)
                && conv_neutral(genv, lvl, var_types, s1, s2)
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
            if i1 != i2 || ls1 != ls2 || b1.len() != b2.len() {
                return false;
            }
            if ms1.is_sprop() != ms2.is_sprop() {
                return false;
            }
            if !conv_ind_params(genv, lvl, var_types, i1, ls1, p1, p2) {
                return false;
            }
            if !conv_val(genv, lvl, var_types, m1, m2, false)
                || !conv_neutral(genv, lvl, var_types, s1, s2)
            {
                return false;
            }
            // If motive lands in `SProp`, all branches return `SProp` values -> proof-irrelevant!
            if ms1.is_sprop() {
                return true;
            }
            b1.iter()
                .zip(b2.iter())
                .all(|(a, b)| conv_val(genv, lvl, var_types, a, b, false))
        }
        // Strict structural comparison for proof neutrals when compared untyped
        // (under typed conversion `conv_typed`, `is_sprop_type` already short-circuits!).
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
        ) => {
            s1.is_sprop() == s2.is_sprop()
                && conv_val(genv, lvl, var_types, t1, t2, false)
                && conv_typed(genv, lvl, var_types, t1, v1, v2)
        }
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
        ) => {
            s1.is_sprop() == s2.is_sprop()
                && conv_val(genv, lvl, var_types, t1, t2, false)
                && conv_val(genv, lvl, var_types, m1, m2, false)
                && conv_typed(genv, lvl, var_types, t1, l1, l2)
                && conv_typed(genv, lvl, var_types, t1, r1, r2)
        }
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
        ) => {
            l1 == l2
                && conv_val(genv, lvl, var_types, t1, t2, false)
                && conv_typed(genv, lvl, var_types, t1, v1, v2)
        }
        _ => false,
    }
}

/// Normalize a core term completely to normal form.
pub fn normalize(genv: &Environment, term: &Term) -> Rc<Term> {
    let val = eval(genv, &[], term);
    quote(genv, 0, &val)
}
