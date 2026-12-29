use std::collections::{BTreeMap, HashSet};
use std::rc::Rc;

use crate::core::{DeclEntry, Environment, InductiveDecl, RecShape, Term};
use crate::level::{Level, Sort};
use crate::nbe::{self, Closure, Val};

/// Kernel error (represents a soundness or typechecking rejection).
#[derive(Clone, Debug)]
pub struct KernelError(pub String);

impl std::fmt::Display for KernelError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Kernel error: {}", self.0)
    }
}

impl std::error::Error for KernelError {}

/// Local context for bidirectional kernel typechecking.
#[derive(Clone, Default)]
pub struct LocalCtx {
    /// Names of bound variables (outermost first, indexed by de Bruijn level).
    pub names: Vec<String>,
    /// Semantic types of bound variables (outermost first).
    pub types: Vec<Rc<Val>>,
    /// Semantic values of bound variables (`Val::var(lvl)`).
    pub vals: Vec<Rc<Val>>,
}

impl LocalCtx {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn lvl(&self) -> usize {
        self.vals.len()
    }

    pub fn push(&mut self, name: String, ty: Rc<Val>) {
        let lvl = self.vals.len();
        self.names.push(name);
        self.types.push(ty);
        self.vals.push(Val::var(lvl));
    }

    pub fn pop(&mut self) {
        self.names.pop();
        self.types.pop();
        self.vals.pop();
    }
}

/// Check that `term` is a valid type and return its `Sort`.
pub fn check_type(
    genv: &Environment,
    ctx: &mut LocalCtx,
    term: &Term,
) -> Result<Sort, KernelError> {
    let ty = synth(genv, ctx, term)?;
    match ty.as_ref() {
        Val::Sort(s) => Ok(s.clone()),
        _ => Err(KernelError(format!(
            "expected a type (Sort), but `{}` has type `{}`",
            term.pretty(&ctx.names),
            nbe::quote(genv, ctx.lvl(), &ty).pretty(&ctx.names)
        ))),
    }
}

/// Bidirectional type synthesis in the trusted kernel.
pub fn synth(genv: &Environment, ctx: &mut LocalCtx, term: &Term) -> Result<Rc<Val>, KernelError> {
    match term {
        Term::Var(ix) => {
            if *ix < ctx.types.len() {
                Ok(ctx.types[ctx.types.len() - 1 - *ix].clone())
            } else {
                Err(KernelError(format!(
                    "de Bruijn index #{ix} out of scope (ctx len {})",
                    ctx.types.len()
                )))
            }
        }

        Term::Const(name, levels) => {
            let entry = genv
                .get(name)
                .ok_or_else(|| KernelError(format!("unknown constant `{name}`")))?;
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
                return Err(KernelError(format!(
                    "constant `{name}` expects {} universe levels, got {}",
                    univ_params.len(),
                    levels.len()
                )));
            }
            let lmap: BTreeMap<String, Rc<Level>> = univ_params
                .into_iter()
                .zip(levels.iter().cloned())
                .collect();
            let inst_ty = ty.subst_levels(&lmap);
            Ok(nbe::eval(genv, &[], &inst_ty))
        }

        Term::Sort(s) => Ok(Rc::new(Val::Sort(s.sort_of()))),

        Term::Pi {
            name,
            dom_sort,
            cod_sort,
            dom,
            cod,
        } => {
            let actual_ds = check_type(genv, ctx, dom)?;
            if !actual_ds.leq(dom_sort) {
                return Err(KernelError(format!(
                    "Pi domain sort mismatch: expected <= {dom_sort}, got {actual_ds}"
                )));
            }
            let dom_v = nbe::eval(genv, &ctx.vals, dom);
            ctx.push(name.clone(), dom_v);
            let actual_cs = check_type(genv, ctx, cod)?;
            ctx.pop();
            if !actual_cs.leq(cod_sort) {
                return Err(KernelError(format!(
                    "Pi codomain sort mismatch: expected <= {cod_sort}, got {actual_cs}"
                )));
            }
            Ok(Rc::new(Val::Sort(Sort::pi_sort(dom_sort, cod_sort))))
        }

        Term::Lam { name, dom, body } => {
            let dom_sort = check_type(genv, ctx, dom)?;
            let dom_v = nbe::eval(genv, &ctx.vals, dom);
            ctx.push(name.clone(), dom_v.clone());
            let body_ty = synth(genv, ctx, body)?;
            let body_ty_term = nbe::quote(genv, ctx.lvl(), &body_ty);
            let cod_sort = check_type(genv, ctx, &body_ty_term)?;
            ctx.pop();
            Ok(Rc::new(Val::Pi {
                name: name.clone(),
                dom_sort,
                cod_sort,
                dom: dom_v,
                cod: Closure::Term(ctx.vals.clone(), body_ty_term),
            }))
        }

        Term::App(f, a) => {
            let f_ty = synth(genv, ctx, f)?;
            match f_ty.as_ref() {
                Val::Pi { dom, cod, .. } => {
                    check(genv, ctx, a, dom)?;
                    let a_v = nbe::eval(genv, &ctx.vals, a);
                    Ok(nbe::apply_closure(genv, cod, a_v))
                }
                _ => Err(KernelError(format!(
                    "expected function type in application `{} {}`, got `{}`",
                    f.pretty(&ctx.names),
                    a.pretty(&ctx.names),
                    nbe::quote(genv, ctx.lvl(), &f_ty).pretty(&ctx.names)
                ))),
            }
        }

        Term::Sigma {
            name,
            fst_sort,
            snd_sort,
            fst,
            snd,
        } => {
            let actual_fs = check_type(genv, ctx, fst)?;
            if !actual_fs.leq(fst_sort) {
                return Err(KernelError(format!(
                    "Sigma fst sort mismatch: expected <= {fst_sort}, got {actual_fs}"
                )));
            }
            let fst_v = nbe::eval(genv, &ctx.vals, fst);
            ctx.push(name.clone(), fst_v);
            let actual_ss = check_type(genv, ctx, snd)?;
            ctx.pop();
            if !actual_ss.leq(snd_sort) {
                return Err(KernelError(format!(
                    "Sigma snd sort mismatch: expected <= {snd_sort}, got {actual_ss}"
                )));
            }
            Ok(Rc::new(Val::Sort(Sort::sigma_sort(fst_sort, snd_sort))))
        }

        Term::Pair { fst, snd, sigma_ty } => {
            let _ = check_type(genv, ctx, sigma_ty)?;
            let sig_v = nbe::eval(genv, &ctx.vals, sigma_ty);
            match sig_v.as_ref() {
                Val::Sigma {
                    fst: a_ty,
                    snd: b_cl,
                    ..
                } => {
                    check(genv, ctx, fst, a_ty)?;
                    let fst_v = nbe::eval(genv, &ctx.vals, fst);
                    let b_ty = nbe::apply_closure(genv, b_cl, fst_v);
                    check(genv, ctx, snd, &b_ty)?;
                    Ok(sig_v)
                }
                _ => Err(KernelError("Pair annotation is not a Sigma type".to_string())),
            }
        }

        Term::Fst(p) => {
            let p_ty = synth(genv, ctx, p)?;
            match p_ty.as_ref() {
                Val::Sigma { fst, .. } => Ok(fst.clone()),
                _ => Err(KernelError(format!(
                    "expected Sigma type for `.1`, got `{}`",
                    nbe::quote(genv, ctx.lvl(), &p_ty).pretty(&ctx.names)
                ))),
            }
        }

        Term::Snd(p) => {
            let p_ty = synth(genv, ctx, p)?;
            match p_ty.as_ref() {
                Val::Sigma { snd, .. } => {
                    let p_v = nbe::eval(genv, &ctx.vals, p);
                    let p1 = nbe::proj_fst(p_v);
                    Ok(nbe::apply_closure(genv, snd, p1))
                }
                _ => Err(KernelError(format!(
                    "expected Sigma type for `.2`, got `{}`",
                    nbe::quote(genv, ctx.lvl(), &p_ty).pretty(&ctx.names)
                ))),
            }
        }

        Term::UnitS | Term::EmptyS => Ok(Rc::new(Val::Sort(Sort::SProp))),
        Term::TtS => Ok(Rc::new(Val::UnitS)),

        Term::Exfalso { target_ty, proof } => {
            let _ = check_type(genv, ctx, target_ty)?;
            check(genv, ctx, proof, &Val::EmptyS)?;
            Ok(nbe::eval(genv, &ctx.vals, target_ty))
        }

        Term::ObsEq {
            ty_sort,
            ty,
            lhs,
            rhs,
        } => {
            let actual_s = check_type(genv, ctx, ty)?;
            if !actual_s.leq(ty_sort) {
                return Err(KernelError(format!(
                    "ObsEq type sort mismatch: expected <= {ty_sort}, got {actual_s}"
                )));
            }
            let ty_v = nbe::eval(genv, &ctx.vals, ty);
            check(genv, ctx, lhs, &ty_v)?;
            check(genv, ctx, rhs, &ty_v)?;
            Ok(Rc::new(Val::Sort(Sort::SProp)))
        }

        Term::Refl { ty_sort, ty, val } => {
            let actual_s = check_type(genv, ctx, ty)?;
            if !actual_s.leq(ty_sort) {
                return Err(KernelError(format!(
                    "Refl type sort mismatch: expected <= {ty_sort}, got {actual_s}"
                )));
            }
            let ty_v = nbe::eval(genv, &ctx.vals, ty);
            check(genv, ctx, val, &ty_v)?;
            let val_v = nbe::eval(genv, &ctx.vals, val);
            Ok(nbe::eval_obs_eq(genv, ty_sort, ty_v, val_v.clone(), val_v))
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
            let actual_s = check_type(genv, ctx, ty)?;
            if !actual_s.leq(ty_sort) {
                return Err(KernelError("SubstS type sort mismatch".to_string()));
            }
            let ty_v = nbe::eval(genv, &ctx.vals, ty);
            check(genv, ctx, lhs, &ty_v)?;
            check(genv, ctx, rhs, &ty_v)?;

            let motive_ty = Val::Pi {
                name: "_".to_string(),
                dom_sort: ty_sort.clone(),
                cod_sort: Sort::type0(),
                dom: ty_v.clone(),
                cod: Closure::Const(Rc::new(Val::Sort(Sort::SProp))),
            };
            check(genv, ctx, motive, &motive_ty)?;

            let lhs_v = nbe::eval(genv, &ctx.vals, lhs);
            let rhs_v = nbe::eval(genv, &ctx.vals, rhs);
            let eq_ty = nbe::eval_obs_eq(genv, ty_sort, ty_v, lhs_v.clone(), rhs_v.clone());
            check(genv, ctx, eq, &eq_ty)?;

            let motive_v = nbe::eval(genv, &ctx.vals, motive);
            let p_lhs = nbe::apply(genv, motive_v.clone(), lhs_v);
            check(genv, ctx, proof, &p_lhs)?;

            Ok(nbe::apply(genv, motive_v, rhs_v))
        }

        Term::Cast {
            level,
            from,
            to,
            eq,
            val,
        } => {
            let sort_u = Sort::Type(level.clone());
            let from_s = check_type(genv, ctx, from)?;
            let to_s = check_type(genv, ctx, to)?;
            if !from_s.leq(&sort_u) || !to_s.leq(&sort_u) {
                return Err(KernelError(format!(
                    "Cast types must inhabit <= {sort_u}, got {from_s} and {to_s}"
                )));
            }
            let from_v = nbe::eval(genv, &ctx.vals, from);
            let to_v = nbe::eval(genv, &ctx.vals, to);
            let eq_ty = nbe::eval_obs_eq(
                genv,
                &Sort::Type(Level::succ(level.clone())),
                Rc::new(Val::Sort(sort_u)),
                from_v.clone(),
                to_v.clone(),
            );
            check(genv, ctx, eq, &eq_ty)?;
            check(genv, ctx, val, &from_v)?;
            Ok(to_v)
        }

        Term::CastRefl {
            level,
            ty,
            eq,
            val,
        } => {
            let sort_u = Sort::Type(level.clone());
            let ty_s = check_type(genv, ctx, ty)?;
            if !ty_s.leq(&sort_u) {
                return Err(KernelError("CastRefl type sort mismatch".to_string()));
            }
            let ty_v = nbe::eval(genv, &ctx.vals, ty);
            let eq_ty = nbe::eval_obs_eq(
                genv,
                &Sort::Type(Level::succ(level.clone())),
                Rc::new(Val::Sort(sort_u.clone())),
                ty_v.clone(),
                ty_v.clone(),
            );
            check(genv, ctx, eq, &eq_ty)?;
            check(genv, ctx, val, &ty_v)?;
            let eq_v = nbe::eval(genv, &ctx.vals, eq);
            let val_v = nbe::eval(genv, &ctx.vals, val);
            let casted = nbe::eval_cast(genv, level, ty_v.clone(), ty_v.clone(), eq_v, val_v.clone());
            Ok(nbe::eval_obs_eq(genv, &sort_u, ty_v, casted, val_v))
        }

        Term::Quot {
            level,
            ty,
            rel,
            equiv,
        } => {
            check_quot_parts(genv, ctx, level, ty, rel, equiv)?;
            Ok(Rc::new(Val::Sort(Sort::Type(level.clone()))))
        }

        Term::QuotMk {
            level,
            ty,
            rel,
            equiv,
            val,
        } => {
            let (ty_v, rel_v, equiv_v) = check_quot_parts(genv, ctx, level, ty, rel, equiv)?;
            check(genv, ctx, val, &ty_v)?;
            Ok(Rc::new(Val::Quot {
                level: level.clone(),
                ty: ty_v,
                rel: rel_v,
                equiv: equiv_v,
            }))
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
            let (ty_v, rel_v, equiv_v) = check_quot_parts(genv, ctx, level, ty, rel, equiv)?;
            let quot_ty = Rc::new(Val::Quot {
                level: level.clone(),
                ty: ty_v.clone(),
                rel: rel_v.clone(),
                equiv: equiv_v.clone(),
            });

            // motive : Quot A R → Sort(motive_sort)
            let motive_ty = Val::Pi {
                name: "_".to_string(),
                dom_sort: Sort::Type(level.clone()),
                cod_sort: motive_sort.sort_of(),
                dom: quot_ty.clone(),
                cod: Closure::Const(Rc::new(Val::Sort(motive_sort.clone()))),
            };
            check(genv, ctx, motive, &motive_ty)?;
            let motive_v = nbe::eval(genv, &ctx.vals, motive);

            // on_mk : Π (a : A), motive ⟦a⟧
            let quot_mk_term = Rc::new(Term::QuotMk {
                level: level.clone(),
                ty: ty.shift(1, 0),
                rel: rel.shift(1, 0),
                equiv: equiv.shift(1, 0),
                val: Term::var(0),
            });
            let on_mk_cod = Term::app(motive.shift(1, 0), quot_mk_term);
            let on_mk_ty = Val::Pi {
                name: "a".to_string(),
                dom_sort: Sort::Type(level.clone()),
                cod_sort: motive_sort.clone(),
                dom: ty_v.clone(),
                cod: Closure::Term(ctx.vals.clone(), on_mk_cod),
            };
            check(genv, ctx, on_mk, &on_mk_ty)?;

            // resp : ∀ (a b : A) (r : R a b), transport motive r (on_mk a) ~[motive ⟦b⟧] on_mk b
            // Note: when motive_sort == SProp, `resp` is trivially satisfied (any two proofs in motive ⟦b⟧ are ~),
            // and when motive is non-dependent `B : Type v`, `cast B B _ (on_mk a)` reduces to `on_mk a`!
            let resp_ty_term = build_quot_resp_type(level, ty, rel, equiv, motive_sort, motive, on_mk);
            let resp_ty_val = nbe::eval(genv, &ctx.vals, &resp_ty_term);
            check(genv, ctx, resp, &resp_ty_val)?;

            check(genv, ctx, scrut, &quot_ty)?;
            let scrut_v = nbe::eval(genv, &ctx.vals, scrut);
            Ok(nbe::apply(genv, motive_v, scrut_v))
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
            let ind = genv
                .get_inductive(ind_name)
                .ok_or_else(|| KernelError(format!("unknown inductive `{ind_name}`")))?;

            if ind.univ_params.len() != levels.len() {
                return Err(KernelError(format!(
                    "IndRec `{ind_name}` universe arity mismatch"
                )));
            }
            if ind.params.len() != params.len() {
                return Err(KernelError(format!(
                    "IndRec `{ind_name}` parameter arity mismatch"
                )));
            }
            if ind.ctors.len() != branches.len() {
                return Err(KernelError(format!(
                    "IndRec `{ind_name}` expects {} branches, got {}",
                    ind.ctors.len(),
                    branches.len()
                )));
            }

            let lmap: BTreeMap<String, Rc<Level>> = ind
                .univ_params
                .iter()
                .cloned()
                .zip(levels.iter().cloned())
                .collect();
            let ind_sort = ind.sort.subst(&lmap);

            // SOUNDNESS RULE: `SProp` inductives may ONLY eliminate into `Type` if they have 0 constructors (Empty)!
            if ind_sort.is_sprop() && !motive_sort.is_sprop() && !ind.ctors.is_empty() {
                return Err(KernelError(format!(
                    "cannot eliminate SProp inductive `{ind_name}` into computational sort `{motive_sort}`"
                )));
            }

            // Check params against inductive parameter telescope
            let mut param_vals = Vec::with_capacity(params.len());
            for (i, p_decl) in ind.params.iter().enumerate() {
                let expected_ty = nbe::eval(genv, &param_vals, &p_decl.ty.subst_levels(&lmap));
                check(genv, ctx, &params[i], &expected_ty)?;
                param_vals.push(nbe::eval(genv, &ctx.vals, &params[i]));
            }

            let ind_val = Rc::new(Val::Ind {
                name: ind_name.clone(),
                levels: levels.clone(),
                params: param_vals,
            });

            // Check motive : Ind params → Sort(motive_sort)
            let motive_ty = Val::Pi {
                name: "_".to_string(),
                dom_sort: ind_sort,
                cod_sort: motive_sort.sort_of(),
                dom: ind_val.clone(),
                cod: Closure::Const(Rc::new(Val::Sort(motive_sort.clone()))),
            };
            check(genv, ctx, motive, &motive_ty)?;
            let motive_v = nbe::eval(genv, &ctx.vals, motive);

            // Check each constructor branch
            for (ci, branch) in branches.iter().enumerate() {
                let branch_ty_term =
                    Environment::ind_branch_type(&ind, levels, params, motive_sort, motive, ci);
                let branch_ty_val = nbe::eval(genv, &ctx.vals, &branch_ty_term);
                check(genv, ctx, branch, &branch_ty_val)?;
            }

            // Check scrutinee
            check(genv, ctx, scrut, &ind_val)?;
            let scrut_v = nbe::eval(genv, &ctx.vals, scrut);
            Ok(nbe::apply(genv, motive_v, scrut_v))
        }
    }
}

/// Bidirectional checking `Γ ⊢ term ⇐ expected`.
pub fn check(
    genv: &Environment,
    ctx: &mut LocalCtx,
    term: &Term,
    expected: &Val,
) -> Result<(), KernelError> {
    let inferred = synth(genv, ctx, term)?;
    if nbe::conv_subtype(genv, ctx.lvl(), &ctx.types, &inferred, expected) {
        Ok(())
    } else {
        Err(KernelError(format!(
            "type mismatch for `{}`:\n  expected: {}\n  inferred: {}",
            term.pretty(&ctx.names),
            nbe::quote(genv, ctx.lvl(), expected).pretty(&ctx.names),
            nbe::quote(genv, ctx.lvl(), &inferred).pretty(&ctx.names)
        )))
    }
}

/// Check the well-formedness of `(ty, rel, equiv)` for a quotient `Quot ty rel equiv`.
fn check_quot_parts(
    genv: &Environment,
    ctx: &mut LocalCtx,
    level: &Rc<Level>,
    ty: &Term,
    rel: &Term,
    equiv: &Term,
) -> Result<(Rc<Val>, Rc<Val>, Rc<Val>), KernelError> {
    let sort_u = Sort::Type(level.clone());
    let actual_s = check_type(genv, ctx, ty)?;
    if !actual_s.leq(&sort_u) {
        return Err(KernelError(format!(
            "Quot base type must inhabit <= {sort_u}, got {actual_s}"
        )));
    }
    let ty_v = nbe::eval(genv, &ctx.vals, ty);

    // rel : A → A → SProp
    let rel_ty = Val::Pi {
        name: "_".to_string(),
        dom_sort: sort_u.clone(),
        cod_sort: Sort::type0(),
        dom: ty_v.clone(),
        cod: Closure::Const(Rc::new(Val::Pi {
            name: "_".to_string(),
            dom_sort: sort_u.clone(),
            cod_sort: Sort::type0(),
            dom: ty_v.clone(),
            cod: Closure::Const(Rc::new(Val::Sort(Sort::SProp))),
        })),
    };
    check(genv, ctx, rel, &rel_ty)?;
    let rel_v = nbe::eval(genv, &ctx.vals, rel);

    // equiv : IsEquivRel A R = (∀ x, R x x) ∧ (∀ x y, R x y → R y x) ∧ (∀ x y z, R x y → R y z → R x z)
    let equiv_ty_term = build_is_equiv_rel_type(level, ty, rel);
    let equiv_ty_val = nbe::eval(genv, &ctx.vals, &equiv_ty_term);
    check(genv, ctx, equiv, &equiv_ty_val)?;
    let equiv_v = nbe::eval(genv, &ctx.vals, equiv);

    Ok((ty_v, rel_v, equiv_v))
}

/// Construct core term for `(∀ x:A, R x x) ∧ ((∀ x y:A, R x y → R y x) ∧ (∀ x y z:A, R x y → R y z → R x z))`.
pub fn build_is_equiv_rel_type(level: &Rc<Level>, ty: &Term, rel: &Term) -> Rc<Term> {
    let su = Sort::Type(level.clone());
    // refl_p : ∀ (x : A), R x x
    let refl_p = Term::pi(
        "x",
        su.clone(),
        Sort::SProp,
        Rc::new(ty.clone()),
        Term::apps(rel.shift(1, 0), [Term::var(0), Term::var(0)]),
    );
    // sym_p : ∀ (x : A) (y : A), R x y → R y x
    let sym_p = Term::pi(
        "x",
        su.clone(),
        Sort::SProp,
        Rc::new(ty.clone()),
        Term::pi(
            "y",
            su.clone(),
            Sort::SProp,
            ty.shift(1, 0),
            Term::pi(
                "h",
                Sort::SProp,
                Sort::SProp,
                Term::apps(rel.shift(2, 0), [Term::var(1), Term::var(0)]),
                Term::apps(rel.shift(3, 0), [Term::var(1), Term::var(2)]),
            ),
        ),
    );
    // trans_p : ∀ (x y z : A), R x y → R y z → R x z
    let trans_p = Term::pi(
        "x",
        su.clone(),
        Sort::SProp,
        Rc::new(ty.clone()),
        Term::pi(
            "y",
            su.clone(),
            Sort::SProp,
            ty.shift(1, 0),
            Term::pi(
                "z",
                su,
                Sort::SProp,
                ty.shift(2, 0),
                Term::pi(
                    "h1",
                    Sort::SProp,
                    Sort::SProp,
                    Term::apps(rel.shift(3, 0), [Term::var(2), Term::var(1)]),
                    Term::pi(
                        "h2",
                        Sort::SProp,
                        Sort::SProp,
                        Term::apps(rel.shift(4, 0), [Term::var(2), Term::var(1)]),
                        Term::apps(rel.shift(5, 0), [Term::var(4), Term::var(2)]),
                    ),
                ),
            ),
        ),
    );
    Term::and_s(refl_p, Term::and_s(sym_p, trans_p))
}

/// Construct core term for quotient eliminator respectfulness obligation:
/// `∀ (a b : A) (r : R a b), cast (motive ⟦a⟧) (motive ⟦b⟧) (cong motive r) (on_mk a) ~[motive ⟦b⟧] on_mk b`.
#[allow(clippy::too_many_arguments)]
pub fn build_quot_resp_type(
    level: &Rc<Level>,
    ty: &Term,
    rel: &Term,
    equiv: &Term,
    motive_sort: &Sort,
    motive: &Term,
    on_mk: &Term,
) -> Rc<Term> {
    let su = Sort::Type(level.clone());
    // Under binders: a (ix 2), b (ix 1), r (ix 0)
    let mk_a = Rc::new(Term::QuotMk {
        level: level.clone(),
        ty: ty.shift(3, 0),
        rel: rel.shift(3, 0),
        equiv: equiv.shift(3, 0),
        val: Term::var(2),
    });
    let mk_b = Rc::new(Term::QuotMk {
        level: level.clone(),
        ty: ty.shift(3, 0),
        rel: rel.shift(3, 0),
        equiv: equiv.shift(3, 0),
        val: Term::var(1),
    });
    let p_a = Term::app(motive.shift(3, 0), mk_a.clone());
    let p_b = Term::app(motive.shift(3, 0), mk_b.clone());
    let fa = Term::app(on_mk.shift(3, 0), Term::var(2));
    let fb = Term::app(on_mk.shift(3, 0), Term::var(1));

    let body = match motive_sort {
        Sort::SProp => {
            // For `motive : Quot A R → SProp`, elements are proof-irrelevant so body is `⊤_s`!
            Rc::new(Term::UnitS)
        }
        Sort::Type(mv_lvl) => {
            // Optimization (sound): if `motive = λ _, B` is non-dependent, `p_a ≡ p_b ≡ B`
            // definitionally, so transport is the identity and no `Cast` is needed!
            if let Term::Lam { body: mbody, .. } = motive {
                if !mbody.mentions(0) {
                    let b_ty = mbody.shift(-1, 0).shift(3, 0);
                    return Term::pi(
                        "a",
                        su.clone(),
                        Sort::SProp,
                        Rc::new(ty.clone()),
                        Term::pi(
                            "b",
                            su,
                            Sort::SProp,
                            ty.shift(1, 0),
                            Term::pi(
                                "r",
                                Sort::SProp,
                                Sort::SProp,
                                Term::apps(rel.shift(2, 0), [Term::var(1), Term::var(0)]),
                                Rc::new(Term::ObsEq {
                                    ty_sort: motive_sort.clone(),
                                    ty: b_ty,
                                    lhs: fa,
                                    rhs: fb,
                                }),
                            ),
                        ),
                    );
                }
            }
            let quot_ty_3 = Rc::new(Term::Quot {
                level: level.clone(),
                ty: ty.shift(3, 0),
                rel: rel.shift(3, 0),
                equiv: equiv.shift(3, 0),
            });
            // cong_motive_r : motive ⟦a⟧ ~[Type mv_lvl] motive ⟦b⟧
            // Constructed via SubstS with motive `λ q, motive ⟦a⟧ ~[Type mv_lvl] motive q`
            let cong_motive = Term::lam(
                "q",
                quot_ty_3.clone(),
                Rc::new(Term::ObsEq {
                    ty_sort: Sort::Type(Level::succ(mv_lvl.clone())),
                    ty: Term::sort(Sort::Type(mv_lvl.clone())),
                    lhs: p_a.shift(1, 0),
                    rhs: Term::app(motive.shift(4, 0), Term::var(0)),
                }),
            );
            let cong_e = Rc::new(Term::SubstS {
                ty_sort: su.clone(),
                ty: quot_ty_3,
                motive: cong_motive,
                lhs: mk_a,
                rhs: mk_b,
                eq: Term::var(0), // r : R a b ≡ ⟦a⟧ ~[Quot A R] ⟦b⟧!
                proof: Rc::new(Term::Refl {
                    ty_sort: Sort::Type(Level::succ(mv_lvl.clone())),
                    ty: Term::sort(Sort::Type(mv_lvl.clone())),
                    val: p_a.clone(),
                }),
            });
            let casted_fa = Rc::new(Term::Cast {
                level: mv_lvl.clone(),
                from: p_a,
                to: p_b.clone(),
                eq: cong_e,
                val: fa,
            });
            Rc::new(Term::ObsEq {
                ty_sort: motive_sort.clone(),
                ty: p_b,
                lhs: casted_fa,
                rhs: fb,
            })
        }
    };

    Term::pi(
        "a",
        su.clone(),
        Sort::SProp,
        Rc::new(ty.clone()),
        Term::pi(
            "b",
            su,
            Sort::SProp,
            ty.shift(1, 0),
            Term::pi(
                "r",
                Sort::SProp,
                Sort::SProp,
                Term::apps(rel.shift(2, 0), [Term::var(1), Term::var(0)]),
                body,
            ),
        ),
    )
}

/// Validate that `univ_params` has no duplicates and return the allowed set.
fn check_unique_univ_params(
    decl_name: &str,
    univ_params: &[String],
) -> Result<HashSet<String>, KernelError> {
    let mut allowed = HashSet::with_capacity(univ_params.len());
    for p in univ_params {
        if !allowed.insert(p.clone()) {
            return Err(KernelError(format!(
                "duplicate universe parameter `{p}` in `{decl_name}`"
            )));
        }
    }
    Ok(allowed)
}

/// Validate that every `Level::Param` in `term` is declared in `allowed`.
fn check_term_univ_scope(
    decl_name: &str,
    allowed: &HashSet<String>,
    term: &Term,
) -> Result<(), KernelError> {
    let mut used = Vec::new();
    term.collect_level_params(&mut used);
    for p in used {
        if !allowed.contains(&p) {
            return Err(KernelError(format!(
                "unbound universe parameter `{p}` in `{decl_name}`"
            )));
        }
    }
    Ok(())
}

/// Validate that every `Level::Param` in `sort` is declared in `allowed`.
fn check_sort_univ_scope(
    decl_name: &str,
    allowed: &HashSet<String>,
    sort: &Sort,
) -> Result<(), KernelError> {
    let mut used = Vec::new();
    sort.collect_params(&mut used);
    for p in used {
        if !allowed.contains(&p) {
            return Err(KernelError(format!(
                "unbound universe parameter `{p}` in `{decl_name}`"
            )));
        }
    }
    Ok(())
}

/// Verify and register a `def` or `theorem` in the kernel environment.
#[allow(clippy::too_many_arguments)]
pub fn add_def(
    genv: &mut Environment,
    name: String,
    univ_params: Vec<String>,
    ty: Rc<Term>,
    body: Rc<Term>,
    is_theorem: bool,
    marked_noncomputable: bool,
) -> Result<(), KernelError> {
    if genv.get(&name).is_some() {
        return Err(KernelError(format!(
            "cannot redefine existing declaration `{name}`"
        )));
    }
    let allowed_univs = check_unique_univ_params(&name, &univ_params)?;
    check_term_univ_scope(&name, &allowed_univs, &ty)?;
    check_term_univ_scope(&name, &allowed_univs, &body)?;

    let mut ctx = LocalCtx::new();
    let ty_sort = check_type(genv, &mut ctx, &ty)?;
    if is_theorem && !ty_sort.is_sprop() {
        return Err(KernelError(format!(
            "theorem `{name}` must have type in SProp, got `{ty_sort}`"
        )));
    }
    let ty_val = nbe::eval(genv, &[], &ty);
    check(genv, &mut ctx, &body, &ty_val)?;

    // Track `noncomputable` taint: computational definitions referencing `noncomputable` axioms/defs
    // MUST be marked `noncomputable` (theorems in SProp are erased so they can freely use classical axioms).
    let mut refs = Vec::new();
    body.collect_consts(&mut refs);
    let uses_noncomputable = refs.iter().any(|c| genv.is_noncomputable(c));
    if !is_theorem && !ty_sort.is_sprop() && uses_noncomputable && !marked_noncomputable {
        return Err(KernelError(format!(
            "definition `{name}` uses a noncomputable classical axiom (e.g. Classical.choice) and must be marked `noncomputable`"
        )));
    }

    genv.insert(
        name,
        DeclEntry::Def {
            univ_params,
            ty,
            ty_sort,
            body,
            is_theorem,
            noncomputable: marked_noncomputable || uses_noncomputable,
        },
    );
    Ok(())
}

/// Verify and register an `axiom` in the kernel environment.
pub fn add_axiom(
    genv: &mut Environment,
    name: String,
    univ_params: Vec<String>,
    ty: Rc<Term>,
    noncomputable: bool,
) -> Result<(), KernelError> {
    if genv.get(&name).is_some() {
        return Err(KernelError(format!(
            "cannot redefine existing declaration `{name}`"
        )));
    }
    let allowed_univs = check_unique_univ_params(&name, &univ_params)?;
    check_term_univ_scope(&name, &allowed_univs, &ty)?;

    let mut ctx = LocalCtx::new();
    let ty_sort = check_type(genv, &mut ctx, &ty)?;
    genv.insert(
        name,
        DeclEntry::Axiom {
            univ_params,
            ty,
            ty_sort,
            noncomputable,
        },
    );
    Ok(())
}

/// Verify strict positivity, universe scoping, and register an `inductive` type + its constructors.
pub fn add_inductive(genv: &mut Environment, ind: InductiveDecl) -> Result<(), KernelError> {
    if genv.get(&ind.name).is_some() {
        return Err(KernelError(format!(
            "cannot redefine existing declaration `{}`",
            ind.name
        )));
    }
    let allowed_univs = check_unique_univ_params(&ind.name, &ind.univ_params)?;
    check_sort_univ_scope(&ind.name, &allowed_univs, &ind.sort)?;

    // Check constructor name uniqueness & no collision with existing environment
    let mut seen_ctors = HashSet::new();
    for ctor in &ind.ctors {
        if ctor.name == ind.name
            || !seen_ctors.insert(ctor.name.clone())
            || genv.get(&ctor.name).is_some()
        {
            return Err(KernelError(format!(
                "duplicate or conflicting constructor name `{}` in inductive `{}`",
                ctor.name, ind.name
            )));
        }
    }

    // 1. Check parameter telescope
    let mut ctx = LocalCtx::new();
    for p in &ind.params {
        check_term_univ_scope(&ind.name, &allowed_univs, &p.ty)?;
        check_sort_univ_scope(&ind.name, &allowed_univs, &p.sort)?;
        let s = check_type(genv, &mut ctx, &p.ty)?;
        if !s.leq(&p.sort) {
            return Err(KernelError(format!(
                "inductive `{}` parameter `{}` sort mismatch",
                ind.name, p.name
            )));
        }
        let pv = nbe::eval(genv, &ctx.vals, &p.ty);
        ctx.push(p.name.clone(), pv);
    }

    // Temporarily insert inductive header so constructor field types can refer to it.
    let ind_rc = Rc::new(ind.clone());
    genv.insert(ind.name.clone(), DeclEntry::Inductive(ind_rc.clone()));
    let n_params = ind.params.len();
    let expected_univ_levels: Vec<Rc<Level>> = ind.univ_params.iter().map(Level::param).collect();

    // 2. Check each constructor's field telescope + strict positivity + RecShape + sort containment
    for (ci, ctor) in ind.ctors.iter().enumerate() {
        let saved_len = ctx.lvl();
        for (fi, f) in ctor.fields.iter().enumerate() {
            if let Err(e) = check_term_univ_scope(&ctor.name, &allowed_univs, &f.ty)
                .and_then(|_| check_sort_univ_scope(&ctor.name, &allowed_univs, &f.sort))
            {
                genv.decls.remove(&ind.name);
                return Err(e);
            }
            let expected_rec = match verify_strict_positivity_and_shape(
                &ind.name,
                &expected_univ_levels,
                n_params,
                fi,
                &f.ty,
            ) {
                Ok(shape) => shape,
                Err(msg) => {
                    genv.decls.remove(&ind.name);
                    return Err(KernelError(format!(
                        "strict positivity violation in constructor `{}` field `{}`: {msg}",
                        ctor.name, f.name
                    )));
                }
            };
            if expected_rec != f.rec_shape {
                genv.decls.remove(&ind.name);
                return Err(KernelError(format!(
                    "recursion shape mismatch in constructor `{}` field `{}`",
                    ctor.name, f.name
                )));
            }
            let fs = match check_type(genv, &mut ctx, &f.ty) {
                Ok(s) => s,
                Err(e) => {
                    genv.decls.remove(&ind.name);
                    return Err(e);
                }
            };
            if !fs.leq(&f.sort) {
                genv.decls.remove(&ind.name);
                return Err(KernelError(format!(
                    "constructor `{}` field `{}` sort mismatch: expected <= {}, got {fs}",
                    ctor.name, f.name, f.sort
                )));
            }
            // Predicativity check for `Type u` inductives (SProp is impredicative!)
            if let Sort::Type(ind_u) = &ind.sort {
                if let Sort::Type(f_u) = &f.sort {
                    if !f_u.leq(ind_u) {
                        genv.decls.remove(&ind.name);
                        return Err(KernelError(format!(
                            "universe inconsistency in inductive `{}`: field `{}` lives in Type {f_u} > Type {ind_u}",
                            ind.name, f.name
                        )));
                    }
                }
            }
            let fv = nbe::eval(genv, &ctx.vals, &f.ty);
            ctx.push(f.name.clone(), fv);
        }
        while ctx.lvl() > saved_len {
            ctx.pop();
        }
        let (ctor_ty, ctor_sort) = Environment::ctor_type(&ind, ci);
        genv.insert(
            ctor.name.clone(),
            DeclEntry::Ctor {
                ind_name: ind.name.clone(),
                ctor_idx: ci,
                univ_params: ind.univ_params.clone(),
                ty: ctor_ty,
                ty_sort: ctor_sort,
            },
        );
    }

    Ok(())
}

/// Strictly positive occurrence & uniform parameter verification for constructor fields:
/// - Non-recursive field: `ind_name` does not occur anywhere -> `RecShape::NonRec`.
/// - Strictly positive recursive field (direct or higher-order W-type):
///   `Π (z_1 : D_1) ... (z_k : D_k), Ind.{u...} param_0 ... param_{m-1}`
///   where none of `D_i` mention `ind_name` and parameters match uniformly -> `RecShape::Rec(doms)`.
pub fn verify_strict_positivity_and_shape(
    ind_name: &str,
    expected_levels: &[Rc<Level>],
    n_params: usize,
    n_prev_fields: usize,
    term: &Term,
) -> Result<RecShape, String> {
    if !mentions_const(ind_name, term) {
        return Ok(RecShape::NonRec);
    }
    let mut doms: Vec<(String, Sort, Rc<Term>)> = Vec::new();
    let mut cur = term;
    while let Term::Pi {
        name,
        dom_sort,
        dom,
        cod,
        ..
    } = cur
    {
        if mentions_const(ind_name, dom) {
            return Err(format!(
                "negative occurrence of `{ind_name}` in domain of function field"
            ));
        }
        doms.push((name.clone(), dom_sort.clone(), dom.clone()));
        cur = cod.as_ref();
    }

    // `cur` must be `Const(ind_name, expected_levels)` applied uniformly to `param_0 .. param_{n_params-1}`
    let mut args = Vec::new();
    let mut head = cur;
    while let Term::App(f, a) = head {
        args.push(a.as_ref());
        head = f.as_ref();
    }
    args.reverse();
    match head {
        Term::Const(n, ls) if n == ind_name => {
            if ls != expected_levels {
                return Err(format!(
                    "non-uniform universe instantiation in recursive occurrence of `{ind_name}`"
                ));
            }
            if args.len() != n_params {
                return Err(format!(
                    "expected {n_params} parameter arguments to `{ind_name}`, got {}",
                    args.len()
                ));
            }
            let k = doms.len();
            for (p, arg) in args.iter().enumerate() {
                let expected_ix = k + n_prev_fields + (n_params - 1 - p);
                if !matches!(arg, Term::Var(ix) if *ix == expected_ix) {
                    return Err(format!(
                        "non-uniform parameter #{p} in recursive occurrence of `{ind_name}`"
                    ));
                }
            }
            Ok(RecShape::Rec(doms))
        }
        _ => Err(format!(
            "`{ind_name}` occurs inside a non-strictly-positive or nested type constructor"
        )),
    }
}

fn mentions_const(name: &str, term: &Term) -> bool {
    let mut consts = Vec::new();
    term.collect_consts(&mut consts);
    consts.iter().any(|c| c == name)
}
