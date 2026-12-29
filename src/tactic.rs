use std::rc::Rc;

use crate::core::Term;
use crate::elab::{fmt_val, ElabCtx, ElabError, ElabState};
use crate::kernel;
use crate::level::Sort;
use crate::nbe::{self, Neutral, Val};
use crate::surface::{BinderKind, SExpr, STactic, Span};

struct Goal {
    ctx: ElabCtx,
    target: Rc<Val>,
}

type Builder = Box<dyn FnOnce(Vec<Rc<Term>>) -> Rc<Term>>;

/// Execute a tactic sequence to produce a complete, kernel-checkable core proof term.
pub fn run_tactics(
    elab: &mut ElabState,
    ctx: &ElabCtx,
    target: &Rc<Val>,
    tacs: &[STactic],
    span: Span,
) -> Result<Rc<Term>, ElabError> {
    let mut goals = vec![Goal {
        ctx: ctx.clone(),
        target: target.clone(),
    }];
    let mut steps: Vec<(usize, Builder)> = Vec::new();

    for tac in tacs {
        if goals.is_empty() {
            return Err(ElabError::new("no goals remaining to solve", span));
        }
        let goal = goals.remove(0);
        let (new_goals, builder) = apply_tactic(elab, goal, tac)?;
        let n_new = new_goals.len();
        // Prepend subgoals (depth-first focus on first subgoal, just like Lean/Coq!)
        let rest = goals;
        goals = new_goals;
        goals.extend(rest);
        steps.push((n_new, builder));
    }

    if !goals.is_empty() {
        let g = &goals[0];
        return Err(ElabError::new(
            format!(
                "unsolved goal(s) ({} remaining):\n  ⊢ {}",
                goals.len(),
                fmt_val(&elab.env, g.ctx.lvl(), &g.ctx.names, &g.target)
            ),
            span,
        ));
    }

    // Reconstruct the single root proof term by unwinding the builder stack in reverse.
    let mut solved_stack: Vec<Rc<Term>> = Vec::new();
    for (n_new, builder) in steps.into_iter().rev() {
        let mut sub_proofs = Vec::with_capacity(n_new);
        for _ in 0..n_new {
            sub_proofs.push(solved_stack.pop().expect("proof stack underflow"));
        }
        let proof = builder(sub_proofs);
        solved_stack.push(proof);
    }
    Ok(solved_stack.pop().expect("empty proof stack"))
}

fn apply_tactic(
    elab: &mut ElabState,
    goal: Goal,
    tac: &STactic,
) -> Result<(Vec<Goal>, Builder), ElabError> {
    match tac {
        STactic::Exact(expr, _span) => {
            let mut ctx = goal.ctx.clone();
            let term = elab.check(&mut ctx, expr, &goal.target)?;
            Ok((vec![], Box::new(move |_| term)))
        }

        STactic::Refl(span) => {
            let mut ctx = goal.ctx.clone();
            let term = elab.check(&mut ctx, &SExpr::Refl(*span), &goal.target)?;
            Ok((vec![], Box::new(move |_| term)))
        }

        STactic::Assumption(span) => {
            if matches!(goal.target.as_ref(), Val::UnitS) {
                return Ok((vec![], Box::new(|_| Rc::new(Term::TtS))));
            }
            for (lvl, ty) in goal.ctx.types.iter().enumerate().rev() {
                if nbe::conv_subtype(
                    &elab.env,
                    goal.ctx.lvl(),
                    &goal.ctx.types,
                    ty,
                    &goal.target,
                )
                .map_err(|e| ElabError::new(e.0, *span))?
                {
                    let ix = goal.ctx.lvl() - 1 - lvl;
                    return Ok((vec![], Box::new(move |_| Term::var(ix))));
                }
            }
            Err(ElabError::new(
                format!(
                    "`assumption` failed: no hypothesis matches `{}`",
                    fmt_val(&elab.env, goal.ctx.lvl(), &goal.ctx.names, &goal.target)
                ),
                *span,
            ))
        }

        STactic::Intro(names, span) => {
            let intro_names = if names.is_empty() {
                vec!["_h".to_string()]
            } else {
                names.clone()
            };
            let mut cur_ctx = goal.ctx.clone();
            let mut cur_target = goal.target.clone();
            let mut binders: Vec<(String, Rc<Term>)> = Vec::new();

            for n in intro_names {
                match cur_target.as_ref() {
                    Val::Pi { name, dom, cod, .. } => {
                        let actual_name = if n == "_h" && !name.is_empty() && name != "_" {
                            name.clone()
                        } else {
                            n
                        };
                        let dom_t = nbe::quote(&elab.env, cur_ctx.lvl(), dom)
                            .map_err(|e| ElabError::new(e.0, *span))?;
                        let v = Val::var(cur_ctx.lvl());
                        cur_ctx.push(actual_name.clone(), dom.clone(), BinderKind::Explicit);
                        binders.push((actual_name, dom_t));
                        cur_target = nbe::apply_closure(&elab.env, cod, v)
                            .map_err(|e| ElabError::new(e.0, *span))?;
                    }
                    _ => {
                        return Err(ElabError::new(
                            format!(
                                "`intro` expects a `∀`/`→` (or function equality) goal, got `{}`",
                                fmt_val(&elab.env, cur_ctx.lvl(), &cur_ctx.names, &cur_target)
                            ),
                            *span,
                        ))
                    }
                }
            }

            let sub = Goal {
                ctx: cur_ctx,
                target: cur_target,
            };
            Ok((
                vec![sub],
                Box::new(move |mut subs| {
                    let mut body = subs.remove(0);
                    for (name, dom_t) in binders.into_iter().rev() {
                        body = Term::lam(name, dom_t, body);
                    }
                    body
                }),
            ))
        }

        STactic::Split(span) => match goal.target.as_ref() {
            Val::Sigma { fst, snd, .. } => {
                // Note: for non-dependent Sigma (`A ∧ B` or `A × B`) we can split cleanly into 2 subgoals!
                let sig_t = nbe::quote(&elab.env, goal.ctx.lvl(), &goal.target)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                let g1 = Goal {
                    ctx: goal.ctx.clone(),
                    target: fst.clone(),
                };
                // Apply closure to a dummy var (works for non-dependent `∧`, `↔`, `×`)
                let snd_ty = nbe::apply_closure(&elab.env, snd, Val::var(goal.ctx.lvl()))
                    .map_err(|e| ElabError::new(e.0, *span))?;
                let g2 = Goal {
                    ctx: goal.ctx.clone(),
                    target: snd_ty,
                };
                Ok((
                    vec![g1, g2],
                    Box::new(move |mut subs| {
                        let p1 = subs.remove(0);
                        let p2 = subs.remove(0);
                        Rc::new(Term::Pair {
                            fst: p1,
                            snd: p2,
                            sigma_ty: sig_t,
                        })
                    }),
                ))
            }
            Val::UnitS => Ok((vec![], Box::new(|_| Rc::new(Term::TtS)))),
            _ => Err(ElabError::new(
                format!(
                    "`split` expects a conjunction `∧`, `↔`, or `×`, got `{}`",
                    fmt_val(&elab.env, goal.ctx.lvl(), &goal.ctx.names, &goal.target)
                ),
                *span,
            )),
        },

        STactic::Left(span) => match goal.target.as_ref() {
            Val::Ind { name, params, .. } if name == "OrS" && params.len() == 2 => {
                let p_t = nbe::quote(&elab.env, goal.ctx.lvl(), &params[0])
                    .map_err(|e| ElabError::new(e.0, *span))?;
                let q_t = nbe::quote(&elab.env, goal.ctx.lvl(), &params[1])
                    .map_err(|e| ElabError::new(e.0, *span))?;
                let g = Goal {
                    ctx: goal.ctx.clone(),
                    target: params[0].clone(),
                };
                Ok((
                    vec![g],
                    Box::new(move |mut subs| {
                        Term::apps(Term::cnst("OrS.inl", vec![]), [p_t, q_t, subs.remove(0)])
                    }),
                ))
            }
            _ => Err(ElabError::new("`left` expects a disjunction `P ∨ Q`", *span)),
        },

        STactic::Right(span) => match goal.target.as_ref() {
            Val::Ind { name, params, .. } if name == "OrS" && params.len() == 2 => {
                let p_t = nbe::quote(&elab.env, goal.ctx.lvl(), &params[0])
                    .map_err(|e| ElabError::new(e.0, *span))?;
                let q_t = nbe::quote(&elab.env, goal.ctx.lvl(), &params[1])
                    .map_err(|e| ElabError::new(e.0, *span))?;
                let g = Goal {
                    ctx: goal.ctx.clone(),
                    target: params[1].clone(),
                };
                Ok((
                    vec![g],
                    Box::new(move |mut subs| {
                        Term::apps(Term::cnst("OrS.inr", vec![]), [p_t, q_t, subs.remove(0)])
                    }),
                ))
            }
            _ => Err(ElabError::new("`right` expects a disjunction `P ∨ Q`", *span)),
        },

        STactic::Exfalso(span) => {
            let target_t = nbe::quote(&elab.env, goal.ctx.lvl(), &goal.target)
                .map_err(|e| ElabError::new(e.0, *span))?;
            let g = Goal {
                ctx: goal.ctx.clone(),
                target: Rc::new(Val::EmptyS),
            };
            Ok((
                vec![g],
                Box::new(move |mut subs| {
                    Rc::new(Term::Exfalso {
                        target_ty: target_t,
                        proof: subs.remove(0),
                    })
                }),
            ))
        }

        STactic::Change(new_ty, span) => {
            let mut ctx = goal.ctx.clone();
            let (nt, _) = elab.elab_type(&mut ctx, new_ty)?;
            let nv = nbe::eval(&elab.env, &ctx.vals, &nt)
                .map_err(|e| ElabError::new(e.0, *span))?;
            if !nbe::conv_subtype(&elab.env, ctx.lvl(), &ctx.types, &nv, &goal.target)
                .map_err(|e| ElabError::new(e.0, *span))?
            {
                return Err(ElabError::new(
                    format!(
                        "`change` type `{}` is not definitionally equal to goal `{}`",
                        nt.pretty(&ctx.names),
                        fmt_val(&elab.env, ctx.lvl(), &ctx.names, &goal.target)
                    ),
                    *span,
                ));
            }
            Ok((
                vec![Goal {
                    ctx: goal.ctx,
                    target: nv,
                }],
                Box::new(|mut subs| subs.remove(0)),
            ))
        }

        STactic::Have {
            name,
            ty,
            proof,
            span,
        } => {
            let mut ctx = goal.ctx.clone();
            let (ty_t, _) = elab.elab_type(&mut ctx, ty)?;
            let ty_v = nbe::eval(&elab.env, &ctx.vals, &ty_t)
                .map_err(|e| ElabError::new(e.0, *span))?;
            let proof_t = elab.check(&mut ctx, proof, &ty_v)?;
            let mut next_ctx = goal.ctx.clone();
            next_ctx.push(name.clone(), ty_v, BinderKind::Explicit);
            let sub = Goal {
                ctx: next_ctx,
                target: goal.target,
            };
            let hname = name.clone();
            Ok((
                vec![sub],
                Box::new(move |mut subs| Term::app(Term::lam(hname, ty_t, subs.remove(0)), proof_t)),
            ))
        }

        STactic::Sym(span) => {
            let (ty_sort, ty_v, lhs_v, rhs_v) = extract_goal_eq(&elab.env, &goal.ctx, &goal.target, *span)?;
            let ty_t = nbe::quote(&elab.env, goal.ctx.lvl(), &ty_v)
                .map_err(|e| ElabError::new(e.0, *span))?;
            let lhs_t = nbe::quote(&elab.env, goal.ctx.lvl(), &lhs_v)
                .map_err(|e| ElabError::new(e.0, *span))?;
            let rhs_t = nbe::quote(&elab.env, goal.ctx.lvl(), &rhs_v)
                .map_err(|e| ElabError::new(e.0, *span))?;
            let rev_goal = nbe::eval_obs_eq(&elab.env, &ty_sort, ty_v, rhs_v, lhs_v)
                .map_err(|e| ElabError::new(e.0, *span))?;
            Ok((
                vec![Goal {
                    ctx: goal.ctx,
                    target: rev_goal,
                }],
                Box::new(move |mut subs| mk_sym(&ty_sort, &ty_t, &rhs_t, &lhs_t, subs.remove(0))),
            ))
        }

        STactic::Trans(mid_expr, span) => {
            let (ty_sort, ty_v, lhs_v, rhs_v) = extract_goal_eq(&elab.env, &goal.ctx, &goal.target, *span)?;
            let mut ctx = goal.ctx.clone();
            let mid_t = elab.check(&mut ctx, mid_expr, &ty_v)?;
            let mid_v = nbe::eval(&elab.env, &ctx.vals, &mid_t)
                .map_err(|e| ElabError::new(e.0, *span))?;
            let ty_t = nbe::quote(&elab.env, ctx.lvl(), &ty_v)
                .map_err(|e| ElabError::new(e.0, *span))?;
            let lhs_t = nbe::quote(&elab.env, ctx.lvl(), &lhs_v)
                .map_err(|e| ElabError::new(e.0, *span))?;
            let rhs_t = nbe::quote(&elab.env, ctx.lvl(), &rhs_v)
                .map_err(|e| ElabError::new(e.0, *span))?;

            let g1 = Goal {
                ctx: goal.ctx.clone(),
                target: nbe::eval_obs_eq(&elab.env, &ty_sort, ty_v.clone(), lhs_v, mid_v.clone())
                    .map_err(|e| ElabError::new(e.0, *span))?,
            };
            let g2 = Goal {
                ctx: goal.ctx,
                target: nbe::eval_obs_eq(&elab.env, &ty_sort, ty_v, mid_v, rhs_v)
                    .map_err(|e| ElabError::new(e.0, *span))?,
            };
            Ok((
                vec![g1, g2],
                Box::new(move |mut subs| {
                    let p1 = subs.remove(0);
                    let p2 = subs.remove(0);
                    mk_trans(&ty_sort, &ty_t, &lhs_t, &mid_t, &rhs_t, p1, p2)
                }),
            ))
        }

        STactic::Apply(expr, span) => {
            let mut ctx = goal.ctx.clone();
            let (f_term, f_ty) = elab.synth(&mut ctx, expr)?;
            // Peel off `Pi` binders until codomain matches `goal.target`
            let mut cur_ty = f_ty;
            let mut arg_goals = Vec::new();
            let mut matched = false;
            for _ in 0..16 {
                if nbe::conv_subtype(&elab.env, ctx.lvl(), &ctx.types, &cur_ty, &goal.target)
                    .map_err(|e| ElabError::new(e.0, *span))?
                {
                    matched = true;
                    break;
                }
                match cur_ty.as_ref() {
                    Val::Pi { dom, cod, .. } => {
                        arg_goals.push(Goal {
                            ctx: goal.ctx.clone(),
                            target: dom.clone(),
                        });
                        cur_ty = nbe::apply_closure(&elab.env, cod, Val::var(ctx.lvl()))
                            .map_err(|e| ElabError::new(e.0, *span))?;
                    }
                    _ => break,
                }
            }
            if !matched {
                return Err(ElabError::new(
                    format!(
                        "`apply` failed: conclusion `{}` does not match goal `{}`",
                        fmt_val(&elab.env, ctx.lvl(), &ctx.names, &cur_ty),
                        fmt_val(&elab.env, ctx.lvl(), &ctx.names, &goal.target)
                    ),
                    *span,
                ));
            }
            Ok((
                arg_goals,
                Box::new(move |subs| Term::apps(f_term, subs)),
            ))
        }

        STactic::Em(prop_expr, span) => {
            if elab.env.get("em").is_none() || elab.env.get("OrS").is_none() {
                return Err(ElabError::new(
                    "`em` tactic requires `OrS` and `em` axiom in scope (import prelude)",
                    *span,
                ));
            }
            let mut ctx = goal.ctx.clone();
            let (p_t, p_s) = elab.elab_type(&mut ctx, prop_expr)?;
            if !p_s.is_sprop() {
                return Err(ElabError::new("`em` requires a proposition in `SProp`", *span));
            }
            let p_v = nbe::eval(&elab.env, &ctx.vals, &p_t)
                .map_err(|e| ElabError::new(e.0, *span))?;
            let not_p_t = Term::pi("_", Sort::SProp, Sort::SProp, p_t.clone(), Rc::new(Term::EmptyS));
            let not_p_v = nbe::eval(&elab.env, &ctx.vals, &not_p_t)
                .map_err(|e| ElabError::new(e.0, *span))?;
            let em_app = Term::app(Term::cnst("em", vec![]), p_t.clone());
            split_on_ors(elab, goal, p_t, p_v, not_p_t, not_p_v, em_app, *span)
        }

        STactic::Cases(scrut_expr, span) => {
            let mut ctx = goal.ctx.clone();
            let (scrut_t, scrut_ty) = elab.synth(&mut ctx, scrut_expr)?;
            match scrut_ty.as_ref() {
                Val::Ind { name, params, .. } if name == "OrS" && params.len() == 2 => {
                    let p_t = nbe::quote(&elab.env, ctx.lvl(), &params[0])
                        .map_err(|e| ElabError::new(e.0, *span))?;
                    let q_t = nbe::quote(&elab.env, ctx.lvl(), &params[1])
                        .map_err(|e| ElabError::new(e.0, *span))?;
                    split_on_ors(
                        elab,
                        goal,
                        p_t,
                        params[0].clone(),
                        q_t,
                        params[1].clone(),
                        scrut_t,
                        *span,
                    )
                }
                Val::EmptyS => {
                    let target_t = nbe::quote(&elab.env, ctx.lvl(), &goal.target)
                        .map_err(|e| ElabError::new(e.0, *span))?;
                    Ok((
                        vec![],
                        Box::new(move |_| {
                            Rc::new(Term::Exfalso {
                                target_ty: target_t,
                                proof: scrut_t,
                            })
                        }),
                    ))
                }
                Val::Sigma { fst, snd, .. } => {
                    let fst_t = nbe::quote(&elab.env, ctx.lvl(), fst)
                        .map_err(|e| ElabError::new(e.0, *span))?;
                    let p1 = Rc::new(Term::Fst(scrut_t.clone()));
                    let p1_v = nbe::eval(&elab.env, &ctx.vals, &p1)
                        .map_err(|e| ElabError::new(e.0, *span))?;
                    let snd_ty = nbe::apply_closure(&elab.env, snd, p1_v)
                        .map_err(|e| ElabError::new(e.0, *span))?;
                    let snd_t = nbe::quote(&elab.env, ctx.lvl(), &snd_ty)
                        .map_err(|e| ElabError::new(e.0, *span))?;
                    let mut next_ctx = goal.ctx.clone();
                    next_ctx.push("h1".to_string(), fst.clone(), BinderKind::Explicit);
                    next_ctx.push("h2".to_string(), snd_ty, BinderKind::Explicit);
                    let g = Goal {
                        ctx: next_ctx,
                        target: goal.target,
                    };
                    let p2 = Rc::new(Term::Snd(scrut_t));
                    Ok((
                        vec![g],
                        Box::new(move |mut subs| {
                            let lam = Term::lam(
                                "h1",
                                fst_t,
                                Term::lam("h2", snd_t.shift(1, 0), subs.remove(0)),
                            );
                            Term::apps(lam, [p1, p2])
                        }),
                    ))
                }
                Val::Quot { .. } => {
                    // `cases q` on a quotient uses `Quot.ind`!
                    induct_on_quot_term(elab, goal, scrut_t, scrut_ty, None, *span)
                }
                _ => Err(ElabError::new(
                    format!(
                        "`cases` does not support type `{}`",
                        fmt_val(&elab.env, ctx.lvl(), &ctx.names, &scrut_ty)
                    ),
                    *span,
                )),
            }
        }

        STactic::Induction {
            var,
            using_quot,
            span,
        } => {
            let (var_ix, var_ty) = goal.ctx.lookup(var).ok_or_else(|| {
                ElabError::new(format!("unknown variable `{var}` for `induction`"), *span)
            })?;
            let var_lvl = goal.ctx.lvl() - 1 - var_ix;

            // Quotient induction (`Quot.ind`)!
            if *using_quot || matches!(var_ty.as_ref(), Val::Quot { .. }) {
                return induct_on_quot_term(
                    elab,
                    goal,
                    Term::var(var_ix),
                    var_ty,
                    Some((var.clone(), var_lvl)),
                    *span,
                );
            }

            // General inductive induction (`IndRec`)!
            let Val::Ind {
                name: ind_name,
                levels,
                params,
            } = var_ty.as_ref()
            else {
                return Err(ElabError::new(
                    format!("`induction` requires an inductive or quotient variable `{var}`"),
                    *span,
                ));
            };
            let ind = elab
                .env
                .get_inductive(ind_name)
                .ok_or_else(|| ElabError::new("inductive missing", *span))?;

            let target_t = nbe::quote(&elab.env, goal.ctx.lvl(), &goal.target)
                .map_err(|e| ElabError::new(e.0, *span))?;
            let mut kctx = goal.ctx.to_kernel_ctx();
            let motive_sort = kernel::check_type(&elab.env, &mut kctx, &target_t)
                .map_err(|e| ElabError::new(e.0, *span))?;

            // Abstract `var_ix` out of `target_t` to form `motive : Ind params → Sort`!
            let var_ty_t = nbe::quote(&elab.env, goal.ctx.lvl(), &var_ty)
                .map_err(|e| ElabError::new(e.0, *span))?;
            let abstracted_target = abstract_var(&target_t, var_ix, 0);
            let motive = Term::lam(var.clone(), var_ty_t, abstracted_target);

            let param_terms: Vec<Rc<Term>> = params
                .iter()
                .map(|p| nbe::quote(&elab.env, goal.ctx.lvl(), p))
                .collect::<Result<_, _>>()
                .map_err(|e| ElabError::new(e.0, *span))?;

            let mut subgoals = Vec::new();
            let mut branch_binders_list: Vec<Vec<(String, Rc<Term>)>> = Vec::new();

            for (ci, ctor) in ind.ctors.iter().enumerate() {
                let branch_ty_t = crate::core::Environment::ind_branch_type(
                    &ind,
                    levels,
                    &param_terms,
                    &motive_sort,
                    &motive,
                    ci,
                );
                let mut cur_bty = nbe::eval(&elab.env, &goal.ctx.vals, &branch_ty_t)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                let mut bctx = goal.ctx.clone();
                let mut bbinders = Vec::new();

                for field in &ctor.fields {
                    let Val::Pi { dom, cod, .. } = cur_bty.as_ref() else {
                        return Err(ElabError::new("internal induction branch error", *span));
                    };
                    let dt = nbe::quote(&elab.env, bctx.lvl(), dom)
                        .map_err(|e| ElabError::new(e.0, *span))?;
                    let vv = Val::var(bctx.lvl());
                    bctx.push(field.name.clone(), dom.clone(), BinderKind::Explicit);
                    bbinders.push((field.name.clone(), dt));
                    cur_bty = nbe::apply_closure(&elab.env, cod, vv)
                        .map_err(|e| ElabError::new(e.0, *span))?;

                    if field.rec_shape.is_rec() {
                        let Val::Pi {
                            dom: idom,
                            cod: icod,
                            ..
                        } = cur_bty.as_ref()
                        else {
                            return Err(ElabError::new("internal induction IH error", *span));
                        };
                        let ih_name = "ih".to_string();
                        let idt = nbe::quote(&elab.env, bctx.lvl(), idom)
                            .map_err(|e| ElabError::new(e.0, *span))?;
                        let iv = Val::var(bctx.lvl());
                        bctx.push(ih_name.clone(), idom.clone(), BinderKind::Explicit);
                        bbinders.push((ih_name, idt));
                        cur_bty = nbe::apply_closure(&elab.env, icod, iv)
                            .map_err(|e| ElabError::new(e.0, *span))?;
                    }
                }
                subgoals.push(Goal {
                    ctx: bctx,
                    target: cur_bty,
                });
                branch_binders_list.push(bbinders);
            }

            let ind_name_c = ind_name.clone();
            let levels_c = levels.clone();
            Ok((
                subgoals,
                Box::new(move |subs| {
                    let branches: Vec<Rc<Term>> = subs
                        .into_iter()
                        .zip(branch_binders_list)
                        .map(|(mut body, bbs)| {
                            for (n, dt) in bbs.into_iter().rev() {
                                body = Term::lam(n, dt, body);
                            }
                            body
                        })
                        .collect();
                    Rc::new(Term::IndRec {
                        ind_name: ind_name_c,
                        levels: levels_c,
                        motive_sort,
                        params: param_terms,
                        motive,
                        branches,
                        scrut: Term::var(var_ix),
                    })
                }),
            ))
        }

        STactic::Rewrite(rules, span) => {
            // Apply each rewrite `(reverse, eq_expr)` in sequence via `SubstS`!
            let mut cur_goal = goal;
            let mut builders: Vec<Builder> = Vec::new();
            for (rev, eq_expr) in rules {
                let (next_goal, b) = apply_single_rewrite(elab, cur_goal, *rev, eq_expr, *span)?;
                cur_goal = next_goal;
                builders.push(b);
            }
            Ok((
                vec![cur_goal],
                Box::new(move |mut subs| {
                    let mut p = subs.remove(0);
                    for b in builders.into_iter().rev() {
                        p = b(vec![p]);
                    }
                    p
                }),
            ))
        }

        STactic::Simp(extras, span) => {
            // Try rewriting with extra lemmas, then try `refl` / `omega` / `assumption`!
            let mut cur_goal = goal;
            let mut builders: Vec<Builder> = Vec::new();
            for ex in extras {
                if let Ok((next_g, b)) = apply_single_rewrite(elab, cur_goal.clone(), false, ex, *span) {
                    cur_goal = next_g;
                    builders.push(b);
                }
            }
            // Try closing by refl or omega
            let mut ctx = cur_goal.ctx.clone();
            if let Ok(p) = elab.check(&mut ctx, &SExpr::Refl(*span), &cur_goal.target) {
                return Ok((
                    vec![],
                    Box::new(move |_| {
                        let mut acc = p;
                        for b in builders.into_iter().rev() {
                            acc = b(vec![acc]);
                        }
                        acc
                    }),
                ));
            }
            if let Ok(p) = solve_omega(elab, &cur_goal.ctx, &cur_goal.target, *span) {
                return Ok((
                    vec![],
                    Box::new(move |_| {
                        let mut acc = p;
                        for b in builders.into_iter().rev() {
                            acc = b(vec![acc]);
                        }
                        acc
                    }),
                ));
            }
            Ok((
                vec![cur_goal],
                Box::new(move |mut subs| {
                    let mut acc = subs.remove(0);
                    for b in builders.into_iter().rev() {
                        acc = b(vec![acc]);
                    }
                    acc
                }),
            ))
        }

        STactic::Unfold(_name, _span) => {
            // NbE already normalizes definitions transparently!
            Ok((vec![goal], Box::new(|mut subs| subs.remove(0))))
        }

        STactic::Omega(span) => {
            let proof = solve_omega(elab, &goal.ctx, &goal.target, *span)?;
            Ok((vec![], Box::new(move |_| proof)))
        }

        STactic::Trivial(span) => {
            if matches!(goal.target.as_ref(), Val::UnitS) {
                return Ok((vec![], Box::new(|_| Rc::new(Term::TtS))));
            }
            let mut ctx = goal.ctx.clone();
            if let Ok(p) = elab.check(&mut ctx, &SExpr::Refl(*span), &goal.target) {
                return Ok((vec![], Box::new(move |_| p)));
            }
            if let Ok((gs, b)) = apply_tactic(elab, goal.clone(), &STactic::Assumption(*span)) {
                return Ok((gs, b));
            }
            let proof = solve_omega(elab, &goal.ctx, &goal.target, *span)?;
            Ok((vec![], Box::new(move |_| proof)))
        }
    }
}

impl Clone for Goal {
    fn clone(&self) -> Self {
        Self {
            ctx: self.ctx.clone(),
            target: self.target.clone(),
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn split_on_ors(
    elab: &ElabState,
    goal: Goal,
    p_t: Rc<Term>,
    p_v: Rc<Val>,
    q_t: Rc<Term>,
    q_v: Rc<Val>,
    scrut_t: Rc<Term>,
    span: Span,
) -> Result<(Vec<Goal>, Builder), ElabError> {
    let target_t = nbe::quote(&elab.env, goal.ctx.lvl(), &goal.target)
        .map_err(|e| ElabError::new(e.0, span))?;
    let mut kctx = goal.ctx.to_kernel_ctx();
    let target_sort = kernel::check_type(&elab.env, &mut kctx, &target_t)
        .map_err(|e| ElabError::new(e.0, span))?;
    if !target_sort.is_sprop() {
        return Err(ElabError::new(
            "cannot case-split on `SProp` disjunction `∨` when goal is not in `SProp` (proof-irrelevance soundness!)",
            span,
        ));
    }

    let ors_ty = Term::apps(Term::cnst("OrS", vec![]), [p_t.clone(), q_t.clone()]);
    let motive = Term::lam("_", ors_ty, target_t.shift(1, 0));

    let mut ctx_l = goal.ctx.clone();
    ctx_l.push("hl".to_string(), p_v, BinderKind::Explicit);
    let mut ctx_r = goal.ctx.clone();
    ctx_r.push("hr".to_string(), q_v, BinderKind::Explicit);

    let g_l = Goal {
        ctx: ctx_l,
        target: goal.target.clone(),
    };
    let g_r = Goal {
        ctx: ctx_r,
        target: goal.target,
    };

    Ok((
        vec![g_l, g_r],
        Box::new(move |mut subs| {
            let bl = Term::lam("hl", p_t.clone(), subs.remove(0));
            let br = Term::lam("hr", q_t.clone(), subs.remove(0));
            Rc::new(Term::IndRec {
                ind_name: "OrS".to_string(),
                levels: vec![],
                motive_sort: Sort::SProp,
                params: vec![p_t, q_t],
                motive,
                branches: vec![bl, br],
                scrut: scrut_t,
            })
        }),
    ))
}

fn induct_on_quot_term(
    elab: &ElabState,
    goal: Goal,
    scrut_t: Rc<Term>,
    scrut_ty: Rc<Val>,
    var_info: Option<(String, usize)>,
    span: Span,
) -> Result<(Vec<Goal>, Builder), ElabError> {
    let Val::Quot {
        level,
        ty: base_ty,
        rel,
        equiv,
    } = scrut_ty.as_ref()
    else {
        return Err(ElabError::new("expected a Quotient type", span));
    };

    let target_t = nbe::quote(&elab.env, goal.ctx.lvl(), &goal.target)
        .map_err(|e| ElabError::new(e.0, span))?;
    let mut kctx = goal.ctx.to_kernel_ctx();
    let target_sort = kernel::check_type(&elab.env, &mut kctx, &target_t)
        .map_err(|e| ElabError::new(e.0, span))?;
    if !target_sort.is_sprop() {
        return Err(ElabError::new(
            "`induction` on quotient (`Quot.ind`) requires goal in `SProp`",
            span,
        ));
    }

    let base_t = nbe::quote(&elab.env, goal.ctx.lvl(), base_ty)
        .map_err(|e| ElabError::new(e.0, span))?;
    let rel_t = nbe::quote(&elab.env, goal.ctx.lvl(), rel)
        .map_err(|e| ElabError::new(e.0, span))?;
    let equiv_t = nbe::quote(&elab.env, goal.ctx.lvl(), equiv)
        .map_err(|e| ElabError::new(e.0, span))?;
    let quot_t = nbe::quote(&elab.env, goal.ctx.lvl(), &scrut_ty)
        .map_err(|e| ElabError::new(e.0, span))?;

    let (vname, motive) = if let Some((vn, var_lvl)) = var_info {
        let var_ix = goal.ctx.lvl() - 1 - var_lvl;
        let abs = abstract_var(&target_t, var_ix, 0);
        (vn.clone(), Term::lam(vn, quot_t, abs))
    } else {
        ("q".to_string(), Term::lam("_", quot_t, target_t.shift(1, 0)))
    };

    // Subgoal: `vname : base_ty ⊢ motive ⟦vname⟧`
    let mut next_ctx = goal.ctx.clone();
    let a_val = Val::var(next_ctx.lvl());
    next_ctx.push(vname.clone(), base_ty.clone(), BinderKind::Explicit);
    let mk_val = Rc::new(Val::QuotMk {
        level: level.clone(),
        ty: base_ty.clone(),
        rel: rel.clone(),
        equiv: equiv.clone(),
        val: a_val,
    });
    let motive_v = nbe::eval(&elab.env, &goal.ctx.vals, &motive)
        .map_err(|e| ElabError::new(e.0, span))?;
    let new_target = nbe::apply(&elab.env, motive_v, mk_val)
        .map_err(|e| ElabError::new(e.0, span))?;

    // Since motive_sort is SProp, `resp` is trivially `λ a b r, tt_s`!
    let resp = Term::lam(
        "_a",
        base_t.clone(),
        Term::lam(
            "_b",
            base_t.shift(1, 0),
            Term::lam(
                "_r",
                Term::apps(rel_t.shift(2, 0), [Term::var(1), Term::var(0)]),
                Rc::new(Term::TtS),
            ),
        ),
    );
    let lvl_c = level.clone();
    Ok((
        vec![Goal {
            ctx: next_ctx,
            target: new_target,
        }],
        Box::new(move |mut subs| {
            let on_mk = Term::lam(vname, base_t.clone(), subs.remove(0));
            Rc::new(Term::QuotRec {
                level: lvl_c,
                ty: base_t,
                rel: rel_t,
                equiv: equiv_t,
                motive_sort: Sort::SProp,
                motive,
                on_mk,
                resp,
                scrut: scrut_t,
            })
        }),
    ))
}

fn apply_single_rewrite(
    elab: &mut ElabState,
    goal: Goal,
    reverse: bool,
    eq_expr: &SExpr,
    span: Span,
) -> Result<(Goal, Builder), ElabError> {
    let mut ctx = goal.ctx.clone();
    let (eq_t, eq_ty) = elab.synth(&mut ctx, eq_expr)?;
    let (ty_sort, ty_v, lhs_v, rhs_v) = extract_goal_eq(&elab.env, &ctx, &eq_ty, span)?;

    let ty_t = nbe::quote(&elab.env, ctx.lvl(), &ty_v)
        .map_err(|e| ElabError::new(e.0, span))?;
    let lhs_t = nbe::quote(&elab.env, ctx.lvl(), &lhs_v)
        .map_err(|e| ElabError::new(e.0, span))?;
    let rhs_t = nbe::quote(&elab.env, ctx.lvl(), &rhs_v)
        .map_err(|e| ElabError::new(e.0, span))?;

    // `from` is what we find in goal and replace with `to`;
    // `SubstS` needs a proof of `to ~ from` to transport `motive to -> motive from`!
    let (from_t, to_t, proof_to_from) = if reverse {
        (rhs_t.clone(), lhs_t.clone(), eq_t)
    } else {
        (
            lhs_t.clone(),
            rhs_t.clone(),
            mk_sym(&ty_sort, &ty_t, &lhs_t, &rhs_t, eq_t),
        )
    };

    let target_t = nbe::quote(&elab.env, ctx.lvl(), &goal.target)
        .map_err(|e| ElabError::new(e.0, span))?;
    let (motive_body, replaced) = replace_subterm_with_var0(&target_t, &from_t, 0);
    if !replaced {
        return Err(ElabError::new(
            format!(
                "`rw` did not find `{}` in goal `{}`",
                from_t.pretty(&ctx.names),
                target_t.pretty(&ctx.names)
            ),
            span,
        ));
    }

    let motive = Term::lam("_rw", ty_t.clone(), motive_body);
    let new_target_t = Term::app(motive.clone(), to_t.clone());
    let new_target_v = nbe::eval(&elab.env, &ctx.vals, &new_target_t)
        .map_err(|e| ElabError::new(e.0, span))?;

    let next_goal = Goal {
        ctx: goal.ctx,
        target: new_target_v,
    };
    Ok((
        next_goal,
        Box::new(move |mut subs| {
            Rc::new(Term::SubstS {
                ty_sort,
                ty: ty_t,
                motive,
                lhs: to_t,
                rhs: from_t,
                eq: proof_to_from,
                proof: subs.remove(0),
            })
        }),
    ))
}

fn extract_goal_eq(
    genv: &crate::core::Environment,
    ctx: &ElabCtx,
    val: &Val,
    span: Span,
) -> Result<(Sort, Rc<Val>, Rc<Val>, Rc<Val>), ElabError> {
    if let Val::Neutral(n) = val {
        if let Neutral::ObsEq {
            ty_sort,
            ty,
            lhs,
            rhs,
        } = n.as_ref()
        {
            return Ok((ty_sort.clone(), ty.clone(), lhs.clone(), rhs.clone()));
        }
    }
    Err(ElabError::new(
        format!(
            "expected an equality `a ~ b`, got `{}`",
            fmt_val(genv, ctx.lvl(), &ctx.names, val)
        ),
        span,
    ))
}

/// Abstract occurrences of de Bruijn index `target_ix` into `Var(depth)` (shifting others by +1).
fn abstract_var(term: &Term, target_ix: usize, depth: usize) -> Rc<Term> {
    match term {
        Term::Var(i) => {
            if *i == target_ix + depth {
                Term::var(depth)
            } else if *i >= depth {
                Term::var(*i + 1)
            } else {
                Term::var(*i)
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
            dom: abstract_var(dom, target_ix, depth),
            cod: abstract_var(cod, target_ix, depth + 1),
        }),
        Term::Lam { name, dom, body } => Rc::new(Term::Lam {
            name: name.clone(),
            dom: abstract_var(dom, target_ix, depth),
            body: abstract_var(body, target_ix, depth + 1),
        }),
        Term::App(f, a) => Rc::new(Term::App(
            abstract_var(f, target_ix, depth),
            abstract_var(a, target_ix, depth),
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
            fst: abstract_var(fst, target_ix, depth),
            snd: abstract_var(snd, target_ix, depth + 1),
        }),
        Term::Pair { fst, snd, sigma_ty } => Rc::new(Term::Pair {
            fst: abstract_var(fst, target_ix, depth),
            snd: abstract_var(snd, target_ix, depth),
            sigma_ty: abstract_var(sigma_ty, target_ix, depth),
        }),
        Term::Fst(p) => Rc::new(Term::Fst(abstract_var(p, target_ix, depth))),
        Term::Snd(p) => Rc::new(Term::Snd(abstract_var(p, target_ix, depth))),
        Term::UnitS => Rc::new(Term::UnitS),
        Term::TtS => Rc::new(Term::TtS),
        Term::EmptyS => Rc::new(Term::EmptyS),
        Term::Exfalso { target_ty, proof } => Rc::new(Term::Exfalso {
            target_ty: abstract_var(target_ty, target_ix, depth),
            proof: abstract_var(proof, target_ix, depth),
        }),
        Term::ObsEq {
            ty_sort,
            ty,
            lhs,
            rhs,
        } => Rc::new(Term::ObsEq {
            ty_sort: ty_sort.clone(),
            ty: abstract_var(ty, target_ix, depth),
            lhs: abstract_var(lhs, target_ix, depth),
            rhs: abstract_var(rhs, target_ix, depth),
        }),
        Term::Refl { ty_sort, ty, val } => Rc::new(Term::Refl {
            ty_sort: ty_sort.clone(),
            ty: abstract_var(ty, target_ix, depth),
            val: abstract_var(val, target_ix, depth),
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
            ty: abstract_var(ty, target_ix, depth),
            motive: abstract_var(motive, target_ix, depth),
            lhs: abstract_var(lhs, target_ix, depth),
            rhs: abstract_var(rhs, target_ix, depth),
            eq: abstract_var(eq, target_ix, depth),
            proof: abstract_var(proof, target_ix, depth),
        }),
        Term::Cast {
            level,
            from,
            to,
            eq,
            val,
        } => Rc::new(Term::Cast {
            level: level.clone(),
            from: abstract_var(from, target_ix, depth),
            to: abstract_var(to, target_ix, depth),
            eq: abstract_var(eq, target_ix, depth),
            val: abstract_var(val, target_ix, depth),
        }),
        Term::CastRefl {
            level,
            ty,
            eq,
            val,
        } => Rc::new(Term::CastRefl {
            level: level.clone(),
            ty: abstract_var(ty, target_ix, depth),
            eq: abstract_var(eq, target_ix, depth),
            val: abstract_var(val, target_ix, depth),
        }),
        Term::Quot {
            level,
            ty,
            rel,
            equiv,
        } => Rc::new(Term::Quot {
            level: level.clone(),
            ty: abstract_var(ty, target_ix, depth),
            rel: abstract_var(rel, target_ix, depth),
            equiv: abstract_var(equiv, target_ix, depth),
        }),
        Term::QuotMk {
            level,
            ty,
            rel,
            equiv,
            val,
        } => Rc::new(Term::QuotMk {
            level: level.clone(),
            ty: abstract_var(ty, target_ix, depth),
            rel: abstract_var(rel, target_ix, depth),
            equiv: abstract_var(equiv, target_ix, depth),
            val: abstract_var(val, target_ix, depth),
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
            ty: abstract_var(ty, target_ix, depth),
            rel: abstract_var(rel, target_ix, depth),
            equiv: abstract_var(equiv, target_ix, depth),
            motive_sort: motive_sort.clone(),
            motive: abstract_var(motive, target_ix, depth),
            on_mk: abstract_var(on_mk, target_ix, depth),
            resp: abstract_var(resp, target_ix, depth),
            scrut: abstract_var(scrut, target_ix, depth),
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
            params: params
                .iter()
                .map(|p| abstract_var(p, target_ix, depth))
                .collect(),
            motive: abstract_var(motive, target_ix, depth),
            branches: branches
                .iter()
                .map(|b| abstract_var(b, target_ix, depth))
                .collect(),
            scrut: abstract_var(scrut, target_ix, depth),
        }),
    }
}

/// Replace syntactic occurrences of `pattern` (shifted by `depth`) with `Var(depth)`, shifting free vars by +1.
fn replace_subterm_with_var0(term: &Term, pattern: &Term, depth: usize) -> (Rc<Term>, bool) {
    let shifted_pat = pattern.shift(depth as isize, 0);
    if term == shifted_pat.as_ref() {
        return (Term::var(depth), true);
    }
    match term {
        Term::Var(i) => {
            if *i >= depth {
                (Term::var(*i + 1), false)
            } else {
                (Term::var(*i), false)
            }
        }
        Term::Const(_, _) | Term::Sort(_) | Term::UnitS | Term::TtS | Term::EmptyS => {
            (Rc::new(term.clone()), false)
        }
        Term::App(f, a) => {
            let (f2, r1) = replace_subterm_with_var0(f, pattern, depth);
            let (a2, r2) = replace_subterm_with_var0(a, pattern, depth);
            (Term::app(f2, a2), r1 || r2)
        }
        Term::ObsEq {
            ty_sort,
            ty,
            lhs,
            rhs,
        } => {
            let (ty2, r0) = replace_subterm_with_var0(ty, pattern, depth);
            let (l2, r1) = replace_subterm_with_var0(lhs, pattern, depth);
            let (rh2, r2) = replace_subterm_with_var0(rhs, pattern, depth);
            (
                Rc::new(Term::ObsEq {
                    ty_sort: ty_sort.clone(),
                    ty: ty2,
                    lhs: l2,
                    rhs: rh2,
                }),
                r0 || r1 || r2,
            )
        }
        Term::Pi {
            name,
            dom_sort,
            cod_sort,
            dom,
            cod,
        } => {
            let (d2, r1) = replace_subterm_with_var0(dom, pattern, depth);
            let (c2, r2) = replace_subterm_with_var0(cod, pattern, depth + 1);
            (
                Term::pi(name.clone(), dom_sort.clone(), cod_sort.clone(), d2, c2),
                r1 || r2,
            )
        }
        Term::Lam { name, dom, body } => {
            let (d2, r1) = replace_subterm_with_var0(dom, pattern, depth);
            let (b2, r2) = replace_subterm_with_var0(body, pattern, depth + 1);
            (Term::lam(name.clone(), d2, b2), r1 || r2)
        }
        Term::Sigma {
            name,
            fst_sort,
            snd_sort,
            fst,
            snd,
        } => {
            let (f2, r1) = replace_subterm_with_var0(fst, pattern, depth);
            let (s2, r2) = replace_subterm_with_var0(snd, pattern, depth + 1);
            (
                Term::sigma(name.clone(), fst_sort.clone(), snd_sort.clone(), f2, s2),
                r1 || r2,
            )
        }
        Term::Fst(p) => {
            let (p2, r) = replace_subterm_with_var0(p, pattern, depth);
            (Rc::new(Term::Fst(p2)), r)
        }
        Term::Snd(p) => {
            let (p2, r) = replace_subterm_with_var0(p, pattern, depth);
            (Rc::new(Term::Snd(p2)), r)
        }
        Term::QuotMk {
            level,
            ty,
            rel,
            equiv,
            val,
        } => {
            let (v2, r) = replace_subterm_with_var0(val, pattern, depth);
            (
                Rc::new(Term::QuotMk {
                    level: level.clone(),
                    ty: ty.shift(1, depth),
                    rel: rel.shift(1, depth),
                    equiv: equiv.shift(1, depth),
                    val: v2,
                }),
                r,
            )
        }
        other => (other.shift(1, depth), false),
    }
}

// ==================== Equality Combinators ====================

fn mk_refl(ty_sort: &Sort, ty: &Rc<Term>, x: &Rc<Term>) -> Rc<Term> {
    Rc::new(Term::Refl {
        ty_sort: ty_sort.clone(),
        ty: ty.clone(),
        val: x.clone(),
    })
}

fn mk_sym(
    ty_sort: &Sort,
    ty: &Rc<Term>,
    lhs: &Rc<Term>,
    rhs: &Rc<Term>,
    eq: Rc<Term>,
) -> Rc<Term> {
    let motive = Term::lam(
        "z",
        ty.clone(),
        Rc::new(Term::ObsEq {
            ty_sort: ty_sort.clone(),
            ty: ty.shift(1, 0),
            lhs: Term::var(0),
            rhs: lhs.shift(1, 0),
        }),
    );
    Rc::new(Term::SubstS {
        ty_sort: ty_sort.clone(),
        ty: ty.clone(),
        motive,
        lhs: lhs.clone(),
        rhs: rhs.clone(),
        eq,
        proof: mk_refl(ty_sort, ty, lhs),
    })
}

fn mk_trans(
    ty_sort: &Sort,
    ty: &Rc<Term>,
    a: &Rc<Term>,
    b: &Rc<Term>,
    c: &Rc<Term>,
    ab: Rc<Term>,
    bc: Rc<Term>,
) -> Rc<Term> {
    let motive = Term::lam(
        "z",
        ty.clone(),
        Rc::new(Term::ObsEq {
            ty_sort: ty_sort.clone(),
            ty: ty.shift(1, 0),
            lhs: a.shift(1, 0),
            rhs: Term::var(0),
        }),
    );
    Rc::new(Term::SubstS {
        ty_sort: ty_sort.clone(),
        ty: ty.clone(),
        motive,
        lhs: b.clone(),
        rhs: c.clone(),
        eq: bc,
        proof: ab,
    })
}

// ==================== Proof-Producing `omega` (Nat Linear Arithmetic) ====================

fn nat_ty() -> Rc<Term> {
    Term::cnst("Nat", vec![])
}

fn nat_zero() -> Rc<Term> {
    Term::cnst("Nat.zero", vec![])
}

fn nat_lit(n: usize) -> Rc<Term> {
    let mut t = nat_zero();
    for _ in 0..n {
        t = Term::app(Term::cnst("Nat.succ", vec![]), t);
    }
    t
}

fn nat_add(a: Rc<Term>, b: Rc<Term>) -> Rc<Term> {
    Term::apps(Term::cnst("Nat.add", vec![]), [a, b])
}

fn nat_refl(x: &Rc<Term>) -> Rc<Term> {
    mk_refl(&Sort::type0(), &nat_ty(), x)
}

fn nat_sym(a: &Rc<Term>, b: &Rc<Term>, e: Rc<Term>) -> Rc<Term> {
    mk_sym(&Sort::type0(), &nat_ty(), a, b, e)
}

fn nat_trans(a: &Rc<Term>, b: &Rc<Term>, c: &Rc<Term>, ab: Rc<Term>, bc: Rc<Term>) -> Rc<Term> {
    mk_trans(&Sort::type0(), &nat_ty(), a, b, c, ab, bc)
}

fn nat_cong_succ(a: &Rc<Term>, b: &Rc<Term>, e: Rc<Term>) -> Rc<Term> {
    let sa = Term::app(Term::cnst("Nat.succ", vec![]), a.clone());
    let motive = Term::lam(
        "z",
        nat_ty(),
        Rc::new(Term::ObsEq {
            ty_sort: Sort::type0(),
            ty: nat_ty(),
            lhs: sa.shift(1, 0),
            rhs: Term::app(Term::cnst("Nat.succ", vec![]), Term::var(0)),
        }),
    );
    Rc::new(Term::SubstS {
        ty_sort: Sort::type0(),
        ty: nat_ty(),
        motive,
        lhs: a.clone(),
        rhs: b.clone(),
        eq: e,
        proof: nat_refl(&sa),
    })
}

fn nat_cong_add(
    a1: &Rc<Term>,
    a2: &Rc<Term>,
    b1: &Rc<Term>,
    b2: &Rc<Term>,
    ea: Rc<Term>,
    eb: Rc<Term>,
) -> Rc<Term> {
    // First rewrite a1 -> a2 in `a1 + b1 ~ a2 + b1`
    let lhs_orig = nat_add(a1.clone(), b1.clone());
    let mid = nat_add(a2.clone(), b1.clone());
    let rhs_final = nat_add(a2.clone(), b2.clone());
    let m1 = Term::lam(
        "z",
        nat_ty(),
        Rc::new(Term::ObsEq {
            ty_sort: Sort::type0(),
            ty: nat_ty(),
            lhs: lhs_orig.shift(1, 0),
            rhs: nat_add(Term::var(0), b1.shift(1, 0)),
        }),
    );
    let p1 = Rc::new(Term::SubstS {
        ty_sort: Sort::type0(),
        ty: nat_ty(),
        motive: m1,
        lhs: a1.clone(),
        rhs: a2.clone(),
        eq: ea,
        proof: nat_refl(&lhs_orig),
    });
    let m2 = Term::lam(
        "z",
        nat_ty(),
        Rc::new(Term::ObsEq {
            ty_sort: Sort::type0(),
            ty: nat_ty(),
            lhs: mid.shift(1, 0),
            rhs: nat_add(a2.shift(1, 0), Term::var(0)),
        }),
    );
    let p2 = Rc::new(Term::SubstS {
        ty_sort: Sort::type0(),
        ty: nat_ty(),
        motive: m2,
        lhs: b1.clone(),
        rhs: b2.clone(),
        eq: eb,
        proof: nat_refl(&mid),
    });
    nat_trans(&lhs_orig, &mid, &rhs_final, p1, p2)
}

#[derive(Clone, Debug)]
struct NatCanon {
    /// Sorted list of `(key, atom_term)`.
    atoms: Vec<(String, Rc<Term>)>,
    c: usize,
}

impl NatCanon {
    fn to_term(&self) -> Rc<Term> {
        let mut acc = nat_lit(self.c);
        for (_, a) in self.atoms.iter().rev() {
            acc = nat_add(a.clone(), acc);
        }
        acc
    }

    fn matches(&self, other: &NatCanon) -> bool {
        self.c == other.c
            && self.atoms.len() == other.atoms.len()
            && self
                .atoms
                .iter()
                .zip(other.atoms.iter())
                .all(|((k1, t1), (k2, t2))| k1 == k2 && t1 == t2)
    }
}

/// Prove `Nat.succ (canon) ~ canon_with_c_plus_1`.
fn prove_succ_push(canon: &NatCanon) -> (NatCanon, Rc<Term>) {
    if canon.atoms.is_empty() {
        let next = NatCanon {
            atoms: vec![],
            c: canon.c + 1,
        };
        let t = next.to_term();
        return (next, nat_refl(&t));
    }
    // `S (a + rest) ~ a + S rest ~ a + rest'`
    let a = canon.atoms[0].1.clone();
    let rest_canon = NatCanon {
        atoms: canon.atoms[1..].to_vec(),
        c: canon.c,
    };
    let rest_t = rest_canon.to_term();
    let s_a_rest = Term::app(Term::cnst("Nat.succ", vec![]), nat_add(a.clone(), rest_t.clone()));
    let a_s_rest = nat_add(a.clone(), Term::app(Term::cnst("Nat.succ", vec![]), rest_t.clone()));
    // `Nat.add_succ a rest : a + S rest ~ S (a + rest)` -> sym gives `S (a + rest) ~ a + S rest`
    let p1 = nat_sym(
        &a_s_rest,
        &s_a_rest,
        Term::apps(Term::cnst("Nat.add_succ", vec![]), [a.clone(), rest_t.clone()]),
    );
    let (next_rest, p_rest) = prove_succ_push(&rest_canon);
    let next_rest_t = next_rest.to_term();
    let a_next_rest = nat_add(a.clone(), next_rest_t.clone());
    let p2 = nat_cong_add(
        &a,
        &a,
        &Term::app(Term::cnst("Nat.succ", vec![]), rest_t),
        &next_rest_t,
        nat_refl(&a),
        p_rest,
    );
    let mut new_atoms = vec![canon.atoms[0].clone()];
    new_atoms.extend(next_rest.atoms);
    let out = NatCanon {
        atoms: new_atoms,
        c: next_rest.c,
    };
    (out, nat_trans(&s_a_rest, &a_s_rest, &a_next_rest, p1, p2))
}

/// Prove `a + canon ~ insert_sorted(a, canon)`.
fn prove_insert_atom(key: String, a: Rc<Term>, canon: &NatCanon) -> (NatCanon, Rc<Term>) {
    if canon.atoms.is_empty() || key <= canon.atoms[0].0 {
        let mut atoms = vec![(key, a)];
        atoms.extend(canon.atoms.clone());
        let out = NatCanon { atoms, c: canon.c };
        let t = out.to_term();
        return (out, nat_refl(&t));
    }
    // `a + (b + rest) ~ (a + b) + rest ~ (b + a) + rest ~ b + (a + rest) ~ b + canon'`
    let b = canon.atoms[0].1.clone();
    let rest = NatCanon {
        atoms: canon.atoms[1..].to_vec(),
        c: canon.c,
    };
    let rest_t = rest.to_term();
    let t0 = nat_add(a.clone(), nat_add(b.clone(), rest_t.clone()));
    let t1 = nat_add(nat_add(a.clone(), b.clone()), rest_t.clone());
    let t2 = nat_add(nat_add(b.clone(), a.clone()), rest_t.clone());
    let t3 = nat_add(b.clone(), nat_add(a.clone(), rest_t.clone()));

    let p01 = nat_sym(
        &t1,
        &t0,
        Term::apps(
            Term::cnst("Nat.add_assoc", vec![]),
            [a.clone(), b.clone(), rest_t.clone()],
        ),
    );
    let p_comm = Term::apps(Term::cnst("Nat.add_comm", vec![]), [a.clone(), b.clone()]);
    let p12 = nat_cong_add(
        &nat_add(a.clone(), b.clone()),
        &nat_add(b.clone(), a.clone()),
        &rest_t,
        &rest_t,
        p_comm,
        nat_refl(&rest_t),
    );
    let p23 = Term::apps(
        Term::cnst("Nat.add_assoc", vec![]),
        [b.clone(), a.clone(), rest_t.clone()],
    );
    let (next_rest, p_rec) = prove_insert_atom(key, a.clone(), &rest);
    let next_rest_t = next_rest.to_term();
    let t4 = nat_add(b.clone(), next_rest_t.clone());
    let p34 = nat_cong_add(
        &b,
        &b,
        &nat_add(a, rest_t),
        &next_rest_t,
        nat_refl(&b),
        p_rec,
    );

    let p02 = nat_trans(&t0, &t1, &t2, p01, p12);
    let p03 = nat_trans(&t0, &t2, &t3, p02, p23);
    let p04 = nat_trans(&t0, &t3, &t4, p03, p34);

    let mut atoms = vec![canon.atoms[0].clone()];
    atoms.extend(next_rest.atoms);
    (NatCanon { atoms, c: next_rest.c }, p04)
}

/// Prove `k + canon ~ canon_with_c_plus_k`.
fn prove_add_const(k: usize, canon: &NatCanon) -> (NatCanon, Rc<Term>) {
    if k == 0 {
        let p = Term::app(Term::cnst("Nat.zero_add", vec![]), canon.to_term());
        return (canon.clone(), p);
    }
    // `(S k') + canon ≡ S (k' + canon) ~ S (canon') ~ canon''`
    let (mid_c, p_rec) = prove_add_const(k - 1, canon);
    let s_lhs = Term::app(
        Term::cnst("Nat.succ", vec![]),
        nat_add(nat_lit(k - 1), canon.to_term()),
    );
    let s_mid = Term::app(Term::cnst("Nat.succ", vec![]), mid_c.to_term());
    let p1 = nat_cong_succ(&nat_add(nat_lit(k - 1), canon.to_term()), &mid_c.to_term(), p_rec);
    let (out_c, p2) = prove_succ_push(&mid_c);
    let p = nat_trans(&s_lhs, &s_mid, &out_c.to_term(), p1, p2);
    (out_c, p)
}

/// Prove `c1 + c2 ~ merged(c1, c2)`.
fn prove_merge_canon(c1: &NatCanon, c2: &NatCanon) -> (NatCanon, Rc<Term>) {
    if c1.atoms.is_empty() {
        return prove_add_const(c1.c, c2);
    }
    // `(a + rest1) + c2 ~ a + (rest1 + c2) ~ a + merged(rest1, c2) ~ insert(a, merged)`
    let a = c1.atoms[0].1.clone();
    let key = c1.atoms[0].0.clone();
    let rest1 = NatCanon {
        atoms: c1.atoms[1..].to_vec(),
        c: c1.c,
    };
    let rest1_t = rest1.to_term();
    let c2_t = c2.to_term();
    let t0 = nat_add(nat_add(a.clone(), rest1_t.clone()), c2_t.clone());
    let t1 = nat_add(a.clone(), nat_add(rest1_t.clone(), c2_t.clone()));
    let p01 = Term::apps(
        Term::cnst("Nat.add_assoc", vec![]),
        [a.clone(), rest1_t.clone(), c2_t.clone()],
    );
    let (merged_rest, p_rec) = prove_merge_canon(&rest1, c2);
    let mr_t = merged_rest.to_term();
    let t2 = nat_add(a.clone(), mr_t.clone());
    let p12 = nat_cong_add(
        &a,
        &a,
        &nat_add(rest1_t, c2_t),
        &mr_t,
        nat_refl(&a),
        p_rec,
    );
    let (out, p23) = prove_insert_atom(key, a, &merged_rest);
    let p02 = nat_trans(&t0, &t1, &t2, p01, p12);
    let p03 = nat_trans(&t0, &t2, &out.to_term(), p02, p23);
    (out, p03)
}

/// Unpack `a + b` whether folded (`Nat.add a b`) or NbE-unfolded (`Nat.rec ... a b`).
fn try_unpack_nat_add(t: &Rc<Term>) -> Option<(Rc<Term>, Rc<Term>)> {
    let Term::App(f, rhs) = t.as_ref() else {
        return None;
    };
    match f.as_ref() {
        Term::App(ff, lhs) => {
            if let Term::Const(n, _) = ff.as_ref() {
                if n == "Nat.add" {
                    return Some((lhs.clone(), rhs.clone()));
                }
            }
            None
        }
        Term::IndRec {
            ind_name,
            branches,
            scrut,
            ..
        } if ind_name == "Nat" && branches.len() == 2 => {
            // Check exact unfolded `Nat.add` branches:
            // branch 0: `λ b, b`
            // branch 1: `λ k ih b, Nat.succ (ih b)`
            let b0_ok = matches!(
                branches[0].as_ref(),
                Term::Lam { body, .. } if matches!(body.as_ref(), Term::Var(0))
            );
            let b1_ok = matches!(
                branches[1].as_ref(),
                Term::Lam { body: b1, .. } if matches!(
                    b1.as_ref(),
                    Term::Lam { body: b2, .. } if matches!(
                        b2.as_ref(),
                        Term::Lam { body: b3, .. } if matches!(
                            b3.as_ref(),
                            Term::App(s, inner) if matches!(s.as_ref(), Term::Const(sn, _) if sn == "Nat.succ")
                                && matches!(inner.as_ref(), Term::App(ih, bv) if matches!(ih.as_ref(), Term::Var(1)) && matches!(bv.as_ref(), Term::Var(0)))
                        )
                    )
                )
            );
            if b0_ok && b1_ok {
                Some((scrut.clone(), rhs.clone()))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Recursively normalize any `Nat` term `t` and produce a kernel-verified proof `t ~ canon(t)`.
fn prove_nat_norm(t: &Rc<Term>) -> (NatCanon, Rc<Term>) {
    if let Some((lhs, rhs)) = try_unpack_nat_add(t) {
        let (cl, pl) = prove_nat_norm(&lhs);
        let (cr, pr) = prove_nat_norm(&rhs);
        let mid = nat_add(cl.to_term(), cr.to_term());
        let p1 = nat_cong_add(&lhs, &cl.to_term(), &rhs, &cr.to_term(), pl, pr);
        let (out, p2) = prove_merge_canon(&cl, &cr);
        return (out.clone(), nat_trans(t, &mid, &out.to_term(), p1, p2));
    }
    match t.as_ref() {
        Term::Const(n, _) if n == "Nat.zero" => (
            NatCanon {
                atoms: vec![],
                c: 0,
            },
            nat_refl(t),
        ),
        Term::App(f, a) => {
            if let Term::Const(n, _) = f.as_ref() {
                if n == "Nat.succ" {
                    let (inner_c, p_inner) = prove_nat_norm(a);
                    let s_inner = Term::app(Term::cnst("Nat.succ", vec![]), inner_c.to_term());
                    let p1 = nat_cong_succ(a, &inner_c.to_term(), p_inner);
                    let (out, p2) = prove_succ_push(&inner_c);
                    return (out.clone(), nat_trans(t, &s_inner, &out.to_term(), p1, p2));
                }
            }
            let key = format!("{t:?}");
            let canon = NatCanon {
                atoms: vec![(key, t.clone())],
                c: 0,
            };
            let p = nat_sym(
                &canon.to_term(),
                t,
                Term::app(Term::cnst("Nat.add_zero", vec![]), t.clone()),
            );
            (canon, p)
        }
        _ => {
            let key = format!("{t:?}");
            let canon = NatCanon {
                atoms: vec![(key, t.clone())],
                c: 0,
            };
            let p = nat_sym(
                &canon.to_term(),
                t,
                Term::app(Term::cnst("Nat.add_zero", vec![]), t.clone()),
            );
            (canon, p)
        }
    }
}

/// Prove `lhs ~ rhs` if they normalize to the exact same `NatCanon`.
fn prove_nat_rearrange(lhs: &Rc<Term>, rhs: &Rc<Term>) -> Option<Rc<Term>> {
    let (cl, pl) = prove_nat_norm(lhs);
    let (cr, pr) = prove_nat_norm(rhs);
    if cl.matches(&cr) {
        let ct = cl.to_term();
        Some(nat_trans(lhs, &ct, rhs, pl, nat_sym(rhs, &ct, pr)))
    } else {
        None
    }
}

/// Proof-producing `omega` solver for `Nat` additive equalities (with optional hypotheses & cancellation!).
fn solve_omega(
    elab: &ElabState,
    ctx: &ElabCtx,
    target: &Rc<Val>,
    span: Span,
) -> Result<Rc<Term>, ElabError> {
    // Verify required prelude lemmas exist
    for req in [
        "Nat.add_zero",
        "Nat.zero_add",
        "Nat.add_succ",
        "Nat.add_assoc",
        "Nat.add_comm",
        "Nat.add_left_cancel",
    ] {
        if elab.env.get(req).is_none() {
            return Err(ElabError::new(
                format!("`omega` requires prelude lemma `{req}`"),
                span,
            ));
        }
    }

    // If goal already reduced to `UnitS`, done!
    if matches!(target.as_ref(), Val::UnitS) {
        return Ok(Rc::new(Term::TtS));
    }

    let (_, ty_v, lhs_v, rhs_v) = extract_goal_eq(&elab.env, ctx, target, span)?;
    if !matches!(ty_v.as_ref(), Val::Ind { name, .. } if name == "Nat") {
        return Err(ElabError::new(
            "`omega` currently solves `Nat` linear additive equalities",
            span,
        ));
    }

    let lhs_t = nbe::quote(&elab.env, ctx.lvl(), &lhs_v)
        .map_err(|e| ElabError::new(e.0, span))?;
    let rhs_t = nbe::quote(&elab.env, ctx.lvl(), &rhs_v)
        .map_err(|e| ElabError::new(e.0, span))?;

    // 1. Direct rearrangement without hypotheses
    if let Some(p) = prove_nat_rearrange(&lhs_t, &rhs_t) {
        return Ok(p);
    }

    // 2. Collect all `Nat` equality hypotheses from local context (in both orientations!)
    let mut hyps: Vec<(Rc<Term>, Rc<Term>, Rc<Term>)> = Vec::new();
    for (lvl, hty) in ctx.types.iter().enumerate() {
        if let Val::Neutral(n) = hty.as_ref() {
            if let Neutral::ObsEq { ty, lhs, rhs, .. } = n.as_ref() {
                if matches!(ty.as_ref(), Val::Ind { name, .. } if name == "Nat") {
                    let ix = ctx.lvl() - 1 - lvl;
                    let hl = nbe::quote(&elab.env, ctx.lvl(), lhs)
                        .map_err(|e| ElabError::new(e.0, span))?;
                    let hr = nbe::quote(&elab.env, ctx.lvl(), rhs)
                        .map_err(|e| ElabError::new(e.0, span))?;
                    let hvar = Term::var(ix);
                    hyps.push((hvar.clone(), hl.clone(), hr.clone()));
                    hyps.push((nat_sym(&hl, &hr, hvar), hr, hl));
                }
            }
        }
    }

    // Helper: given `h_eq : h_l ~ h_r`, try proving `lhs ~ rhs` via `Nat.add_left_cancel`:
    //   `h_l + lhs ~ h_r + lhs ~ h_l + rhs  ==>  lhs ~ rhs`!
    let try_with_eq = |h_eq: Rc<Term>, h_l: &Rc<Term>, h_r: &Rc<Term>| -> Option<Rc<Term>> {
        let hl_lhs = nat_add(h_l.clone(), lhs_t.clone());
        let hr_lhs = nat_add(h_r.clone(), lhs_t.clone());
        let hl_rhs = nat_add(h_l.clone(), rhs_t.clone());
        let p2 = prove_nat_rearrange(&hr_lhs, &hl_rhs)?;
        let p1 = nat_cong_add(h_l, h_r, &lhs_t, &lhs_t, h_eq, nat_refl(&lhs_t));
        let p_all = nat_trans(&hl_lhs, &hr_lhs, &hl_rhs, p1, p2);
        Some(Term::apps(
            Term::cnst("Nat.add_left_cancel", vec![]),
            [h_l.clone(), lhs_t.clone(), rhs_t.clone(), p_all],
        ))
    };

    // 2a. Try single hypothesis
    for (heq, hl, hr) in &hyps {
        if let Some(p) = try_with_eq(heq.clone(), hl, hr) {
            return Ok(p);
        }
    }

    // 2b. Try sums of two hypotheses `h1 + h2 : (hl1 + hl2) ~ (hr1 + hr2)`
    for (i, (heq1, hl1, hr1)) in hyps.iter().enumerate() {
        for (j, (heq2, hl2, hr2)) in hyps.iter().enumerate() {
            if i / 2 == j / 2 {
                continue; // skip pairing a hypothesis with itself/its flip
            }
            let sum_l = nat_add(hl1.clone(), hl2.clone());
            let sum_r = nat_add(hr1.clone(), hr2.clone());
            let sum_eq = nat_cong_add(hl1, hr1, hl2, hr2, heq1.clone(), heq2.clone());
            if let Some(p) = try_with_eq(sum_eq, &sum_l, &sum_r) {
                return Ok(p);
            }
        }
    }

    Err(ElabError::new(
        format!(
            "`omega` could not prove `{} ~ {}`",
            lhs_t.pretty(&ctx.names),
            rhs_t.pretty(&ctx.names)
        ),
        span,
    ))
}
