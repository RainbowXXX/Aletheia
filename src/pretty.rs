//! Non-TCB pretty-printing and display utilities for core `Term`s.

use std::fmt;

use crate::core::Term;
use crate::level::Sort;

impl Term {
    /// Pretty-print a core term given a stack of binder names (outermost first).
    pub fn pretty(&self, names: &[String]) -> String {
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
                format!(
                    "exfalso ({}) ({})",
                    target_ty.pretty(names),
                    proof.pretty(names)
                )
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
