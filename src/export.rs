use std::fmt::Write;
use std::fs;
use std::path::Path;

use crate::core::{DeclEntry, Environment, InductiveDecl, Term};
use crate::level::{Level, Sort};

/// Export a verified kernel `Environment` to the standalone `.alecore` S-expression format
/// for independent external verification (e.g. by the Lean 4 `aletheia-check` checker).
///
/// This module is strictly outside the TCB: it only serializes declarations in verified
/// dependency order, omitting precomputed metadata (`ty_sort`, `ctor_type`, `rec_shape`)
/// so the external checker must independently recompute and verify every check from scratch.
pub fn export_env(env: &Environment) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "(alecore 1");
    for name in env.names() {
        let Some(entry) = env.get(name) else {
            continue;
        };
        match entry {
            DeclEntry::Axiom {
                univ_params,
                ty,
                noncomputable,
                ..
            } => {
                out.push_str("  (axiom ");
                write_str(&mut out, name);
                out.push(' ');
                write_str_list(&mut out, univ_params);
                out.push(' ');
                write_term(&mut out, ty);
                out.push(' ');
                write_bool(&mut out, *noncomputable);
                out.push_str(")\n");
            }
            DeclEntry::Def {
                univ_params,
                ty,
                body,
                is_theorem,
                noncomputable,
                ..
            } => {
                out.push_str("  (def ");
                write_str(&mut out, name);
                out.push(' ');
                write_str_list(&mut out, univ_params);
                out.push(' ');
                write_term(&mut out, ty);
                out.push(' ');
                write_term(&mut out, body);
                out.push(' ');
                write_bool(&mut out, *is_theorem);
                out.push(' ');
                write_bool(&mut out, *noncomputable);
                out.push_str(")\n");
            }
            DeclEntry::Inductive(ind) => {
                write_inductive(&mut out, ind);
            }
            DeclEntry::Ctor { .. } => {
                // Constructors are embedded inside `Inductive` and independently re-derived.
            }
        }
    }
    out.push_str(")\n");
    out
}

/// Export a verified kernel `Environment` directly to a `.alecore` file on disk.
pub fn export_env_to_file(env: &Environment, path: &Path) -> Result<(), String> {
    let content = export_env(env);
    fs::write(path, content).map_err(|e| format!("failed to write `{}`: {e}", path.display()))
}

fn write_inductive(out: &mut String, ind: &InductiveDecl) {
    out.push_str("  (inductive ");
    write_str(out, &ind.name);
    out.push(' ');
    write_str_list(out, &ind.univ_params);
    out.push_str(" (");
    for (i, p) in ind.params.iter().enumerate() {
        if i > 0 {
            out.push(' ');
        }
        out.push_str("(param ");
        write_str(out, &p.name);
        out.push(' ');
        write_term(out, &p.ty);
        out.push(' ');
        write_sort(out, &p.sort);
        out.push(')');
    }
    out.push_str(") ");
    write_sort(out, &ind.sort);
    out.push_str(" (");
    for (i, c) in ind.ctors.iter().enumerate() {
        if i > 0 {
            out.push(' ');
        }
        out.push_str("(ctor ");
        write_str(out, &c.name);
        out.push_str(" (");
        for (j, f) in c.fields.iter().enumerate() {
            if j > 0 {
                out.push(' ');
            }
            out.push_str("(field ");
            write_str(out, &f.name);
            out.push(' ');
            write_term(out, &f.ty);
            out.push(' ');
            write_sort(out, &f.sort);
            out.push(')');
        }
        out.push_str("))");
    }
    out.push_str("))\n");
}

fn write_bool(out: &mut String, b: bool) {
    out.push_str(if b { "true" } else { "false" });
}

fn write_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
}

fn write_str_list(out: &mut String, list: &[String]) {
    out.push('(');
    for (i, s) in list.iter().enumerate() {
        if i > 0 {
            out.push(' ');
        }
        write_str(out, s);
    }
    out.push(')');
}

fn write_level(out: &mut String, lvl: &Level) {
    match lvl {
        Level::Zero => out.push_str("(z)"),
        Level::Succ(l) => {
            out.push_str("(s ");
            write_level(out, l);
            out.push(')');
        }
        Level::Max(a, b) => {
            out.push_str("(m ");
            write_level(out, a);
            out.push(' ');
            write_level(out, b);
            out.push(')');
        }
        Level::Param(p) => {
            out.push_str("(p ");
            write_str(out, p);
            out.push(')');
        }
    }
}

fn write_level_list(out: &mut String, list: &[std::rc::Rc<Level>]) {
    out.push('(');
    for (i, l) in list.iter().enumerate() {
        if i > 0 {
            out.push(' ');
        }
        write_level(out, l);
    }
    out.push(')');
}

fn write_sort(out: &mut String, sort: &Sort) {
    match sort {
        Sort::SProp => out.push_str("(sprop)"),
        Sort::Type(l) => {
            out.push_str("(type ");
            write_level(out, l);
            out.push(')');
        }
    }
}

fn write_term_list(out: &mut String, list: &[std::rc::Rc<Term>]) {
    out.push('(');
    for (i, t) in list.iter().enumerate() {
        if i > 0 {
            out.push(' ');
        }
        write_term(out, t);
    }
    out.push(')');
}

fn write_term(out: &mut String, term: &Term) {
    match term {
        Term::Var(ix) => {
            let _ = write!(out, "(var {ix})");
        }
        Term::Const(name, ls) => {
            out.push_str("(const ");
            write_str(out, name);
            out.push(' ');
            write_level_list(out, ls);
            out.push(')');
        }
        Term::Sort(s) => {
            out.push_str("(sort ");
            write_sort(out, s);
            out.push(')');
        }
        Term::Pi {
            name,
            dom_sort,
            cod_sort,
            dom,
            cod,
        } => {
            out.push_str("(pi ");
            write_str(out, name);
            out.push(' ');
            write_sort(out, dom_sort);
            out.push(' ');
            write_sort(out, cod_sort);
            out.push(' ');
            write_term(out, dom);
            out.push(' ');
            write_term(out, cod);
            out.push(')');
        }
        Term::Lam { name, dom, body } => {
            out.push_str("(lam ");
            write_str(out, name);
            out.push(' ');
            write_term(out, dom);
            out.push(' ');
            write_term(out, body);
            out.push(')');
        }
        Term::App(f, a) => {
            out.push_str("(app ");
            write_term(out, f);
            out.push(' ');
            write_term(out, a);
            out.push(')');
        }
        Term::Sigma {
            name,
            fst_sort,
            snd_sort,
            fst,
            snd,
        } => {
            out.push_str("(sigma ");
            write_str(out, name);
            out.push(' ');
            write_sort(out, fst_sort);
            out.push(' ');
            write_sort(out, snd_sort);
            out.push(' ');
            write_term(out, fst);
            out.push(' ');
            write_term(out, snd);
            out.push(')');
        }
        Term::Pair { fst, snd, sigma_ty } => {
            out.push_str("(pair ");
            write_term(out, fst);
            out.push(' ');
            write_term(out, snd);
            out.push(' ');
            write_term(out, sigma_ty);
            out.push(')');
        }
        Term::Fst(p) => {
            out.push_str("(fst ");
            write_term(out, p);
            out.push(')');
        }
        Term::Snd(p) => {
            out.push_str("(snd ");
            write_term(out, p);
            out.push(')');
        }
        Term::UnitS => out.push_str("(units)"),
        Term::TtS => out.push_str("(tts)"),
        Term::EmptyS => out.push_str("(emptys)"),
        Term::Exfalso { target_ty, proof } => {
            out.push_str("(exfalso ");
            write_term(out, target_ty);
            out.push(' ');
            write_term(out, proof);
            out.push(')');
        }
        Term::ObsEq {
            ty_sort,
            ty,
            lhs,
            rhs,
        } => {
            out.push_str("(obseq ");
            write_sort(out, ty_sort);
            out.push(' ');
            write_term(out, ty);
            out.push(' ');
            write_term(out, lhs);
            out.push(' ');
            write_term(out, rhs);
            out.push(')');
        }
        Term::Refl { ty_sort, ty, val } => {
            out.push_str("(refl ");
            write_sort(out, ty_sort);
            out.push(' ');
            write_term(out, ty);
            out.push(' ');
            write_term(out, val);
            out.push(')');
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
            out.push_str("(substs ");
            write_sort(out, ty_sort);
            out.push(' ');
            write_term(out, ty);
            out.push(' ');
            write_term(out, motive);
            out.push(' ');
            write_term(out, lhs);
            out.push(' ');
            write_term(out, rhs);
            out.push(' ');
            write_term(out, eq);
            out.push(' ');
            write_term(out, proof);
            out.push(')');
        }
        Term::Cast {
            level,
            from,
            to,
            eq,
            val,
        } => {
            out.push_str("(cast ");
            write_level(out, level);
            out.push(' ');
            write_term(out, from);
            out.push(' ');
            write_term(out, to);
            out.push(' ');
            write_term(out, eq);
            out.push(' ');
            write_term(out, val);
            out.push(')');
        }
        Term::CastRefl {
            level,
            ty,
            eq,
            val,
        } => {
            out.push_str("(castrefl ");
            write_level(out, level);
            out.push(' ');
            write_term(out, ty);
            out.push(' ');
            write_term(out, eq);
            out.push(' ');
            write_term(out, val);
            out.push(')');
        }
        Term::Quot {
            level,
            ty,
            rel,
            equiv,
        } => {
            out.push_str("(quot ");
            write_level(out, level);
            out.push(' ');
            write_term(out, ty);
            out.push(' ');
            write_term(out, rel);
            out.push(' ');
            write_term(out, equiv);
            out.push(')');
        }
        Term::QuotMk {
            level,
            ty,
            rel,
            equiv,
            val,
        } => {
            out.push_str("(quotmk ");
            write_level(out, level);
            out.push(' ');
            write_term(out, ty);
            out.push(' ');
            write_term(out, rel);
            out.push(' ');
            write_term(out, equiv);
            out.push(' ');
            write_term(out, val);
            out.push(')');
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
            out.push_str("(quotrec ");
            write_level(out, level);
            out.push(' ');
            write_term(out, ty);
            out.push(' ');
            write_term(out, rel);
            out.push(' ');
            write_term(out, equiv);
            out.push(' ');
            write_sort(out, motive_sort);
            out.push(' ');
            write_term(out, motive);
            out.push(' ');
            write_term(out, on_mk);
            out.push(' ');
            write_term(out, resp);
            out.push(' ');
            write_term(out, scrut);
            out.push(')');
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
            out.push_str("(indrec ");
            write_str(out, ind_name);
            out.push(' ');
            write_level_list(out, levels);
            out.push(' ');
            write_sort(out, motive_sort);
            out.push(' ');
            write_term_list(out, params);
            out.push(' ');
            write_term(out, motive);
            out.push(' ');
            write_term_list(out, branches);
            out.push(' ');
            write_term(out, scrut);
            out.push(')');
        }
    }
}
