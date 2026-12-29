use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

use crate::core::{CtorDecl, DeclEntry, Environment, FieldDecl, InductiveDecl, ParamDecl, RecShape, Term};
use crate::kernel::{self, LocalCtx};
use crate::level::{Level, Sort};
use crate::lexer;
use crate::nbe::{self, Closure, Val};
use crate::parser::Parser;
use crate::surface::*;
use crate::tactic;

#[derive(Clone, Debug)]
pub struct ElabError {
    pub msg: String,
    pub span: Option<Span>,
}

impl ElabError {
    pub fn new(msg: impl Into<String>, span: Span) -> Self {
        Self {
            msg: msg.into(),
            span: Some(span),
        }
    }

    pub fn plain(msg: impl Into<String>) -> Self {
        Self {
            msg: msg.into(),
            span: None,
        }
    }
}

impl std::fmt::Display for ElabError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some(s) = self.span {
            write!(f, "Elaboration error at {s}: {}", self.msg)
        } else {
            write!(f, "Elaboration error: {}", self.msg)
        }
    }
}

impl std::error::Error for ElabError {}

impl From<crate::kernel::KernelError> for ElabError {
    fn from(e: crate::kernel::KernelError) -> Self {
        ElabError::plain(e.0)
    }
}

pub(crate) fn fmt_val(env: &Environment, lvl: usize, names: &[String], v: &Val) -> String {
    nbe::quote(env, lvl, v)
        .map(|t| t.pretty(names))
        .unwrap_or_else(|e| format!("<unquotable: {e}>"))
}

#[derive(Clone, Debug)]
pub struct StructureInfo {
    pub name: String,
    pub ctor_name: String,
    pub n_params: usize,
    pub fields: Vec<String>,
    pub is_class: bool,
}

#[derive(Clone, Debug)]
pub struct InstanceEntry {
    pub name: String,
    pub class_name: String,
    pub univ_params: Vec<String>,
    pub ty: Rc<Term>,
}

#[derive(Clone, Debug)]
pub struct QuotientInfo {
    pub name: String,
    pub level: Rc<Level>,
    pub base_ty: Rc<Term>,
    pub rel: Rc<Term>,
    pub equiv: Rc<Term>,
}

/// Information about an enclosing structurally recursive definition being elaborated.
#[derive(Clone, Debug)]
pub struct RecDefInfo {
    pub fn_name: String,
    /// Parameter index of the recursive scrutinee (0-based in `def` params).
    pub rec_param_idx: usize,
    /// Index of the recursive scrutinee among explicit params only (when implicit args are omitted in self-call).
    pub rec_explicit_idx: usize,
    /// Leading parameters before `rec_param_idx`: `(de Bruijn level, BinderKind)`.
    pub leading_params: Vec<(usize, BinderKind)>,
    /// Total number of `def` params.
    pub total_params: usize,
    /// Remaining param names after `rec_param_idx` (captured in motive).
    pub trailing_param_names: Vec<String>,
    /// Active recursive field de Bruijn level -> `(de Bruijn level of IH in ElabCtx, higher-order arity)`.
    pub ih_map: HashMap<usize, (usize, usize)>,
}

#[derive(Clone, Default)]
pub struct ElabCtx {
    pub names: Vec<String>,
    pub types: Vec<Rc<Val>>,
    pub vals: Vec<Rc<Val>>,
    pub kinds: Vec<BinderKind>,
    pub rec_info: Option<RecDefInfo>,
}

impl ElabCtx {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn lvl(&self) -> usize {
        self.vals.len()
    }

    pub fn push(&mut self, name: String, ty: Rc<Val>, kind: BinderKind) {
        let lvl = self.vals.len();
        self.names.push(name);
        self.types.push(ty);
        self.vals.push(Val::var(lvl));
        self.kinds.push(kind);
    }

    pub fn pop(&mut self) {
        self.names.pop();
        self.types.pop();
        self.vals.pop();
        self.kinds.pop();
    }

    /// Look up a local variable by name, returning `(de Bruijn index, type)`.
    pub fn lookup(&self, name: &str) -> Option<(usize, Rc<Val>)> {
        for (lvl, n) in self.names.iter().enumerate().rev() {
            if n == name {
                let ix = self.names.len() - 1 - lvl;
                return Some((ix, self.types[lvl].clone()));
            }
        }
        None
    }

    pub fn to_kernel_ctx(&self) -> LocalCtx {
        LocalCtx {
            names: self.names.clone(),
            types: self.types.clone(),
            vals: self.vals.clone(),
            fuel: nbe::Fuel::default_budget(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ModuleLoadState {
    Loading,
    Loaded,
}

#[derive(Clone)]
pub struct ElabState {
    pub env: Environment,
    pub binder_infos: HashMap<String, Vec<BinderKind>>,
    pub structures: HashMap<String, StructureInfo>,
    pub instances: HashMap<String, Vec<InstanceEntry>>,
    pub quotients: HashMap<String, QuotientInfo>,
    pub simp_lemmas: Vec<String>,
    pub search_paths: Vec<PathBuf>,
    pub loaded_files: HashMap<PathBuf, ModuleLoadState>,
    pub outputs: Vec<String>,
    pub instance_counter: usize,
}

impl ElabState {
    pub fn new() -> Self {
        Self {
            env: Environment::new(),
            binder_infos: HashMap::new(),
            structures: HashMap::new(),
            instances: HashMap::new(),
            quotients: HashMap::new(),
            simp_lemmas: Vec::new(),
            search_paths: vec![PathBuf::from("."), PathBuf::from("stdlib")],
            loaded_files: HashMap::new(),
            outputs: Vec::new(),
            instance_counter: 0,
        }
    }

    pub fn add_search_path(&mut self, path: impl Into<PathBuf>) {
        self.search_paths.push(path.into());
    }

    /// Parse and elaborate a source string.
    pub fn load_source(&mut self, src: &str, base_dir: Option<&Path>) -> Result<(), ElabError> {
        let tokens = lexer::lex(src).map_err(|e| ElabError::new(e.msg, e.span))?;
        let mut parser = Parser::new(tokens);
        let decls = parser
            .parse_file()
            .map_err(|e| ElabError::new(e.msg, e.span))?;
        for decl in decls {
            self.elab_decl(&decl, base_dir)?;
        }
        Ok(())
    }

    /// Load a `.ale` file from disk transactionally:
    /// on any read/parse/elaboration error, rolls back all environment & metadata changes!
    pub fn load_file(&mut self, path: &Path) -> Result<(), ElabError> {
        let canon = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
        match self.loaded_files.get(&canon) {
            Some(ModuleLoadState::Loaded) => return Ok(()),
            Some(ModuleLoadState::Loading) => {
                return Err(ElabError::plain(format!(
                    "cyclic import detected while loading `{}`",
                    path.display()
                )));
            }
            None => {}
        }
        let snapshot = self.clone();
        self.loaded_files.insert(canon.clone(), ModuleLoadState::Loading);
        let result = (|| {
            let src = std::fs::read_to_string(path).map_err(|e| {
                ElabError::plain(format!("failed to read `{}`: {e}", path.display()))
            })?;
            self.load_source(&src, path.parent())
        })();
        match result {
            Ok(()) => {
                self.loaded_files.insert(canon, ModuleLoadState::Loaded);
                Ok(())
            }
            Err(e) => {
                *self = snapshot;
                Err(e)
            }
        }
    }

    fn resolve_import(&self, spec: &str, base_dir: Option<&Path>) -> Option<PathBuf> {
        let rel = if spec.ends_with(".ale") {
            PathBuf::from(spec)
        } else {
            PathBuf::from(format!("{}.ale", spec.replace('.', "/")))
        };
        if let Some(dir) = base_dir {
            let p = dir.join(&rel);
            if p.exists() {
                return Some(p);
            }
        }
        for sp in &self.search_paths {
            let p = sp.join(&rel);
            if p.exists() {
                return Some(p);
            }
        }
        if rel.exists() {
            return Some(rel);
        }
        None
    }

    pub fn elab_decl(&mut self, decl: &SDecl, base_dir: Option<&Path>) -> Result<(), ElabError> {
        match decl {
            SDecl::Import(spec, span) => {
                let path = self.resolve_import(spec, base_dir).ok_or_else(|| {
                    ElabError::new(format!("cannot resolve import `{spec}`"), *span)
                })?;
                self.load_file(&path)
            }

            SDecl::Axiom {
                name,
                univ_params,
                binders,
                ty,
                noncomputable,
                span,
            } => {
                let mut ctx = ElabCtx::new();
                let (flat_binders, binder_kinds) = self.elab_binders(&mut ctx, binders)?;
                let (ret_ty, ret_sort) = self.elab_type(&mut ctx, ty)?;
                let full_ty = wrap_pi(flat_binders, ret_ty, ret_sort);
                kernel::add_axiom(
                    &mut self.env,
                    name.clone(),
                    univ_params.clone(),
                    full_ty,
                    *noncomputable,
                )
                .map_err(|e| ElabError::new(e.0, *span))?;
                self.binder_infos.insert(name.clone(), binder_kinds);
                Ok(())
            }

            SDecl::Def {
                name,
                univ_params,
                binders,
                ty,
                body,
                is_theorem,
                noncomputable,
                span,
            } => {
                let mut ctx = ElabCtx::new();
                let (flat_binders, binder_kinds) = self.elab_binders(&mut ctx, binders)?;

                let (ret_ty_term, ret_sort) = if let Some(t_expr) = ty {
                    self.elab_type(&mut ctx, t_expr)?
                } else {
                    // Infer return type from body
                    let (_, inferred_val) = self.synth(&mut ctx, body)?;
                    let t_term = nbe::quote(&self.env, ctx.lvl(), &inferred_val)
                        .map_err(|e| ElabError::new(e.0, *span))?;
                    let mut kctx = ctx.to_kernel_ctx();
                    let s = kernel::check_type(&self.env, &mut kctx, &t_term)
                        .map_err(|e| ElabError::new(e.0, *span))?;
                    (t_term, s)
                };

                let full_ty = wrap_pi(flat_binders.clone(), ret_ty_term.clone(), ret_sort.clone());

                // Check for structural recursion: `def f ... (x : Ind ...) ... : R := match x with ...`
                let body_term = if let Some(rec_term) = self.try_elab_recursive_def(
                    name,
                    &flat_binders,
                    &binder_kinds,
                    &ret_ty_term,
                    &ret_sort,
                    body,
                    *span,
                )? {
                    rec_term
                } else {
                    let ret_ty_val = nbe::eval(&self.env, &ctx.vals, &ret_ty_term)
                        .map_err(|e| ElabError::new(e.0, *span))?;
                    let inner_body = self.check(&mut ctx, body, &ret_ty_val)?;
                    wrap_lam(flat_binders, inner_body)
                };

                kernel::add_def(
                    &mut self.env,
                    name.clone(),
                    univ_params.clone(),
                    full_ty,
                    body_term,
                    *is_theorem,
                    *noncomputable,
                )
                .map_err(|e| ElabError::new(e.0, *span))?;
                self.binder_infos.insert(name.clone(), binder_kinds);
                Ok(())
            }

            SDecl::Inductive {
                name,
                univ_params,
                binders,
                sort,
                ctors,
                span,
            } => {
                let ind_sort = self.elab_sort_opt(sort);
                let mut ctx = ElabCtx::new();
                let (flat_params, param_kinds) = self.elab_binders(&mut ctx, binders)?;
                let params: Vec<ParamDecl> = flat_params
                    .iter()
                    .map(|(n, s, t)| ParamDecl {
                        name: n.clone(),
                        ty: t.clone(),
                        sort: s.clone(),
                    })
                    .collect();

                // Elaborate constructors against an isolated temporary clone of `self.env`
                // so the verified `self.env` is NEVER mutated directly by the elaborator!
                let temp_ind = InductiveDecl {
                    name: name.clone(),
                    univ_params: univ_params.clone(),
                    params: params.clone(),
                    sort: ind_sort.clone(),
                    ctors: Vec::new(),
                };
                let temp_env = self.env.clone_with_temp_inductive(temp_ind);
                let saved_env = std::mem::replace(&mut self.env, temp_env);
                let prev_binder_info = self
                    .binder_infos
                    .insert(name.clone(), param_kinds.clone());

                let expected_univ_levels: Vec<Rc<Level>> =
                    univ_params.iter().map(Level::param).collect();
                let mut core_ctors = Vec::new();
                let mut ctor_binder_infos = Vec::new();
                let elab_ctors_res: Result<(), ElabError> = (|| {
                    for sc in ctors {
                        let saved = ctx.lvl();
                        let (flat_fields, field_kinds) = self.elab_binders(&mut ctx, &sc.binders)?;
                        let mut fields = Vec::new();
                        for (fi, (fname, fsort, fty)) in flat_fields.into_iter().enumerate() {
                            let rec_shape = kernel::verify_strict_positivity_and_shape(
                                name,
                                &expected_univ_levels,
                                params.len(),
                                fi,
                                &fty,
                            )
                            .map_err(|msg| {
                                ElabError::new(
                                    format!(
                                        "strict positivity violation in constructor `{name}.{}` field `{fname}`: {msg}",
                                        sc.name
                                    ),
                                    sc.span,
                                )
                            })?;
                            fields.push(FieldDecl {
                                name: fname,
                                ty: fty,
                                sort: fsort,
                                rec_shape,
                            });
                        }
                        while ctx.lvl() > saved {
                            ctx.pop();
                        }
                        let full_cname = format!("{name}.{}", sc.name);
                        let mut all_kinds: Vec<BinderKind> =
                            vec![BinderKind::Implicit; params.len()];
                        all_kinds.extend(field_kinds);
                        ctor_binder_infos.push((full_cname.clone(), all_kinds));
                        core_ctors.push(CtorDecl {
                            name: full_cname,
                            fields,
                        });
                    }
                    Ok(())
                })();

                // Always restore the untouched verified environment!
                self.env = saved_env;
                if let Err(e) = elab_ctors_res {
                    match prev_binder_info {
                        Some(old) => {
                            self.binder_infos.insert(name.clone(), old);
                        }
                        None => {
                            self.binder_infos.remove(name);
                        }
                    }
                    return Err(e);
                }

                let ind_decl = InductiveDecl {
                    name: name.clone(),
                    univ_params: univ_params.clone(),
                    params,
                    sort: ind_sort,
                    ctors: core_ctors,
                };
                if let Err(e) = kernel::add_inductive(&mut self.env, ind_decl) {
                    match prev_binder_info {
                        Some(old) => {
                            self.binder_infos.insert(name.clone(), old);
                        }
                        None => {
                            self.binder_infos.remove(name);
                        }
                    }
                    return Err(ElabError::new(e.0, *span));
                }
                for (cname, kinds) in ctor_binder_infos {
                    self.binder_infos.insert(cname, kinds);
                }
                Ok(())
            }

            SDecl::Structure {
                name,
                univ_params,
                binders,
                sort,
                is_class,
                fields,
                span,
            } => {
                // Desugar `structure` / `class` to a single-constructor `inductive` + named projection defs!
                let ind_sort = self.elab_sort_opt(sort);
                let mut ctx = ElabCtx::new();
                let (flat_params, param_kinds) = self.elab_binders(&mut ctx, binders)?;
                let params: Vec<ParamDecl> = flat_params
                    .iter()
                    .map(|(n, s, t)| ParamDecl {
                        name: n.clone(),
                        ty: t.clone(),
                        sort: s.clone(),
                    })
                    .collect();

                let mut field_decls = Vec::new();
                let mut field_names = Vec::new();
                let saved = ctx.lvl();
                for sf in fields {
                    let (fty, fsort) = self.elab_type(&mut ctx, &sf.ty)?;
                    let fval = nbe::eval(&self.env, &ctx.vals, &fty)
                        .map_err(|e| ElabError::new(e.0, *span))?;
                    ctx.push(sf.name.clone(), fval, BinderKind::Explicit);
                    field_names.push(sf.name.clone());
                    field_decls.push(FieldDecl {
                        name: sf.name.clone(),
                        ty: fty,
                        sort: fsort,
                        rec_shape: RecShape::NonRec,
                    });
                }
                while ctx.lvl() > saved {
                    ctx.pop();
                }

                let ctor_name = format!("{name}.mk");
                let ind_decl = InductiveDecl {
                    name: name.clone(),
                    univ_params: univ_params.clone(),
                    params: params.clone(),
                    sort: ind_sort.clone(),
                    ctors: vec![CtorDecl {
                        name: ctor_name.clone(),
                        fields: field_decls.clone(),
                    }],
                };
                kernel::add_inductive(&mut self.env, ind_decl.clone())
                    .map_err(|e| ElabError::new(e.0, *span))?;

                self.binder_infos.insert(name.clone(), param_kinds);
                let mut ctor_kinds = vec![BinderKind::Implicit; params.len()];
                ctor_kinds.extend(vec![BinderKind::Explicit; field_decls.len()]);
                self.binder_infos.insert(ctor_name.clone(), ctor_kinds);

                self.structures.insert(
                    name.clone(),
                    StructureInfo {
                        name: name.clone(),
                        ctor_name,
                        n_params: params.len(),
                        fields: field_names.clone(),
                        is_class: *is_class,
                    },
                );

                // Generate projection functions `StructName.field` via `IndRec`!
                let univ_levels: Vec<Rc<Level>> =
                    univ_params.iter().map(Level::param).collect();
                let n_params = params.len();
                let n_fields = field_decls.len();

                for (fi, fdecl) in field_decls.iter().enumerate() {
                    // Build `StructName.field : Π {params...} (self : StructName params), field_ty`
                    // Only simple/dependent field projections referencing earlier fields are supported!
                    // Substitute earlier fields `f_0..f_{fi-1}` with `StructName.f_k self`.
                    let mut struct_ty = Term::cnst(name.clone(), univ_levels.clone());
                    for pi in 0..n_params {
                        struct_ty = Term::app(struct_ty, Term::var(n_params - 1 - pi));
                    }

                    // Build return type in context `[params..., self]`
                    let mut ret_ty = fdecl.ty.clone();
                    // In `fdecl.ty`, vars `0..fi-1` are previous fields; vars `fi..fi+n_params-1` are params.
                    // Replace previous field vars with projection calls on `self` (var 0 in `[params..., self]`).
                    // Shift params by +1 for `self`.
                    ret_ty = substitute_prev_fields(
                        &ret_ty,
                        name,
                        &univ_levels,
                        n_params,
                        &field_names[..fi],
                    );

                    // Motive: `λ (self : StructName params), ret_ty`
                    let motive = Term::lam("self", struct_ty.clone(), ret_ty.clone());

                    // Branch: `λ f_0 ... f_{k-1}, f_fi`
                    // Inside branch, `f_fi` has index `n_fields - 1 - fi`.
                    let mut branch = Term::var(n_fields - 1 - fi);
                    for (fj, fd) in field_decls.iter().enumerate().rev() {
                        // `fd.ty` is already in `[params..., f_0..f_{fj-1}]`!
                        branch = Term::lam(fd.name.clone(), fd.ty.clone(), branch);
                        let _ = fj;
                    }

                    // Body under `[params..., self]`: `IndRec`
                    let mut param_vars = Vec::new();
                    for pi in 0..n_params {
                        param_vars.push(Term::var(n_params - pi)); // +1 because of `self`
                    }
                    let rec_body = Rc::new(Term::IndRec {
                        ind_name: name.clone(),
                        levels: univ_levels.clone(),
                        motive_sort: fdecl.sort.clone(),
                        params: param_vars,
                        motive: motive.shift(1, 0),
                        branches: vec![branch.shift(1, 0)],
                        scrut: Term::var(0),
                    });

                    // Wrap `self` and `params`
                    let mut full_body = Term::lam("self", struct_ty.clone(), rec_body);
                    let mut full_ty = Term::pi(
                        "self",
                        ind_sort.clone(),
                        fdecl.sort.clone(),
                        struct_ty,
                        ret_ty,
                    );
                    let mut cur_sort = Sort::pi_sort(&ind_sort, &fdecl.sort);
                    for p in params.iter().rev() {
                        full_body = Term::lam(p.name.clone(), p.ty.clone(), full_body);
                        let next_sort = Sort::pi_sort(&p.sort, &cur_sort);
                        full_ty = Term::pi(
                            p.name.clone(),
                            p.sort.clone(),
                            cur_sort,
                            p.ty.clone(),
                            full_ty,
                        );
                        cur_sort = next_sort;
                    }

                    let proj_name = format!("{name}.{}", fdecl.name);
                    kernel::add_def(
                        &mut self.env,
                        proj_name.clone(),
                        univ_params.clone(),
                        full_ty,
                        full_body,
                        false,
                        false,
                    )
                    .map_err(|e| ElabError::new(e.0, *span))?;

                    // For `class`, the `self` argument is an `[Instance]` binder so `Monoid.op a b` resolves automatically!
                    let mut proj_kinds = vec![BinderKind::Implicit; n_params];
                    proj_kinds.push(if *is_class {
                        BinderKind::Instance
                    } else {
                        BinderKind::Explicit
                    });
                    self.binder_infos.insert(proj_name, proj_kinds);
                }
                Ok(())
            }

            SDecl::Instance {
                name,
                univ_params,
                binders,
                class_ty,
                fields,
                span,
            } => {
                let mut ctx = ElabCtx::new();
                let (flat_binders, binder_kinds) = self.elab_binders(&mut ctx, binders)?;
                let (class_ty_term, class_sort) = self.elab_type(&mut ctx, class_ty)?;
                let class_ty_val = nbe::eval(&self.env, &ctx.vals, &class_ty_term)
                    .map_err(|e| ElabError::new(e.0, *span))?;

                let (class_name, class_levels, class_params) = match class_ty_val.as_ref() {
                    Val::Ind {
                        name,
                        levels,
                        params,
                    } => (name.clone(), levels.clone(), params.clone()),
                    _ => {
                        return Err(ElabError::new(
                            "instance type must be a typeclass",
                            *span,
                        ))
                    }
                };
                let sinfo = self
                    .structures
                    .get(&class_name)
                    .cloned()
                    .ok_or_else(|| {
                        ElabError::new(format!("`{class_name}` is not a known class/structure"), *span)
                    })?;

                let ind = self
                    .env
                    .get_inductive(&class_name)
                    .ok_or_else(|| ElabError::new("class inductive missing", *span))?;
                let ctor = &ind.ctors[0];
                let lmap: BTreeMap<String, Rc<Level>> = ind
                    .univ_params
                    .iter()
                    .cloned()
                    .zip(class_levels.iter().cloned())
                    .collect();

                // Map provided field values by name
                let field_map: HashMap<&str, &SExpr> =
                    fields.iter().map(|(k, v)| (k.as_str(), v)).collect();

                let mut ctor_app = Term::cnst(sinfo.ctor_name.clone(), class_levels.clone());
                for p in &class_params {
                    ctor_app = Term::app(
                        ctor_app,
                        nbe::quote(&self.env, ctx.lvl(), p)
                            .map_err(|e| ElabError::new(e.0, *span))?,
                    );
                }

                let mut fenv = class_params.clone();
                for fdecl in &ctor.fields {
                    let sexpr = field_map.get(fdecl.name.as_str()).ok_or_else(|| {
                        ElabError::new(
                            format!("missing field `{}` in instance of `{class_name}`", fdecl.name),
                            *span,
                        )
                    })?;
                    let expected_fty = nbe::eval(&self.env, &fenv, &fdecl.ty.subst_levels(&lmap))
                        .map_err(|e| ElabError::new(e.0, *span))?;
                    let fterm = self.check(&mut ctx, sexpr, &expected_fty)?;
                    let fval = nbe::eval(&self.env, &ctx.vals, &fterm)
                        .map_err(|e| ElabError::new(e.0, *span))?;
                    fenv.push(fval);
                    ctor_app = Term::app(ctor_app, fterm);
                }

                let inst_name = name.clone().unwrap_or_else(|| {
                    self.instance_counter += 1;
                    format!("inst_{class_name}_{}", self.instance_counter)
                });
                let full_ty = wrap_pi(flat_binders.clone(), class_ty_term, class_sort);
                let full_body = wrap_lam(flat_binders, ctor_app);

                kernel::add_def(
                    &mut self.env,
                    inst_name.clone(),
                    univ_params.clone(),
                    full_ty.clone(),
                    full_body,
                    false,
                    false,
                )
                .map_err(|e| ElabError::new(e.0, *span))?;
                self.binder_infos.insert(inst_name.clone(), binder_kinds);
                self.instances
                    .entry(class_name.clone())
                    .or_default()
                    .push(InstanceEntry {
                        name: inst_name,
                        class_name,
                        univ_params: univ_params.clone(),
                        ty: full_ty,
                    });
                Ok(())
            }

            SDecl::Quotient {
                name,
                univ_params,
                binders,
                base_ty,
                rel,
                equiv,
                span,
            } => {
                let mut ctx = ElabCtx::new();
                let (flat_binders, binder_kinds) = self.elab_binders(&mut ctx, binders)?;
                let (base_term, base_sort) = self.elab_type(&mut ctx, base_ty)?;
                let Sort::Type(lvl) = base_sort else {
                    return Err(ElabError::new(
                        "quotient base type must live in `Type u`, not `SProp`",
                        *span,
                    ));
                };
                let base_val = nbe::eval(&self.env, &ctx.vals, &base_term)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                let rel_expected = Val::Pi {
                    name: "_".to_string(),
                    dom_sort: Sort::Type(lvl.clone()),
                    cod_sort: Sort::type0(),
                    dom: base_val.clone(),
                    cod: Closure::Const(Rc::new(Val::Pi {
                        name: "_".to_string(),
                        dom_sort: Sort::Type(lvl.clone()),
                        cod_sort: Sort::type0(),
                        dom: base_val,
                        cod: Closure::Const(Rc::new(Val::Sort(Sort::SProp))),
                    })),
                };
                let rel_term = self.check(&mut ctx, rel, &Rc::new(rel_expected))?;
                let equiv_ty_term = kernel::build_is_equiv_rel_type(&lvl, &base_term, &rel_term);
                let equiv_ty_val = nbe::eval(&self.env, &ctx.vals, &equiv_ty_term)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                let equiv_term = self.check(&mut ctx, equiv, &equiv_ty_val)?;

                // Register `equiv` as an opaque `theorem` in `SProp` so it is kernel-checked ONCE
                // and never duplicated/re-checked when `Quot` unfolds!
                let equiv_ref = if flat_binders.is_empty() {
                    let eq_name = format!("{name}._equiv");
                    kernel::add_def(
                        &mut self.env,
                        eq_name.clone(),
                        univ_params.clone(),
                        equiv_ty_term,
                        equiv_term,
                        true,
                        false,
                    )
                    .map_err(|e| ElabError::new(e.0, *span))?;
                    let univ_levels: Vec<Rc<Level>> =
                        univ_params.iter().map(Level::param).collect();
                    Term::cnst(eq_name, univ_levels)
                } else {
                    equiv_term
                };

                let quot_term = Rc::new(Term::Quot {
                    level: lvl.clone(),
                    ty: base_term.clone(),
                    rel: rel_term.clone(),
                    equiv: equiv_ref.clone(),
                });
                let full_ty = wrap_pi(
                    flat_binders.clone(),
                    Term::sort(Sort::Type(lvl.clone())),
                    Sort::Type(Level::succ(lvl.clone())),
                );
                let full_body = wrap_lam(flat_binders.clone(), quot_term);

                kernel::add_def(
                    &mut self.env,
                    name.clone(),
                    univ_params.clone(),
                    full_ty,
                    full_body,
                    false,
                    false,
                )
                .map_err(|e| ElabError::new(e.0, *span))?;
                self.binder_infos.insert(name.clone(), binder_kinds);

                if flat_binders.is_empty() {
                    self.quotients.insert(
                        name.clone(),
                        QuotientInfo {
                            name: name.clone(),
                            level: lvl,
                            base_ty: base_term,
                            rel: rel_term,
                            equiv: equiv_ref,
                        },
                    );
                }
                Ok(())
            }

            SDecl::Check(expr, span) => {
                if let SExpr::Var(name, ls, _) = expr {
                    let (term, ty_val) = self.resolve_const(name, ls, *span)?;
                    let ty_term = nbe::quote(&self.env, 0, &ty_val)
                        .map_err(|e| ElabError::new(e.0, *span))?;
                    self.outputs.push(format!(
                        "#check {} : {}",
                        term.pretty(&[]),
                        ty_term.pretty(&[])
                    ));
                    return Ok(());
                }
                let mut ctx = ElabCtx::new();
                let (term, ty_val) = self.synth(&mut ctx, expr)?;
                let ty_term = nbe::quote(&self.env, 0, &ty_val)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                self.outputs.push(format!(
                    "#check {} : {}",
                    term.pretty(&[]),
                    ty_term.pretty(&[])
                ));
                Ok(())
            }

            SDecl::Eval(expr, span) => {
                let mut ctx = ElabCtx::new();
                let (term, _ty_val) = self.synth(&mut ctx, expr)?;
                let nf = nbe::normalize(&self.env, &term)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                self.outputs.push(format!("#eval {}", nf.pretty(&[])));
                Ok(())
            }

            SDecl::Print(name, span) => {
                let entry = self
                    .env
                    .get(name)
                    .ok_or_else(|| ElabError::new(format!("unknown constant `{name}`"), *span))?;
                let msg = match entry {
                    DeclEntry::Def {
                        ty,
                        is_theorem,
                        noncomputable,
                        ..
                    } => {
                        let kw = if *is_theorem {
                            "theorem"
                        } else if *noncomputable {
                            "noncomputable def"
                        } else {
                            "def"
                        };
                        format!("{kw} {name} : {}", ty.pretty(&[]))
                    }
                    DeclEntry::Axiom {
                        ty, noncomputable, ..
                    } => {
                        let kw = if *noncomputable {
                            "noncomputable axiom"
                        } else {
                            "axiom"
                        };
                        format!("{kw} {name} : {}", ty.pretty(&[]))
                    }
                    DeclEntry::Inductive(ind) => {
                        let (ty, _) = Environment::ind_type(ind);
                        format!("inductive {name} : {}", ty.pretty(&[]))
                    }
                    DeclEntry::Ctor { ty, .. } => format!("constructor {name} : {}", ty.pretty(&[])),
                };
                self.outputs.push(msg);
                Ok(())
            }

            SDecl::CorePrint(name, span) => {
                let entry = self
                    .env
                    .get(name)
                    .ok_or_else(|| ElabError::new(format!("unknown constant `{name}`"), *span))?;
                let msg = match entry {
                    DeclEntry::Def { ty, body, .. } => {
                        format!(
                            "core {name} : {}\n  := {}",
                            ty.pretty(&[]),
                            body.pretty(&[])
                        )
                    }
                    DeclEntry::Axiom { ty, .. } => format!("core axiom {name} : {}", ty.pretty(&[])),
                    DeclEntry::Inductive(ind) => format!("core inductive {name} ({} ctors)", ind.ctors.len()),
                    DeclEntry::Ctor { ty, .. } => format!("core ctor {name} : {}", ty.pretty(&[])),
                };
                self.outputs.push(msg);
                Ok(())
            }
        }
    }

    /// Compile structurally recursive `def f (p₀..pₖ) : R := match pᵢ with ...` into `Term::IndRec`!
    #[allow(clippy::too_many_arguments)]
    fn try_elab_recursive_def(
        &mut self,
        fn_name: &str,
        flat_binders: &[(String, Sort, Rc<Term>)],
        binder_kinds: &[BinderKind],
        ret_ty_term: &Rc<Term>,
        ret_sort: &Sort,
        body: &SExpr,
        span: Span,
    ) -> Result<Option<Rc<Term>>, ElabError> {
        let SExpr::Match { scrut, arms, .. } = body else {
            return Ok(None);
        };
        let SExpr::Var(scrut_name, _, _) = scrut.as_ref() else {
            return Ok(None);
        };
        // Find which parameter is being matched on
        let Some(rec_idx) = flat_binders.iter().position(|(n, _, _)| n == scrut_name) else {
            return Ok(None);
        };

        // Build context up to `rec_idx` (exclusive)
        let mut ctx = ElabCtx::new();
        let mut leading_params = Vec::with_capacity(rec_idx);
        for (pi, (n, _, t)) in flat_binders[..rec_idx].iter().enumerate() {
            let tv = nbe::eval(&self.env, &ctx.vals, t)
                .map_err(|e| ElabError::new(e.0, span))?;
            let p_lvl = ctx.lvl();
            let p_kind = binder_kinds[pi];
            leading_params.push((p_lvl, p_kind));
            ctx.push(n.clone(), tv, p_kind);
        }
        let scrut_ty_val = nbe::eval(&self.env, &ctx.vals, &flat_binders[rec_idx].2)
            .map_err(|e| ElabError::new(e.0, span))?;
        let Val::Ind {
            name: ind_name,
            levels,
            params,
        } = scrut_ty_val.as_ref()
        else {
            return Ok(None);
        };
        let Some(ind) = self.env.get_inductive(ind_name) else {
            return Ok(None);
        };

        validate_match_arms(&ind, arms)?;

        // Check if `body` actually mentions `fn_name` (if not, normal match elaboration works too,
        // or we can handle both right here cleanly!)
        // Motive is `λ (scrut : Ind params), Π trailing_binders, ret_ty_term`!
        let trailing = &flat_binders[rec_idx + 1..];
        let trailing_names: Vec<String> = trailing.iter().map(|(n, _, _)| n.clone()).collect();
        let motive_body = wrap_pi(trailing.to_vec(), ret_ty_term.clone(), ret_sort.clone());
        let motive_sort = trailing
            .iter()
            .rev()
            .fold(ret_sort.clone(), |acc, (_, s, _)| Sort::pi_sort(s, &acc));
        let motive = Term::lam(
            flat_binders[rec_idx].0.clone(),
            flat_binders[rec_idx].2.clone(),
            motive_body,
        );

        let param_terms: Vec<Rc<Term>> = params
            .iter()
            .map(|p| nbe::quote(&self.env, ctx.lvl(), p))
            .collect::<Result<_, _>>()
            .map_err(|e| ElabError::new(e.0, span))?;

        // Elaborate each constructor arm!
        let lmap: BTreeMap<String, Rc<Level>> = ind
            .univ_params
            .iter()
            .cloned()
            .zip(levels.iter().cloned())
            .collect();

        let mut branches = Vec::with_capacity(ind.ctors.len());
        for (ci, ctor) in ind.ctors.iter().enumerate() {
            let branch_ty_term = Environment::ind_branch_type(
                &ind,
                levels,
                &param_terms,
                &motive_sort,
                &motive,
                ci,
            );
            let arm = find_matching_arm(arms, ind_name, ctor, ci).ok_or_else(|| {
                ElabError::new(
                    format!("non-exhaustive match on `{ind_name}`: missing branch `{}`", ctor.name),
                    span,
                )
            })?;

            // Push constructor field binders + IH binders into `ctx`
            let saved = ctx.lvl();
            let mut cur_branch_ty = nbe::eval(&self.env, &ctx.vals, &branch_ty_term)
                .map_err(|e| ElabError::new(e.0, arm.span))?;
            let mut branch_binders: Vec<(String, Rc<Term>)> = Vec::new();
            let mut ih_map = HashMap::new();
            let pat_vars = extract_pattern_vars(&arm.pat, ctor.fields.len());

            for (fi, field) in ctor.fields.iter().enumerate() {
                let var_name = pat_vars
                    .get(fi)
                    .cloned()
                    .unwrap_or_else(|| field.name.clone());
                let Val::Pi { dom, cod, .. } = cur_branch_ty.as_ref() else {
                    return Err(ElabError::new("internal error in branch type", arm.span));
                };
                let dom_term = nbe::quote(&self.env, ctx.lvl(), dom)
                    .map_err(|e| ElabError::new(e.0, arm.span))?;
                let field_lvl = ctx.lvl();
                let var_val = Val::var(field_lvl);
                ctx.push(var_name.clone(), dom.clone(), BinderKind::Explicit);
                branch_binders.push((var_name.clone(), dom_term));
                cur_branch_ty = nbe::apply_closure(&self.env, cod, var_val)
                    .map_err(|e| ElabError::new(e.0, arm.span))?;

                if field.rec_shape.is_rec() {
                    let Val::Pi { dom: ih_dom, cod: ih_cod, .. } = cur_branch_ty.as_ref() else {
                        return Err(ElabError::new("internal error in IH type", arm.span));
                    };
                    let ih_lvl = ctx.lvl();
                    let ih_name = format!("__ih_{var_name}");
                    let ih_dom_term = nbe::quote(&self.env, ctx.lvl(), ih_dom)
                        .map_err(|e| ElabError::new(e.0, arm.span))?;
                    let ih_val = Val::var(ih_lvl);
                    ctx.push(ih_name.clone(), ih_dom.clone(), BinderKind::Explicit);
                    branch_binders.push((ih_name, ih_dom_term));
                    ih_map.insert(field_lvl, (ih_lvl, field.rec_shape.arity()));
                    cur_branch_ty = nbe::apply_closure(&self.env, ih_cod, ih_val)
                        .map_err(|e| ElabError::new(e.0, arm.span))?;
                }
            }

            // Now push trailing params from the def!
            let mut trailing_binders = Vec::new();
            for (tname, _, _) in trailing {
                let Val::Pi { dom, cod, .. } = cur_branch_ty.as_ref() else {
                    return Err(ElabError::new("internal error pushing trailing param", arm.span));
                };
                let dom_term = nbe::quote(&self.env, ctx.lvl(), dom)
                    .map_err(|e| ElabError::new(e.0, arm.span))?;
                let tv = Val::var(ctx.lvl());
                ctx.push(tname.clone(), dom.clone(), BinderKind::Explicit);
                trailing_binders.push((tname.clone(), dom_term));
                cur_branch_ty = nbe::apply_closure(&self.env, cod, tv)
                    .map_err(|e| ElabError::new(e.0, arm.span))?;
            }

            let rec_explicit_idx = binder_kinds[..rec_idx]
                .iter()
                .filter(|k| **k == BinderKind::Explicit)
                .count();
            ctx.rec_info = Some(RecDefInfo {
                fn_name: fn_name.to_string(),
                rec_param_idx: rec_idx,
                rec_explicit_idx,
                leading_params: leading_params.clone(),
                total_params: flat_binders.len(),
                trailing_param_names: trailing_names.clone(),
                ih_map,
            });
            let arm_body = self.check(&mut ctx, &arm.body, &cur_branch_ty)?;
            ctx.rec_info = None;

            while ctx.lvl() > saved {
                ctx.pop();
            }

            let mut branch_term = arm_body;
            for (n, dom) in trailing_binders.into_iter().rev() {
                branch_term = Term::lam(n, dom, branch_term);
            }
            for (n, dom) in branch_binders.into_iter().rev() {
                branch_term = Term::lam(n, dom, branch_term);
            }
            branches.push(branch_term);
            let _ = &lmap;
        }

        // Build `λ p₀..p_{rec_idx-1} scrut p_{rec_idx+1}..p_{n-1}, (IndRec ... scrut) p_{rec_idx+1}..p_{n-1}`
        // Actually even cleaner: inside `[p₀..p_{rec_idx-1}, scrut]`, apply `IndRec` directly!
        let rec_expr = Rc::new(Term::IndRec {
            ind_name: ind_name.clone(),
            levels: levels.clone(),
            motive_sort,
            params: param_terms.iter().map(|p| p.shift(1, 0)).collect(),
            motive: motive.shift(1, 0),
            branches: branches.iter().map(|b| b.shift(1, 0)).collect(),
            scrut: Term::var(0),
        });
        let mut full_body = Term::lam(
            flat_binders[rec_idx].0.clone(),
            flat_binders[rec_idx].2.clone(),
            rec_expr,
        );
        for (n, _, t) in flat_binders[..rec_idx].iter().rev() {
            full_body = Term::lam(n.clone(), t.clone(), full_body);
        }
        Ok(Some(full_body))
    }

    fn elab_sort_opt(&self, sort: &Option<SSort>) -> Sort {
        match sort {
            Some(SSort::SProp) => Sort::SProp,
            Some(SSort::Type(Some(l))) => Sort::Type(l.clone()),
            Some(SSort::Type(None)) | None => Sort::type0(),
        }
    }

    pub fn elab_binders(
        &mut self,
        ctx: &mut ElabCtx,
        binders: &[SBinder],
    ) -> Result<(Vec<(String, Sort, Rc<Term>)>, Vec<BinderKind>), ElabError> {
        let mut flat = Vec::new();
        let mut kinds = Vec::new();
        for b in binders {
            let ty_expr = b.ty.as_ref().ok_or_else(|| {
                ElabError::new("binder requires explicit type annotation here", b.span)
            })?;
            let (ty_term, ty_sort) = self.elab_type(ctx, ty_expr)?;
            let ty_val = nbe::eval(&self.env, &ctx.vals, &ty_term)
                .map_err(|e| ElabError::new(e.0, b.span))?;
            for (idx, name) in b.names.iter().enumerate() {
                // Shift `ty_term` for subsequent names in the same group `(a b : Nat)`!
                let shifted_ty = ty_term.shift(idx as isize, 0);
                flat.push((name.clone(), ty_sort.clone(), shifted_ty));
                kinds.push(b.kind);
                ctx.push(name.clone(), ty_val.clone(), b.kind);
            }
        }
        Ok((flat, kinds))
    }

    /// Elaborate `expr` as a type and return `(core_term, sort)`.
    pub fn elab_type(
        &mut self,
        ctx: &mut ElabCtx,
        expr: &SExpr,
    ) -> Result<(Rc<Term>, Sort), ElabError> {
        let (term, ty_val) = self.synth(ctx, expr)?;
        match ty_val.as_ref() {
            Val::Sort(s) => Ok((term, s.clone())),
            _ => Err(ElabError::new(
                format!(
                    "expected a type (SProp or Type), got `{}` of type `{}`",
                    term.pretty(&ctx.names),
                    fmt_val(&self.env, ctx.lvl(), &ctx.names, &ty_val)
                ),
                expr.span(),
            )),
        }
    }

    /// Bidirectional synthesis `Γ ⊢ expr ⇒ (core_term, semantic_type)`.
    pub fn synth(
        &mut self,
        ctx: &mut ElabCtx,
        expr: &SExpr,
    ) -> Result<(Rc<Term>, Rc<Val>), ElabError> {
        self.elab_expr(ctx, expr, None)
    }

    /// Bidirectional checking `Γ ⊢ expr ⇐ expected_ty ⇒ core_term`.
    pub fn check(
        &mut self,
        ctx: &mut ElabCtx,
        expr: &SExpr,
        expected: &Rc<Val>,
    ) -> Result<Rc<Term>, ElabError> {
        let (term, inferred) = self.elab_expr(ctx, expr, Some(expected))?;
        if nbe::conv_subtype(&self.env, ctx.lvl(), &ctx.types, &inferred, expected)
            .map_err(|e| ElabError::new(e.0, expr.span()))?
        {
            Ok(term)
        } else {
            Err(ElabError::new(
                format!(
                    "type mismatch for `{}`:\n  expected: {}\n  inferred: {}",
                    term.pretty(&ctx.names),
                    fmt_val(&self.env, ctx.lvl(), &ctx.names, expected),
                    fmt_val(&self.env, ctx.lvl(), &ctx.names, &inferred)
                ),
                expr.span(),
            ))
        }
    }

    fn elab_expr(
        &mut self,
        ctx: &mut ElabCtx,
        expr: &SExpr,
        expected: Option<&Rc<Val>>,
    ) -> Result<(Rc<Term>, Rc<Val>), ElabError> {
        match expr {
            SExpr::NatLit(n, span) => {
                if self.env.get("Nat").is_none() {
                    return Err(ElabError::new(
                        "numeric literal used before `Nat` is defined (import prelude)",
                        *span,
                    ));
                }
                let mut t = Term::cnst("Nat.zero", vec![]);
                for _ in 0..*n {
                    t = Term::app(Term::cnst("Nat.succ", vec![]), t);
                }
                let nat_val = nbe::eval(&self.env, &[], &Term::cnst("Nat", vec![]))
                    .map_err(|e| ElabError::new(e.0, *span))?;
                Ok((t, nat_val))
            }

            SExpr::Sort(s, _) => {
                let sort = match s {
                    SSort::SProp => Sort::SProp,
                    SSort::Type(Some(l)) => Sort::Type(l.clone()),
                    SSort::Type(None) => Sort::type0(),
                };
                Ok((Term::sort(sort.clone()), Rc::new(Val::Sort(sort.sort_of()))))
            }

            SExpr::UnitS(_) => Ok((Rc::new(Term::UnitS), Rc::new(Val::Sort(Sort::SProp)))),
            SExpr::TtS(_) => Ok((Rc::new(Term::TtS), Rc::new(Val::UnitS))),
            SExpr::EmptyS(_) => Ok((Rc::new(Term::EmptyS), Rc::new(Val::Sort(Sort::SProp)))),

            SExpr::Exfalso(ty_e, proof_e, span) => {
                let (ty_t, _) = self.elab_type(ctx, ty_e)?;
                let proof_t = self.check(ctx, proof_e, &Rc::new(Val::EmptyS))?;
                let ty_v = nbe::eval(&self.env, &ctx.vals, &ty_t)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                Ok((
                    Rc::new(Term::Exfalso {
                        target_ty: ty_t,
                        proof: proof_t,
                    }),
                    ty_v,
                ))
            }

            SExpr::Refl(span) => {
                let exp = expected.ok_or_else(|| {
                    ElabError::new("`refl` requires an expected equality type", *span)
                })?;
                self.synth_refl_for_expected(ctx, exp, *span)
            }

            SExpr::SubstS {
                motive,
                eq,
                proof,
                span,
            } => {
                let (motive_t, motive_ty) = self.synth(ctx, motive)?;
                let Val::Pi {
                    dom_sort,
                    dom: ty_v,
                    ..
                } = motive_ty.as_ref()
                else {
                    return Err(ElabError::new("subst_s motive must be a predicate `A → SProp`", *span));
                };
                let (eq_t, eq_ty) = self.synth(ctx, eq)?;
                let (lhs_v, rhs_v) = extract_eq_endpoints(&self.env, ctx, &eq_ty, *span)?;
                let motive_v = nbe::eval(&self.env, &ctx.vals, &motive_t)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                let p_lhs = nbe::apply(&self.env, motive_v.clone(), lhs_v.clone())
                    .map_err(|e| ElabError::new(e.0, *span))?;
                let proof_t = self.check(ctx, proof, &p_lhs)?;
                let p_rhs = nbe::apply(&self.env, motive_v, rhs_v.clone())
                    .map_err(|e| ElabError::new(e.0, *span))?;
                let term = Rc::new(Term::SubstS {
                    ty_sort: dom_sort.clone(),
                    ty: nbe::quote(&self.env, ctx.lvl(), ty_v)
                        .map_err(|e| ElabError::new(e.0, *span))?,
                    motive: motive_t,
                    lhs: nbe::quote(&self.env, ctx.lvl(), &lhs_v)
                        .map_err(|e| ElabError::new(e.0, *span))?,
                    rhs: nbe::quote(&self.env, ctx.lvl(), &rhs_v)
                        .map_err(|e| ElabError::new(e.0, *span))?,
                    eq: eq_t,
                    proof: proof_t,
                });
                Ok((term, p_rhs))
            }

            SExpr::Cast {
                from,
                to,
                eq,
                val,
                span,
            } => {
                let (from_t, from_s) = self.elab_type(ctx, from)?;
                let (to_t, _to_s) = self.elab_type(ctx, to)?;
                let Sort::Type(lvl) = from_s else {
                    return Err(ElabError::new("cast source type must live in `Type u`", *span));
                };
                let from_v = nbe::eval(&self.env, &ctx.vals, &from_t)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                let to_v = nbe::eval(&self.env, &ctx.vals, &to_t)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                let eq_expected = nbe::eval_obs_eq(
                    &self.env,
                    &Sort::Type(Level::succ(lvl.clone())),
                    Rc::new(Val::Sort(Sort::Type(lvl.clone()))),
                    from_v.clone(),
                    to_v.clone(),
                )
                .map_err(|e| ElabError::new(e.0, *span))?;
                let eq_t = self.check(ctx, eq, &eq_expected)?;
                let val_t = self.check(ctx, val, &from_v)?;
                Ok((
                    Rc::new(Term::Cast {
                        level: lvl,
                        from: from_t,
                        to: to_t,
                        eq: eq_t,
                        val: val_t,
                    }),
                    to_v,
                ))
            }

            SExpr::CastRefl(val_e, span) => {
                let (val_t, ty_v) = self.synth(ctx, val_e)?;
                let ty_t = nbe::quote(&self.env, ctx.lvl(), &ty_v)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                let mut kctx = ctx.to_kernel_ctx();
                let Sort::Type(lvl) = kernel::check_type(&self.env, &mut kctx, &ty_t)
                    .map_err(|e| ElabError::new(e.0, *span))?
                else {
                    return Err(ElabError::new("cast_refl requires a Type inhabitant", *span));
                };
                let eq_t = Rc::new(Term::Refl {
                    ty_sort: Sort::Type(Level::succ(lvl.clone())),
                    ty: Term::sort(Sort::Type(lvl.clone())),
                    val: ty_t.clone(),
                });
                let term = Rc::new(Term::CastRefl {
                    level: lvl.clone(),
                    ty: ty_t,
                    eq: eq_t,
                    val: val_t,
                });
                let mut kctx2 = ctx.to_kernel_ctx();
                let out_ty = kernel::synth(&self.env, &mut kctx2, &term)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                Ok((term, out_ty))
            }

            SExpr::Ann(e, t, span) => {
                let (ty_t, _) = self.elab_type(ctx, t)?;
                let ty_v = nbe::eval(&self.env, &ctx.vals, &ty_t)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                let term = self.check(ctx, e, &ty_v)?;
                Ok((term, ty_v))
            }

            SExpr::Arrow(dom, cod, span) => {
                let (d_t, d_s) = self.elab_type(ctx, dom)?;
                let d_v = nbe::eval(&self.env, &ctx.vals, &d_t)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                ctx.push("_".to_string(), d_v, BinderKind::Explicit);
                let (c_t, c_s) = self.elab_type(ctx, cod)?;
                ctx.pop();
                let res_sort = Sort::pi_sort(&d_s, &c_s);
                Ok((
                    Term::pi("_", d_s, c_s, d_t, c_t),
                    Rc::new(Val::Sort(res_sort)),
                ))
            }

            SExpr::Pi { binders, body, .. } => {
                let saved = ctx.lvl();
                let (flat, _) = self.elab_binders(ctx, binders)?;
                let (body_t, body_s) = self.elab_type(ctx, body)?;
                while ctx.lvl() > saved {
                    ctx.pop();
                }
                let final_sort = flat
                    .iter()
                    .rev()
                    .fold(body_s.clone(), |acc, (_, s, _)| Sort::pi_sort(s, &acc));
                let term = wrap_pi(flat, body_t, body_s);
                Ok((term, Rc::new(Val::Sort(final_sort))))
            }

            SExpr::Sigma {
                name,
                fst,
                snd,
                span,
            } => {
                let (f_t, f_s) = self.elab_type(ctx, fst)?;
                let f_v = nbe::eval(&self.env, &ctx.vals, &f_t)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                ctx.push(name.clone(), f_v, BinderKind::Explicit);
                let (s_t, s_s) = self.elab_type(ctx, snd)?;
                ctx.pop();
                let res_sort = Sort::sigma_sort(&f_s, &s_s);
                Ok((
                    Term::sigma(name.clone(), f_s, s_s, f_t, s_t),
                    Rc::new(Val::Sort(res_sort)),
                ))
            }

            SExpr::Prod(a, b, _) => {
                let (a_t, a_s) = self.elab_type(ctx, a)?;
                let (b_t, b_s) = self.elab_type(ctx, b)?;
                let res_sort = Sort::sigma_sort(&a_s, &b_s);
                Ok((
                    Term::sigma("_", a_s, b_s, a_t, b_t.shift(1, 0)),
                    Rc::new(Val::Sort(res_sort)),
                ))
            }

            SExpr::AndS(a, b, span) => {
                let (a_t, a_s) = self.elab_type(ctx, a)?;
                let (b_t, b_s) = self.elab_type(ctx, b)?;
                if !a_s.is_sprop() || !b_s.is_sprop() {
                    return Err(ElabError::new("`∧` requires both sides in `SProp`", *span));
                }
                Ok((Term::and_s(a_t, b_t), Rc::new(Val::Sort(Sort::SProp))))
            }

            SExpr::IffS(a, b, span) => {
                let (a_t, a_s) = self.elab_type(ctx, a)?;
                let (b_t, b_s) = self.elab_type(ctx, b)?;
                if !a_s.is_sprop() || !b_s.is_sprop() {
                    return Err(ElabError::new("`↔` requires both sides in `SProp`", *span));
                }
                let fwd = Term::pi("_", Sort::SProp, Sort::SProp, a_t.clone(), b_t.shift(1, 0));
                let bwd = Term::pi("_", Sort::SProp, Sort::SProp, b_t, a_t.shift(1, 0));
                Ok((Term::and_s(fwd, bwd), Rc::new(Val::Sort(Sort::SProp))))
            }

            SExpr::NotS(p, span) => {
                let (p_t, p_s) = self.elab_type(ctx, p)?;
                if !p_s.is_sprop() {
                    return Err(ElabError::new("`¬` requires operand in `SProp`", *span));
                }
                Ok((
                    Term::pi("_", Sort::SProp, Sort::SProp, p_t, Rc::new(Term::EmptyS)),
                    Rc::new(Val::Sort(Sort::SProp)),
                ))
            }

            SExpr::OrS(a, b, span) => {
                let (a_t, a_s) = self.elab_type(ctx, a)?;
                let (b_t, b_s) = self.elab_type(ctx, b)?;
                if !a_s.is_sprop() || !b_s.is_sprop() {
                    return Err(ElabError::new("`∨` requires both sides in `SProp`", *span));
                }
                if self.env.get("OrS").is_none() {
                    return Err(ElabError::new(
                        "`∨` requires `OrS` inductive in scope (import prelude)",
                        *span,
                    ));
                }
                Ok((
                    Term::apps(Term::cnst("OrS", vec![]), [a_t, b_t]),
                    Rc::new(Val::Sort(Sort::SProp)),
                ))
            }

            SExpr::Pair(a, b, span) => {
                if let Some(exp) = expected {
                    match exp.as_ref() {
                        Val::Sigma { fst, snd, .. } => {
                            let a_t = self.check(ctx, a, fst)?;
                            let a_v = nbe::eval(&self.env, &ctx.vals, &a_t)
                                .map_err(|e| ElabError::new(e.0, *span))?;
                            let b_ty = nbe::apply_closure(&self.env, snd, a_v)
                                .map_err(|e| ElabError::new(e.0, *span))?;
                            let b_t = self.check(ctx, b, &b_ty)?;
                            let sig_t = nbe::quote(&self.env, ctx.lvl(), exp)
                                .map_err(|e| ElabError::new(e.0, *span))?;
                            return Ok((
                                Rc::new(Term::Pair {
                                    fst: a_t,
                                    snd: b_t,
                                    sigma_ty: sig_t,
                                }),
                                exp.clone(),
                            ));
                        }
                        Val::Ind {
                            name,
                            levels,
                            params,
                        } => {
                            // Allow `⟨a, b⟩` to construct a 2-field single-constructor inductive/structure!
                            if let Some(ind) = self.env.get_inductive(name) {
                                if ind.ctors.len() == 1 && ind.ctors[0].fields.len() == 2 {
                                    let ctor = &ind.ctors[0];
                                    let lmap: BTreeMap<String, Rc<Level>> = ind
                                        .univ_params
                                        .iter()
                                        .cloned()
                                        .zip(levels.iter().cloned())
                                        .collect();
                                    let mut fenv = params.clone();
                                    let f0_ty = nbe::eval(
                                        &self.env,
                                        &fenv,
                                        &ctor.fields[0].ty.subst_levels(&lmap),
                                    )
                                    .map_err(|e| ElabError::new(e.0, *span))?;
                                    let a_t = self.check(ctx, a, &f0_ty)?;
                                    fenv.push(
                                        nbe::eval(&self.env, &ctx.vals, &a_t)
                                            .map_err(|e| ElabError::new(e.0, *span))?,
                                    );
                                    let f1_ty = nbe::eval(
                                        &self.env,
                                        &fenv,
                                        &ctor.fields[1].ty.subst_levels(&lmap),
                                    )
                                    .map_err(|e| ElabError::new(e.0, *span))?;
                                    let b_t = self.check(ctx, b, &f1_ty)?;
                                    let mut app = Term::cnst(ctor.name.clone(), levels.clone());
                                    for p in params {
                                        app = Term::app(
                                            app,
                                            nbe::quote(&self.env, ctx.lvl(), p)
                                                .map_err(|e| ElabError::new(e.0, *span))?,
                                        );
                                    }
                                    app = Term::app(Term::app(app, a_t), b_t);
                                    return Ok((app, exp.clone()));
                                }
                            }
                        }
                        _ => {}
                    }
                }
                // Synthesize non-dependent pair `(a, b) : A × B`
                let (a_t, a_ty) = self.synth(ctx, a)?;
                let (b_t, b_ty) = self.synth(ctx, b)?;
                let a_ty_t = nbe::quote(&self.env, ctx.lvl(), &a_ty)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                let b_ty_t = nbe::quote(&self.env, ctx.lvl(), &b_ty)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                let mut kctx = ctx.to_kernel_ctx();
                let a_s = kernel::check_type(&self.env, &mut kctx, &a_ty_t)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                let b_s = kernel::check_type(&self.env, &mut kctx, &b_ty_t)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                let sig_t = Term::sigma("_", a_s, b_s, a_ty_t, b_ty_t.shift(1, 0));
                let sig_v = nbe::eval(&self.env, &ctx.vals, &sig_t)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                Ok((
                    Rc::new(Term::Pair {
                        fst: a_t,
                        snd: b_t,
                        sigma_ty: sig_t,
                    }),
                    sig_v,
                ))
            }

            SExpr::ProjFst(p, span) => {
                let (pt, pty) = self.synth(ctx, p)?;
                match pty.as_ref() {
                    Val::Sigma { fst, .. } => Ok((Rc::new(Term::Fst(pt)), fst.clone())),
                    _ => Err(ElabError::new("`.1` expects a pair / Sigma type", *span)),
                }
            }

            SExpr::ProjSnd(p, span) => {
                let (pt, pty) = self.synth(ctx, p)?;
                match pty.as_ref() {
                    Val::Sigma { snd, .. } => {
                        let pv = nbe::eval(&self.env, &ctx.vals, &pt)
                            .map_err(|e| ElabError::new(e.0, *span))?;
                        let pfst = nbe::proj_fst(pv).map_err(|e| ElabError::new(e.0, *span))?;
                        let b_ty = nbe::apply_closure(&self.env, snd, pfst)
                            .map_err(|e| ElabError::new(e.0, *span))?;
                        Ok((Rc::new(Term::Snd(pt)), b_ty))
                    }
                    _ => Err(ElabError::new("`.2` expects a pair / Sigma type", *span)),
                }
            }

            SExpr::FieldProj(obj, field, span) => {
                let (obj_t, obj_ty) = self.synth(ctx, obj)?;
                match obj_ty.as_ref() {
                    Val::Ind {
                        name,
                        levels,
                        params,
                    } => {
                        let proj_name = format!("{name}.{field}");
                        if self.env.get(&proj_name).is_none() {
                            return Err(ElabError::new(
                                format!("structure `{name}` has no field `{field}`"),
                                *span,
                            ));
                        }
                        let mut app = Term::cnst(proj_name, levels.clone());
                        for p in params {
                            app = Term::app(
                                app,
                                nbe::quote(&self.env, ctx.lvl(), p)
                                    .map_err(|e| ElabError::new(e.0, *span))?,
                            );
                        }
                        app = Term::app(app, obj_t);
                        let mut kctx = ctx.to_kernel_ctx();
                        let res_ty = kernel::synth(&self.env, &mut kctx, &app)
                            .map_err(|e| ElabError::new(e.0, *span))?;
                        Ok((app, res_ty))
                    }
                    _ => Err(ElabError::new(
                        format!("cannot project field `.{field}` on non-structure type"),
                        *span,
                    )),
                }
            }

            SExpr::ObsEq { ty, lhs, rhs, span } => {
                let (ty_t, ty_s, lhs_t, rhs_t) = if let Some(te) = ty {
                    let (tt, ts) = self.elab_type(ctx, te)?;
                    let tv = nbe::eval(&self.env, &ctx.vals, &tt)
                        .map_err(|e| ElabError::new(e.0, *span))?;
                    let lt = self.check(ctx, lhs, &tv)?;
                    let rt = self.check(ctx, rhs, &tv)?;
                    (tt, ts, lt, rt)
                } else {
                    let (lt, lty) = self.synth(ctx, lhs)?;
                    let rt = self.check(ctx, rhs, &lty)?;
                    let tt = nbe::quote(&self.env, ctx.lvl(), &lty)
                        .map_err(|e| ElabError::new(e.0, *span))?;
                    let mut kctx = ctx.to_kernel_ctx();
                    let ts = kernel::check_type(&self.env, &mut kctx, &tt)
                        .map_err(|e| ElabError::new(e.0, *span))?;
                    (tt, ts, lt, rt)
                };
                Ok((
                    Rc::new(Term::ObsEq {
                        ty_sort: ty_s,
                        ty: ty_t,
                        lhs: lhs_t,
                        rhs: rhs_t,
                    }),
                    Rc::new(Val::Sort(Sort::SProp)),
                ))
            }

            SExpr::BinOp { op, lhs, rhs, span } => {
                let (lt, lty) = self.synth(ctx, lhs)?;
                let rt = self.check(ctx, rhs, &lty)?;
                let fn_name = match op.as_str() {
                    "+" => {
                        // Try typeclass `Add` first, then `Nat.add` / `Int.add`
                        if let Some(res) = self.try_class_binop(ctx, "Add", "add", &lty, lt.clone(), rt.clone())? {
                            return Ok(res);
                        }
                        match lty.as_ref() {
                            Val::Ind { name, .. } if name == "Nat" => "Nat.add",
                            _ => {
                                return Err(ElabError::new(
                                    format!(
                                        "no `+` (`Add` instance) found for type `{}`",
                                        fmt_val(&self.env, ctx.lvl(), &ctx.names, &lty)
                                    ),
                                    *span,
                                ))
                            }
                        }
                    }
                    "*" => {
                        if let Some(res) = self.try_class_binop(ctx, "Mul", "mul", &lty, lt.clone(), rt.clone())? {
                            return Ok(res);
                        }
                        match lty.as_ref() {
                            Val::Ind { name, .. } if name == "Nat" => "Nat.mul",
                            _ => {
                                return Err(ElabError::new(
                                    format!(
                                        "no `*` (`Mul` instance) found for type `{}`",
                                        fmt_val(&self.env, ctx.lvl(), &ctx.names, &lty)
                                    ),
                                    *span,
                                ))
                            }
                        }
                    }
                    _ => return Err(ElabError::new(format!("unknown operator `{op}`"), *span)),
                };
                let app = Term::apps(Term::cnst(fn_name, vec![]), [lt, rt]);
                Ok((app, lty))
            }

            SExpr::Quot {
                ty,
                rel,
                equiv,
                span,
            } => {
                let (ty_t, ty_s) = self.elab_type(ctx, ty)?;
                let Sort::Type(lvl) = ty_s else {
                    return Err(ElabError::new("Quot base type must live in Type u", *span));
                };
                let ty_v = nbe::eval(&self.env, &ctx.vals, &ty_t)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                let rel_ty = Val::Pi {
                    name: "_".to_string(),
                    dom_sort: Sort::Type(lvl.clone()),
                    cod_sort: Sort::type0(),
                    dom: ty_v.clone(),
                    cod: Closure::Const(Rc::new(Val::Pi {
                        name: "_".to_string(),
                        dom_sort: Sort::Type(lvl.clone()),
                        cod_sort: Sort::type0(),
                        dom: ty_v,
                        cod: Closure::Const(Rc::new(Val::Sort(Sort::SProp))),
                    })),
                };
                let rel_t = self.check(ctx, rel, &Rc::new(rel_ty))?;
                let eq_ty_t = kernel::build_is_equiv_rel_type(&lvl, &ty_t, &rel_t);
                let eq_ty_v = nbe::eval(&self.env, &ctx.vals, &eq_ty_t)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                let eq_t = self.check(ctx, equiv, &eq_ty_v)?;
                Ok((
                    Rc::new(Term::Quot {
                        level: lvl.clone(),
                        ty: ty_t,
                        rel: rel_t,
                        equiv: eq_t,
                    }),
                    Rc::new(Val::Sort(Sort::Type(lvl))),
                ))
            }

            SExpr::QuotMk(inner, span) => {
                let exp = expected.ok_or_else(|| {
                    ElabError::new("`⟦...⟧` requires an expected quotient type (add `: Q`)", *span)
                })?;
                let Val::Quot {
                    level,
                    ty,
                    rel,
                    equiv,
                } = exp.as_ref()
                else {
                    return Err(ElabError::new(
                        format!(
                            "`⟦...⟧` expects a Quotient type, got `{}`",
                            fmt_val(&self.env, ctx.lvl(), &ctx.names, exp)
                        ),
                        *span,
                    ));
                };
                let val_t = self.check(ctx, inner, ty)?;
                let term = Rc::new(Term::QuotMk {
                    level: level.clone(),
                    ty: nbe::quote(&self.env, ctx.lvl(), ty)
                        .map_err(|e| ElabError::new(e.0, *span))?,
                    rel: nbe::quote(&self.env, ctx.lvl(), rel)
                        .map_err(|e| ElabError::new(e.0, *span))?,
                    equiv: nbe::quote(&self.env, ctx.lvl(), equiv)
                        .map_err(|e| ElabError::new(e.0, *span))?,
                    val: val_t,
                });
                Ok((term, exp.clone()))
            }

            SExpr::Lift { func, resp, span } => {
                let exp = expected.ok_or_else(|| {
                    ElabError::new("`lift` requires an expected function type `Q → B` or `Q₁ → Q₂ → B`", *span)
                })?;
                self.elab_lift(ctx, func, resp, exp, *span)
            }

            SExpr::Lam {
                binders,
                body,
                span,
            } => self.elab_lam(ctx, binders, body, expected, *span),

            SExpr::Let {
                name,
                ty,
                val,
                body,
                span,
            } => {
                let (val_t, val_ty) = if let Some(te) = ty {
                    let (tt, _) = self.elab_type(ctx, te)?;
                    let tv = nbe::eval(&self.env, &ctx.vals, &tt)
                        .map_err(|e| ElabError::new(e.0, *span))?;
                    let vt = self.check(ctx, val, &tv)?;
                    (vt, tv)
                } else {
                    self.synth(ctx, val)?
                };
                let val_ty_t = nbe::quote(&self.env, ctx.lvl(), &val_ty)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                ctx.push(name.clone(), val_ty, BinderKind::Explicit);
                let (body_t, body_ty) = self.elab_expr(ctx, body, expected)?;
                ctx.pop();
                let lam = Term::lam(name.clone(), val_ty_t, body_t);
                // Substitute `val_t` into `body_ty` if needed
                let app = Term::app(lam, val_t);
                Ok((app, body_ty))
            }

            SExpr::Have {
                name,
                ty,
                proof,
                body,
                span,
            } => {
                let (ty_t, _) = self.elab_type(ctx, ty)?;
                let ty_v = nbe::eval(&self.env, &ctx.vals, &ty_t)
                    .map_err(|e| ElabError::new(e.0, *span))?;
                let proof_t = self.check(ctx, proof, &ty_v)?;
                ctx.push(name.clone(), ty_v, BinderKind::Explicit);
                let (body_t, body_ty) = self.elab_expr(ctx, body, expected)?;
                ctx.pop();
                let lam = Term::lam(name.clone(), ty_t, body_t);
                Ok((Term::app(lam, proof_t), body_ty))
            }

            SExpr::Match {
                scrut, arms, span, ..
            } => self.elab_match(ctx, scrut, arms, expected, *span),

            SExpr::By(tacs, span) => {
                let exp = expected.ok_or_else(|| {
                    ElabError::new("`by` tactic block requires an expected target type", *span)
                })?;
                let term = tactic::run_tactics(self, ctx, exp, tacs, *span)?;
                Ok((term, exp.clone()))
            }

            SExpr::Calc { start, steps, span } => self.elab_calc(ctx, start, steps, *span),

            SExpr::Hole(span) => Err(ElabError::new("unresolved hole `_`", *span)),

            SExpr::Var(_, _, _) | SExpr::ExplicitVar(_, _, _) | SExpr::App(_, _, _) => {
                self.elab_app_spine(ctx, expr, expected)
            }
        }
    }

    fn synth_refl_for_expected(
        &mut self,
        ctx: &mut ElabCtx,
        expected: &Rc<Val>,
        span: Span,
    ) -> Result<(Rc<Term>, Rc<Val>), ElabError> {
        // Case 1: expected already reduced to `UnitS` (e.g. `0 ~ 0`, `Nat ~ Nat`, `p ~[P] q`)!
        if matches!(expected.as_ref(), Val::UnitS) {
            return Ok((Rc::new(Term::TtS), Rc::new(Val::UnitS)));
        }
        // Case 2: expected is neutral `ObsEq(ty_sort, ty, lhs, rhs)` with `lhs ≡ rhs`!
        if let Val::Neutral(n) = expected.as_ref() {
            if let nbe::Neutral::ObsEq {
                ty_sort,
                ty,
                lhs,
                rhs,
            } = n.as_ref()
            {
                if nbe::conv_typed(&self.env, ctx.lvl(), &ctx.types, ty, lhs, rhs)
                    .map_err(|e| ElabError::new(e.0, span))?
                {
                    let term = Rc::new(Term::Refl {
                        ty_sort: ty_sort.clone(),
                        ty: nbe::quote(&self.env, ctx.lvl(), ty)
                            .map_err(|e| ElabError::new(e.0, span))?,
                        val: nbe::quote(&self.env, ctx.lvl(), lhs)
                            .map_err(|e| ElabError::new(e.0, span))?,
                    });
                    return Ok((term, expected.clone()));
                }
            }
        }
        // Case 3: expected reduced to `Pi` (function extensionality `f ~[A → B] f`)!
        if let Val::Pi { name, dom, cod, .. } = expected.as_ref() {
            let dom_t = nbe::quote(&self.env, ctx.lvl(), dom)
                .map_err(|e| ElabError::new(e.0, span))?;
            let x = Val::var(ctx.lvl());
            let cod_x = nbe::apply_closure(&self.env, cod, x)
                .map_err(|e| ElabError::new(e.0, span))?;
            ctx.push(name.clone(), dom.clone(), BinderKind::Explicit);
            let res = self.synth_refl_for_expected(ctx, &cod_x, span);
            ctx.pop();
            if let Ok((body, _)) = res {
                return Ok((Term::lam(name.clone(), dom_t, body), expected.clone()));
            }
        }
        // Case 4: expected reduced to `Sigma` in `SProp` (`AndS` from pair/ctor/iff equality)!
        if let Val::Sigma {
            fst_sort: Sort::SProp,
            snd_sort: Sort::SProp,
            fst,
            snd,
            ..
        } = expected.as_ref()
        {
            if let Ok((p1, _)) = self.synth_refl_for_expected(ctx, fst, span) {
                let v1 = nbe::eval(&self.env, &ctx.vals, &p1)
                    .map_err(|e| ElabError::new(e.0, span))?;
                let snd_ty = nbe::apply_closure(&self.env, snd, v1)
                    .map_err(|e| ElabError::new(e.0, span))?;
                if let Ok((p2, _)) = self.synth_refl_for_expected(ctx, &snd_ty, span) {
                    let sig_t = nbe::quote(&self.env, ctx.lvl(), expected)
                        .map_err(|e| ElabError::new(e.0, span))?;
                    return Ok((
                        Rc::new(Term::Pair {
                            fst: p1,
                            snd: p2,
                            sigma_ty: sig_t,
                        }),
                        expected.clone(),
                    ));
                }
            }
        }
        // Case 5: expected is `R a b` for some quotient where `a ≡ b` -> try `equiv.1 a`?
        // Handled cleanly if user writes `exact equiv.1 a`, or if `P → P` (`fun h => h`)!
        if let Val::Pi {
            dom_sort: Sort::SProp,
            cod_sort: Sort::SProp,
            dom,
            cod,
            ..
        } = expected.as_ref()
        {
            let x = Val::var(ctx.lvl());
            let cod_x = nbe::apply_closure(&self.env, cod, x)
                .map_err(|e| ElabError::new(e.0, span))?;
            if nbe::conv_val(&self.env, ctx.lvl() + 1, &ctx.types, dom, &cod_x, false)
                .map_err(|e| ElabError::new(e.0, span))?
            {
                let dom_t = nbe::quote(&self.env, ctx.lvl(), dom)
                    .map_err(|e| ElabError::new(e.0, span))?;
                return Ok((Term::lam("h", dom_t, Term::var(0)), expected.clone()));
            }
        }

        Err(ElabError::new(
            format!(
                "`refl` failed: goal `{}` is not definitionally reflexive",
                fmt_val(&self.env, ctx.lvl(), &ctx.names, expected)
            ),
            span,
        ))
    }

    fn elab_lam(
        &mut self,
        ctx: &mut ElabCtx,
        binders: &[SBinder],
        body: &SExpr,
        expected: Option<&Rc<Val>>,
        span: Span,
    ) -> Result<(Rc<Term>, Rc<Val>), ElabError> {
        // Flatten binder list into `(name, Option<SExpr>, BinderKind)`
        let mut flat: Vec<(String, Option<&SExpr>, BinderKind)> = Vec::new();
        for b in binders {
            for n in &b.names {
                flat.push((n.clone(), b.ty.as_deref(), b.kind));
            }
        }

        fn go(
            this: &mut ElabState,
            ctx: &mut ElabCtx,
            flat: &[(String, Option<&SExpr>, BinderKind)],
            body: &SExpr,
            expected: Option<&Rc<Val>>,
            span: Span,
        ) -> Result<(Rc<Term>, Rc<Val>), ElabError> {
            if flat.is_empty() {
                return this.elab_expr(ctx, body, expected);
            }
            let (name, ann_ty, kind) = &flat[0];
            let (dom_t, dom_v, dom_sort, next_expected) = if let Some(exp) = expected {
                match exp.as_ref() {
                    Val::Pi {
                        dom_sort, dom, cod, ..
                    } => {
                        let dom_t = if let Some(ann) = ann_ty {
                            let (at, _) = this.elab_type(ctx, ann)?;
                            let av = nbe::eval(&this.env, &ctx.vals, &at)
                                .map_err(|e| ElabError::new(e.0, span))?;
                            if !nbe::conv_val(&this.env, ctx.lvl(), &ctx.types, &av, dom, false)
                                .map_err(|e| ElabError::new(e.0, span))?
                            {
                                return Err(ElabError::new(
                                    format!(
                                        "lambda parameter `{name}` type mismatch:\n  expected: {}\n  annotated: {}",
                                        fmt_val(&this.env, ctx.lvl(), &ctx.names, dom),
                                        at.pretty(&ctx.names)
                                    ),
                                    span,
                                ));
                            }
                            at
                        } else {
                            nbe::quote(&this.env, ctx.lvl(), dom)
                                .map_err(|e| ElabError::new(e.0, span))?
                        };
                        let x = Val::var(ctx.lvl());
                        let next_exp = nbe::apply_closure(&this.env, cod, x)
                            .map_err(|e| ElabError::new(e.0, span))?;
                        (dom_t, dom.clone(), dom_sort.clone(), Some(next_exp))
                    }
                    _ => {
                        return Err(ElabError::new(
                            format!(
                                "lambda expects a function type, got `{}`",
                                fmt_val(&this.env, ctx.lvl(), &ctx.names, exp)
                            ),
                            span,
                        ))
                    }
                }
            } else {
                let ann = ann_ty.ok_or_else(|| {
                    ElabError::new(
                        format!("cannot infer type of lambda parameter `{name}` without annotation"),
                        span,
                    )
                })?;
                let (dt, ds) = this.elab_type(ctx, ann)?;
                let dv = nbe::eval(&this.env, &ctx.vals, &dt)
                    .map_err(|e| ElabError::new(e.0, span))?;
                (dt, dv, ds, None)
            };

            ctx.push(name.clone(), dom_v.clone(), *kind);
            let (body_t, body_ty) = go(this, ctx, &flat[1..], body, next_expected.as_ref(), span)?;
            let body_ty_t = nbe::quote(&this.env, ctx.lvl(), &body_ty)
                .map_err(|e| ElabError::new(e.0, span))?;
            let mut kctx = ctx.to_kernel_ctx();
            let cod_sort = kernel::check_type(&this.env, &mut kctx, &body_ty_t)
                .map_err(|e| ElabError::new(e.0, span))?;
            ctx.pop();

            let lam_term = Term::lam(name.clone(), dom_t, body_t);
            let pi_val = Rc::new(Val::Pi {
                name: name.clone(),
                dom_sort,
                cod_sort,
                dom: dom_v,
                cod: Closure::Term(ctx.vals.clone(), body_ty_t),
            });
            Ok((lam_term, pi_val))
        }

        go(self, ctx, &flat, body, expected, span)
    }

    /// Elaborate `f a₁ a₂ ... aₖ` with automatic implicit `{...}` unification and `[Instance]` synthesis!
    fn elab_app_spine(
        &mut self,
        ctx: &mut ElabCtx,
        expr: &SExpr,
        expected: Option<&Rc<Val>>,
    ) -> Result<(Rc<Term>, Rc<Val>), ElabError> {
        // Unwind application spine
        let mut args: Vec<&SExpr> = Vec::new();
        let mut cur = expr;
        while let SExpr::App(f, a, _) = cur {
            args.push(a.as_ref());
            cur = f.as_ref();
        }
        args.reverse();

        // Check if this is a structural recursive self-call inside a recursive `def`
        // (supports both direct `f k ...` and higher-order `f (g b₁ ... bᵣ) ...` for W-types!).
        if let SExpr::Var(head_name, head_lvls, span) | SExpr::ExplicitVar(head_name, head_lvls, span) = cur {
            let is_explicit_at = matches!(cur, SExpr::ExplicitVar(..));
            let is_shadowed_head = !is_explicit_at && ctx.lookup(head_name).is_some();
            if !is_shadowed_head && head_lvls.is_empty() {
                if let Some(rec) = ctx.rec_info.clone() {
                    if head_name == &rec.fn_name {
                        let target_pos = if is_explicit_at {
                            rec.rec_param_idx
                        } else {
                            rec.rec_explicit_idx
                        };
                        if args.len() > target_pos {
                            // Unwind `args[target_pos]` into `(var_name, ho_args)`!
                            let mut ho_args: Vec<&SExpr> = Vec::new();
                            let mut scrut_cur = args[target_pos];
                            while let SExpr::App(hf, ha, _) = scrut_cur {
                                ho_args.push(ha.as_ref());
                                scrut_cur = hf.as_ref();
                            }
                            ho_args.reverse();
                            if let SExpr::Var(arg_var, arg_lvls, _) = scrut_cur {
                                if arg_lvls.is_empty() {
                                    if let Some((arg_ix, _)) = ctx.lookup(arg_var) {
                                        let arg_lvl = ctx.lvl() - 1 - arg_ix;
                                        if let Some(&(ih_lvl, rec_arity)) = rec.ih_map.get(&arg_lvl) {
                                            if ho_args.len() == rec_arity {
                                                // Verify all leading arguments `args[..target_pos]` match
                                                // the fixed outer parameters (never silently drop them!).
                                                let expected_leading: Vec<usize> = if is_explicit_at {
                                                    rec.leading_params.iter().map(|(l, _)| *l).collect()
                                                } else {
                                                    rec.leading_params
                                                        .iter()
                                                        .filter(|(_, k)| *k == BinderKind::Explicit)
                                                        .map(|(l, _)| *l)
                                                        .collect()
                                                };
                                                for (arg_expr, param_lvl) in
                                                    args[..target_pos].iter().zip(expected_leading)
                                                {
                                                    let param_ty = ctx.types[param_lvl].clone();
                                                    let arg_t = self.check(ctx, arg_expr, &param_ty)?;
                                                    let arg_v = nbe::eval(&self.env, &ctx.vals, &arg_t)
                                                        .map_err(|e| ElabError::new(e.0, arg_expr.span()))?;
                                                    let fixed_v = Val::var(param_lvl);
                                                    let same = nbe::conv_typed(
                                                        &self.env,
                                                        ctx.lvl(),
                                                        &ctx.types,
                                                        &param_ty,
                                                        &arg_v,
                                                        &fixed_v,
                                                    )
                                                    .map_err(|e| ElabError::new(e.0, arg_expr.span()))?;
                                                    if !same {
                                                        return Err(ElabError::new(
                                                            format!(
                                                                "recursive call to `{}` must keep parameter `{}` before the recursive argument unchanged (got `{}`; move varying parameters after the recursive argument)",
                                                                rec.fn_name,
                                                                ctx.names[param_lvl],
                                                                arg_t.pretty(&ctx.names)
                                                            ),
                                                            arg_expr.span(),
                                                        ));
                                                    }
                                                }

                                                let ih_ix = ctx.lvl() - 1 - ih_lvl;
                                                let mut term = Term::var(ih_ix);
                                                let mut cur_ty = ctx.types[ih_lvl].clone();
                                                // First apply higher-order domain arguments `b₁ .. bᵣ`,
                                                // then apply trailing arguments after `target_pos`!
                                                for arg_expr in ho_args
                                                    .into_iter()
                                                    .chain(args[target_pos + 1..].iter().copied())
                                                {
                                                    let Val::Pi { dom, cod, .. } = cur_ty.as_ref() else {
                                                        return Err(ElabError::new(
                                                            "too many arguments in recursive call",
                                                            *span,
                                                        ));
                                                    };
                                                    let at = self.check(ctx, arg_expr, dom)?;
                                                    let av = nbe::eval(&self.env, &ctx.vals, &at)
                                                        .map_err(|e| ElabError::new(e.0, *span))?;
                                                    term = Term::app(term, at);
                                                    cur_ty = nbe::apply_closure(&self.env, cod, av)
                                                        .map_err(|e| ElabError::new(e.0, *span))?;
                                                }
                                                return Ok((term, cur_ty));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        if self.env.get(head_name).is_none() {
                            return Err(ElabError::new(
                                format!(
                                    "invalid non-structural recursive call to `{}`: argument #{} must be a structurally smaller pattern variable (not shadowed)",
                                    rec.fn_name,
                                    target_pos + 1
                                ),
                                *span,
                            ));
                        }
                    }
                }
            }
        }

        // Resolve head expression
        let (head_term, head_ty, head_binder_kinds, disable_implicits) = match cur {
            SExpr::ExplicitVar(name, levels, span) => {
                let (t, ty) = self.resolve_const(name, levels, *span)?;
                (t, ty, Vec::new(), true)
            }
            SExpr::Var(name, levels, span) => {
                if levels.is_empty() {
                    if let Some((ix, ty)) = ctx.lookup(name) {
                        (Term::var(ix), ty, Vec::new(), false)
                    } else {
                        let (t, ty) = self.resolve_const(name, levels, *span)?;
                        let kinds = self
                            .binder_infos
                            .get(name)
                            .cloned()
                            .unwrap_or_default();
                        (t, ty, kinds, false)
                    }
                } else {
                    let (t, ty) = self.resolve_const(name, levels, *span)?;
                    let kinds = self
                        .binder_infos
                        .get(name)
                        .cloned()
                        .unwrap_or_default();
                    (t, ty, kinds, false)
                }
            }
            other => {
                let (t, ty) = self.synth(ctx, other)?;
                (t, ty, Vec::new(), true)
            }
        };

        // Fast path: no implicit/instance binders
        if disable_implicits
            || !head_binder_kinds
                .iter()
                .any(|k| *k != BinderKind::Explicit)
        {
            let mut acc_term = head_term;
            let mut acc_ty = head_ty;
            for arg in args {
                let Val::Pi { dom, cod, .. } = acc_ty.as_ref() else {
                    return Err(ElabError::new(
                        format!(
                            "cannot apply non-function `{}` of type `{}`",
                            acc_term.pretty(&ctx.names),
                            fmt_val(&self.env, ctx.lvl(), &ctx.names, &acc_ty)
                        ),
                        arg.span(),
                    ));
                };
                let arg_t = self.check(ctx, arg, dom)?;
                let arg_v = nbe::eval(&self.env, &ctx.vals, &arg_t)
                    .map_err(|e| ElabError::new(e.0, arg.span()))?;
                acc_term = Term::app(acc_term, arg_t);
                acc_ty = nbe::apply_closure(&self.env, cod, arg_v)
                    .map_err(|e| ElabError::new(e.0, arg.span()))?;
            }
            return Ok((acc_term, acc_ty));
        }

        // Spine elaboration with implicit unification & typeclass instance synthesis!
        self.elab_app_with_implicits(
            ctx,
            head_term,
            head_ty,
            &head_binder_kinds,
            &args,
            expected,
            expr.span(),
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn elab_app_with_implicits(
        &mut self,
        ctx: &mut ElabCtx,
        head_term: Rc<Term>,
        head_ty: Rc<Val>,
        binder_kinds: &[BinderKind],
        explicit_args: &[&SExpr],
        expected: Option<&Rc<Val>>,
        span: Span,
    ) -> Result<(Rc<Term>, Rc<Val>), ElabError> {
        // Assign temporary fresh de Bruijn levels above `ctx.lvl()` to represent implicit holes!
        let hole_base = ctx.lvl() + 10_000;
        let mut hole_types: Vec<Rc<Val>> = Vec::new();
        let mut hole_sols: Vec<Option<Rc<Val>>> = Vec::new();
        let mut hole_is_instance: Vec<bool> = Vec::new();

        // Walk the binder list, interleaving holes (for Implicit/Instance) and explicit args
        #[derive(Clone)]
        enum ArgSlot<'a> {
            Hole(usize),
            Explicit(Rc<Term>, Rc<Val>),
            Deferred(&'a SExpr),
        }
        let mut slots: Vec<ArgSlot<'_>> = Vec::new();
        let mut cur_ty = head_ty.clone();
        let mut exp_idx = 0usize;
        let mut kind_idx = 0usize;

        // Pre-seed implicit holes from `expected` return type BEFORE inspecting explicit arguments!
        // (Essential in OTT because `S a ~ S b` reduces to `a ~ b`, so return type determines `{x, z}` cleanly.)
        if let Some(exp) = expected {
            let mut peek_ty = head_ty.clone();
            let mut p_exp_idx = 0usize;
            let mut p_kind_idx = 0usize;
            let mut p_holes = 0usize;
            while p_exp_idx < explicit_args.len()
                || (p_kind_idx < binder_kinds.len()
                    && binder_kinds[p_kind_idx] != BinderKind::Explicit)
            {
                let kind = binder_kinds
                    .get(p_kind_idx)
                    .copied()
                    .unwrap_or(BinderKind::Explicit);
                let Val::Pi { cod, .. } = peek_ty.as_ref() else {
                    break;
                };
                p_kind_idx += 1;
                match kind {
                    BinderKind::Implicit | BinderKind::Instance => {
                        let h_val = Val::var(hole_base + p_holes);
                        p_holes += 1;
                        peek_ty = nbe::apply_closure(&self.env, cod, h_val)
                            .map_err(|e| ElabError::new(e.0, span))?;
                    }
                    BinderKind::Explicit => {
                        p_exp_idx += 1;
                        peek_ty = nbe::apply_closure(
                            &self.env,
                            cod,
                            Val::var(hole_base + 5000 + p_exp_idx),
                        )
                        .map_err(|e| ElabError::new(e.0, span))?;
                    }
                }
            }
            let mut pre_sols = vec![None; p_holes];
            unify_holes(&self.env, &peek_ty, exp, hole_base, &mut pre_sols);
            hole_sols = pre_sols;
        }

        while exp_idx < explicit_args.len()
            || (kind_idx < binder_kinds.len() && binder_kinds[kind_idx] != BinderKind::Explicit)
        {
            let kind = binder_kinds
                .get(kind_idx)
                .copied()
                .unwrap_or(BinderKind::Explicit);
            let Val::Pi { dom, cod, .. } = cur_ty.as_ref() else {
                if exp_idx < explicit_args.len() {
                    return Err(ElabError::new("too many arguments in application", span));
                }
                break;
            };
            kind_idx += 1;

            match kind {
                BinderKind::Implicit | BinderKind::Instance => {
                    let h_id = hole_types.len();
                    let resolved_dom = subst_holes(&self.env, dom, hole_base, &hole_sols)
                        .map_err(|e| ElabError::new(e.0, span))?;
                    hole_types.push(resolved_dom);
                    if h_id >= hole_sols.len() {
                        hole_sols.push(None);
                    }
                    hole_is_instance.push(kind == BinderKind::Instance);
                    let h_val = Val::var(hole_base + h_id);
                    slots.push(ArgSlot::Hole(h_id));
                    cur_ty = nbe::apply_closure(&self.env, cod, h_val)
                        .map_err(|e| ElabError::new(e.0, span))?;
                }
                BinderKind::Explicit => {
                    let arg_expr = explicit_args[exp_idx];
                    exp_idx += 1;
                    let resolved_dom = subst_holes(&self.env, dom, hole_base, &hole_sols)
                        .map_err(|e| ElabError::new(e.0, span))?;
                    if contains_hole(&resolved_dom, hole_base) {
                        match self.synth(ctx, arg_expr) {
                            Ok((at, aty)) => {
                                unify_holes(&self.env, &resolved_dom, &aty, hole_base, &mut hole_sols);
                                let av = nbe::eval(&self.env, &ctx.vals, &at)
                                    .map_err(|e| ElabError::new(e.0, arg_expr.span()))?;
                                slots.push(ArgSlot::Explicit(at, av.clone()));
                                cur_ty = nbe::apply_closure(&self.env, cod, av)
                                    .map_err(|e| ElabError::new(e.0, arg_expr.span()))?;
                            }
                            Err(_) => {
                                // Defer arguments that require an expected type (e.g. `Monoid.empty`, `⟦a⟧`, `fun x => ...`)
                                // until later explicit arguments or `expected` resolve the holes!
                                slots.push(ArgSlot::Deferred(arg_expr));
                                cur_ty = nbe::apply_closure(
                                    &self.env,
                                    cod,
                                    Val::var(hole_base + 5000 + exp_idx),
                                )
                                .map_err(|e| ElabError::new(e.0, arg_expr.span()))?;
                            }
                        }
                    } else {
                        let at = self.check(ctx, arg_expr, &resolved_dom)?;
                        let av = nbe::eval(&self.env, &ctx.vals, &at)
                            .map_err(|e| ElabError::new(e.0, arg_expr.span()))?;
                        slots.push(ArgSlot::Explicit(at, av.clone()));
                        cur_ty = nbe::apply_closure(&self.env, cod, av)
                            .map_err(|e| ElabError::new(e.0, arg_expr.span()))?;
                    }
                }
            }
        }

        // Unify return type against `expected` if available!
        if let Some(exp) = expected {
            let resolved_ret = subst_holes(&self.env, &cur_ty, hole_base, &hole_sols)
                .map_err(|e| ElabError::new(e.0, span))?;
            unify_holes(&self.env, &resolved_ret, exp, hole_base, &mut hole_sols);
        }

        // Resolve `[Instance]` holes via typeclass search!
        for h_id in 0..hole_types.len() {
            if hole_is_instance[h_id] && hole_sols[h_id].is_none() {
                let target = subst_holes(&self.env, &hole_types[h_id], hole_base, &hole_sols)
                    .map_err(|e| ElabError::new(e.0, span))?;
                if contains_hole(&target, hole_base) {
                    return Err(ElabError::new(
                        "cannot synthesize typeclass instance with unresolved implicit arguments",
                        span,
                    ));
                }
                if let Some(inst_term) = self.resolve_instance(ctx, &target) {
                    let inst_val = nbe::eval(&self.env, &ctx.vals, &inst_term)
                        .map_err(|e| ElabError::new(e.0, span))?;
                    hole_sols[h_id] = Some(inst_val);
                } else {
                    return Err(ElabError::new(
                        format!(
                            "failed to synthesize typeclass instance for `{}`",
                            fmt_val(&self.env, ctx.lvl(), &ctx.names, &target)
                        ),
                        span,
                    ));
                }
            }
        }

        // Reconstruct final core application and verify types!
        let mut final_term = head_term;
        let mut final_ty = head_ty;
        for slot in slots {
            let Val::Pi { dom, cod, .. } = final_ty.as_ref() else {
                return Err(ElabError::new("internal error reconstructing application", span));
            };
            let (arg_t, arg_v) = match slot {
                ArgSlot::Hole(h_id) => {
                    let sol = hole_sols[h_id].clone().ok_or_else(|| {
                        let ty_desc = if contains_hole(&hole_types[h_id], hole_base) {
                            "<unresolved type>".to_string()
                        } else {
                            fmt_val(&self.env, ctx.lvl(), &ctx.names, &hole_types[h_id])
                        };
                        ElabError::new(
                            format!(
                                "could not infer implicit argument #{} of type `{ty_desc}`",
                                h_id + 1
                            ),
                            span,
                        )
                    })?;
                    let sol_resolved = subst_holes(&self.env, &sol, hole_base, &hole_sols)
                        .map_err(|e| ElabError::new(e.0, span))?;
                    if contains_hole(&sol_resolved, hole_base) {
                        return Err(ElabError::new(
                            format!("implicit argument #{} still contains unresolved holes", h_id + 1),
                            span,
                        ));
                    }
                    let t = nbe::quote(&self.env, ctx.lvl(), &sol_resolved)
                        .map_err(|e| ElabError::new(e.0, span))?;
                    (t, sol_resolved)
                }
                ArgSlot::Explicit(at, av) => {
                    // Double-check against instantiated domain
                    let mut kctx = ctx.to_kernel_ctx();
                    kernel::check(&self.env, &mut kctx, &at, dom)
                        .map_err(|e| ElabError::new(e.0, span))?;
                    (at, av)
                }
                ArgSlot::Deferred(arg_expr) => {
                    let at = self.check(ctx, arg_expr, dom)?;
                    let av = nbe::eval(&self.env, &ctx.vals, &at)
                        .map_err(|e| ElabError::new(e.0, arg_expr.span()))?;
                    (at, av)
                }
            };
            final_term = Term::app(final_term, arg_t);
            final_ty = nbe::apply_closure(&self.env, cod, arg_v)
                .map_err(|e| ElabError::new(e.0, span))?;
        }

        Ok((final_term, final_ty))
    }

    fn resolve_const(
        &self,
        name: &str,
        levels: &[Rc<Level>],
        span: Span,
    ) -> Result<(Rc<Term>, Rc<Val>), ElabError> {
        let entry = self
            .env
            .get(name)
            .ok_or_else(|| ElabError::new(format!("unknown identifier `{name}`"), span))?;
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
        let actual_levels = if levels.is_empty() && !univ_params.is_empty() {
            // Default unspecified universe params to `Level::zero()`
            vec![Level::zero(); univ_params.len()]
        } else if levels.len() == univ_params.len() {
            levels.to_vec()
        } else {
            return Err(ElabError::new(
                format!(
                    "`{name}` expects {} universe arguments, got {}",
                    univ_params.len(),
                    levels.len()
                ),
                span,
            ));
        };
        let lmap: BTreeMap<String, Rc<Level>> = univ_params
            .into_iter()
            .zip(actual_levels.iter().cloned())
            .collect();
        let inst_ty = ty.subst_levels(&lmap);
        let ty_val = nbe::eval(&self.env, &[], &inst_ty)
            .map_err(|e| ElabError::new(e.0, span))?;
        Ok((Term::cnst(name, actual_levels), ty_val))
    }

    /// Synthesize a typeclass instance matching `target` (searches local context first, then global instances).
    pub fn resolve_instance(&self, ctx: &ElabCtx, target: &Val) -> Option<Rc<Term>> {
        // 1. Search local context
        for (lvl, ty) in ctx.types.iter().enumerate().rev() {
            if nbe::conv_val(&self.env, ctx.lvl(), &ctx.types, ty, target, false).unwrap_or(false) {
                let ix = ctx.lvl() - 1 - lvl;
                return Some(Term::var(ix));
            }
        }
        // 2. Search global instances for the target class
        let Val::Ind {
            name: class_name, ..
        } = target
        else {
            return None;
        };
        let entries = self.instances.get(class_name)?;
        for entry in entries.iter().rev() {
            let ls = vec![Level::zero(); entry.univ_params.len()];
            let lmap: BTreeMap<String, Rc<Level>> = entry
                .univ_params
                .iter()
                .cloned()
                .zip(ls.iter().cloned())
                .collect();
            if let Ok(inst_ty) = nbe::eval(&self.env, &[], &entry.ty.subst_levels(&lmap)) {
                if nbe::conv_val(&self.env, ctx.lvl(), &ctx.types, &inst_ty, target, false)
                    .unwrap_or(false)
                {
                    return Some(Term::cnst(entry.name.clone(), ls));
                }
            }
        }
        None
    }

    fn try_class_binop(
        &self,
        ctx: &ElabCtx,
        class_name: &str,
        method_name: &str,
        elem_ty: &Rc<Val>,
        lhs: Rc<Term>,
        rhs: Rc<Term>,
    ) -> Result<Option<(Rc<Term>, Rc<Val>)>, ElabError> {
        let proj = format!("{class_name}.{method_name}");
        if self.env.get(&proj).is_none() {
            return Ok(None);
        }
        let target_class = Val::Ind {
            name: class_name.to_string(),
            levels: vec![],
            params: vec![elem_ty.clone()],
        };
        if let Some(inst) = self.resolve_instance(ctx, &target_class) {
            let elem_t = nbe::quote(&self.env, ctx.lvl(), elem_ty)?;
            let app = Term::apps(Term::cnst(proj, vec![]), [elem_t, inst, lhs, rhs]);
            return Ok(Some((app, elem_ty.clone())));
        }
        Ok(None)
    }

    /// Elaborate `lift f by resp` for both 1-argument (`Q → B`) and 2-argument (`Q₁ → Q₂ → B`) quotient lifts!
    fn elab_lift(
        &mut self,
        ctx: &mut ElabCtx,
        func: &SExpr,
        resp: &SExpr,
        expected: &Rc<Val>,
        span: Span,
    ) -> Result<(Rc<Term>, Rc<Val>), ElabError> {
        let Val::Pi {
            dom: q1_val,
            cod: cod1,
            ..
        } = expected.as_ref()
        else {
            return Err(ElabError::new("`lift` expects a function type `Q → ...`", span));
        };
        let Val::Quot {
            level: lvl1,
            ty: a1_val,
            rel: r1_val,
            equiv: eq1_val,
        } = q1_val.as_ref()
        else {
            return Err(ElabError::new("`lift` domain must be a Quotient type", span));
        };

        let ret1 = nbe::apply_closure(&self.env, cod1, Val::var(ctx.lvl()))
            .map_err(|e| ElabError::new(e.0, span))?;
        // Check if 2-argument curried lift `Q₁ → Q₂ → B`!
        if let Val::Pi {
            dom: q2_val,
            cod: cod2,
            ..
        } = ret1.as_ref()
        {
            if let Val::Quot {
                level: lvl2,
                ty: a2_val,
                rel: r2_val,
                equiv: eq2_val,
            } = q2_val.as_ref()
            {
                let b_val = nbe::apply_closure(&self.env, cod2, Val::var(ctx.lvl() + 1))
                    .map_err(|e| ElabError::new(e.0, span))?;
                let a1_t = nbe::quote(&self.env, ctx.lvl(), a1_val)
                    .map_err(|e| ElabError::new(e.0, span))?;
                let r1_t = nbe::quote(&self.env, ctx.lvl(), r1_val)
                    .map_err(|e| ElabError::new(e.0, span))?;
                let eq1_t = nbe::quote(&self.env, ctx.lvl(), eq1_val)
                    .map_err(|e| ElabError::new(e.0, span))?;
                let a2_t = nbe::quote(&self.env, ctx.lvl(), a2_val)
                    .map_err(|e| ElabError::new(e.0, span))?;
                let r2_t = nbe::quote(&self.env, ctx.lvl(), r2_val)
                    .map_err(|e| ElabError::new(e.0, span))?;
                let eq2_t = nbe::quote(&self.env, ctx.lvl(), eq2_val)
                    .map_err(|e| ElabError::new(e.0, span))?;
                let b_t = nbe::quote(&self.env, ctx.lvl(), &b_val)
                    .map_err(|e| ElabError::new(e.0, span))?;
                let mut kctx = ctx.to_kernel_ctx();
                let b_sort = kernel::check_type(&self.env, &mut kctx, &b_t)
                    .map_err(|e| ElabError::new(e.0, span))?;

                // Expected type of `func`: `A₁ → A₂ → B`
                let f_expected = Val::Pi {
                    name: "p".to_string(),
                    dom_sort: Sort::Type(lvl1.clone()),
                    cod_sort: Sort::pi_sort(&Sort::Type(lvl2.clone()), &b_sort),
                    dom: a1_val.clone(),
                    cod: Closure::Const(Rc::new(Val::Pi {
                        name: "q".to_string(),
                        dom_sort: Sort::Type(lvl2.clone()),
                        cod_sort: b_sort.clone(),
                        dom: a2_val.clone(),
                        cod: Closure::Const(b_val.clone()),
                    })),
                };
                let f_t = self.check(ctx, func, &Rc::new(f_expected))?;

                // Expected type of `resp`:
                // `∀ (p p' : A₁) (hp : R₁ p p') (q q' : A₂) (hq : R₂ q q'), f p q ~[B] f p' q'`
                let su1 = Sort::Type(lvl1.clone());
                let su2 = Sort::Type(lvl2.clone());
                let resp_ty_t = Term::pi(
                    "p",
                    su1.clone(),
                    Sort::SProp,
                    a1_t.clone(),
                    Term::pi(
                        "p'",
                        su1.clone(),
                        Sort::SProp,
                        a1_t.shift(1, 0),
                        Term::pi(
                            "hp",
                            Sort::SProp,
                            Sort::SProp,
                            Term::apps(r1_t.shift(2, 0), [Term::var(1), Term::var(0)]),
                            Term::pi(
                                "q",
                                su2.clone(),
                                Sort::SProp,
                                a2_t.shift(3, 0),
                                Term::pi(
                                    "q'",
                                    su2.clone(),
                                    Sort::SProp,
                                    a2_t.shift(4, 0),
                                    Term::pi(
                                        "hq",
                                        Sort::SProp,
                                        Sort::SProp,
                                        Term::apps(r2_t.shift(5, 0), [Term::var(1), Term::var(0)]),
                                        Rc::new(Term::ObsEq {
                                            ty_sort: b_sort.clone(),
                                            ty: b_t.shift(6, 0),
                                            lhs: Term::apps(
                                                f_t.shift(6, 0),
                                                [Term::var(5), Term::var(2)],
                                            ),
                                            rhs: Term::apps(
                                                f_t.shift(6, 0),
                                                [Term::var(4), Term::var(1)],
                                            ),
                                        }),
                                    ),
                                ),
                            ),
                        ),
                    ),
                );
                let resp_ty_v = nbe::eval(&self.env, &ctx.vals, &resp_ty_t)
                    .map_err(|e| ElabError::new(e.0, span))?;
                let resp_raw = self.check(ctx, resp, &resp_ty_v)?;
                let resp_t = if ctx.lvl() == 0 {
                    self.instance_counter += 1;
                    let rname = format!("_lift_resp_{}", self.instance_counter);
                    kernel::add_def(
                        &mut self.env,
                        rname.clone(),
                        vec![],
                        resp_ty_t,
                        resp_raw,
                        true,
                        false,
                    )
                    .map_err(|e| ElabError::new(e.0, span))?;
                    Term::cnst(rname, vec![])
                } else {
                    resp_raw
                };

                // Build nested QuotRec:
                // `λ (x : Q₁), QuotRec (λ _, Q₂ → B) (on_mk_1) (resp_1) x`
                let q1_t = nbe::quote(&self.env, ctx.lvl(), q1_val)
                    .map_err(|e| ElabError::new(e.0, span))?;
                let q2_t = nbe::quote(&self.env, ctx.lvl(), q2_val)
                    .map_err(|e| ElabError::new(e.0, span))?;
                let q2_to_b = Term::pi("_", su2.clone(), b_sort.clone(), q2_t.clone(), b_t.shift(1, 0));
                let q2_to_b_sort = Sort::pi_sort(&su2, &b_sort);

                // Inner `on_mk_1 : A₁ → Q₂ → B`:
                // `λ (p : A₁) (y : Q₂), QuotRec (λ _, B) (λ q, f p q) (λ q q' hq, resp p p (eq1.1 p) q q' hq) y`
                let inner_resp = Term::lam(
                    "q",
                    a2_t.shift(2, 0),
                    Term::lam(
                        "q'",
                        a2_t.shift(3, 0),
                        Term::lam(
                            "hq",
                            Term::apps(r2_t.shift(4, 0), [Term::var(1), Term::var(0)]),
                            Term::apps(
                                resp_t.shift(5, 0),
                                [
                                    Term::var(4), // p
                                    Term::var(4), // p
                                    Term::app(Rc::new(Term::Fst(eq1_t.shift(5, 0))), Term::var(4)),
                                    Term::var(2), // q
                                    Term::var(1), // q'
                                    Term::var(0), // hq
                                ],
                            ),
                        ),
                    ),
                );
                let inner_on_mk = Term::lam(
                    "q",
                    a2_t.shift(2, 0),
                    Term::apps(f_t.shift(3, 0), [Term::var(2), Term::var(0)]),
                );
                let on_mk_1 = Term::lam(
                    "p",
                    a1_t.clone(),
                    Term::lam(
                        "y",
                        q2_t.shift(1, 0),
                        Rc::new(Term::QuotRec {
                            level: lvl2.clone(),
                            ty: a2_t.shift(2, 0),
                            rel: r2_t.shift(2, 0),
                            equiv: eq2_t.shift(2, 0),
                            motive_sort: b_sort.clone(),
                            motive: Term::lam("_", q2_t.shift(2, 0), b_t.shift(3, 0)),
                            on_mk: inner_on_mk,
                            resp: inner_resp,
                            scrut: Term::var(0),
                        }),
                    ),
                );

                // Outer `resp_1 : ∀ p p' hp, (on_mk_1 p) ~[Q₂ → B] (on_mk_1 p')`
                // By OTT funext, that is `∀ p p' hp y, on_mk_1 p y ~[B] on_mk_1 p' y`,
                // proved by Quot.ind (QuotRec into SProp) on `y : Q₂`!
                let outer_resp_motive = Term::lam(
                    "y",
                    q2_t.shift(3, 0),
                    Rc::new(Term::ObsEq {
                        ty_sort: b_sort.clone(),
                        ty: b_t.shift(4, 0),
                        lhs: Term::apps(on_mk_1.shift(4, 0), [Term::var(3), Term::var(0)]),
                        rhs: Term::apps(on_mk_1.shift(4, 0), [Term::var(2), Term::var(0)]),
                    }),
                );
                let outer_resp_on_mk = Term::lam(
                    "q",
                    a2_t.shift(4, 0),
                    Term::apps(
                        resp_t.shift(5, 0),
                        [
                            Term::var(4), // p
                            Term::var(3), // p'
                            Term::var(2), // hp
                            Term::var(0), // q
                            Term::var(0), // q
                            Term::app(Rc::new(Term::Fst(eq2_t.shift(5, 0))), Term::var(0)),
                        ],
                    ),
                );
                let outer_resp_triv = Term::lam(
                    "_a",
                    a2_t.shift(4, 0),
                    Term::lam(
                        "_b",
                        a2_t.shift(5, 0),
                        Term::lam(
                            "_r",
                            Term::apps(r2_t.shift(6, 0), [Term::var(1), Term::var(0)]),
                            Rc::new(Term::TtS),
                        ),
                    ),
                );
                let outer_resp = Term::lam(
                    "p",
                    a1_t.clone(),
                    Term::lam(
                        "p'",
                        a1_t.shift(1, 0),
                        Term::lam(
                            "hp",
                            Term::apps(r1_t.shift(2, 0), [Term::var(1), Term::var(0)]),
                            Term::lam(
                                "y",
                                q2_t.shift(3, 0),
                                Rc::new(Term::QuotRec {
                                    level: lvl2.clone(),
                                    ty: a2_t.shift(4, 0),
                                    rel: r2_t.shift(4, 0),
                                    equiv: eq2_t.shift(4, 0),
                                    motive_sort: Sort::SProp,
                                    motive: outer_resp_motive.shift(1, 0),
                                    on_mk: outer_resp_on_mk,
                                    resp: outer_resp_triv,
                                    scrut: Term::var(0),
                                }),
                            ),
                        ),
                    ),
                );

                let full = Term::lam(
                    "x",
                    q1_t.clone(),
                    Rc::new(Term::QuotRec {
                        level: lvl1.clone(),
                        ty: a1_t.shift(1, 0),
                        rel: r1_t.shift(1, 0),
                        equiv: eq1_t.shift(1, 0),
                        motive_sort: q2_to_b_sort,
                        motive: Term::lam("_", q1_t.shift(1, 0), q2_to_b.shift(2, 0)),
                        on_mk: on_mk_1.shift(1, 0),
                        resp: outer_resp.shift(1, 0),
                        scrut: Term::var(0),
                    }),
                );
                return Ok((full, expected.clone()));
            }
        }

        // 1-argument lift `Q₁ → B`
        let b_val = ret1;
        let a1_t = nbe::quote(&self.env, ctx.lvl(), a1_val)
            .map_err(|e| ElabError::new(e.0, span))?;
        let r1_t = nbe::quote(&self.env, ctx.lvl(), r1_val)
            .map_err(|e| ElabError::new(e.0, span))?;
        let eq1_t = nbe::quote(&self.env, ctx.lvl(), eq1_val)
            .map_err(|e| ElabError::new(e.0, span))?;
        let q1_t = nbe::quote(&self.env, ctx.lvl(), q1_val)
            .map_err(|e| ElabError::new(e.0, span))?;
        let b_t = nbe::quote(&self.env, ctx.lvl(), &b_val)
            .map_err(|e| ElabError::new(e.0, span))?;
        let mut kctx = ctx.to_kernel_ctx();
        let b_sort = kernel::check_type(&self.env, &mut kctx, &b_t)
            .map_err(|e| ElabError::new(e.0, span))?;

        let f_expected = Val::Pi {
            name: "a".to_string(),
            dom_sort: Sort::Type(lvl1.clone()),
            cod_sort: b_sort.clone(),
            dom: a1_val.clone(),
            cod: Closure::Const(b_val),
        };
        let f_t = self.check(ctx, func, &Rc::new(f_expected))?;
        let motive = Term::lam("_", q1_t.clone(), b_t.shift(1, 0));
        let resp_ty_t =
            kernel::build_quot_resp_type(lvl1, &a1_t, &r1_t, &eq1_t, &b_sort, &motive, &f_t);
        let resp_ty_v = nbe::eval(&self.env, &ctx.vals, &resp_ty_t)
            .map_err(|e| ElabError::new(e.0, span))?;
        let resp_raw = self.check(ctx, resp, &resp_ty_v)?;
        let resp_t = if ctx.lvl() == 0 {
            self.instance_counter += 1;
            let rname = format!("_lift_resp_{}", self.instance_counter);
            kernel::add_def(
                &mut self.env,
                rname.clone(),
                vec![],
                resp_ty_t,
                resp_raw,
                true,
                false,
            )
            .map_err(|e| ElabError::new(e.0, span))?;
            Term::cnst(rname, vec![])
        } else {
            resp_raw
        };

        let full = Term::lam(
            "x",
            q1_t.clone(),
            Rc::new(Term::QuotRec {
                level: lvl1.clone(),
                ty: a1_t.shift(1, 0),
                rel: r1_t.shift(1, 0),
                equiv: eq1_t.shift(1, 0),
                motive_sort: b_sort,
                motive: motive.shift(1, 0),
                on_mk: f_t.shift(1, 0),
                resp: resp_t.shift(1, 0),
                scrut: Term::var(0),
            }),
        );
        Ok((full, expected.clone()))
    }

    /// Elaborate non-recursive `match scrut with | ... => ...` into `IndRec` / `Fst`/`Snd`.
    fn elab_match(
        &mut self,
        ctx: &mut ElabCtx,
        scrut: &SExpr,
        arms: &[SMatchArm],
        expected: Option<&Rc<Val>>,
        span: Span,
    ) -> Result<(Rc<Term>, Rc<Val>), ElabError> {
        let (scrut_t, scrut_ty) = self.synth(ctx, scrut)?;

        // Special case: matching on a pair `⟨a, b⟩`
        if let Val::Sigma { fst, snd, .. } = scrut_ty.as_ref() {
            if arms.len() != 1 {
                return Err(ElabError::new(
                    "`match` on a pair/Sigma type requires exactly one `⟨a, b⟩` arm",
                    span,
                ));
            }
            match &arms[0].pat {
                SPattern::Pair(pa, pb) => {
                    let na = match pa.as_ref() {
                        SPattern::Var(s) => s.clone(),
                        SPattern::Wild => "_".to_string(),
                        _ => {
                            return Err(ElabError::new(
                                "nested patterns inside `⟨a, b⟩` are not supported yet",
                                arms[0].span,
                            ))
                        }
                    };
                    let nb = match pb.as_ref() {
                        SPattern::Var(s) => s.clone(),
                        SPattern::Wild => "_".to_string(),
                        _ => {
                            return Err(ElabError::new(
                                "nested patterns inside `⟨a, b⟩` are not supported yet",
                                arms[0].span,
                            ))
                        }
                    };
                    if na != "_" && na == nb {
                        return Err(ElabError::new(
                            format!("duplicate pattern variable `{na}` in pair pattern"),
                            arms[0].span,
                        ));
                    }
                    let fst_t = nbe::quote(&self.env, ctx.lvl(), fst)
                        .map_err(|e| ElabError::new(e.0, span))?;
                    let p1 = Rc::new(Term::Fst(scrut_t.clone()));
                    let p1_v = nbe::eval(&self.env, &ctx.vals, &p1)
                        .map_err(|e| ElabError::new(e.0, span))?;
                    let b_ty = nbe::apply_closure(&self.env, snd, p1_v)
                        .map_err(|e| ElabError::new(e.0, span))?;
                    let snd_t = nbe::quote(&self.env, ctx.lvl(), &b_ty)
                        .map_err(|e| ElabError::new(e.0, span))?;
                    ctx.push(na.clone(), fst.clone(), BinderKind::Explicit);
                    ctx.push(nb.clone(), b_ty, BinderKind::Explicit);
                    let (body_t, res_ty) = self.elab_expr(ctx, &arms[0].body, expected)?;
                    ctx.pop();
                    ctx.pop();
                    let lam = Term::lam(na, fst_t, Term::lam(nb, snd_t.shift(1, 0), body_t));
                    let p2 = Rc::new(Term::Snd(scrut_t));
                    return Ok((Term::apps(lam, [p1, p2]), res_ty));
                }
                _ => {
                    return Err(ElabError::new(
                        "`match` on a pair/Sigma type expects pattern `⟨a, b⟩`",
                        arms[0].span,
                    ));
                }
            }
        }

        // General inductive match -> `IndRec`
        let Val::Ind {
            name: ind_name,
            levels,
            params,
        } = scrut_ty.as_ref()
        else {
            return Err(ElabError::new(
                format!(
                    "`match` expects an inductive or pair type, got `{}`",
                    fmt_val(&self.env, ctx.lvl(), &ctx.names, &scrut_ty)
                ),
                span,
            ));
        };
        let ind = self
            .env
            .get_inductive(ind_name)
            .ok_or_else(|| ElabError::new("inductive missing", span))?;

        validate_match_arms(&ind, arms)?;

        let ret_ty_val = if let Some(exp) = expected {
            exp.clone()
        } else {
            // Infer return type from the arm matching the first constructor
            let saved = ctx.lvl();
            let ctor0 = ind
                .ctors
                .first()
                .ok_or_else(|| ElabError::new("cannot infer result type for empty inductive match", span))?;
            let arm0 = find_matching_arm(arms, ind_name, ctor0, 0)
                .ok_or_else(|| {
                    ElabError::new(
                        format!("non-exhaustive match on `{ind_name}`: missing `{}`", ctor0.name),
                        span,
                    )
                })?;
            let lmap: BTreeMap<String, Rc<Level>> = ind
                .univ_params
                .iter()
                .cloned()
                .zip(levels.iter().cloned())
                .collect();
            let pvars = extract_pattern_vars(&arm0.pat, ctor0.fields.len());
            let mut fenv = params.clone();
            for (fi, f) in ctor0.fields.iter().enumerate() {
                let ft = nbe::eval(&self.env, &fenv, &f.ty.subst_levels(&lmap))
                    .map_err(|e| ElabError::new(e.0, span))?;
                let vn = pvars.get(fi).cloned().unwrap_or_else(|| f.name.clone());
                fenv.push(Val::var(ctx.lvl()));
                ctx.push(vn, ft, BinderKind::Explicit);
            }
            let (_, ty0) = self.synth(ctx, &arm0.body)?;
            while ctx.lvl() > saved {
                ctx.pop();
            }
            ty0
        };

        let ret_ty_t = nbe::quote(&self.env, ctx.lvl(), &ret_ty_val)
            .map_err(|e| ElabError::new(e.0, span))?;
        let mut kctx = ctx.to_kernel_ctx();
        let motive_sort = kernel::check_type(&self.env, &mut kctx, &ret_ty_t)
            .map_err(|e| ElabError::new(e.0, span))?;
        let scrut_ty_t = nbe::quote(&self.env, ctx.lvl(), &scrut_ty)
            .map_err(|e| ElabError::new(e.0, span))?;
        let motive = Term::lam("_", scrut_ty_t, ret_ty_t.shift(1, 0));

        let param_terms: Vec<Rc<Term>> = params
            .iter()
            .map(|p| nbe::quote(&self.env, ctx.lvl(), p))
            .collect::<Result<_, _>>()
            .map_err(|e| ElabError::new(e.0, span))?;

        let mut branches = Vec::with_capacity(ind.ctors.len());
        for (ci, ctor) in ind.ctors.iter().enumerate() {
            let arm = find_matching_arm(arms, ind_name, ctor, ci).ok_or_else(|| {
                ElabError::new(
                    format!("non-exhaustive match on `{ind_name}`: missing `{}`", ctor.name),
                    span,
                )
            })?;
            let branch_ty_t = Environment::ind_branch_type(
                &ind,
                levels,
                &param_terms,
                &motive_sort,
                &motive,
                ci,
            );
            let mut cur_bty = nbe::eval(&self.env, &ctx.vals, &branch_ty_t)
                .map_err(|e| ElabError::new(e.0, arm.span))?;
            let saved = ctx.lvl();
            let mut bbinders = Vec::new();
            let pvars = extract_pattern_vars(&arm.pat, ctor.fields.len());

            for (fi, field) in ctor.fields.iter().enumerate() {
                let vn = pvars.get(fi).cloned().unwrap_or_else(|| field.name.clone());
                let Val::Pi { dom, cod, .. } = cur_bty.as_ref() else {
                    return Err(ElabError::new("internal branch type error", arm.span));
                };
                let dt = nbe::quote(&self.env, ctx.lvl(), dom)
                    .map_err(|e| ElabError::new(e.0, arm.span))?;
                let vv = Val::var(ctx.lvl());
                ctx.push(vn.clone(), dom.clone(), BinderKind::Explicit);
                bbinders.push((vn, dt));
                cur_bty = nbe::apply_closure(&self.env, cod, vv)
                    .map_err(|e| ElabError::new(e.0, arm.span))?;
                if field.rec_shape.is_rec() {
                    let Val::Pi { dom: idom, cod: icod, .. } = cur_bty.as_ref() else {
                        return Err(ElabError::new("internal IH branch error", arm.span));
                    };
                    let idt = nbe::quote(&self.env, ctx.lvl(), idom)
                        .map_err(|e| ElabError::new(e.0, arm.span))?;
                    let iv = Val::var(ctx.lvl());
                    ctx.push("_ih".to_string(), idom.clone(), BinderKind::Explicit);
                    bbinders.push(("_ih".to_string(), idt));
                    cur_bty = nbe::apply_closure(&self.env, icod, iv)
                        .map_err(|e| ElabError::new(e.0, arm.span))?;
                }
            }
            let body_t = self.check(ctx, &arm.body, &cur_bty)?;
            while ctx.lvl() > saved {
                ctx.pop();
            }
            let mut br = body_t;
            for (n, dt) in bbinders.into_iter().rev() {
                br = Term::lam(n, dt, br);
            }
            branches.push(br);
        }

        let term = Rc::new(Term::IndRec {
            ind_name: ind_name.clone(),
            levels: levels.clone(),
            motive_sort,
            params: param_terms,
            motive,
            branches,
            scrut: scrut_t,
        });
        Ok((term, ret_ty_val))
    }

    /// Elaborate `calc a ~ b by p1 ~ c by p2 ...` via `SubstS` transitivity!
    fn elab_calc(
        &mut self,
        ctx: &mut ElabCtx,
        start: &SExpr,
        steps: &[SCalcStep],
        span: Span,
    ) -> Result<(Rc<Term>, Rc<Val>), ElabError> {
        let (start_t, elem_ty) = self.synth(ctx, start)?;
        let elem_ty_t = nbe::quote(&self.env, ctx.lvl(), &elem_ty)
            .map_err(|e| ElabError::new(e.0, span))?;
        let mut kctx = ctx.to_kernel_ctx();
        let elem_sort = kernel::check_type(&self.env, &mut kctx, &elem_ty_t)
            .map_err(|e| ElabError::new(e.0, span))?;

        let mut cur_lhs = start_t.clone();
        let mut cur_lhs_v = nbe::eval(&self.env, &ctx.vals, &cur_lhs)
            .map_err(|e| ElabError::new(e.0, span))?;
        let start_v = cur_lhs_v.clone();
        let mut acc_proof: Option<Rc<Term>> = None;

        for step in steps {
            let rhs_t = self.check(ctx, &step.rhs, &elem_ty)?;
            let rhs_v = nbe::eval(&self.env, &ctx.vals, &rhs_t)
                .map_err(|e| ElabError::new(e.0, span))?;
            let step_eq_v = nbe::eval_obs_eq(
                &self.env,
                &elem_sort,
                elem_ty.clone(),
                cur_lhs_v.clone(),
                rhs_v.clone(),
            )
            .map_err(|e| ElabError::new(e.0, span))?;
            let step_proof = self.check(ctx, &step.proof, &step_eq_v)?;

            acc_proof = Some(match acc_proof {
                None => step_proof,
                Some(prev_proof) => {
                    // `trans prev_proof step_proof` via `SubstS (λ z, start ~ z) step_proof prev_proof`
                    let motive = Term::lam(
                        "z",
                        elem_ty_t.clone(),
                        Rc::new(Term::ObsEq {
                            ty_sort: elem_sort.clone(),
                            ty: elem_ty_t.shift(1, 0),
                            lhs: start_t.shift(1, 0),
                            rhs: Term::var(0),
                        }),
                    );
                    Rc::new(Term::SubstS {
                        ty_sort: elem_sort.clone(),
                        ty: elem_ty_t.clone(),
                        motive,
                        lhs: cur_lhs.clone(),
                        rhs: rhs_t.clone(),
                        eq: step_proof,
                        proof: prev_proof,
                    })
                }
            });
            cur_lhs = rhs_t;
            cur_lhs_v = rhs_v;
        }

        let final_proof = acc_proof.ok_or_else(|| ElabError::new("empty `calc` block", span))?;
        let final_ty = nbe::eval_obs_eq(&self.env, &elem_sort, elem_ty, start_v, cur_lhs_v)
            .map_err(|e| ElabError::new(e.0, span))?;
        Ok((final_proof, final_ty))
    }
}

// ==================== Helper Functions ====================

fn wrap_pi(binders: Vec<(String, Sort, Rc<Term>)>, mut body: Rc<Term>, mut cod_sort: Sort) -> Rc<Term> {
    for (name, dom_sort, dom) in binders.into_iter().rev() {
        let next = Sort::pi_sort(&dom_sort, &cod_sort);
        body = Term::pi(name, dom_sort, cod_sort, dom, body);
        cod_sort = next;
    }
    body
}

fn wrap_lam(binders: Vec<(String, Sort, Rc<Term>)>, mut body: Rc<Term>) -> Rc<Term> {
    for (name, _, dom) in binders.into_iter().rev() {
        body = Term::lam(name, dom, body);
    }
    body
}

fn substitute_prev_fields(
    ty: &Term,
    struct_name: &str,
    levels: &[Rc<Level>],
    n_params: usize,
    prev_field_names: &[String],
) -> Rc<Term> {
    let n_prev = prev_field_names.len();
    fn go(
        t: &Term,
        depth: usize,
        struct_name: &str,
        levels: &[Rc<Level>],
        n_params: usize,
        prev_field_names: &[String],
        n_prev: usize,
    ) -> Rc<Term> {
        match t {
            Term::Var(i) => {
                if *i < depth {
                    Term::var(*i)
                } else {
                    let rel = *i - depth;
                    if rel < n_prev {
                        // Replace previous field `k` with `StructName.field_k params self`
                        let field_idx = n_prev - 1 - rel;
                        let proj_name = format!("{struct_name}.{}", prev_field_names[field_idx]);
                        let mut app = Term::cnst(proj_name, levels.to_vec());
                        for pi in 0..n_params {
                            app = Term::app(app, Term::var(depth + (n_params - pi)));
                        }
                        app = Term::app(app, Term::var(depth)); // `self`
                        app
                    } else {
                        // Parameter var: shift from `n_prev + (n_params - 1 - pi)` to `1 + (n_params - 1 - pi)`
                        let param_rel = rel - n_prev;
                        Term::var(depth + 1 + param_rel)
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
                dom: go(dom, depth, struct_name, levels, n_params, prev_field_names, n_prev),
                cod: go(cod, depth + 1, struct_name, levels, n_params, prev_field_names, n_prev),
            }),
            Term::Lam { name, dom, body } => Rc::new(Term::Lam {
                name: name.clone(),
                dom: go(dom, depth, struct_name, levels, n_params, prev_field_names, n_prev),
                body: go(body, depth + 1, struct_name, levels, n_params, prev_field_names, n_prev),
            }),
            Term::App(f, a) => Rc::new(Term::App(
                go(f, depth, struct_name, levels, n_params, prev_field_names, n_prev),
                go(a, depth, struct_name, levels, n_params, prev_field_names, n_prev),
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
                fst: go(fst, depth, struct_name, levels, n_params, prev_field_names, n_prev),
                snd: go(snd, depth + 1, struct_name, levels, n_params, prev_field_names, n_prev),
            }),
            Term::ObsEq {
                ty_sort,
                ty,
                lhs,
                rhs,
            } => Rc::new(Term::ObsEq {
                ty_sort: ty_sort.clone(),
                ty: go(ty, depth, struct_name, levels, n_params, prev_field_names, n_prev),
                lhs: go(lhs, depth, struct_name, levels, n_params, prev_field_names, n_prev),
                rhs: go(rhs, depth, struct_name, levels, n_params, prev_field_names, n_prev),
            }),
            other => Rc::new(other.clone()),
        }
    }
    go(ty, 0, struct_name, levels, n_params, prev_field_names, n_prev)
}

fn find_ctor_by_pattern_name<'a>(
    ind: &'a InductiveDecl,
    pat_name: &str,
) -> Option<(usize, &'a CtorDecl)> {
    let prefix = format!("{}.", ind.name);
    for (ci, ctor) in ind.ctors.iter().enumerate() {
        let short_name = ctor.name.strip_prefix(&prefix).unwrap_or(&ctor.name);
        if pat_name == ctor.name || pat_name == short_name {
            return Some((ci, ctor));
        }
    }
    None
}

/// Strictly validate match arms against `ind` so unsupported patterns (nested constructors,
/// non-zero numeric literals, wrong arity, duplicate bindings, unknown constructors) are
/// NEVER silently miscompiled or ignored!
fn validate_match_arms(ind: &InductiveDecl, arms: &[SMatchArm]) -> Result<(), ElabError> {
    for arm in arms {
        match &arm.pat {
            SPattern::Wild => {}
            SPattern::NatLit(0) if ind.name == "Nat" => {}
            SPattern::NatLit(n) => {
                return Err(ElabError::new(
                    format!(
                        "unsupported numeric literal pattern `{n}` on `{}` (only `0` is supported in flat patterns on `Nat`; use `Nat.succ k` + nested `match`)",
                        ind.name
                    ),
                    arm.span,
                ));
            }
            SPattern::Var(name) => {
                let Some((_, ctor)) = find_ctor_by_pattern_name(ind, name) else {
                    return Err(ElabError::new(
                        format!(
                            "unknown constructor pattern `{name}` for inductive `{}` (use `_` for a wildcard arm)",
                            ind.name
                        ),
                        arm.span,
                    ));
                };
                if !ctor.fields.is_empty() {
                    return Err(ElabError::new(
                        format!(
                            "constructor pattern `{}` expects {} argument(s), got 0",
                            ctor.name,
                            ctor.fields.len()
                        ),
                        arm.span,
                    ));
                }
            }
            SPattern::Ctor(name, subpats) => {
                let Some((_, ctor)) = find_ctor_by_pattern_name(ind, name) else {
                    return Err(ElabError::new(
                        format!(
                            "unknown constructor pattern `{name}` for inductive `{}`",
                            ind.name
                        ),
                        arm.span,
                    ));
                };
                if subpats.len() != ctor.fields.len() {
                    return Err(ElabError::new(
                        format!(
                            "constructor pattern `{}` expects {} argument(s), got {}",
                            ctor.name,
                            ctor.fields.len(),
                            subpats.len()
                        ),
                        arm.span,
                    ));
                }
                let mut seen: HashSet<&str> = HashSet::new();
                for sp in subpats {
                    match sp {
                        SPattern::Wild => {}
                        SPattern::Var(v) => {
                            if v != "_" && !seen.insert(v.as_str()) {
                                return Err(ElabError::new(
                                    format!(
                                        "duplicate pattern variable `{v}` in constructor `{}`",
                                        ctor.name
                                    ),
                                    arm.span,
                                ));
                            }
                        }
                        _ => {
                            return Err(ElabError::new(
                                format!(
                                    "nested pattern inside constructor `{}` is not supported yet (bind a variable and use a nested `match`)",
                                    ctor.name
                                ),
                                arm.span,
                            ));
                        }
                    }
                }
            }
            SPattern::Pair(_, _) => {
                return Err(ElabError::new(
                    format!("pair pattern `⟨_, _⟩` cannot match inductive type `{}`", ind.name),
                    arm.span,
                ));
            }
            SPattern::QuotMk(_) => {
                return Err(ElabError::new(
                    format!(
                        "quotient pattern `⟦_⟧` cannot match inductive type `{}` (use `lift` or `induction` on quotients)",
                        ind.name
                    ),
                    arm.span,
                ));
            }
        }
    }
    Ok(())
}

fn find_matching_arm<'a>(
    arms: &'a [SMatchArm],
    ind_name: &str,
    ctor: &CtorDecl,
    ctor_idx: usize,
) -> Option<&'a SMatchArm> {
    let short_name = ctor
        .name
        .strip_prefix(&format!("{ind_name}."))
        .unwrap_or(&ctor.name);
    for arm in arms {
        match &arm.pat {
            SPattern::Wild => return Some(arm),
            SPattern::NatLit(0) if ind_name == "Nat" && ctor_idx == 0 => return Some(arm),
            SPattern::Var(n) if n == &ctor.name || n == short_name => return Some(arm),
            SPattern::Ctor(n, _) if n == &ctor.name || n == short_name => return Some(arm),
            _ => {}
        }
    }
    None
}

fn extract_pattern_vars(pat: &SPattern, arity: usize) -> Vec<String> {
    match pat {
        SPattern::Ctor(_, args) => args
            .iter()
            .map(|a| match a {
                SPattern::Var(s) => s.clone(),
                _ => "_".to_string(),
            })
            .collect(),
        _ => vec!["_".to_string(); arity],
    }
}

fn extract_eq_endpoints(
    genv: &Environment,
    ctx: &ElabCtx,
    ty: &Val,
    span: Span,
) -> Result<(Rc<Val>, Rc<Val>), ElabError> {
    if let Val::Neutral(n) = ty {
        if let nbe::Neutral::ObsEq { lhs, rhs, .. } = n.as_ref() {
            return Ok((lhs.clone(), rhs.clone()));
        }
    }
    Err(ElabError::new(
        format!(
            "expected an equality proof `a ~ b`, got `{}`",
            fmt_val(genv, ctx.lvl(), &ctx.names, ty)
        ),
        span,
    ))
}

fn contains_hole(val: &Val, hole_base: usize) -> bool {
    match val {
        Val::Neutral(n) => neutral_contains_hole(n, hole_base),
        Val::Pi { dom, .. } => contains_hole(dom, hole_base),
        Val::Sigma { fst, snd, .. } => {
            contains_hole(fst, hole_base) || closure_contains_hole(snd, hole_base)
        }
        Val::Ind { params, .. } => params.iter().any(|p| contains_hole(p, hole_base)),
        Val::Ctor { params, fields, .. } => {
            params.iter().any(|p| contains_hole(p, hole_base))
                || fields.iter().any(|f| contains_hole(f, hole_base))
        }
        Val::Quot { ty, rel, .. } => {
            contains_hole(ty, hole_base) || contains_hole(rel, hole_base)
        }
        Val::QuotMk { val, .. } => contains_hole(val, hole_base),
        _ => false,
    }
}

fn closure_contains_hole(cl: &Closure, hole_base: usize) -> bool {
    match cl {
        Closure::Term(env, _) => env.iter().any(|v| contains_hole(v, hole_base)),
        Closure::Const(v) => contains_hole(v, hole_base),
        _ => false,
    }
}

fn neutral_contains_hole(n: &nbe::Neutral, hole_base: usize) -> bool {
    match n {
        nbe::Neutral::Var(l) => *l >= hole_base,
        nbe::Neutral::App(f, a) => {
            neutral_contains_hole(f, hole_base) || contains_hole(a, hole_base)
        }
        nbe::Neutral::ObsEq { ty, lhs, rhs, .. } => {
            contains_hole(ty, hole_base)
                || contains_hole(lhs, hole_base)
                || contains_hole(rhs, hole_base)
        }
        _ => false,
    }
}

fn subst_holes(
    genv: &Environment,
    val: &Rc<Val>,
    hole_base: usize,
    sols: &[Option<Rc<Val>>],
) -> Result<Rc<Val>, crate::kernel::KernelError> {
    match val.as_ref() {
        Val::Neutral(n) => match n.as_ref() {
            nbe::Neutral::Var(l) if *l >= hole_base => {
                let idx = *l - hole_base;
                if let Some(Some(s)) = sols.get(idx) {
                    subst_holes(genv, s, hole_base, sols)
                } else {
                    Ok(val.clone())
                }
            }
            nbe::Neutral::App(f, a) => {
                let f_v = subst_holes(genv, &Val::Neutral(f.clone()).into(), hole_base, sols)?;
                let a_v = subst_holes(genv, a, hole_base, sols)?;
                nbe::apply(genv, f_v, a_v)
            }
            nbe::Neutral::ObsEq {
                ty_sort,
                ty,
                lhs,
                rhs,
            } => {
                let ty_v = subst_holes(genv, ty, hole_base, sols)?;
                let lhs_v = subst_holes(genv, lhs, hole_base, sols)?;
                let rhs_v = subst_holes(genv, rhs, hole_base, sols)?;
                nbe::eval_obs_eq(genv, ty_sort, ty_v, lhs_v, rhs_v)
            }
            _ => Ok(val.clone()),
        },
        Val::Ind {
            name,
            levels,
            params,
        } => {
            let mut new_params = Vec::with_capacity(params.len());
            for p in params {
                new_params.push(subst_holes(genv, p, hole_base, sols)?);
            }
            Ok(Rc::new(Val::Ind {
                name: name.clone(),
                levels: levels.clone(),
                params: new_params,
            }))
        }
        Val::Ctor {
            ind_name,
            ctor_idx,
            levels,
            params,
            fields,
        } => {
            let mut new_params = Vec::with_capacity(params.len());
            for p in params {
                new_params.push(subst_holes(genv, p, hole_base, sols)?);
            }
            let mut new_fields = Vec::with_capacity(fields.len());
            for f in fields {
                new_fields.push(subst_holes(genv, f, hole_base, sols)?);
            }
            Ok(Rc::new(Val::Ctor {
                ind_name: ind_name.clone(),
                ctor_idx: *ctor_idx,
                levels: levels.clone(),
                params: new_params,
                fields: new_fields,
            }))
        }
        Val::Pi {
            name,
            dom_sort,
            cod_sort,
            dom,
            cod,
        } => Ok(Rc::new(Val::Pi {
            name: name.clone(),
            dom_sort: dom_sort.clone(),
            cod_sort: cod_sort.clone(),
            dom: subst_holes(genv, dom, hole_base, sols)?,
            cod: subst_closure_holes(genv, cod, hole_base, sols)?,
        })),
        Val::Sigma {
            name,
            fst_sort,
            snd_sort,
            fst,
            snd,
        } => Ok(Rc::new(Val::Sigma {
            name: name.clone(),
            fst_sort: fst_sort.clone(),
            snd_sort: snd_sort.clone(),
            fst: subst_holes(genv, fst, hole_base, sols)?,
            snd: subst_closure_holes(genv, snd, hole_base, sols)?,
        })),
        _ => Ok(val.clone()),
    }
}

fn subst_closure_holes(
    genv: &Environment,
    cl: &Closure,
    hole_base: usize,
    sols: &[Option<Rc<Val>>],
) -> Result<Closure, crate::kernel::KernelError> {
    match cl {
        Closure::Term(env, body) => {
            let mut new_env = Vec::with_capacity(env.len());
            for v in env {
                new_env.push(subst_holes(genv, v, hole_base, sols)?);
            }
            Ok(Closure::Term(new_env, body.clone()))
        }
        Closure::Const(v) => Ok(Closure::Const(subst_holes(genv, v, hole_base, sols)?)),
        other => Ok(other.clone()),
    }
}

/// First-order + pattern unification for implicit holes.
fn unify_holes(
    genv: &Environment,
    pat: &Val,
    actual: &Rc<Val>,
    hole_base: usize,
    sols: &mut [Option<Rc<Val>>],
) {
    match pat {
        Val::Neutral(n) => match n.as_ref() {
            nbe::Neutral::Var(l) if *l >= hole_base => {
                let idx = *l - hole_base;
                if idx < sols.len() && sols[idx].is_none() {
                    sols[idx] = Some(actual.clone());
                }
            }
            nbe::Neutral::App(f, a) => {
                // Do not match `dummy_arg ?x` against arbitrary applications during return-type pre-seeding!
                if neutral_contains_hole(f, hole_base + 5000) {
                    return;
                }
                if let Val::Neutral(an) = actual.as_ref() {
                    if let nbe::Neutral::App(af, aa) = an.as_ref() {
                        unify_holes(
                            genv,
                            &Val::Neutral(f.clone()),
                            &Rc::new(Val::Neutral(af.clone())),
                            hole_base,
                            sols,
                        );
                        unify_holes(genv, a, aa, hole_base, sols);
                    }
                }
            }
            nbe::Neutral::ObsEq { ty, lhs, rhs, .. } => {
                if let Val::Neutral(an) = actual.as_ref() {
                    if let nbe::Neutral::ObsEq {
                        ty: aty,
                        lhs: alhs,
                        rhs: arhs,
                        ..
                    } = an.as_ref()
                    {
                        unify_holes(genv, ty, aty, hole_base, sols);
                        // Guard against OTT-reduced constructor equalities (`S a ~ S b` -> `a ~ b`):
                        // if one side is concrete (no holes) and disagrees with `actual`, don't misbind the other side!
                        let lhs_concrete_mismatch = !contains_hole(lhs, hole_base)
                            && !nbe::conv_val(genv, hole_base, &[], lhs, alhs, false)
                                .unwrap_or(false);
                        let rhs_concrete_mismatch = !contains_hole(rhs, hole_base)
                            && !nbe::conv_val(genv, hole_base, &[], rhs, arhs, false)
                                .unwrap_or(false);
                        if !lhs_concrete_mismatch && !rhs_concrete_mismatch {
                            unify_holes(genv, lhs, alhs, hole_base, sols);
                            unify_holes(genv, rhs, arhs, hole_base, sols);
                        }
                    }
                }
            }
            _ => {}
        },
        Val::Ind {
            name: n1,
            params: p1,
            ..
        } => {
            if let Val::Ind {
                name: n2,
                params: p2,
                ..
            } = actual.as_ref()
            {
                if n1 == n2 && p1.len() == p2.len() {
                    for (a, b) in p1.iter().zip(p2.iter()) {
                        unify_holes(genv, a, b, hole_base, sols);
                    }
                }
            }
        }
        Val::Ctor {
            ind_name: n1,
            ctor_idx: c1,
            params: p1,
            fields: f1,
            ..
        } => {
            if let Val::Ctor {
                ind_name: n2,
                ctor_idx: c2,
                params: p2,
                fields: f2,
                ..
            } = actual.as_ref()
            {
                if n1 == n2 && c1 == c2 && p1.len() == p2.len() && f1.len() == f2.len() {
                    for (a, b) in p1.iter().zip(p2.iter()) {
                        unify_holes(genv, a, b, hole_base, sols);
                    }
                    for (a, b) in f1.iter().zip(f2.iter()) {
                        unify_holes(genv, a, b, hole_base, sols);
                    }
                }
            }
        }
        Val::Pi {
            dom: d1, cod: c1, ..
        } => {
            if let Val::Pi {
                dom: d2, cod: c2, ..
            } = actual.as_ref()
            {
                unify_holes(genv, d1, d2, hole_base, sols);
                let probe = Val::var(hole_base + sols.len() + 100);
                if let (Ok(b1), Ok(b2)) = (
                    nbe::apply_closure(genv, c1, probe.clone()),
                    nbe::apply_closure(genv, c2, probe),
                ) {
                    unify_holes(genv, &b1, &b2, hole_base, sols);
                }
            }
        }
        Val::Lam { body: b1, .. } => {
            if let Val::Lam { body: b2, .. } = actual.as_ref() {
                let probe = Val::var(hole_base + sols.len() + 100);
                if let (Ok(v1), Ok(v2)) = (
                    nbe::apply_closure(genv, b1, probe.clone()),
                    nbe::apply_closure(genv, b2, probe),
                ) {
                    unify_holes(genv, &v1, &v2, hole_base, sols);
                }
            }
        }
        Val::Sigma {
            fst: f1, snd: s1, ..
        } => {
            if let Val::Sigma {
                fst: f2, snd: s2, ..
            } = actual.as_ref()
            {
                unify_holes(genv, f1, f2, hole_base, sols);
                let probe = Val::var(hole_base + sols.len() + 100);
                if let (Ok(b1), Ok(b2)) = (
                    nbe::apply_closure(genv, s1, probe.clone()),
                    nbe::apply_closure(genv, s2, probe),
                ) {
                    unify_holes(genv, &b1, &b2, hole_base, sols);
                }
            }
        }
        _ => {}
    }
}
