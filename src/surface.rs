use std::rc::Rc;

use crate::level::Level;

/// Source span for clear error messages.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Span {
    pub line: usize,
    pub col: usize,
}

impl std::fmt::Display for Span {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}:{}", self.line, self.col)
    }
}

/// Binder kind in surface syntax.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinderKind {
    /// `(x : A)`
    Explicit,
    /// `{x : A}`
    Implicit,
    /// `[C x]` (typeclass instance)
    Instance,
}

#[derive(Clone, Debug)]
pub struct SBinder {
    pub names: Vec<String>,
    pub ty: Option<Box<SExpr>>,
    pub kind: BinderKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum SSort {
    SProp,
    Type(Option<Rc<Level>>),
}

/// Pattern in `match` arms.
#[derive(Clone, Debug)]
pub enum SPattern {
    Var(String),
    Wild,
    NatLit(usize),
    Ctor(String, Vec<SPattern>),
    Pair(Box<SPattern>, Box<SPattern>),
    QuotMk(Box<SPattern>),
}

#[derive(Clone, Debug)]
pub struct SMatchArm {
    pub pat: SPattern,
    pub body: SExpr,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct SCalcStep {
    pub rhs: SExpr,
    pub proof: SExpr,
    pub span: Span,
}

/// Tactic statements in a `by` block.
#[derive(Clone, Debug)]
pub enum STactic {
    Intro(Vec<String>, Span),
    Exact(SExpr, Span),
    Apply(SExpr, Span),
    Assumption(Span),
    Refl(Span),
    Sym(Span),
    Trans(SExpr, Span),
    /// `rw [h1, <-h2]`
    Rewrite(Vec<(bool, SExpr)>, Span),
    Simp(Vec<SExpr>, Span),
    /// `induction x` or `induction x using Quot.ind`
    Induction {
        var: String,
        using_quot: bool,
        span: Span,
    },
    Cases(SExpr, Span),
    Split(Span),
    Left(Span),
    Right(Span),
    Exfalso(Span),
    Change(SExpr, Span),
    Have {
        name: String,
        ty: SExpr,
        proof: SExpr,
        span: Span,
    },
    /// `em P` — classical case split on `P ∨_s ¬P` in `SProp`
    Em(SExpr, Span),
    /// `omega` — proof-producing natural number linear arithmetic solver
    Omega(Span),
    /// `unfold f` — unfold a definition in the goal
    Unfold(String, Span),
    /// `trivial` — tries `refl`, `assumption`, `tt`, `omega`
    Trivial(Span),
}

/// Surface expressions.
#[derive(Clone, Debug)]
pub enum SExpr {
    Var(String, Vec<Rc<Level>>, Span),
    Hole(Span),
    NatLit(usize, Span),
    Sort(SSort, Span),
    UnitS(Span),
    TtS(Span),
    EmptyS(Span),
    Refl(Span),
    Exfalso(Box<SExpr>, Box<SExpr>, Span),
    SubstS {
        motive: Box<SExpr>,
        eq: Box<SExpr>,
        proof: Box<SExpr>,
        span: Span,
    },
    Cast {
        from: Box<SExpr>,
        to: Box<SExpr>,
        eq: Box<SExpr>,
        val: Box<SExpr>,
        span: Span,
    },
    CastRefl(Box<SExpr>, Span),
    Pi {
        binders: Vec<SBinder>,
        body: Box<SExpr>,
        span: Span,
    },
    Arrow(Box<SExpr>, Box<SExpr>, Span),
    Lam {
        binders: Vec<SBinder>,
        body: Box<SExpr>,
        span: Span,
    },
    App(Box<SExpr>, Box<SExpr>, Span),
    /// Explicit application `@f a b` (disables implicit insertion for `f`).
    ExplicitVar(String, Vec<Rc<Level>>, Span),
    Sigma {
        name: String,
        fst: Box<SExpr>,
        snd: Box<SExpr>,
        span: Span,
    },
    Prod(Box<SExpr>, Box<SExpr>, Span),
    AndS(Box<SExpr>, Box<SExpr>, Span),
    OrS(Box<SExpr>, Box<SExpr>, Span),
    IffS(Box<SExpr>, Box<SExpr>, Span),
    NotS(Box<SExpr>, Span),
    Pair(Box<SExpr>, Box<SExpr>, Span),
    ProjFst(Box<SExpr>, Span),
    ProjSnd(Box<SExpr>, Span),
    FieldProj(Box<SExpr>, String, Span),
    ObsEq {
        ty: Option<Box<SExpr>>,
        lhs: Box<SExpr>,
        rhs: Box<SExpr>,
        span: Span,
    },
    BinOp {
        op: String,
        lhs: Box<SExpr>,
        rhs: Box<SExpr>,
        span: Span,
    },
    Quot {
        ty: Box<SExpr>,
        rel: Box<SExpr>,
        equiv: Box<SExpr>,
        span: Span,
    },
    QuotMk(Box<SExpr>, Span),
    Lift {
        func: Box<SExpr>,
        resp: Box<SExpr>,
        span: Span,
    },
    Let {
        name: String,
        ty: Option<Box<SExpr>>,
        val: Box<SExpr>,
        body: Box<SExpr>,
        span: Span,
    },
    Have {
        name: String,
        ty: Box<SExpr>,
        proof: Box<SExpr>,
        body: Box<SExpr>,
        span: Span,
    },
    Match {
        scrut: Box<SExpr>,
        motive: Option<Box<SExpr>>,
        arms: Vec<SMatchArm>,
        span: Span,
    },
    By(Vec<STactic>, Span),
    Calc {
        start: Box<SExpr>,
        steps: Vec<SCalcStep>,
        span: Span,
    },
    Ann(Box<SExpr>, Box<SExpr>, Span),
}

impl SExpr {
    pub fn span(&self) -> Span {
        match self {
            SExpr::Var(_, _, s)
            | SExpr::ExplicitVar(_, _, s)
            | SExpr::Hole(s)
            | SExpr::NatLit(_, s)
            | SExpr::Sort(_, s)
            | SExpr::UnitS(s)
            | SExpr::TtS(s)
            | SExpr::EmptyS(s)
            | SExpr::Refl(s)
            | SExpr::Exfalso(_, _, s)
            | SExpr::SubstS { span: s, .. }
            | SExpr::Cast { span: s, .. }
            | SExpr::CastRefl(_, s)
            | SExpr::Pi { span: s, .. }
            | SExpr::Arrow(_, _, s)
            | SExpr::Lam { span: s, .. }
            | SExpr::App(_, _, s)
            | SExpr::Sigma { span: s, .. }
            | SExpr::Prod(_, _, s)
            | SExpr::AndS(_, _, s)
            | SExpr::OrS(_, _, s)
            | SExpr::IffS(_, _, s)
            | SExpr::NotS(_, s)
            | SExpr::Pair(_, _, s)
            | SExpr::ProjFst(_, s)
            | SExpr::ProjSnd(_, s)
            | SExpr::FieldProj(_, _, s)
            | SExpr::ObsEq { span: s, .. }
            | SExpr::BinOp { span: s, .. }
            | SExpr::Quot { span: s, .. }
            | SExpr::QuotMk(_, s)
            | SExpr::Lift { span: s, .. }
            | SExpr::Let { span: s, .. }
            | SExpr::Have { span: s, .. }
            | SExpr::Match { span: s, .. }
            | SExpr::By(_, s)
            | SExpr::Calc { span: s, .. }
            | SExpr::Ann(_, _, s) => *s,
        }
    }
}

#[derive(Clone, Debug)]
pub struct SCtorDecl {
    pub name: String,
    pub binders: Vec<SBinder>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct SFieldDecl {
    pub name: String,
    pub ty: SExpr,
    pub span: Span,
}

/// Top-level declarations & commands.
#[derive(Clone, Debug)]
pub enum SDecl {
    Import(String, Span),
    Def {
        name: String,
        univ_params: Vec<String>,
        binders: Vec<SBinder>,
        ty: Option<SExpr>,
        body: SExpr,
        is_theorem: bool,
        noncomputable: bool,
        span: Span,
    },
    Axiom {
        name: String,
        univ_params: Vec<String>,
        binders: Vec<SBinder>,
        ty: SExpr,
        noncomputable: bool,
        span: Span,
    },
    Inductive {
        name: String,
        univ_params: Vec<String>,
        binders: Vec<SBinder>,
        sort: Option<SSort>,
        ctors: Vec<SCtorDecl>,
        span: Span,
    },
    Structure {
        name: String,
        univ_params: Vec<String>,
        binders: Vec<SBinder>,
        sort: Option<SSort>,
        is_class: bool,
        fields: Vec<SFieldDecl>,
        span: Span,
    },
    Instance {
        name: Option<String>,
        univ_params: Vec<String>,
        binders: Vec<SBinder>,
        class_ty: SExpr,
        fields: Vec<(String, SExpr)>,
        span: Span,
    },
    Quotient {
        name: String,
        univ_params: Vec<String>,
        binders: Vec<SBinder>,
        base_ty: SExpr,
        rel: SExpr,
        equiv: SExpr,
        span: Span,
    },
    Check(SExpr, Span),
    Eval(SExpr, Span),
    Print(String, Span),
    CorePrint(String, Span),
}
