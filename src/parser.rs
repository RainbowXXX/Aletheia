use std::rc::Rc;

use crate::level::Level;
use crate::lexer::{Token, TokenKind};
use crate::surface::*;

#[derive(Clone, Debug)]
pub struct ParseError {
    pub msg: String,
    pub span: Span,
}

impl std::fmt::Display for ParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Parse error at {}: {}", self.span, self.msg)
    }
}

impl std::error::Error for ParseError {}

pub struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    /// Line number of the most recently consumed token.
    last_line: usize,
    /// When parsing fields of `structure`/`class` (`Some(Colon)`) or `instance` (`Some(ColonEq)`).
    where_stop: Option<TokenKind>,
    /// When parsing the proof of a `calc` step (don't steal the next `~ rhs` step).
    in_calc_proof: bool,
    /// When parsing an argument expression of a tactic (stop at a tactic keyword on a new line).
    in_tactic_arg: bool,
}

impl Parser {
    pub fn new(tokens: Vec<Token>) -> Self {
        Self {
            tokens,
            pos: 0,
            last_line: 1,
            where_stop: None,
            in_calc_proof: false,
            in_tactic_arg: false,
        }
    }

    fn peek(&self) -> &Token {
        self.tokens
            .get(self.pos)
            .unwrap_or_else(|| self.tokens.last().unwrap())
    }

    fn peek_n(&self, n: usize) -> &Token {
        self.tokens
            .get(self.pos + n)
            .unwrap_or_else(|| self.tokens.last().unwrap())
    }

    fn bump(&mut self) -> Token {
        let tok = self.peek().clone();
        self.last_line = tok.span.line;
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn span(&self) -> Span {
        self.peek().span
    }

    fn check(&self, kind: &TokenKind) -> bool {
        &self.peek().kind == kind
    }

    fn eat(&mut self, kind: &TokenKind) -> bool {
        if self.check(kind) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, kind: &TokenKind, what: &str) -> Result<Token, ParseError> {
        if self.check(kind) {
            Ok(self.bump())
        } else {
            Err(ParseError {
                msg: format!("expected {what}, found `{:?}`", self.peek().kind),
                span: self.span(),
            })
        }
    }

    fn expect_ident(&mut self, what: &str) -> Result<String, ParseError> {
        match self.peek().kind.clone() {
            TokenKind::Ident(s) => {
                self.bump();
                Ok(s)
            }
            _ => Err(ParseError {
                msg: format!("expected {what}, found `{:?}`", self.peek().kind),
                span: self.span(),
            }),
        }
    }

    /// Parse dotted identifier `A.B.C` (without consuming `.1`, `.2`, or `.{...}`).
    fn parse_qual_ident(&mut self, what: &str) -> Result<String, ParseError> {
        let mut name = self.expect_ident(what)?;
        while self.check(&TokenKind::Dot) {
            if let TokenKind::Ident(seg) = self.peek_n(1).kind.clone() {
                self.bump(); // `.`
                self.bump(); // `seg`
                name.push('.');
                name.push_str(&seg);
            } else {
                break;
            }
        }
        Ok(name)
    }

    fn is_top_level_start(&self) -> bool {
        matches!(
            self.peek().kind,
            TokenKind::Import
                | TokenKind::Def
                | TokenKind::Noncomputable
                | TokenKind::Theorem
                | TokenKind::Axiom
                | TokenKind::Inductive
                | TokenKind::Structure
                | TokenKind::Class
                | TokenKind::Instance
                | TokenKind::Quotient
                | TokenKind::HashCheck
                | TokenKind::HashEval
                | TokenKind::HashPrint
                | TokenKind::HashCore
                | TokenKind::Eof
        )
    }

    pub fn parse_file(&mut self) -> Result<Vec<SDecl>, ParseError> {
        let mut decls = Vec::new();
        while !self.check(&TokenKind::Eof) {
            decls.push(self.parse_decl()?);
        }
        Ok(decls)
    }

    pub fn parse_single_expr(&mut self) -> Result<SExpr, ParseError> {
        let e = self.parse_expr()?;
        if !self.check(&TokenKind::Eof) {
            return Err(ParseError {
                msg: format!("unexpected trailing token `{:?}`", self.peek().kind),
                span: self.span(),
            });
        }
        Ok(e)
    }

    fn parse_univ_params(&mut self) -> Result<Vec<String>, ParseError> {
        if !self.eat(&TokenKind::DotLBrace) {
            return Ok(Vec::new());
        }
        let mut ps = Vec::new();
        while !self.check(&TokenKind::RBrace) {
            ps.push(self.expect_ident("universe parameter")?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(ps)
    }

    fn parse_univ_args(&mut self) -> Result<Vec<Rc<Level>>, ParseError> {
        if !self.eat(&TokenKind::DotLBrace) {
            return Ok(Vec::new());
        }
        let mut ls = Vec::new();
        while !self.check(&TokenKind::RBrace) {
            ls.push(self.parse_level()?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(ls)
    }

    fn parse_level(&mut self) -> Result<Rc<Level>, ParseError> {
        let mut base = match self.peek().kind.clone() {
            TokenKind::Nat(n) => {
                self.bump();
                Level::from_usize(n)
            }
            TokenKind::Ident(s) if s == "max" => {
                self.bump();
                let a = self.parse_level()?;
                let b = self.parse_level()?;
                Level::max(a, b)
            }
            TokenKind::Ident(s) => {
                self.bump();
                Level::param(s)
            }
            TokenKind::LParen => {
                self.bump();
                let l = self.parse_level()?;
                self.expect(&TokenKind::RParen, "`)`")?;
                l
            }
            _ => {
                return Err(ParseError {
                    msg: format!("expected universe level, found `{:?}`", self.peek().kind),
                    span: self.span(),
                })
            }
        };
        while self.eat(&TokenKind::Plus) {
            match self.peek().kind {
                TokenKind::Nat(k) => {
                    self.bump();
                    for _ in 0..k {
                        base = Level::succ(base);
                    }
                }
                _ => {
                    return Err(ParseError {
                        msg: "expected integer offset after `+` in universe level".to_string(),
                        span: self.span(),
                    })
                }
            }
        }
        Ok(base)
    }

    pub fn parse_decl(&mut self) -> Result<SDecl, ParseError> {
        let span = self.span();
        match self.peek().kind.clone() {
            TokenKind::Import => {
                self.bump();
                let path = match self.peek().kind.clone() {
                    TokenKind::Str(s) => {
                        self.bump();
                        s
                    }
                    TokenKind::Ident(_) => self.parse_qual_ident("module name")?,
                    _ => {
                        return Err(ParseError {
                            msg: "expected module name or path after `import`".to_string(),
                            span: self.span(),
                        })
                    }
                };
                Ok(SDecl::Import(path, span))
            }
            TokenKind::Noncomputable => {
                self.bump();
                if self.check(&TokenKind::Axiom) {
                    self.parse_axiom(true, span)
                } else {
                    self.parse_def_or_theorem(false, true, span)
                }
            }
            TokenKind::Def => self.parse_def_or_theorem(false, false, span),
            TokenKind::Theorem => self.parse_def_or_theorem(true, false, span),
            TokenKind::Axiom => self.parse_axiom(false, span),
            TokenKind::Inductive => self.parse_inductive(span),
            TokenKind::Structure => self.parse_structure(false, span),
            TokenKind::Class => self.parse_structure(true, span),
            TokenKind::Instance => self.parse_instance(span),
            TokenKind::Quotient => self.parse_quotient(span),
            TokenKind::HashCheck => {
                self.bump();
                Ok(SDecl::Check(self.parse_expr()?, span))
            }
            TokenKind::HashEval => {
                self.bump();
                Ok(SDecl::Eval(self.parse_expr()?, span))
            }
            TokenKind::HashPrint => {
                self.bump();
                let name = self.parse_qual_ident("constant name")?;
                Ok(SDecl::Print(name, span))
            }
            TokenKind::HashCore => {
                self.bump();
                let name = self.parse_qual_ident("constant name")?;
                Ok(SDecl::CorePrint(name, span))
            }
            _ => Err(ParseError {
                msg: format!("expected declaration, found `{:?}`", self.peek().kind),
                span,
            }),
        }
    }

    fn parse_def_or_theorem(
        &mut self,
        is_theorem: bool,
        noncomputable: bool,
        span: Span,
    ) -> Result<SDecl, ParseError> {
        self.bump(); // `def` or `theorem`
        let name = self.parse_qual_ident("declaration name")?;
        let univ_params = self.parse_univ_params()?;
        let binders = self.parse_binders()?;
        let ty = if self.eat(&TokenKind::Colon) {
            Some(self.parse_expr()?)
        } else if is_theorem {
            return Err(ParseError {
                msg: format!("theorem `{name}` requires an explicit type annotation `: P`"),
                span: self.span(),
            });
        } else {
            None
        };
        self.expect(&TokenKind::ColonEq, "`:=`")?;
        let body = self.parse_expr()?;
        Ok(SDecl::Def {
            name,
            univ_params,
            binders,
            ty,
            body,
            is_theorem,
            noncomputable,
            span,
        })
    }

    fn parse_axiom(&mut self, noncomputable: bool, span: Span) -> Result<SDecl, ParseError> {
        self.bump(); // `axiom`
        let name = self.parse_qual_ident("axiom name")?;
        let univ_params = self.parse_univ_params()?;
        let binders = self.parse_binders()?;
        self.expect(&TokenKind::Colon, "`:`")?;
        let ty = self.parse_expr()?;
        Ok(SDecl::Axiom {
            name,
            univ_params,
            binders,
            ty,
            noncomputable,
            span,
        })
    }

    fn parse_inductive(&mut self, span: Span) -> Result<SDecl, ParseError> {
        self.bump(); // `inductive`
        let name = self.parse_qual_ident("inductive name")?;
        let univ_params = self.parse_univ_params()?;
        let binders = self.parse_binders()?;
        let sort = if self.eat(&TokenKind::Colon) {
            Some(self.parse_sort()?)
        } else {
            None
        };
        self.expect(&TokenKind::Where, "`where`")?;
        let mut ctors = Vec::new();
        while self.eat(&TokenKind::Pipe) {
            let cspan = self.span();
            let cname = self.expect_ident("constructor name")?;
            let cbinders = self.parse_binders()?;
            ctors.push(SCtorDecl {
                name: cname,
                binders: cbinders,
                span: cspan,
            });
        }
        Ok(SDecl::Inductive {
            name,
            univ_params,
            binders,
            sort,
            ctors,
            span,
        })
    }

    fn parse_structure(&mut self, is_class: bool, span: Span) -> Result<SDecl, ParseError> {
        self.bump(); // `structure` or `class`
        let name = self.parse_qual_ident("structure/class name")?;
        let univ_params = self.parse_univ_params()?;
        let binders = self.parse_binders()?;
        let sort = if self.eat(&TokenKind::Colon) {
            Some(self.parse_sort()?)
        } else {
            None
        };
        self.expect(&TokenKind::Where, "`where`")?;
        let mut fields = Vec::new();
        let prev_stop = self.where_stop.replace(TokenKind::Colon);
        while !self.is_top_level_start() {
            let fspan = self.span();
            let _ = self.eat(&TokenKind::Pipe);
            if self.is_top_level_start() {
                break;
            }
            let fname = self.expect_ident("field name")?;
            self.expect(&TokenKind::Colon, "`:`")?;
            let fty = self.parse_expr()?;
            let _ = self.eat(&TokenKind::Semi);
            fields.push(SFieldDecl {
                name: fname,
                ty: fty,
                span: fspan,
            });
        }
        self.where_stop = prev_stop;
        Ok(SDecl::Structure {
            name,
            univ_params,
            binders,
            sort,
            is_class,
            fields,
            span,
        })
    }

    fn parse_instance(&mut self, span: Span) -> Result<SDecl, ParseError> {
        self.bump(); // `instance`
        // Optional instance name before binders or `:`
        let name = if let TokenKind::Ident(s) = self.peek().kind.clone() {
            if matches!(
                self.peek_n(1).kind,
                TokenKind::DotLBrace
                    | TokenKind::LParen
                    | TokenKind::LBrace
                    | TokenKind::LBracket
                    | TokenKind::Colon
            ) {
                self.bump();
                Some(s)
            } else {
                None
            }
        } else {
            None
        };
        let univ_params = self.parse_univ_params()?;
        let binders = self.parse_binders()?;
        self.expect(&TokenKind::Colon, "`:`")?;
        let class_ty = self.parse_expr()?;
        self.expect(&TokenKind::Where, "`where`")?;
        let mut fields = Vec::new();
        let prev_stop = self.where_stop.replace(TokenKind::ColonEq);
        while !self.is_top_level_start() {
            let _ = self.eat(&TokenKind::Pipe);
            if self.is_top_level_start() {
                break;
            }
            let fname = self.expect_ident("field name")?;
            self.expect(&TokenKind::ColonEq, "`:=`")?;
            let fval = self.parse_expr()?;
            let _ = self.eat(&TokenKind::Semi);
            fields.push((fname, fval));
        }
        self.where_stop = prev_stop;
        Ok(SDecl::Instance {
            name,
            univ_params,
            binders,
            class_ty,
            fields,
            span,
        })
    }

    fn parse_quotient(&mut self, span: Span) -> Result<SDecl, ParseError> {
        self.bump(); // `quotient`
        let name = self.parse_qual_ident("quotient name")?;
        let univ_params = self.parse_univ_params()?;
        let binders = self.parse_binders()?;
        self.expect(&TokenKind::ColonEq, "`:=`")?;
        let base_ty = self.parse_app()?;
        self.expect(&TokenKind::Slash, "`/`")?;
        let rel = self.parse_app()?;
        self.expect(&TokenKind::By, "`by`")?;
        let equiv = if self.check(&TokenKind::LBrace) {
            self.parse_by_block(self.span())?
        } else {
            let bspan = self.span();
            SExpr::By(self.parse_tactic_seq(false)?, bspan)
        };
        Ok(SDecl::Quotient {
            name,
            univ_params,
            binders,
            base_ty,
            rel,
            equiv,
            span,
        })
    }

    fn parse_sort(&mut self) -> Result<SSort, ParseError> {
        match self.peek().kind {
            TokenKind::SProp => {
                self.bump();
                Ok(SSort::SProp)
            }
            TokenKind::Type => {
                self.bump();
                let lvl = match self.peek().kind {
                    TokenKind::Nat(_) | TokenKind::Ident(_) => Some(self.parse_level()?),
                    _ => None,
                };
                Ok(SSort::Type(lvl))
            }
            _ => Err(ParseError {
                msg: format!("expected `SProp` or `Type`, found `{:?}`", self.peek().kind),
                span: self.span(),
            }),
        }
    }

    /// Parse zero or more binders `(x y : A)`, `{x : A}`, `[C x]`.
    fn parse_binders(&mut self) -> Result<Vec<SBinder>, ParseError> {
        let mut out = Vec::new();
        loop {
            let span = self.span();
            match self.peek().kind {
                TokenKind::LParen => {
                    self.bump();
                    let names = self.parse_binder_names()?;
                    let ty = if self.eat(&TokenKind::Colon) {
                        Some(Box::new(self.parse_expr()?))
                    } else {
                        None
                    };
                    self.expect(&TokenKind::RParen, "`)`")?;
                    out.push(SBinder {
                        names,
                        ty,
                        kind: BinderKind::Explicit,
                        span,
                    });
                }
                TokenKind::LBrace => {
                    self.bump();
                    let names = self.parse_binder_names()?;
                    let ty = if self.eat(&TokenKind::Colon) {
                        Some(Box::new(self.parse_expr()?))
                    } else {
                        None
                    };
                    self.expect(&TokenKind::RBrace, "`}`")?;
                    out.push(SBinder {
                        names,
                        ty,
                        kind: BinderKind::Implicit,
                        span,
                    });
                }
                TokenKind::LBracket => {
                    self.bump();
                    // Either `[inst : C x]` or `[C x]`
                    let (names, ty) = if matches!(self.peek().kind, TokenKind::Ident(_))
                        && self.peek_n(1).kind == TokenKind::Colon
                    {
                        let n = self.expect_ident("instance binder name")?;
                        self.bump(); // `:`
                        let t = self.parse_expr()?;
                        (vec![n], t)
                    } else {
                        let t = self.parse_expr()?;
                        (vec!["_inst".to_string()], t)
                    };
                    self.expect(&TokenKind::RBracket, "`]`")?;
                    out.push(SBinder {
                        names,
                        ty: Some(Box::new(ty)),
                        kind: BinderKind::Instance,
                        span,
                    });
                }
                _ => break,
            }
        }
        Ok(out)
    }

    fn parse_binder_names(&mut self) -> Result<Vec<String>, ParseError> {
        let mut names = Vec::new();
        loop {
            match self.peek().kind.clone() {
                TokenKind::Ident(s) => {
                    self.bump();
                    names.push(s);
                }
                TokenKind::Underscore => {
                    self.bump();
                    names.push("_".to_string());
                }
                _ => break,
            }
        }
        if names.is_empty() {
            return Err(ParseError {
                msg: "expected binder variable name".to_string(),
                span: self.span(),
            });
        }
        Ok(names)
    }

    /// Parse binders in `fun x y => ...` or `∀ x y, ...` (also allows bare identifiers!).
    fn parse_lam_or_pi_binders(&mut self) -> Result<Vec<SBinder>, ParseError> {
        let mut out = Vec::new();
        loop {
            let span = self.span();
            match self.peek().kind.clone() {
                TokenKind::LParen | TokenKind::LBrace | TokenKind::LBracket => {
                    let mut bs = self.parse_binders()?;
                    out.append(&mut bs);
                }
                TokenKind::Ident(s) => {
                    self.bump();
                    out.push(SBinder {
                        names: vec![s],
                        ty: None,
                        kind: BinderKind::Explicit,
                        span,
                    });
                }
                TokenKind::Underscore => {
                    self.bump();
                    out.push(SBinder {
                        names: vec!["_".to_string()],
                        ty: None,
                        kind: BinderKind::Explicit,
                        span,
                    });
                }
                _ => break,
            }
        }
        if out.is_empty() {
            return Err(ParseError {
                msg: "expected at least one binder".to_string(),
                span: self.span(),
            });
        }
        Ok(out)
    }

    // ==================== Expressions ====================

    pub fn parse_expr(&mut self) -> Result<SExpr, ParseError> {
        let span = self.span();
        match self.peek().kind {
            TokenKind::Forall => {
                self.bump();
                let binders = self.parse_lam_or_pi_binders()?;
                self.expect(&TokenKind::Comma, "`,` after `∀` binders")?;
                let body = self.parse_expr()?;
                Ok(SExpr::Pi {
                    binders,
                    body: Box::new(body),
                    span,
                })
            }
            TokenKind::Sigma => {
                self.bump();
                self.expect(&TokenKind::LParen, "`(` after `Σ`")?;
                let name = if self.eat(&TokenKind::Underscore) {
                    "_".to_string()
                } else {
                    self.expect_ident("Sigma binder name")?
                };
                self.expect(&TokenKind::Colon, "`:`")?;
                let fst = self.parse_expr()?;
                self.expect(&TokenKind::RParen, "`)`")?;
                self.expect(&TokenKind::Comma, "`,`")?;
                let snd = self.parse_expr()?;
                Ok(SExpr::Sigma {
                    name,
                    fst: Box::new(fst),
                    snd: Box::new(snd),
                    span,
                })
            }
            TokenKind::Fun => {
                self.bump();
                let binders = self.parse_lam_or_pi_binders()?;
                self.expect(&TokenKind::FatArrow, "`=>`")?;
                let body = self.parse_expr()?;
                Ok(SExpr::Lam {
                    binders,
                    body: Box::new(body),
                    span,
                })
            }
            TokenKind::Let => {
                self.bump();
                let name = self.expect_ident("let variable name")?;
                let ty = if self.eat(&TokenKind::Colon) {
                    Some(Box::new(self.parse_expr()?))
                } else {
                    None
                };
                self.expect(&TokenKind::ColonEq, "`:=`")?;
                let val = self.parse_expr()?;
                if !self.eat(&TokenKind::Semi) {
                    self.expect(&TokenKind::In, "`;` or `in`")?;
                }
                let body = self.parse_expr()?;
                Ok(SExpr::Let {
                    name,
                    ty,
                    val: Box::new(val),
                    body: Box::new(body),
                    span,
                })
            }
            TokenKind::Have => {
                self.bump();
                let name = self.expect_ident("hypothesis name")?;
                self.expect(&TokenKind::Colon, "`:`")?;
                let ty = self.parse_expr()?;
                self.expect(&TokenKind::ColonEq, "`:=`")?;
                let proof = self.parse_expr()?;
                if !self.eat(&TokenKind::Semi) {
                    self.expect(&TokenKind::In, "`;` or `in`")?;
                }
                let body = self.parse_expr()?;
                Ok(SExpr::Have {
                    name,
                    ty: Box::new(ty),
                    proof: Box::new(proof),
                    body: Box::new(body),
                    span,
                })
            }
            TokenKind::Match => self.parse_match(span),
            TokenKind::By => {
                self.bump();
                self.parse_by_block(span)
            }
            TokenKind::Calc => self.parse_calc(span),
            TokenKind::Lift => {
                self.bump();
                let func = self.parse_app()?;
                self.expect(&TokenKind::By, "`by`")?;
                let resp = self.parse_by_block(self.span())?;
                Ok(SExpr::Lift {
                    func: Box::new(func),
                    resp: Box::new(resp),
                    span,
                })
            }
            _ => self.parse_iff(),
        }
    }

    fn parse_match(&mut self, span: Span) -> Result<SExpr, ParseError> {
        self.bump(); // `match`
        let scrut = self.parse_iff()?;
        self.expect(&TokenKind::With, "`with`")?;
        let mut arms = Vec::new();
        while self.eat(&TokenKind::Pipe) {
            let aspan = self.span();
            let pat = self.parse_pattern()?;
            self.expect(&TokenKind::FatArrow, "`=>`")?;
            let body = self.parse_expr()?;
            arms.push(SMatchArm {
                pat,
                body,
                span: aspan,
            });
        }
        Ok(SExpr::Match {
            scrut: Box::new(scrut),
            motive: None,
            arms,
            span,
        })
    }

    fn parse_pattern(&mut self) -> Result<SPattern, ParseError> {
        let mut head = self.parse_pattern_atom()?;
        if let SPattern::Var(name) = &head {
            // Check if followed by pattern arguments (constructor application like `Nat.succ n`)
            let mut args = Vec::new();
            while matches!(
                self.peek().kind,
                TokenKind::Ident(_)
                    | TokenKind::Underscore
                    | TokenKind::Nat(_)
                    | TokenKind::LParen
                    | TokenKind::LAngle
                    | TokenKind::LQuot
            ) {
                args.push(self.parse_pattern_atom()?);
            }
            if !args.is_empty() {
                head = SPattern::Ctor(name.clone(), args);
            }
        }
        Ok(head)
    }

    fn parse_pattern_atom(&mut self) -> Result<SPattern, ParseError> {
        match self.peek().kind.clone() {
            TokenKind::Underscore => {
                self.bump();
                Ok(SPattern::Wild)
            }
            TokenKind::Nat(n) => {
                self.bump();
                Ok(SPattern::NatLit(n))
            }
            TokenKind::Ident(_) => {
                let name = self.parse_qual_ident("pattern")?;
                Ok(SPattern::Var(name))
            }
            TokenKind::LAngle => {
                self.bump();
                let a = self.parse_pattern()?;
                self.expect(&TokenKind::Comma, "`,`")?;
                let b = self.parse_pattern()?;
                self.expect(&TokenKind::RAngle, "`⟩`")?;
                Ok(SPattern::Pair(Box::new(a), Box::new(b)))
            }
            TokenKind::LQuot => {
                self.bump();
                let inner = self.parse_pattern()?;
                self.expect(&TokenKind::RQuot, "`⟧`")?;
                Ok(SPattern::QuotMk(Box::new(inner)))
            }
            TokenKind::LParen => {
                self.bump();
                let p = self.parse_pattern()?;
                self.expect(&TokenKind::RParen, "`)`")?;
                Ok(p)
            }
            _ => Err(ParseError {
                msg: format!("expected pattern, found `{:?}`", self.peek().kind),
                span: self.span(),
            }),
        }
    }

    fn parse_calc(&mut self, span: Span) -> Result<SExpr, ParseError> {
        self.bump(); // `calc`
        let start = self.parse_add()?;
        let mut steps = Vec::new();
        while self.eat(&TokenKind::Tilde) {
            let sspan = self.span();
            let rhs = self.parse_add()?;
            let proof = if self.eat(&TokenKind::By) {
                if self.check(&TokenKind::LBrace) {
                    self.parse_by_block(self.span())?
                } else {
                    let tspan = self.span();
                    let prev_calc = self.in_calc_proof;
                    self.in_calc_proof = true;
                    let tac = self.parse_tactic()?;
                    self.in_calc_proof = prev_calc;
                    SExpr::By(vec![tac], tspan)
                }
            } else {
                self.expect(&TokenKind::ColonEq, "`by` or `:=` in `calc` step")?;
                self.parse_app()?
            };
            steps.push(SCalcStep {
                rhs,
                proof,
                span: sspan,
            });
        }
        if steps.is_empty() {
            return Err(ParseError {
                msg: "`calc` requires at least one `~ rhs by proof` step".to_string(),
                span,
            });
        }
        Ok(SExpr::Calc {
            start: Box::new(start),
            steps,
            span,
        })
    }

    fn parse_by_block(&mut self, span: Span) -> Result<SExpr, ParseError> {
        let braced = self.eat(&TokenKind::LBrace);
        let tacs = self.parse_tactic_seq(braced)?;
        if braced {
            self.expect(&TokenKind::RBrace, "`}`")?;
        }
        Ok(SExpr::By(tacs, span))
    }

    fn parse_tactic_seq(&mut self, braced: bool) -> Result<Vec<STactic>, ParseError> {
        let mut tacs = Vec::new();
        loop {
            if self.is_tactic_end(braced) {
                break;
            }
            tacs.push(self.parse_tactic()?);
            let _ = self.eat(&TokenKind::Semi);
        }
        Ok(tacs)
    }

    fn is_tactic_end(&self, braced: bool) -> bool {
        if braced {
            matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof)
        } else {
            self.is_top_level_start()
                || matches!(
                    self.peek().kind,
                    TokenKind::RParen
                        | TokenKind::RBracket
                        | TokenKind::RBrace
                        | TokenKind::RAngle
                        | TokenKind::Comma
                        | TokenKind::Pipe
                        | TokenKind::Where
                        | TokenKind::In
                )
        }
    }

    fn parse_tactic(&mut self) -> Result<STactic, ParseError> {
        let span = self.span();
        match self.peek().kind.clone() {
            TokenKind::Refl => {
                self.bump();
                Ok(STactic::Refl(span))
            }
            TokenKind::Exfalso => {
                self.bump();
                Ok(STactic::Exfalso(span))
            }
            TokenKind::Have => {
                self.bump();
                let name = self.expect_ident("hypothesis name")?;
                self.expect(&TokenKind::Colon, "`:`")?;
                let ty = self.parse_iff()?;
                self.expect(&TokenKind::ColonEq, "`:=`")?;
                let proof = self.parse_expr()?;
                Ok(STactic::Have {
                    name,
                    ty,
                    proof,
                    span,
                })
            }
            TokenKind::Ident(kw) => {
                self.bump();
                match kw.as_str() {
                    "intro" | "intros" => {
                        let mut names = Vec::new();
                        while let TokenKind::Ident(s) = self.peek().kind.clone() {
                            if is_tactic_keyword(&s) {
                                break;
                            }
                            self.bump();
                            names.push(s);
                        }
                        if names.is_empty() && self.eat(&TokenKind::Underscore) {
                            names.push("_".to_string());
                        }
                        Ok(STactic::Intro(names, span))
                    }
                    "exact" => {
                        let prev = self.in_tactic_arg;
                        self.in_tactic_arg = true;
                        let e = self.parse_expr();
                        self.in_tactic_arg = prev;
                        Ok(STactic::Exact(e?, span))
                    }
                    "apply" => {
                        let prev = self.in_tactic_arg;
                        self.in_tactic_arg = true;
                        let e = self.parse_expr();
                        self.in_tactic_arg = prev;
                        Ok(STactic::Apply(e?, span))
                    }
                    "assumption" => Ok(STactic::Assumption(span)),
                    "rfl" => Ok(STactic::Refl(span)),
                    "sym" | "symmetry" => Ok(STactic::Sym(span)),
                    "trans" | "transitivity" => Ok(STactic::Trans(self.parse_iff()?, span)),
                    "rw" | "rewrite" => {
                        let mut rules = Vec::new();
                        if self.eat(&TokenKind::LBracket) {
                            while !self.check(&TokenKind::RBracket) {
                                let rev = self.eat(&TokenKind::LArrow);
                                let e = self.parse_app()?;
                                rules.push((rev, e));
                                if !self.eat(&TokenKind::Comma) {
                                    break;
                                }
                            }
                            self.expect(&TokenKind::RBracket, "`]`")?;
                        } else {
                            let rev = self.eat(&TokenKind::LArrow);
                            let e = self.parse_app()?;
                            rules.push((rev, e));
                        }
                        Ok(STactic::Rewrite(rules, span))
                    }
                    "simp" => {
                        let mut extras = Vec::new();
                        if self.eat(&TokenKind::LBracket) {
                            while !self.check(&TokenKind::RBracket) {
                                extras.push(self.parse_app()?);
                                if !self.eat(&TokenKind::Comma) {
                                    break;
                                }
                            }
                            self.expect(&TokenKind::RBracket, "`]`")?;
                        }
                        Ok(STactic::Simp(extras, span))
                    }
                    "induction" => {
                        let var = self.expect_ident("variable for induction")?;
                        let using_quot = if self.eat(&TokenKind::Using) {
                            let u = self.parse_qual_ident("induction principle")?;
                            u.contains("Quot")
                        } else {
                            false
                        };
                        Ok(STactic::Induction {
                            var,
                            using_quot,
                            span,
                        })
                    }
                    "cases" => {
                        let prev = self.in_tactic_arg;
                        self.in_tactic_arg = true;
                        let e = self.parse_app();
                        self.in_tactic_arg = prev;
                        Ok(STactic::Cases(e?, span))
                    }
                    "split" | "constructor" => Ok(STactic::Split(span)),
                    "left" => Ok(STactic::Left(span)),
                    "right" => Ok(STactic::Right(span)),
                    "change" => {
                        let prev = self.in_tactic_arg;
                        self.in_tactic_arg = true;
                        let e = self.parse_iff();
                        self.in_tactic_arg = prev;
                        Ok(STactic::Change(e?, span))
                    }
                    "em" => {
                        let prev = self.in_tactic_arg;
                        self.in_tactic_arg = true;
                        let e = self.parse_app();
                        self.in_tactic_arg = prev;
                        Ok(STactic::Em(e?, span))
                    }
                    "omega" => Ok(STactic::Omega(span)),
                    "unfold" => {
                        let name = self.parse_qual_ident("definition to unfold")?;
                        Ok(STactic::Unfold(name, span))
                    }
                    "trivial" => Ok(STactic::Trivial(span)),
                    _ => Err(ParseError {
                        msg: format!("unknown tactic `{kw}`"),
                        span,
                    }),
                }
            }
            _ => Err(ParseError {
                msg: format!("expected tactic, found `{:?}`", self.peek().kind),
                span,
            }),
        }
    }

    fn parse_iff(&mut self) -> Result<SExpr, ParseError> {
        let mut lhs = self.parse_arrow()?;
        while self.check(&TokenKind::Iff) {
            let span = self.bump().span;
            let rhs = self.parse_arrow()?;
            lhs = SExpr::IffS(Box::new(lhs), Box::new(rhs), span);
        }
        Ok(lhs)
    }

    fn parse_arrow(&mut self) -> Result<SExpr, ParseError> {
        let lhs = self.parse_or()?;
        if self.check(&TokenKind::Arrow) {
            let span = self.bump().span;
            let rhs = self.parse_expr()?;
            Ok(SExpr::Arrow(Box::new(lhs), Box::new(rhs), span))
        } else {
            Ok(lhs)
        }
    }

    fn parse_or(&mut self) -> Result<SExpr, ParseError> {
        let lhs = self.parse_and()?;
        if self.check(&TokenKind::Or) {
            let span = self.bump().span;
            let rhs = self.parse_or()?;
            Ok(SExpr::OrS(Box::new(lhs), Box::new(rhs), span))
        } else {
            Ok(lhs)
        }
    }

    fn parse_and(&mut self) -> Result<SExpr, ParseError> {
        let lhs = self.parse_eq()?;
        if self.check(&TokenKind::And) {
            let span = self.bump().span;
            let rhs = self.parse_and()?;
            Ok(SExpr::AndS(Box::new(lhs), Box::new(rhs), span))
        } else {
            Ok(lhs)
        }
    }

    fn parse_eq(&mut self) -> Result<SExpr, ParseError> {
        let lhs = self.parse_prod()?;
        if !self.in_calc_proof && self.check(&TokenKind::Tilde) {
            let span = self.bump().span;
            let ty = if self.eat(&TokenKind::LBracket) {
                let t = self.parse_expr()?;
                self.expect(&TokenKind::RBracket, "`]`")?;
                Some(Box::new(t))
            } else {
                None
            };
            let rhs = self.parse_prod()?;
            Ok(SExpr::ObsEq {
                ty,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            })
        } else {
            Ok(lhs)
        }
    }

    fn parse_prod(&mut self) -> Result<SExpr, ParseError> {
        let lhs = self.parse_add()?;
        if self.check(&TokenKind::Times) {
            let span = self.bump().span;
            let rhs = self.parse_prod()?;
            Ok(SExpr::Prod(Box::new(lhs), Box::new(rhs), span))
        } else {
            Ok(lhs)
        }
    }

    fn parse_add(&mut self) -> Result<SExpr, ParseError> {
        let mut lhs = self.parse_mul()?;
        while self.check(&TokenKind::Plus) {
            let span = self.bump().span;
            let rhs = self.parse_mul()?;
            lhs = SExpr::BinOp {
                op: "+".to_string(),
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<SExpr, ParseError> {
        let mut lhs = self.parse_prefix()?;
        while self.check(&TokenKind::Star) {
            let span = self.bump().span;
            let rhs = self.parse_prefix()?;
            lhs = SExpr::BinOp {
                op: "*".to_string(),
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_prefix(&mut self) -> Result<SExpr, ParseError> {
        if self.check(&TokenKind::Not) {
            let span = self.bump().span;
            let inner = self.parse_prefix()?;
            Ok(SExpr::NotS(Box::new(inner), span))
        } else {
            self.parse_app()
        }
    }

    fn parse_app(&mut self) -> Result<SExpr, ParseError> {
        // Special prefix core forms
        let span = self.span();
        match self.peek().kind {
            TokenKind::Exfalso => {
                self.bump();
                let ty = self.parse_atom()?;
                let proof = self.parse_atom()?;
                return Ok(SExpr::Exfalso(Box::new(ty), Box::new(proof), span));
            }
            TokenKind::SubstS => {
                self.bump();
                let motive = self.parse_atom()?;
                let eq = self.parse_atom()?;
                let proof = self.parse_atom()?;
                return Ok(SExpr::SubstS {
                    motive: Box::new(motive),
                    eq: Box::new(eq),
                    proof: Box::new(proof),
                    span,
                });
            }
            TokenKind::Cast => {
                self.bump();
                let from = self.parse_atom()?;
                let to = self.parse_atom()?;
                let eq = self.parse_atom()?;
                let val = self.parse_atom()?;
                return Ok(SExpr::Cast {
                    from: Box::new(from),
                    to: Box::new(to),
                    eq: Box::new(eq),
                    val: Box::new(val),
                    span,
                });
            }
            TokenKind::CastRefl => {
                self.bump();
                let val = self.parse_atom()?;
                return Ok(SExpr::CastRefl(Box::new(val), span));
            }
            TokenKind::Quot => {
                self.bump();
                let ty = self.parse_atom()?;
                let rel = self.parse_atom()?;
                let equiv = self.parse_atom()?;
                return Ok(SExpr::Quot {
                    ty: Box::new(ty),
                    rel: Box::new(rel),
                    equiv: Box::new(equiv),
                    span,
                });
            }
            _ => {}
        }

        let mut head = self.parse_postfix()?;
        while self.can_start_atom() {
            let arg = self.parse_postfix()?;
            let aspan = head.span();
            head = SExpr::App(Box::new(head), Box::new(arg), aspan);
        }
        Ok(head)
    }

    fn can_start_atom(&self) -> bool {
        if let Some(ref stop_tok) = self.where_stop {
            if matches!(self.peek().kind, TokenKind::Ident(_)) && &self.peek_n(1).kind == stop_tok
            {
                return false;
            }
        }
        if self.in_tactic_arg && self.peek().span.line > self.last_line {
            match &self.peek().kind {
                TokenKind::Refl | TokenKind::Exfalso | TokenKind::Have => return false,
                TokenKind::Ident(s) if is_tactic_keyword(s) => return false,
                _ => {}
            }
        }
        matches!(
            self.peek().kind,
            TokenKind::Ident(_)
                | TokenKind::At
                | TokenKind::Underscore
                | TokenKind::Nat(_)
                | TokenKind::SProp
                | TokenKind::Type
                | TokenKind::UnitS
                | TokenKind::TtS
                | TokenKind::EmptyS
                | TokenKind::Refl
                | TokenKind::LParen
                | TokenKind::LAngle
                | TokenKind::LQuot
        )
    }

    fn parse_postfix(&mut self) -> Result<SExpr, ParseError> {
        let mut expr = self.parse_atom()?;
        while self.check(&TokenKind::Dot) {
            let span = self.span();
            match self.peek_n(1).kind.clone() {
                TokenKind::Nat(1) => {
                    self.bump();
                    self.bump();
                    expr = SExpr::ProjFst(Box::new(expr), span);
                }
                TokenKind::Nat(2) => {
                    self.bump();
                    self.bump();
                    expr = SExpr::ProjSnd(Box::new(expr), span);
                }
                TokenKind::Ident(field) => {
                    self.bump();
                    self.bump();
                    expr = SExpr::FieldProj(Box::new(expr), field, span);
                }
                _ => break,
            }
        }
        Ok(expr)
    }

    fn parse_atom(&mut self) -> Result<SExpr, ParseError> {
        let span = self.span();
        match self.peek().kind.clone() {
            TokenKind::At => {
                self.bump();
                let name = self.parse_qual_ident("constant name after `@`")?;
                let ls = self.parse_univ_args()?;
                Ok(SExpr::ExplicitVar(name, ls, span))
            }
            TokenKind::Ident(_) => {
                // Parse `A.B` as qualified name, stopping if `.1` or `.2` or field proj on lowercase local var.
                let first = self.expect_ident("identifier")?;
                let mut name = first;
                // Only merge dotted segments when first segment starts uppercase (module/type namespace like `Nat.add`, `Int.add`, `Classical.choice`)
                if name.chars().next().is_some_and(|c| c.is_uppercase()) {
                    while self.check(&TokenKind::Dot) {
                        if let TokenKind::Ident(seg) = self.peek_n(1).kind.clone() {
                            self.bump();
                            self.bump();
                            name.push('.');
                            name.push_str(&seg);
                        } else {
                            break;
                        }
                    }
                }
                let ls = self.parse_univ_args()?;
                Ok(SExpr::Var(name, ls, span))
            }
            TokenKind::Underscore => {
                self.bump();
                Ok(SExpr::Hole(span))
            }
            TokenKind::Nat(n) => {
                self.bump();
                Ok(SExpr::NatLit(n, span))
            }
            TokenKind::SProp => {
                self.bump();
                Ok(SExpr::Sort(SSort::SProp, span))
            }
            TokenKind::Type => {
                self.bump();
                let lvl = match self.peek().kind {
                    TokenKind::Nat(_) => Some(self.parse_level()?),
                    TokenKind::Ident(_) => {
                        let is_where_field = self
                            .where_stop
                            .as_ref()
                            .is_some_and(|stop| &self.peek_n(1).kind == stop);
                        if !is_where_field {
                            Some(self.parse_level()?)
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                Ok(SExpr::Sort(SSort::Type(lvl), span))
            }
            TokenKind::UnitS => {
                self.bump();
                Ok(SExpr::UnitS(span))
            }
            TokenKind::TtS => {
                self.bump();
                Ok(SExpr::TtS(span))
            }
            TokenKind::EmptyS => {
                self.bump();
                Ok(SExpr::EmptyS(span))
            }
            TokenKind::Refl => {
                self.bump();
                Ok(SExpr::Refl(span))
            }
            TokenKind::LQuot => {
                self.bump();
                let inner = self.parse_expr()?;
                self.expect(&TokenKind::RQuot, "`⟧` or `|]`")?;
                Ok(SExpr::QuotMk(Box::new(inner), span))
            }
            TokenKind::LAngle => {
                self.bump();
                let mut items = Vec::new();
                while !self.check(&TokenKind::RAngle) {
                    items.push(self.parse_expr()?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RAngle, "`⟩`")?;
                if items.len() < 2 {
                    return Err(ParseError {
                        msg: "`⟨...⟩` requires at least two elements".to_string(),
                        span,
                    });
                }
                // Right-nested pairs: `⟨a, b, c⟩` = `⟨a, ⟨b, c⟩⟩`
                let mut iter = items.into_iter().rev();
                let last = iter.next().unwrap();
                Ok(iter.fold(last, |acc, item| {
                    SExpr::Pair(Box::new(item), Box::new(acc), span)
                }))
            }
            TokenKind::LParen => {
                self.bump();
                let prev_calc = self.in_calc_proof;
                let prev_where = self.where_stop.take();
                let prev_tac = self.in_tactic_arg;
                self.in_calc_proof = false;
                self.in_tactic_arg = false;
                let e = self.parse_expr()?;
                let res = if self.eat(&TokenKind::Comma) {
                    let b = self.parse_expr()?;
                    self.expect(&TokenKind::RParen, "`)`")?;
                    Ok(SExpr::Pair(Box::new(e), Box::new(b), span))
                } else if self.eat(&TokenKind::Colon) {
                    let ty = self.parse_expr()?;
                    self.expect(&TokenKind::RParen, "`)`")?;
                    Ok(SExpr::Ann(Box::new(e), Box::new(ty), span))
                } else {
                    self.expect(&TokenKind::RParen, "`)`")?;
                    Ok(e)
                };
                self.in_calc_proof = prev_calc;
                self.where_stop = prev_where;
                self.in_tactic_arg = prev_tac;
                res
            }
            _ => Err(ParseError {
                msg: format!("expected expression, found `{:?}`", self.peek().kind),
                span,
            }),
        }
    }
}

fn is_tactic_keyword(s: &str) -> bool {
    matches!(
        s,
        "intro"
            | "intros"
            | "exact"
            | "apply"
            | "assumption"
            | "rfl"
            | "sym"
            | "symmetry"
            | "trans"
            | "transitivity"
            | "rw"
            | "rewrite"
            | "simp"
            | "induction"
            | "cases"
            | "split"
            | "constructor"
            | "left"
            | "right"
            | "change"
            | "em"
            | "omega"
            | "unfold"
            | "trivial"
    )
}
