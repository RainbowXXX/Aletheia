use crate::level::{Level, USort};
use crate::syntax::{RawDecl, Term};

/// S-expression AST for `.alecore` v2 interchange format (1-to-1 with `formal/Aletheia/SExpr.lean`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SExp {
    Atom(String),
    Str(String),
    List(Vec<SExp>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
    LParen,
    RParen,
    Atom(String),
    Str(String),
}

fn is_ws(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\n' | '\r')
}

fn tokenize(input: &str) -> Result<Vec<Tok>, String> {
    let chars: Vec<char> = input.chars().collect();
    let mut i = 0usize;
    let mut out = Vec::new();
    while let Some(&c) = chars.get(i) {
        if is_ws(c) {
            i += 1;
        } else if c == ';' {
            i += 1;
            while let Some(&cc) = chars.get(i) {
                i += 1;
                if cc == '\n' {
                    break;
                }
            }
        } else if c == '(' {
            out.push(Tok::LParen);
            i += 1;
        } else if c == ')' {
            out.push(Tok::RParen);
            i += 1;
        } else if c == '"' {
            i += 1;
            let mut s = String::new();
            let mut closed = false;
            while let Some(&cc) = chars.get(i) {
                i += 1;
                if cc == '"' {
                    closed = true;
                    break;
                } else if cc == '\\' {
                    match chars.get(i) {
                        Some(&'"') => {
                            s.push('"');
                            i += 1;
                        }
                        Some(&'\\') => {
                            s.push('\\');
                            i += 1;
                        }
                        Some(&'n') => {
                            s.push('\n');
                            i += 1;
                        }
                        Some(&'t') => {
                            s.push('\t');
                            i += 1;
                        }
                        Some(&other) => {
                            s.push(other);
                            i += 1;
                        }
                        None => return Err("unterminated string literal".to_string()),
                    }
                } else {
                    s.push(cc);
                }
            }
            if !closed {
                return Err("unterminated string literal".to_string());
            }
            out.push(Tok::Str(s));
        } else {
            let mut atom = String::new();
            atom.push(c);
            i += 1;
            while let Some(&cc) = chars.get(i) {
                if is_ws(cc) || cc == '(' || cc == ')' || cc == ';' || cc == '"' {
                    break;
                }
                atom.push(cc);
                i += 1;
            }
            out.push(Tok::Atom(atom));
        }
    }
    Ok(out)
}

fn parse_one(fuel: usize, toks: &[Tok]) -> Result<(SExp, &[Tok]), String> {
    let Some(fuel) = fuel.checked_sub(1) else {
        return Err("parser fuel exhausted".to_string());
    };
    let Some((first, rest)) = toks.split_first() else {
        return Err("unexpected end of input".to_string());
    };
    match first {
        Tok::RParen => Err("unexpected ')'".to_string()),
        Tok::Atom(s) => Ok((SExp::Atom(s.clone()), rest)),
        Tok::Str(s) => Ok((SExp::Str(s.clone()), rest)),
        Tok::LParen => parse_list(fuel, rest),
    }
}

fn parse_list(mut fuel: usize, mut toks: &[Tok]) -> Result<(SExp, &[Tok]), String> {
    let mut acc = Vec::new();
    loop {
        let Some(next_fuel) = fuel.checked_sub(1) else {
            return Err("parser fuel exhausted".to_string());
        };
        fuel = next_fuel;
        let Some((first, rest)) = toks.split_first() else {
            return Err("unterminated '('".to_string());
        };
        if matches!(first, Tok::RParen) {
            return Ok((SExp::List(acc), rest));
        }
        let (e, rem) = parse_one(fuel, toks)?;
        acc.push(e);
        toks = rem;
    }
}

pub fn parse_all(input: &str) -> Result<Vec<SExp>, String> {
    let toks = tokenize(input)?;
    let mut slice: &[Tok] = &toks;
    let mut acc = Vec::new();
    while !slice.is_empty() {
        let (e, rest) = parse_one(slice.len().saturating_add(1), slice)?;
        acc.push(e);
        slice = rest;
    }
    Ok(acc)
}

// ==================== Decoders for Level / USort / Term / RawDecl ====================

fn expect_str(e: &SExp) -> Result<String, String> {
    match e {
        SExp::Str(s) | SExp::Atom(s) => Ok(s.clone()),
        SExp::List(_) => Err("expected string or atom".to_string()),
    }
}

fn expect_nat(e: &SExp) -> Result<usize, String> {
    match e {
        SExp::Atom(s) => {
            if !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()) {
                s.parse::<usize>()
                    .map_err(|_| format!("expected nat, got '{s}'"))
            } else {
                Err(format!("expected nat, got '{s}'"))
            }
        }
        _ => Err("expected nat atom".to_string()),
    }
}

fn expect_bool(e: &SExp) -> Result<bool, String> {
    match e {
        SExp::Atom(s) if s == "true" => Ok(true),
        SExp::Atom(s) if s == "false" => Ok(false),
        _ => Err("expected bool ('true' or 'false')".to_string()),
    }
}

pub fn decode_level(e: &SExp) -> Result<Level, String> {
    match e {
        SExp::Atom(s) if s == "0" => Ok(Level::Zero),
        SExp::List(items) => match items.as_slice() {
            [SExp::Atom(tag)] if tag == "zero" => Ok(Level::Zero),
            [SExp::Atom(tag), l] if tag == "succ" => Ok(Level::succ(decode_level(l)?)),
            [SExp::Atom(tag), a, b] if tag == "max" => {
                Ok(Level::max(decode_level(a)?, decode_level(b)?))
            }
            [SExp::Atom(tag), p] if tag == "param" => Ok(Level::Param(expect_str(p)?)),
            _ => Err("invalid level s-expression".to_string()),
        },
        _ => Err("invalid level s-expression".to_string()),
    }
}

fn decode_level_list(e: &SExp) -> Result<Vec<Level>, String> {
    match e {
        SExp::List(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                out.push(decode_level(x)?);
            }
            Ok(out)
        }
        _ => Err("expected list of levels".to_string()),
    }
}

pub fn decode_usort(e: &SExp) -> Result<USort, String> {
    match e {
        SExp::Atom(s) if s == "sprop" => Ok(USort::SProp),
        SExp::List(items) => match items.as_slice() {
            [SExp::Atom(tag)] if tag == "sprop" => Ok(USort::SProp),
            [SExp::Atom(tag), l] if tag == "type" => Ok(USort::Type(decode_level(l)?)),
            _ => Err("invalid sort s-expression".to_string()),
        },
        _ => Err("invalid sort s-expression".to_string()),
    }
}

pub fn decode_term(e: &SExp) -> Result<Term, String> {
    match e {
        SExp::Atom(s) => match s.as_str() {
            "unitS" => Ok(Term::UnitS),
            "ttS" => Ok(Term::TtS),
            "emptyS" => Ok(Term::EmptyS),
            "unit" => Ok(Term::Unit),
            "tt" => Ok(Term::Tt),
            "empty" => Ok(Term::Empty),
            "bool" => Ok(Term::Bool),
            "btrue" => Ok(Term::BTrue),
            "bfalse" => Ok(Term::BFalse),
            _ => Err("invalid term s-expression".to_string()),
        },
        SExp::List(items) => match items.as_slice() {
            [SExp::Atom(tag), i] if tag == "var" => Ok(Term::Var(expect_nat(i)?)),
            [SExp::Atom(tag), n, ls] if tag == "const" => {
                Ok(Term::Const(expect_str(n)?, decode_level_list(ls)?))
            }
            [SExp::Atom(tag), s] if tag == "sort" => Ok(Term::Sort(decode_usort(s)?)),
            [SExp::Atom(tag), u, v, t] if tag == "ulift" => {
                Ok(Term::ulift(decode_level(u)?, decode_level(v)?, decode_term(t)?))
            }
            [SExp::Atom(tag), u, v, t, x] if tag == "uliftMk" => Ok(Term::ulift_mk(
                decode_level(u)?,
                decode_level(v)?,
                decode_term(t)?,
                decode_term(x)?,
            )),
            [SExp::Atom(tag), u, v, t, x] if tag == "uliftDown" => Ok(Term::ulift_down(
                decode_level(u)?,
                decode_level(v)?,
                decode_term(t)?,
                decode_term(x)?,
            )),
            [SExp::Atom(tag), n, ds, cs, d, c] if tag == "pi" => Ok(Term::pi(
                expect_str(n)?,
                decode_usort(ds)?,
                decode_usort(cs)?,
                decode_term(d)?,
                decode_term(c)?,
            )),
            [SExp::Atom(tag), n, d, b] if tag == "lam" => {
                Ok(Term::lam(expect_str(n)?, decode_term(d)?, decode_term(b)?))
            }
            [SExp::Atom(tag), f, a] if tag == "app" => {
                Ok(Term::app(decode_term(f)?, decode_term(a)?))
            }
            [SExp::Atom(tag), n, fs, ss, a, b] if tag == "sigma" => Ok(Term::sigma(
                expect_str(n)?,
                decode_usort(fs)?,
                decode_usort(ss)?,
                decode_term(a)?,
                decode_term(b)?,
            )),
            [SExp::Atom(tag), a, b, s] if tag == "pair" => {
                Ok(Term::pair(decode_term(a)?, decode_term(b)?, decode_term(s)?))
            }
            [SExp::Atom(tag), p] if tag == "fst" => Ok(Term::fst(decode_term(p)?)),
            [SExp::Atom(tag), p] if tag == "snd" => Ok(Term::snd(decode_term(p)?)),
            [SExp::Atom(tag)] if tag == "unitS" => Ok(Term::UnitS),
            [SExp::Atom(tag)] if tag == "ttS" => Ok(Term::TtS),
            [SExp::Atom(tag)] if tag == "emptyS" => Ok(Term::EmptyS),
            [SExp::Atom(tag), t, p] if tag == "exfalso" => {
                Ok(Term::exfalso(decode_term(t)?, decode_term(p)?))
            }
            [SExp::Atom(tag)] if tag == "unit" => Ok(Term::Unit),
            [SExp::Atom(tag)] if tag == "tt" => Ok(Term::Tt),
            [SExp::Atom(tag), ms, m, o, sc] if tag == "unitRec" => Ok(Term::unit_rec(
                decode_usort(ms)?,
                decode_term(m)?,
                decode_term(o)?,
                decode_term(sc)?,
            )),
            [SExp::Atom(tag)] if tag == "empty" => Ok(Term::Empty),
            [SExp::Atom(tag), ms, m, sc] if tag == "emptyRec" => Ok(Term::empty_rec(
                decode_usort(ms)?,
                decode_term(m)?,
                decode_term(sc)?,
            )),
            [SExp::Atom(tag)] if tag == "bool" => Ok(Term::Bool),
            [SExp::Atom(tag)] if tag == "btrue" => Ok(Term::BTrue),
            [SExp::Atom(tag)] if tag == "bfalse" => Ok(Term::BFalse),
            [SExp::Atom(tag), ms, m, t, fl, sc] if tag == "boolRec" => Ok(Term::bool_rec(
                decode_usort(ms)?,
                decode_term(m)?,
                decode_term(t)?,
                decode_term(fl)?,
                decode_term(sc)?,
            )),
            [SExp::Atom(tag), u, a, b] if tag == "wType" => {
                Ok(Term::w_type(decode_level(u)?, decode_term(a)?, decode_term(b)?))
            }
            [SExp::Atom(tag), u, a, b, x, f] if tag == "sup" => Ok(Term::sup(
                decode_level(u)?,
                decode_term(a)?,
                decode_term(b)?,
                decode_term(x)?,
                decode_term(f)?,
            )),
            [SExp::Atom(tag), u, a, b, ms, m, st, sc] if tag == "wRec" => Ok(Term::w_rec(
                decode_level(u)?,
                decode_term(a)?,
                decode_term(b)?,
                decode_usort(ms)?,
                decode_term(m)?,
                decode_term(st)?,
                decode_term(sc)?,
            )),
            [SExp::Atom(tag), u, t, r, eq] if tag == "quot" => Ok(Term::quot(
                decode_level(u)?,
                decode_term(t)?,
                decode_term(r)?,
                decode_term(eq)?,
            )),
            [SExp::Atom(tag), u, t, r, eq, v] if tag == "quotMk" => Ok(Term::quot_mk(
                decode_level(u)?,
                decode_term(t)?,
                decode_term(r)?,
                decode_term(eq)?,
                decode_term(v)?,
            )),
            [SExp::Atom(tag), u, t, r, eq, ms, m, o, rp, sc] if tag == "quotRec" => {
                Ok(Term::quot_rec(
                    decode_level(u)?,
                    decode_term(t)?,
                    decode_term(r)?,
                    decode_term(eq)?,
                    decode_usort(ms)?,
                    decode_term(m)?,
                    decode_term(o)?,
                    decode_term(rp)?,
                    decode_term(sc)?,
                ))
            }
            [SExp::Atom(tag), s, t, l, r] if tag == "obsEq" => Ok(Term::obs_eq(
                decode_usort(s)?,
                decode_term(t)?,
                decode_term(l)?,
                decode_term(r)?,
            )),
            [SExp::Atom(tag), s, t, v] if tag == "refl" => {
                Ok(Term::refl(decode_usort(s)?, decode_term(t)?, decode_term(v)?))
            }
            [SExp::Atom(tag), s, t, m, l, r, eq, p] if tag == "substS" => Ok(Term::subst_s(
                decode_usort(s)?,
                decode_term(t)?,
                decode_term(m)?,
                decode_term(l)?,
                decode_term(r)?,
                decode_term(eq)?,
                decode_term(p)?,
            )),
            [SExp::Atom(tag), u, f, t, eq, v] if tag == "cast" => Ok(Term::cast(
                decode_level(u)?,
                decode_term(f)?,
                decode_term(t)?,
                decode_term(eq)?,
                decode_term(v)?,
            )),
            [SExp::Atom(tag), u, t, eq, v] if tag == "castRefl" => Ok(Term::cast_refl(
                decode_level(u)?,
                decode_term(t)?,
                decode_term(eq)?,
                decode_term(v)?,
            )),
            _ => Err("invalid term s-expression".to_string()),
        },
        SExp::Str(_) => Err("invalid term s-expression".to_string()),
    }
}

fn decode_string_list(e: &SExp) -> Result<Vec<String>, String> {
    match e {
        SExp::List(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                out.push(expect_str(x)?);
            }
            Ok(out)
        }
        _ => Err("expected list of strings".to_string()),
    }
}

pub fn decode_raw_decl(e: &SExp) -> Result<RawDecl, String> {
    match e {
        SExp::List(items) => match items.as_slice() {
            [SExp::Atom(tag), n, ups, ty, nc] if tag == "axiom" => Ok(RawDecl::AxiomDecl {
                name: expect_str(n)?,
                univ_params: decode_string_list(ups)?,
                ty: decode_term(ty)?,
                is_noncomp: expect_bool(nc)?,
            }),
            [SExp::Atom(tag), n, ups, ty, body, is_thm, nc] if tag == "def" => {
                Ok(RawDecl::DefDecl {
                    name: expect_str(n)?,
                    univ_params: decode_string_list(ups)?,
                    ty: decode_term(ty)?,
                    body: decode_term(body)?,
                    is_theorem: expect_bool(is_thm)?,
                    is_noncomp: expect_bool(nc)?,
                })
            }
            _ => Err("invalid declaration s-expression".to_string()),
        },
        _ => Err("invalid declaration s-expression".to_string()),
    }
}

pub fn parse_decls(input: &str) -> Result<Vec<RawDecl>, String> {
    let exps = parse_all(input)?;
    match exps.as_slice() {
        [SExp::List(items)] => match items.split_first() {
            Some((SExp::Atom(tag), rest)) if tag == "alecore" => match rest.split_first() {
                Some((SExp::Atom(ver), decl_exps)) if ver == "2" => {
                    let mut out = Vec::with_capacity(decl_exps.len());
                    for de in decl_exps {
                        out.push(decode_raw_decl(de)?);
                    }
                    Ok(out)
                }
                _ => Err("expected top-level (alecore 2 ...)".to_string()),
            },
            _ => Err("expected top-level (alecore 2 ...)".to_string()),
        },
        _ => Err("expected top-level (alecore 2 ...)".to_string()),
    }
}

// ==================== Canonical `.alecore` v2 Encoder (For Differential Testing & Export) ====================

fn escape_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            other => out.push(other),
        }
    }
    out.push('"');
    out
}

pub fn encode_level(l: &Level) -> String {
    match l {
        Level::Zero => "0".to_string(),
        Level::Succ(inner) => format!("(succ {})", encode_level(inner)),
        Level::Max(a, b) => format!("(max {} {})", encode_level(a), encode_level(b)),
        Level::Param(p) => format!("(param {})", escape_str(p)),
    }
}

pub fn encode_usort(s: &USort) -> String {
    match s {
        USort::SProp => "sprop".to_string(),
        USort::Type(l) => format!("(type {})", encode_level(l)),
    }
}

pub fn encode_term(t: &Term) -> String {
    match t {
        Term::Var(i) => format!("(var {i})"),
        Term::Const(n, ls) => {
            let ls_str: Vec<String> = ls.iter().map(encode_level).collect();
            format!("(const {} ({}))", escape_str(n), ls_str.join(" "))
        }
        Term::Sort(s) => format!("(sort {})", encode_usort(s)),
        Term::ULift(u, v, ty) => format!(
            "(ulift {} {} {})",
            encode_level(u),
            encode_level(v),
            encode_term(ty)
        ),
        Term::ULiftMk(u, v, ty, x) => format!(
            "(uliftMk {} {} {} {})",
            encode_level(u),
            encode_level(v),
            encode_term(ty),
            encode_term(x)
        ),
        Term::ULiftDown(u, v, ty, x) => format!(
            "(uliftDown {} {} {} {})",
            encode_level(u),
            encode_level(v),
            encode_term(ty),
            encode_term(x)
        ),
        Term::Pi(n, ds, cs, d, c) => format!(
            "(pi {} {} {} {} {})",
            escape_str(n),
            encode_usort(ds),
            encode_usort(cs),
            encode_term(d),
            encode_term(c)
        ),
        Term::Lam(n, d, b) => format!(
            "(lam {} {} {})",
            escape_str(n),
            encode_term(d),
            encode_term(b)
        ),
        Term::App(f, a) => format!("(app {} {})", encode_term(f), encode_term(a)),
        Term::Sigma(n, fs, ss, a, b) => format!(
            "(sigma {} {} {} {} {})",
            escape_str(n),
            encode_usort(fs),
            encode_usort(ss),
            encode_term(a),
            encode_term(b)
        ),
        Term::Pair(a, b, s) => format!(
            "(pair {} {} {})",
            encode_term(a),
            encode_term(b),
            encode_term(s)
        ),
        Term::Fst(p) => format!("(fst {})", encode_term(p)),
        Term::Snd(p) => format!("(snd {})", encode_term(p)),
        Term::UnitS => "unitS".to_string(),
        Term::TtS => "ttS".to_string(),
        Term::EmptyS => "emptyS".to_string(),
        Term::Exfalso(ty, p) => format!("(exfalso {} {})", encode_term(ty), encode_term(p)),
        Term::Unit => "unit".to_string(),
        Term::Tt => "tt".to_string(),
        Term::UnitRec(ms, m, o, sc) => format!(
            "(unitRec {} {} {} {})",
            encode_usort(ms),
            encode_term(m),
            encode_term(o),
            encode_term(sc)
        ),
        Term::Empty => "empty".to_string(),
        Term::EmptyRec(ms, m, sc) => format!(
            "(emptyRec {} {} {})",
            encode_usort(ms),
            encode_term(m),
            encode_term(sc)
        ),
        Term::Bool => "bool".to_string(),
        Term::BTrue => "btrue".to_string(),
        Term::BFalse => "bfalse".to_string(),
        Term::BoolRec(ms, m, on_t, on_f, sc) => format!(
            "(boolRec {} {} {} {} {})",
            encode_usort(ms),
            encode_term(m),
            encode_term(on_t),
            encode_term(on_f),
            encode_term(sc)
        ),
        Term::WType(u, a, b) => format!(
            "(wType {} {} {})",
            encode_level(u),
            encode_term(a),
            encode_term(b)
        ),
        Term::Sup(u, a, b, x, f) => format!(
            "(sup {} {} {} {} {})",
            encode_level(u),
            encode_term(a),
            encode_term(b),
            encode_term(x),
            encode_term(f)
        ),
        Term::WRec(u, a, b, ms, m, st, sc) => format!(
            "(wRec {} {} {} {} {} {} {})",
            encode_level(u),
            encode_term(a),
            encode_term(b),
            encode_usort(ms),
            encode_term(m),
            encode_term(st),
            encode_term(sc)
        ),
        Term::Quot(u, ty, r, eq) => format!(
            "(quot {} {} {} {})",
            encode_level(u),
            encode_term(ty),
            encode_term(r),
            encode_term(eq)
        ),
        Term::QuotMk(u, ty, r, eq, v) => format!(
            "(quotMk {} {} {} {} {})",
            encode_level(u),
            encode_term(ty),
            encode_term(r),
            encode_term(eq),
            encode_term(v)
        ),
        Term::QuotRec(u, ty, r, eq, ms, m, o, rp, sc) => format!(
            "(quotRec {} {} {} {} {} {} {} {} {})",
            encode_level(u),
            encode_term(ty),
            encode_term(r),
            encode_term(eq),
            encode_usort(ms),
            encode_term(m),
            encode_term(o),
            encode_term(rp),
            encode_term(sc)
        ),
        Term::ObsEq(s, ty, l, r) => format!(
            "(obsEq {} {} {} {})",
            encode_usort(s),
            encode_term(ty),
            encode_term(l),
            encode_term(r)
        ),
        Term::Refl(s, ty, v) => format!(
            "(refl {} {} {})",
            encode_usort(s),
            encode_term(ty),
            encode_term(v)
        ),
        Term::SubstS(s, ty, m, l, r, eq, p) => format!(
            "(substS {} {} {} {} {} {} {})",
            encode_usort(s),
            encode_term(ty),
            encode_term(m),
            encode_term(l),
            encode_term(r),
            encode_term(eq),
            encode_term(p)
        ),
        Term::Cast(u, f, ty, eq, v) => format!(
            "(cast {} {} {} {} {})",
            encode_level(u),
            encode_term(f),
            encode_term(ty),
            encode_term(eq),
            encode_term(v)
        ),
        Term::CastRefl(u, ty, eq, v) => format!(
            "(castRefl {} {} {} {})",
            encode_level(u),
            encode_term(ty),
            encode_term(eq),
            encode_term(v)
        ),
    }
}

pub fn encode_raw_decl(d: &RawDecl) -> String {
    match d {
        RawDecl::AxiomDecl {
            name,
            univ_params,
            ty,
            is_noncomp,
        } => {
            let ups: Vec<String> = univ_params.iter().map(|s| escape_str(s)).collect();
            format!(
                "(axiom {} ({}) {} {})",
                escape_str(name),
                ups.join(" "),
                encode_term(ty),
                if *is_noncomp { "true" } else { "false" }
            )
        }
        RawDecl::DefDecl {
            name,
            univ_params,
            ty,
            body,
            is_theorem,
            is_noncomp,
        } => {
            let ups: Vec<String> = univ_params.iter().map(|s| escape_str(s)).collect();
            format!(
                "(def {} ({}) {} {} {} {})",
                escape_str(name),
                ups.join(" "),
                encode_term(ty),
                encode_term(body),
                if *is_theorem { "true" } else { "false" },
                if *is_noncomp { "true" } else { "false" }
            )
        }
    }
}

pub fn encode_decls(decls: &[RawDecl]) -> String {
    let mut out = String::from("(alecore 2");
    for d in decls {
        out.push('\n');
        out.push_str("  ");
        out.push_str(&encode_raw_decl(d));
    }
    out.push_str("\n)\n");
    out
}
