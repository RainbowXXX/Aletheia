use crate::surface::Span;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TokenKind {
    // Keywords
    Import,
    Def,
    Noncomputable,
    Theorem,
    Axiom,
    Inductive,
    Structure,
    Class,
    Instance,
    Quotient,
    Where,
    Forall,
    Sigma,
    Fun,
    Let,
    Have,
    In,
    Match,
    With,
    By,
    Calc,
    Lift,
    Using,
    SProp,
    Type,
    Refl,
    SubstS,
    Cast,
    CastRefl,
    Exfalso,
    Quot,
    UnitS,
    TtS,
    EmptyS,

    // Hash commands
    HashCheck,
    HashEval,
    HashPrint,
    HashCore,

    // Identifiers & literals
    Ident(String),
    Nat(usize),
    Str(String),

    // Delimiters & punctuation
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    LAngle,    // ⟨
    RAngle,    // ⟩
    LQuot,     // ⟦
    RQuot,     // ⟧
    Comma,
    Colon,
    ColonEq,   // :=
    Semi,
    Pipe,      // |
    Underscore,
    At,        // @
    Dot,       // .
    DotLBrace, // .{

    // Operators
    Arrow,     // → or ->
    FatArrow,  // =>
    LArrow,    // ← or <-
    Iff,       // ↔ or <->
    And,       // ∧ or /\
    Or,        // ∨ or \/
    Not,       // ¬
    Times,     // ×
    Tilde,     // ~
    Plus,      // +
    Star,      // *
    Slash,     // /

    Eof,
}

#[derive(Clone, Debug)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct LexError {
    pub msg: String,
    pub span: Span,
}

impl std::fmt::Display for LexError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Lex error at {}: {}", self.span, self.msg)
    }
}

pub fn lex(src: &str) -> Result<Vec<Token>, LexError> {
    let chars: Vec<char> = src.chars().collect();
    let mut i = 0;
    let mut line = 1usize;
    let mut col = 1usize;
    let mut tokens = Vec::new();

    while i < chars.len() {
        let ch = chars[i];
        let span = Span { line, col };

        // Whitespace
        if ch.is_whitespace() {
            if ch == '\n' {
                line += 1;
                col = 1;
            } else {
                col += 1;
            }
            i += 1;
            continue;
        }

        // Line comment `--`
        if ch == '-' && i + 1 < chars.len() && chars[i + 1] == '-' {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
                col += 1;
            }
            continue;
        }

        // Nested block comment `/- ... -/`
        if ch == '/' && i + 1 < chars.len() && chars[i + 1] == '-' {
            i += 2;
            col += 2;
            let mut depth = 1usize;
            while i < chars.len() && depth > 0 {
                if chars[i] == '/' && i + 1 < chars.len() && chars[i + 1] == '-' {
                    depth += 1;
                    i += 2;
                    col += 2;
                } else if chars[i] == '-' && i + 1 < chars.len() && chars[i + 1] == '/' {
                    depth -= 1;
                    i += 2;
                    col += 2;
                } else if chars[i] == '\n' {
                    line += 1;
                    col = 1;
                    i += 1;
                } else {
                    i += 1;
                    col += 1;
                }
            }
            if depth > 0 {
                return Err(LexError {
                    msg: "unterminated block comment".to_string(),
                    span,
                });
            }
            continue;
        }

        // String literal (used for imports if quoted)
        if ch == '"' {
            i += 1;
            col += 1;
            let mut s = String::new();
            while i < chars.len() && chars[i] != '"' {
                if chars[i] == '\n' {
                    return Err(LexError {
                        msg: "unterminated string literal".to_string(),
                        span,
                    });
                }
                s.push(chars[i]);
                i += 1;
                col += 1;
            }
            if i >= chars.len() {
                return Err(LexError {
                    msg: "unterminated string literal".to_string(),
                    span,
                });
            }
            i += 1;
            col += 1;
            tokens.push(Token {
                kind: TokenKind::Str(s),
                span,
            });
            continue;
        }

        // Hash commands `#check`, `#eval`, `#print`, `#core`
        if ch == '#' {
            i += 1;
            col += 1;
            let start = i;
            while i < chars.len() && (chars[i].is_alphanumeric() || chars[i] == '_') {
                i += 1;
                col += 1;
            }
            let cmd: String = chars[start..i].iter().collect();
            let kind = match cmd.as_str() {
                "check" => TokenKind::HashCheck,
                "eval" => TokenKind::HashEval,
                "print" => TokenKind::HashPrint,
                "core" => TokenKind::HashCore,
                _ => {
                    return Err(LexError {
                        msg: format!("unknown command `#{cmd}`"),
                        span,
                    })
                }
            };
            tokens.push(Token { kind, span });
            continue;
        }

        // Multi-char ASCII operators
        if ch == ':' && i + 1 < chars.len() && chars[i + 1] == '=' {
            tokens.push(Token {
                kind: TokenKind::ColonEq,
                span,
            });
            i += 2;
            col += 2;
            continue;
        }
        if ch == '-' && i + 1 < chars.len() && chars[i + 1] == '>' {
            tokens.push(Token {
                kind: TokenKind::Arrow,
                span,
            });
            i += 2;
            col += 2;
            continue;
        }
        if ch == '=' && i + 1 < chars.len() && chars[i + 1] == '>' {
            tokens.push(Token {
                kind: TokenKind::FatArrow,
                span,
            });
            i += 2;
            col += 2;
            continue;
        }
        if ch == '<'
            && i + 2 < chars.len()
            && chars[i + 1] == '-'
            && chars[i + 2] == '>'
        {
            tokens.push(Token {
                kind: TokenKind::Iff,
                span,
            });
            i += 3;
            col += 3;
            continue;
        }
        if ch == '<' && i + 1 < chars.len() && chars[i + 1] == '-' {
            tokens.push(Token {
                kind: TokenKind::LArrow,
                span,
            });
            i += 2;
            col += 2;
            continue;
        }
        if ch == '/' && i + 1 < chars.len() && chars[i + 1] == '\\' {
            tokens.push(Token {
                kind: TokenKind::And,
                span,
            });
            i += 2;
            col += 2;
            continue;
        }
        if ch == '\\' && i + 1 < chars.len() && chars[i + 1] == '/' {
            tokens.push(Token {
                kind: TokenKind::Or,
                span,
            });
            i += 2;
            col += 2;
            continue;
        }
        if ch == '.' && i + 1 < chars.len() && chars[i + 1] == '{' {
            tokens.push(Token {
                kind: TokenKind::DotLBrace,
                span,
            });
            i += 2;
            col += 2;
            continue;
        }
        if ch == '[' && i + 1 < chars.len() && chars[i + 1] == '|' {
            tokens.push(Token {
                kind: TokenKind::LQuot,
                span,
            });
            i += 2;
            col += 2;
            continue;
        }
        if ch == '|' && i + 1 < chars.len() && chars[i + 1] == ']' {
            tokens.push(Token {
                kind: TokenKind::RQuot,
                span,
            });
            i += 2;
            col += 2;
            continue;
        }

        // Single-char symbols (ASCII + Unicode math)
        let single = match ch {
            '(' => Some(TokenKind::LParen),
            ')' => Some(TokenKind::RParen),
            '{' => Some(TokenKind::LBrace),
            '}' => Some(TokenKind::RBrace),
            '[' => Some(TokenKind::LBracket),
            ']' => Some(TokenKind::RBracket),
            '⟨' => Some(TokenKind::LAngle),
            '⟩' => Some(TokenKind::RAngle),
            '⟦' => Some(TokenKind::LQuot),
            '⟧' => Some(TokenKind::RQuot),
            ',' => Some(TokenKind::Comma),
            ':' => Some(TokenKind::Colon),
            ';' => Some(TokenKind::Semi),
            '|' => Some(TokenKind::Pipe),
            '@' => Some(TokenKind::At),
            '.' => Some(TokenKind::Dot),
            '→' => Some(TokenKind::Arrow),
            '←' => Some(TokenKind::LArrow),
            '↔' => Some(TokenKind::Iff),
            '∧' => Some(TokenKind::And),
            '∨' => Some(TokenKind::Or),
            '¬' => Some(TokenKind::Not),
            '×' => Some(TokenKind::Times),
            '~' | '=' => Some(TokenKind::Tilde),
            '+' => Some(TokenKind::Plus),
            '*' => Some(TokenKind::Star),
            '/' => Some(TokenKind::Slash),
            '∀' | 'Π' => Some(TokenKind::Forall),
            'Σ' => Some(TokenKind::Sigma),
            'λ' => Some(TokenKind::Fun),
            '⊤' => Some(TokenKind::UnitS),
            '⊥' => Some(TokenKind::EmptyS),
            _ => None,
        };
        if let Some(kind) = single {
            tokens.push(Token { kind, span });
            i += 1;
            col += 1;
            continue;
        }

        // Numbers
        if ch.is_ascii_digit() {
            let start = i;
            while i < chars.len() && chars[i].is_ascii_digit() {
                i += 1;
                col += 1;
            }
            let s: String = chars[start..i].iter().collect();
            let n = s.parse::<usize>().map_err(|_| LexError {
                msg: format!("invalid integer literal `{s}`"),
                span,
            })?;
            tokens.push(Token {
                kind: TokenKind::Nat(n),
                span,
            });
            continue;
        }

        // Identifiers & keywords (supports unicode letters, digits, `_`, `'`)
        if ch.is_alphabetic() || ch == '_' {
            let start = i;
            while i < chars.len()
                && (chars[i].is_alphanumeric() || chars[i] == '_' || chars[i] == '\'')
            {
                i += 1;
                col += 1;
            }
            let word: String = chars[start..i].iter().collect();
            let kind = match word.as_str() {
                "_" => TokenKind::Underscore,
                "import" => TokenKind::Import,
                "def" => TokenKind::Def,
                "noncomputable" => TokenKind::Noncomputable,
                "theorem" | "lemma" => TokenKind::Theorem,
                "axiom" => TokenKind::Axiom,
                "inductive" => TokenKind::Inductive,
                "structure" => TokenKind::Structure,
                "class" => TokenKind::Class,
                "instance" => TokenKind::Instance,
                "quotient" => TokenKind::Quotient,
                "where" => TokenKind::Where,
                "forall" | "Pi" => TokenKind::Forall,
                "Sigma" => TokenKind::Sigma,
                "fun" => TokenKind::Fun,
                "let" => TokenKind::Let,
                "have" => TokenKind::Have,
                "in" => TokenKind::In,
                "match" => TokenKind::Match,
                "with" => TokenKind::With,
                "by" => TokenKind::By,
                "calc" => TokenKind::Calc,
                "lift" => TokenKind::Lift,
                "using" => TokenKind::Using,
                "SProp" => TokenKind::SProp,
                "Type" => TokenKind::Type,
                "refl" => TokenKind::Refl,
                "subst_s" => TokenKind::SubstS,
                "cast" => TokenKind::Cast,
                "cast_refl" => TokenKind::CastRefl,
                "exfalso" => TokenKind::Exfalso,
                "Quot" => TokenKind::Quot,
                "True" => TokenKind::UnitS,
                "tt" => TokenKind::TtS,
                "False" => TokenKind::EmptyS,
                _ => TokenKind::Ident(word),
            };
            tokens.push(Token { kind, span });
            continue;
        }

        return Err(LexError {
            msg: format!("unexpected character `{ch}`"),
            span,
        });
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        span: Span { line, col },
    });
    Ok(tokens)
}
