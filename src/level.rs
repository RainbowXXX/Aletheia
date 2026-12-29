use std::collections::BTreeMap;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

/// Three-valued algebraic equality decision for universe levels / sorts across all assignments `Param -> Nat`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LevelEq {
    /// Identical under every non-negative assignment to universe parameters.
    Equal,
    /// Strictly distinct under every non-negative assignment to universe parameters.
    Disjoint,
    /// Depends on the concrete instantiation of universe parameters.
    Unknown,
}

/// Universe level expressions: `0`, `u + 1`, `max u v`, or universe parameter `u`.
#[derive(Clone, Debug)]
pub enum Level {
    Zero,
    Succ(Rc<Level>),
    Max(Rc<Level>, Rc<Level>),
    Param(String),
}

impl Level {
    pub fn zero() -> Rc<Self> {
        Rc::new(Level::Zero)
    }

    pub fn one() -> Rc<Self> {
        Self::succ(Self::zero())
    }

    pub fn from_usize(n: usize) -> Rc<Self> {
        let mut l = Self::zero();
        for _ in 0..n {
            l = Self::succ(l);
        }
        l
    }

    pub fn param(name: impl Into<String>) -> Rc<Self> {
        Rc::new(Level::Param(name.into()))
    }

    pub fn succ(l: Rc<Self>) -> Rc<Self> {
        Rc::new(Level::Succ(l))
    }

    pub fn max(a: Rc<Self>, b: Rc<Self>) -> Rc<Self> {
        if a.leq(&b) {
            return b;
        }
        if b.leq(&a) {
            return a;
        }
        Rc::new(Level::Max(a, b)).normalize()
    }

    /// Canonical decomposition: `max(const_part, param_i + offset_i, ...)`.
    pub fn decompose(&self) -> (usize, BTreeMap<String, usize>) {
        let mut const_val = 0usize;
        let mut params = BTreeMap::new();
        self.collect(0, &mut const_val, &mut params);
        (const_val, params)
    }

    fn collect(&self, offset: usize, const_val: &mut usize, params: &mut BTreeMap<String, usize>) {
        match self {
            Level::Zero => {
                if offset > *const_val {
                    *const_val = offset;
                }
            }
            Level::Succ(inner) => inner.collect(offset + 1, const_val, params),
            Level::Max(a, b) => {
                a.collect(offset, const_val, params);
                b.collect(offset, const_val, params);
            }
            Level::Param(name) => {
                let entry = params.entry(name.clone()).or_insert(0);
                if offset > *entry {
                    *entry = offset;
                }
            }
        }
    }

    pub fn normalize(&self) -> Rc<Self> {
        let (c, params) = self.decompose();
        let mut terms: Vec<Rc<Self>> = Vec::new();
        // Constant term is redundant if some param has offset >= c.
        let max_param_offset = params.values().copied().max().unwrap_or(0);
        if c > max_param_offset || params.is_empty() {
            terms.push(Self::from_usize(c));
        }
        for (p, off) in params {
            let mut t = Self::param(p);
            for _ in 0..off {
                t = Self::succ(t);
            }
            terms.push(t);
        }
        let mut iter = terms.into_iter();
        let first = iter.next().unwrap_or_else(Self::zero);
        iter.fold(first, |acc, t| Rc::new(Level::Max(acc, t)))
    }

    /// Exact algebraic comparison: `self <= other` under all non-negative assignments to params.
    pub fn leq(&self, other: &Self) -> bool {
        let (c1, p1) = self.decompose();
        let (c2, p2) = other.decompose();
        let min_other = p2.values().copied().fold(c2, usize::max);
        if c1 > min_other {
            return false;
        }
        for (name, off1) in &p1 {
            match p2.get(name) {
                Some(off2) if off1 <= off2 => {}
                _ => return false,
            }
        }
        true
    }

    /// Canonical decomposition eliminating redundant constant terms:
    /// `canonical_decompose(a) == canonical_decompose(b)` iff `a == b` under all `Param -> Nat` assignments.
    pub fn canonical_decompose(&self) -> (usize, BTreeMap<String, usize>) {
        let (c, params) = self.decompose();
        let max_param_offset = params.values().copied().max().unwrap_or(0);
        let effective_c = if params.is_empty() || c > max_param_offset {
            c
        } else {
            0
        };
        (effective_c, params)
    }

    /// Sound three-valued equality decision under all `Param -> Nat` assignments:
    /// - `Equal`: `self == other` for every assignment (`self <= other && other <= self`).
    /// - `Disjoint`: `self != other` for every assignment (proven via `self + 1 <= other` or `other + 1 <= self`).
    /// - `Unknown`: equality depends on how universe parameters are instantiated.
    pub fn decide_eq(a: &Rc<Self>, b: &Rc<Self>) -> LevelEq {
        if a == b {
            return LevelEq::Equal;
        }
        if Self::succ(a.clone()).leq(b) || Self::succ(b.clone()).leq(a) {
            return LevelEq::Disjoint;
        }
        LevelEq::Unknown
    }

    pub fn subst(&self, env: &BTreeMap<String, Rc<Level>>) -> Rc<Self> {
        match self {
            Level::Zero => Self::zero(),
            Level::Succ(l) => Self::succ(l.subst(env)),
            Level::Max(a, b) => Self::max(a.subst(env), b.subst(env)),
            Level::Param(name) => env
                .get(name)
                .cloned()
                .unwrap_or_else(|| Self::param(name.clone())),
        }
    }

    /// Collect all universe parameter names referenced in this level expression.
    pub fn collect_params(&self, out: &mut Vec<String>) {
        match self {
            Level::Zero => {}
            Level::Succ(l) => l.collect_params(out),
            Level::Max(a, b) => {
                a.collect_params(out);
                b.collect_params(out);
            }
            Level::Param(name) => out.push(name.clone()),
        }
    }
}

impl PartialEq for Level {
    fn eq(&self, other: &Self) -> bool {
        self.leq(other) && other.leq(self)
    }
}

impl Eq for Level {}

impl Hash for Level {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let (c, params) = self.canonical_decompose();
        c.hash(state);
        params.hash(state);
    }
}

impl fmt::Display for Level {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (c, params) = self.decompose();
        let max_param_offset = params.values().copied().max().unwrap_or(0);
        let mut parts = Vec::new();
        if c > max_param_offset || params.is_empty() {
            parts.push(c.to_string());
        }
        for (p, off) in params {
            if off == 0 {
                parts.push(p);
            } else {
                parts.push(format!("{p}+{off}"));
            }
        }
        if parts.len() == 1 {
            write!(f, "{}", parts[0])
        } else {
            write!(f, "max({})", parts.join(", "))
        }
    }
}

/// Sorts of Aletheia:
/// - `SProp`: Impredicative, definitionally proof-irrelevant strict propositions.
/// - `Type(u)`: Predicative, cumulative universe hierarchy of mathematical & computational types.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Sort {
    SProp,
    Type(Rc<Level>),
}

impl Sort {
    pub fn type0() -> Self {
        Sort::Type(Level::zero())
    }

    pub fn type_u(u: Rc<Level>) -> Self {
        Sort::Type(u)
    }

    pub fn is_sprop(&self) -> bool {
        matches!(self, Sort::SProp)
    }

    /// Sort of a sort itself:
    /// `SProp : Type 0`, `Type u : Type (u + 1)`.
    pub fn sort_of(&self) -> Sort {
        match self {
            Sort::SProp => Sort::Type(Level::zero()),
            Sort::Type(u) => Sort::Type(Level::succ(u.clone())),
        }
    }

    /// Cumulativity relation: `SProp` is isolated; `Type u <= Type v` iff `u <= v`.
    pub fn leq(&self, other: &Sort) -> bool {
        match (self, other) {
            (Sort::SProp, Sort::SProp) => true,
            (Sort::Type(u), Sort::Type(v)) => u.leq(v),
            _ => false,
        }
    }

    /// Sort rule for `Π (x : A), B`:
    /// - `(_, SProp) => SProp` (impredicative strict propositions)
    /// - `(SProp, Type v) => Type v` (proof preconditions erased)
    /// - `(Type u, Type v) => Type (max u v)`
    pub fn pi_sort(dom: &Sort, cod: &Sort) -> Sort {
        match (dom, cod) {
            (_, Sort::SProp) => Sort::SProp,
            (Sort::SProp, Sort::Type(v)) => Sort::Type(v.clone()),
            (Sort::Type(u), Sort::Type(v)) => Sort::Type(Level::max(u.clone(), v.clone())),
        }
    }

    /// Sort rule for `Σ (x : A), B`:
    /// - `(SProp, SProp) => SProp` (strict conjunction)
    /// - `(Type u, SProp) => Type u` (subset type `{x : A // P x}`)
    /// - `(SProp, Type v) => Type v`
    /// - `(Type u, Type v) => Type (max u v)`
    pub fn sigma_sort(fst: &Sort, snd: &Sort) -> Sort {
        match (fst, snd) {
            (Sort::SProp, Sort::SProp) => Sort::SProp,
            (Sort::Type(u), Sort::SProp) => Sort::Type(u.clone()),
            (Sort::SProp, Sort::Type(v)) => Sort::Type(v.clone()),
            (Sort::Type(u), Sort::Type(v)) => Sort::Type(Level::max(u.clone(), v.clone())),
        }
    }

    /// Sound three-valued equality decision for sorts under all universe parameter assignments.
    pub fn decide_eq(&self, other: &Sort) -> LevelEq {
        match (self, other) {
            (Sort::SProp, Sort::SProp) => LevelEq::Equal,
            (Sort::SProp, Sort::Type(_)) | (Sort::Type(_), Sort::SProp) => LevelEq::Disjoint,
            (Sort::Type(u), Sort::Type(v)) => Level::decide_eq(u, v),
        }
    }

    pub fn subst(&self, env: &BTreeMap<String, Rc<Level>>) -> Sort {
        match self {
            Sort::SProp => Sort::SProp,
            Sort::Type(u) => Sort::Type(u.subst(env)),
        }
    }

    pub fn collect_params(&self, out: &mut Vec<String>) {
        if let Sort::Type(u) = self {
            u.collect_params(out);
        }
    }
}

impl fmt::Display for Sort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Sort::SProp => write!(f, "SProp"),
            Sort::Type(u) if **u == *Level::zero() => write!(f, "Type"),
            Sort::Type(u) => write!(f, "Type {u}"),
        }
    }
}
