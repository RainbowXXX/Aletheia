use std::fmt;

/// Three-valued algebraic equality decision for universe levels / sorts
/// across all `String -> usize` assignments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LevelEq {
    Equal,
    Disjoint,
    Unknown,
}

/// Universe level expressions: `0`, `l + 1`, `max(a, b)`, or universe parameter `u`.
/// `PartialEq`/`Eq` is exact syntactic AST equality (matching Lean `DecidableEq Level`);
/// semantic algebraic equality is `Level::eqv`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Level {
    Zero,
    Succ(Box<Level>),
    Max(Box<Level>, Box<Level>),
    Param(String),
}

impl Level {
    pub fn zero() -> Self {
        Self::Zero
    }

    pub fn succ(l: Level) -> Self {
        Self::Succ(Box::new(l))
    }

    pub fn max(a: Level, b: Level) -> Self {
        Self::Max(Box::new(a), Box::new(b))
    }

    pub fn param(name: impl Into<String>) -> Self {
        Self::Param(name.into())
    }

    /// Sorted association-list insertion keeping the maximum offset for each parameter.
    fn insert_max(k: &str, v: usize, list: &mut Vec<(String, usize)>) {
        let mut idx = 0;
        while idx < list.len() {
            if let Some((k_cur, v_cur)) = list.get_mut(idx) {
                if k == k_cur.as_str() {
                    if v > *v_cur {
                        *v_cur = v;
                    }
                    return;
                } else if k < k_cur.as_str() {
                    list.insert(idx, (k.to_string(), v));
                    return;
                }
            }
            idx += 1;
        }
        list.push((k.to_string(), v));
    }

    fn lookup_opt(k: &str, list: &[(String, usize)]) -> Option<usize> {
        for (k_cur, v_cur) in list {
            if k == k_cur.as_str() {
                return Some(*v_cur);
            }
        }
        None
    }

    fn collect(&self, offset: usize, acc_const: &mut usize, acc_params: &mut Vec<(String, usize)>) {
        match self {
            Level::Zero => {
                if offset > *acc_const {
                    *acc_const = offset;
                }
            }
            Level::Succ(l) => l.collect(offset.saturating_add(1), acc_const, acc_params),
            Level::Max(a, b) => {
                a.collect(offset, acc_const, acc_params);
                b.collect(offset, acc_const, acc_params);
            }
            Level::Param(name) => Self::insert_max(name, offset, acc_params),
        }
    }

    /// Decompose a level into `max(const_part, { p_i + off_i })`.
    pub fn decompose(&self) -> (usize, Vec<(String, usize)>) {
        let mut c = 0;
        let mut ps = Vec::new();
        self.collect(0, &mut c, &mut ps);
        (c, ps)
    }

    /// Canonical decomposition eliminating redundant constant terms.
    pub fn canonical_decompose(&self) -> (usize, Vec<(String, usize)>) {
        let (c, ps) = self.decompose();
        let max_off = ps.iter().fold(0usize, |acc, (_, off)| acc.max(*off));
        let eff_c = if ps.is_empty() || c > max_off { c } else { 0 };
        (eff_c, ps)
    }

    /// Exact algebraic order: `self <= other` under every assignment `sigma : String -> Nat`.
    pub fn leq(&self, other: &Level) -> bool {
        let (c1, p1) = self.decompose();
        let (c2, p2) = other.decompose();
        let min_other = p2.iter().fold(c2, |acc, (_, off)| acc.max(*off));
        if c1 > min_other {
            return false;
        }
        p1.iter().all(|(name, off1)| match Self::lookup_opt(name, &p2) {
            Some(off2) => *off1 <= off2,
            None => false,
        })
    }

    /// Algebraic equality: `self == other` iff `self <= other && other <= self`.
    pub fn eqv(&self, other: &Level) -> bool {
        self.leq(other) && other.leq(self)
    }

    /// Sound three-valued equality decision across all `String -> Nat` assignments.
    pub fn decide_eq(&self, other: &Level) -> LevelEq {
        if self.eqv(other) {
            LevelEq::Equal
        } else if Level::succ(self.clone()).leq(other) || Level::succ(other.clone()).leq(self) {
            LevelEq::Disjoint
        } else {
            LevelEq::Unknown
        }
    }

    pub fn from_nat(n: usize) -> Level {
        let mut acc = Level::Zero;
        let mut i = 0;
        while i < n {
            acc = Level::succ(acc);
            i += 1;
        }
        acc
    }

    fn add_succ(k: usize, mut t: Level) -> Level {
        let mut i = 0;
        while i < k {
            t = Level::succ(t);
            i += 1;
        }
        t
    }

    pub fn normalize(&self) -> Level {
        let (c, ps) = self.decompose();
        let max_off = ps.iter().fold(0usize, |acc, (_, off)| acc.max(*off));
        let mut terms: Vec<Level> = Vec::new();
        if c > max_off || ps.is_empty() {
            terms.push(Self::from_nat(c));
        }
        for (p, off) in ps {
            terms.push(Self::add_succ(off, Level::Param(p)));
        }
        let mut iter = terms.into_iter();
        match iter.next() {
            None => Level::Zero,
            Some(first) => iter.fold(first, Level::max),
        }
    }

    pub fn mk_max(a: Level, b: Level) -> Level {
        if a.leq(&b) {
            b
        } else if b.leq(&a) {
            a
        } else {
            Level::max(a, b).normalize()
        }
    }

    pub fn subst(&self, env: &[(String, Level)]) -> Level {
        match self {
            Level::Zero => Level::Zero,
            Level::Succ(l) => Level::succ(l.subst(env)),
            Level::Max(a, b) => Level::mk_max(a.subst(env), b.subst(env)),
            Level::Param(u) => {
                for (k, l) in env {
                    if k == u {
                        return l.clone();
                    }
                }
                Level::Param(u.clone())
            }
        }
    }

    pub fn collect_params(&self, out: &mut Vec<String>) {
        match self {
            Level::Zero => {}
            Level::Succ(l) => l.collect_params(out),
            Level::Max(a, b) => {
                a.collect_params(out);
                b.collect_params(out);
            }
            Level::Param(u) => out.push(u.clone()),
        }
    }
}

impl fmt::Display for Level {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (c, ps) = self.decompose();
        let max_off = ps.iter().fold(0usize, |acc, (_, off)| acc.max(*off));
        let mut parts: Vec<String> = Vec::new();
        if c > max_off || ps.is_empty() {
            parts.push(c.to_string());
        }
        for (p, off) in ps {
            if off == 0 {
                parts.push(p);
            } else {
                parts.push(format!("{p}+{off}"));
            }
        }
        if parts.len() == 1
            && let Some(single) = parts.first()
        {
            return f.write_str(single);
        }
        write!(f, "max({})", parts.join(", "))
    }
}

/// Sorts of Aletheia-Reset: strict proof-irrelevant `SProp` and non-cumulative predicative `Type l`
/// (cross-level lifting uses explicit `ULift`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum USort {
    SProp,
    Type(Level),
}

impl USort {
    pub fn type0() -> Self {
        Self::Type(Level::Zero)
    }

    pub fn is_sprop(&self) -> bool {
        matches!(self, USort::SProp)
    }

    pub fn eqv(&self, other: &USort) -> bool {
        match (self, other) {
            (USort::SProp, USort::SProp) => true,
            (USort::Type(u), USort::Type(v)) => u.eqv(v),
            _ => false,
        }
    }

    pub fn sort_of(&self) -> USort {
        match self {
            USort::SProp => USort::Type(Level::Zero),
            USort::Type(u) => USort::Type(Level::succ(u.clone())),
        }
    }

    pub fn leq(&self, other: &USort) -> bool {
        match (self, other) {
            (USort::SProp, USort::SProp) => true,
            (USort::Type(u), USort::Type(v)) => u.leq(v),
            _ => false,
        }
    }

    pub fn pi_sort(dom: &USort, cod: &USort) -> USort {
        match (dom, cod) {
            (_, USort::SProp) => USort::SProp,
            (USort::SProp, USort::Type(v)) => USort::Type(v.clone()),
            (USort::Type(u), USort::Type(v)) => USort::Type(Level::mk_max(u.clone(), v.clone())),
        }
    }

    pub fn sigma_sort(fst: &USort, snd: &USort) -> USort {
        match (fst, snd) {
            (USort::SProp, USort::SProp) => USort::SProp,
            (USort::Type(u), USort::SProp) => USort::Type(u.clone()),
            (USort::SProp, USort::Type(v)) => USort::Type(v.clone()),
            (USort::Type(u), USort::Type(v)) => USort::Type(Level::mk_max(u.clone(), v.clone())),
        }
    }

    pub fn decide_eq(&self, other: &USort) -> LevelEq {
        match (self, other) {
            (USort::SProp, USort::SProp) => LevelEq::Equal,
            (USort::SProp, USort::Type(_)) => LevelEq::Disjoint,
            (USort::Type(_), USort::SProp) => LevelEq::Disjoint,
            (USort::Type(u), USort::Type(v)) => u.decide_eq(v),
        }
    }

    pub fn subst(&self, env: &[(String, Level)]) -> USort {
        match self {
            USort::SProp => USort::SProp,
            USort::Type(u) => USort::Type(u.subst(env)),
        }
    }

    pub fn collect_params(&self, out: &mut Vec<String>) {
        if let USort::Type(u) = self {
            u.collect_params(out);
        }
    }
}

impl fmt::Display for USort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            USort::SProp => f.write_str("SProp"),
            USort::Type(u) => {
                if u.eqv(&Level::Zero) {
                    f.write_str("Type")
                } else {
                    write!(f, "Type {u}")
                }
            }
        }
    }
}
