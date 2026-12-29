# Aletheia Core Type Theory Specification (TCB Freeze Candidate)

This document defines the exact formal rules of **Aletheia**'s Trusted Computing Base (TCB), independent of the Rust implementation. Every `match` arm in the 4 TCB files corresponds 1-to-1 to a numbered rule below.

## 0. Trusted Computing Base (TCB) Boundary

| File | Role | Properties |
|---|---|---|
| `src/level.rs` | Universe level algebra (`≤`, `=`, 3-valued `decide_eq`, canonical `Hash`) & sorts (`SProp`, `Type u`) | Pure, total, zero-panic |
| `src/core.rs` | Core syntax (`Term`), unified `map_term`/`visit_term`, `InductiveDecl`, append-only `Environment` | Deterministic `BTreeMap`, zero-panic |
| `src/nbe.rs` | Fuel-bounded NbE evaluator, OTT `ObsEq` & `Cast`, `transport_val`, quotation, type-directed conversion | Explicit `Fuel` budget, zero-panic, zero `HashMap`/`unsafe` |
| `src/kernel.rs` | Bidirectional typechecker (`synth`/`check`), strict positivity checker, atomic `add_*_with_fuel` | Explicit `Fuel` budget, atomic rollback, zero-panic |

Everything else (`lexer.rs`, `parser.rs`, `surface.rs`, `elab.rs`, `tactic.rs`, `pretty.rs`, `nbe_helpers.rs`, `main.rs`) is **outside the TCB** and can only produce `Term`s verified by `kernel`.

---

## 1. Universe Levels & Sorts (`src/level.rs`)

### 1.1 Syntax
$$\ell ::= 0 \mid \ell + 1 \mid \max(\ell_1, \ell_2) \mid u \qquad (u \in \mathcal{U}_{\text{param}})$$
$$s ::= \mathsf{SProp} \mid \mathsf{Type}_\ell$$

### 1.2 Algebraic Semantics (over all assignments $\sigma : \mathcal{U}_{\text{param}} \to \mathbb{N}$)
Every level $\ell$ canonically decomposes into $\max(c, \{ u_i + k_i \})$ (dropping $c$ when $\exists i, k_i \ge c$).

- **Order (`Level::leq`)**: $\ell_1 \le \ell_2 \iff \forall \sigma,\ \ell_1[\sigma] \le \ell_2[\sigma]$.
- **Equality (`Level::eq`)**: $\ell_1 = \ell_2 \iff \ell_1 \le \ell_2 \land \ell_2 \le \ell_1$.
- **Three-Valued Equality (`Level::decide_eq`)** — critical for Universe Substitution Lemma:
  $$\mathsf{decide\_eq}(\ell_1, \ell_2) = \begin{cases} \mathsf{Equal} & \text{if } \ell_1 = \ell_2 \\ \mathsf{Disjoint} & \text{if } \ell_1 + 1 \le \ell_2 \lor \ell_2 + 1 \le \ell_1 \\ \mathsf{Unknown} & \text{otherwise} \end{cases}$$
- **Sort Rules**:
  - $\mathsf{sort\_of}(\mathsf{SProp}) = \mathsf{Type}_0$, $\quad \mathsf{sort\_of}(\mathsf{Type}_\ell) = \mathsf{Type}_{\ell+1}$.
  - **Cumulativity (`Sort::leq`)**: $\mathsf{SProp} \le \mathsf{SProp}$, $\quad \mathsf{Type}_{\ell_1} \le \mathsf{Type}_{\ell_2} \iff \ell_1 \le \ell_2$ ($\mathsf{SProp}$ and $\mathsf{Type}_\ell$ are strictly disjoint!).
  - **Impredicative $\Pi$-sort (`Sort::pi_sort`)**:
    $$\Pi(\_, \mathsf{SProp}) = \mathsf{SProp}, \quad \Pi(\mathsf{SProp}, \mathsf{Type}_v) = \mathsf{Type}_v, \quad \Pi(\mathsf{Type}_u, \mathsf{Type}_v) = \mathsf{Type}_{\max(u,v)}$$
  - **$\Sigma$-sort (`Sort::sigma_sort`)**:
    $$\Sigma(\mathsf{SProp}, \mathsf{SProp}) = \mathsf{SProp}, \quad \Sigma(\mathsf{Type}_u, \mathsf{SProp}) = \mathsf{Type}_u, \quad \Sigma(\mathsf{SProp}, \mathsf{Type}_v) = \mathsf{Type}_v, \quad \Sigma(\mathsf{Type}_u, \mathsf{Type}_v) = \mathsf{Type}_{\max(u,v)}$$

---

## 2. Core Syntax (`src/core.rs`)

```text
t, A, B ::= x                         (de Bruijn index)
          | c.{ℓ...}                  (global constant: def / axiom / ind / ctor)
          | s                         (SProp | Type ℓ)
          | Π_{s₁,s₂} (x : A), B      | λ (x : A), t       | t₁ t₂
          | Σ_{s₁,s₂} (x : A), B      | ⟨t₁, t₂⟩_Σ         | t.1 | t.2
          | ⊤_s | tt_s | ⊥_s          | exfalso A p
          | a ~_{s}[A] b              | refl_{s} A a       | subst_s_{s} A P a b e p
          | cast_{ℓ} A B e a          | cast_refl_{ℓ} A e a
          | Quot_{ℓ} A R eqv          | ⟦a⟧_{ℓ,A,R,eqv}    | Quot.rec_{ℓ,s} A R eqv P f resp q
          | Ind.rec_{I.{ℓ...}, s} ps P bs scrut
```

---

## 3. Judgments

We track five judgments parameterized by a verified global signature $\Sigma$ (append-only, unique names, closed universe params):

1. $\vdash_{\Sigma} \Gamma\ \mathrm{ctx}$ — Well-formed local context.
2. $\Gamma \vdash_{\Sigma} A : s$ — Type formation (`kernel::check_type`).
3. $\Gamma \vdash_{\Sigma} t : A$ — Bidirectional typing (`kernel::synth` / `kernel::check`).
4. $\Gamma \vdash_{\Sigma} t \rightsquigarrow v$ — Structural OTT NbE evaluation (`nbe::eval_with_fuel`).
5. $\Gamma \vdash_{\Sigma} t_1 \equiv t_2 : A$ and $\Gamma \vdash_{\Sigma} A \le B$ — Type-directed conversion & cumulativity (`nbe::conv_typed_with_fuel` / `nbe::conv_subtype_with_fuel`).

---

## 4. Typing Rules (`src/kernel.rs`)

### 4.1 Structural & Core Dependent Types
- **[T-Var]**: $\frac{(x : A) \in \Gamma}{\Gamma \vdash x : A}$
- **[T-Const]**: $\frac{(c.\{\vec{u}\} : A) \in \Sigma \quad |\vec{\ell}| = |\vec{u}|}{\Gamma \vdash c.\{\vec{\ell}\} : A[\vec{\ell}/\vec{u}]}$
- **[T-Sort]**: $\frac{}{\Gamma \vdash s : \mathsf{sort\_of}(s)}$
- **[T-Pi]**: $\frac{\Gamma \vdash A : s_1' \quad s_1' \le s_1 \quad \Gamma, x:A \vdash B : s_2' \quad s_2' \le s_2}{\Gamma \vdash \Pi_{s_1,s_2}(x:A), B : \Pi(s_1, s_2)}$
- **[T-Lam]**: $\frac{\Gamma \vdash A : s_1 \quad \Gamma, x:A \vdash t : B \quad \Gamma, x:A \vdash B : s_2}{\Gamma \vdash \lambda(x:A), t : \Pi_{s_1,s_2}(x:A), B}$
- **[T-App]**: $\frac{\Gamma \vdash f : \Pi_{s_1,s_2}(x:A), B \quad \Gamma \vdash a : A}{\Gamma \vdash f\ a : B[a/x]}$
- **[T-Sigma / T-Pair / T-Fst / T-Snd]**: Standard dependent pair formation, annotated introduction, and projections.
- **[T-Conv]**: $\frac{\Gamma \vdash t : A \quad \Gamma \vdash A \le B}{\Gamma \vdash t : B}$

### 4.2 Strict Propositions (`SProp`)
- **[T-UnitS / T-TtS / T-EmptyS]**: $\Gamma \vdash \top_s : \mathsf{SProp}$, $\Gamma \vdash \mathsf{tt}_s : \top_s$, $\Gamma \vdash \bot_s : \mathsf{SProp}$.
- **[T-Exfalso]**: $\frac{\Gamma \vdash A : s \quad \Gamma \vdash p : \bot_s}{\Gamma \vdash \mathsf{exfalso}\ A\ p : A}$ (large elimination allowed from empty `SProp`!).

### 4.3 Observational Equality & Coercion (OTT)
- **[T-ObsEq]**: $\frac{\Gamma \vdash A : s' \quad s' \le s \quad \Gamma \vdash a : A \quad \Gamma \vdash b : A}{\Gamma \vdash (a \sim_s[A] b) : \mathsf{SProp}}$
- **[T-Refl]**: $\frac{\Gamma \vdash A : s' \quad s' \le s \quad \Gamma \vdash a : A}{\Gamma \vdash \mathsf{refl}_s\ A\ a : (a \sim_s[A] a)}$
- **[T-SubstS]**: $\frac{\Gamma \vdash A : s' \quad s' \le s \quad \Gamma \vdash a, b : A \quad \Gamma \vdash P : A \to \mathsf{SProp} \quad \Gamma \vdash e : (a \sim_s[A] b) \quad \Gamma \vdash p : P\ a}{\Gamma \vdash \mathsf{subst\_s}_s\ A\ P\ a\ b\ e\ p : P\ b}$
- **[T-Cast]**: $\frac{\Gamma \vdash A : s_A \quad \Gamma \vdash B : s_B \quad s_A, s_B \le \mathsf{Type}_\ell \quad \Gamma \vdash e : (A \sim_{\mathsf{Type}_{\ell+1}}[\mathsf{Type}_\ell] B) \quad \Gamma \vdash a : A}{\Gamma \vdash \mathsf{cast}_\ell\ A\ B\ e\ a : B}$
- **[T-CastRefl]**: $\frac{\Gamma \vdash A : s_A \quad s_A \le \mathsf{Type}_\ell \quad \Gamma \vdash e : (A \sim [\mathsf{Type}_\ell] A) \quad \Gamma \vdash a : A}{\Gamma \vdash \mathsf{cast\_refl}_\ell\ A\ e\ a : (\mathsf{cast}_\ell\ A\ A\ e\ a \sim_{\mathsf{Type}_\ell}[A] a)}$

### 4.4 Native Quotients
Let $\mathsf{IsEquiv}_\ell(A, R) \in \mathsf{SProp}$ encode reflexivity, symmetry, and transitivity of $R : A \to A \to \mathsf{SProp}$.
- **[T-Quot]**: $\frac{\Gamma \vdash A : s_A \quad s_A \le \mathsf{Type}_\ell \quad \Gamma \vdash R : A \to A \to \mathsf{SProp} \quad \Gamma \vdash \mathit{eqv} : \mathsf{IsEquiv}_\ell(A, R)}{\Gamma \vdash \mathsf{Quot}_\ell\ A\ R\ \mathit{eqv} : \mathsf{Type}_\ell}$
- **[T-QuotMk]**: $\frac{\Gamma \vdash \mathsf{Quot}_\ell\ A\ R\ \mathit{eqv} : \mathsf{Type}_\ell \quad \Gamma \vdash a : A}{\Gamma \vdash \llbracket a \rrbracket : \mathsf{Quot}_\ell\ A\ R\ \mathit{eqv}}$
- **[T-QuotRec]**:
  Given $Q = \mathsf{Quot}_\ell\ A\ R\ \mathit{eqv}$, motive $P : Q \to s_P$, branch $f : \Pi(a:A), P\ \llbracket a \rrbracket$, and respectfulness proof $\mathit{resp}$:
  - if $s_P = \mathsf{SProp}$: $\mathit{resp} : \forall a\ b\ (r : R\ a\ b), \top_s$ (trivially inhabited by proof irrelevance);
  - if $s_P = \mathsf{Type}_v$: $\mathit{resp} : \forall a\ b\ (r : R\ a\ b), \mathsf{cast}_v\ (P\ \llbracket a \rrbracket)\ (P\ \llbracket b \rrbracket)\ (\mathsf{cong}\ P\ r)\ (f\ a) \sim[P\ \llbracket b \rrbracket] f\ b$;
  then $\Gamma \vdash \mathsf{Quot.rec}\ P\ f\ \mathit{resp}\ q : P\ q$.

### 4.5 Strictly Positive Higher-Order Inductives (`W`-types)
An inductive $I.\{\vec{u}\}(\vec{p}) : s_I$ with constructors $C_i(\vec{f})$ is accepted atomically iff:
1. All universe params are unique and every term/sort in $\vec{p}, s_I, \vec{f}$ is closed over $\vec{u}$.
2. **Predicativity**: if $s_I = \mathsf{Type}_u$, every computational field sort $\mathsf{Type}_v$ satisfies $v \le u$ (impredicative only when $s_I = \mathsf{SProp}$).
3. **Strict Positivity & Uniformity**: every field type either does not mention $I$ (`NonRec`), or has shape $\Pi(\vec{z} : \vec{D}), I.\{\vec{u}\}\ \vec{p}$ (`Rec(doms)`) where $I$ does not occur in $\vec{D}$ and $\vec{u}, \vec{p}$ match uniformly.
4. **SProp Elimination Restriction (`IndRec`)**: if $s_I = \mathsf{SProp}$ and $I$ has $\ge 1$ constructor, then the eliminator motive sort $s_P$ MUST be $\mathsf{SProp}$ (0-constructor empty `SProp` allows large elimination).

---

## 5. Reduction Rules (`src/nbe.rs`)

### 5.1 Unified OTT Transport (`transport_val`)
$$\mathsf{transport}(s, A, B, e, x) = \begin{cases} e.1\ x & \text{if } s = \mathsf{SProp} \\ \mathsf{cast}_u\ A\ B\ e\ x & \text{if } s = \mathsf{Type}_u \end{cases}$$

### 5.2 Structural Observational Equality (`eval_obs_eq_with_fuel` / `eval_obs_eq_type`)
1. **[Eq-SProp-Elem]**: $a \sim_{\mathsf{SProp}}[P] b \rightsquigarrow \top_s$.
2. **[Eq-PropExt]**: $P \sim[\mathsf{SProp}] Q \rightsquigarrow (P \to Q) \land_s (Q \to P)$.
3. **[Eq-FunExt]**: $f \sim[\Pi(x:A), B] g \rightsquigarrow \forall(x:A), f\ x \sim[B\ x] g\ x$.
4. **[Eq-Sigma]**: $p \sim[\Sigma(x:A), B] q \rightsquigarrow \Sigma(e : p.1 \sim[A] q.1), \mathsf{cast}(B\ p.1, B\ q.1, \mathsf{cong}\ B\ e, p.2) \sim[B\ q.1] q.2$ (or $\top_s$ if $B : \mathsf{SProp}$).
5. **[Eq-Quot]**: $\llbracket a \rrbracket \sim[\mathsf{Quot}\ A\ R] \llbracket b \rrbracket \rightsquigarrow R\ a\ b$.
6. **[Eq-Ctor]**: $C_i(\vec{a}) \sim[I\ \vec{p}] C_j(\vec{b}) \rightsquigarrow \bot_s$ if $i \neq j$; else telescope equality on $(\vec{a}, \vec{b})$ (or $\top_s$ if 0 fields).
7. **[Eq-Type-Sort]**: $s_1 \sim[\mathsf{Type}_\ell] s_2 \rightsquigarrow \top_s$ if $\mathsf{decide\_eq}(s_1, s_2) = \mathsf{Equal}$; $\bot_s$ if $\mathsf{Disjoint}$; **neutral** if $\mathsf{Unknown}$.
8. **[Eq-Type-Pi]**: $(\Pi_{s_1,s_2} A_1\ B_1) \sim (\Pi_{s_1',s_2'} A_2\ B_2) \rightsquigarrow \bot_s$ if sorts disagree on `SProp`/`Type`; else with $s_d = s_1 \sqcup s_1', s_c = s_2 \sqcup s_2'$:
   $$\Sigma(e_A : A_2 \sim[s_d] A_1),\ \forall(x' : A_2),\ B_1(\mathsf{transport}(s_d, A_2, A_1, e_A, x')) \sim[s_c] B_2\ x'$$
9. **[Eq-Type-Sigma]**: Symmetric covariant rule using $\mathsf{transport}(s_1 \sqcup s_1', A_1, A_2, e_A, x)$.
10. **[Eq-Type-Quot]**: $\Sigma(e_A : A_1 \sim A_2),\ \forall(x\ y : A_1),\ R_1\ x\ y \sim[\mathsf{SProp}] R_2(\mathsf{cast}\ e_A\ x)(\mathsf{cast}\ e_A\ y)$.
11. **[Eq-Type-Ind]**: $I_1.\{\vec{\ell}_1\}\ \vec{p}_1 \sim I_2.\{\vec{\ell}_2\}\ \vec{p}_2$:
    - $\bot_s$ if $I_1 \neq I_2$, arities differ, or any $\mathsf{decide\_eq}(\ell_{1,k}, \ell_{2,k}) = \mathsf{Disjoint}$;
    - **neutral** if any $\mathsf{decide\_eq}(\ell_{1,k}, \ell_{2,k}) = \mathsf{Unknown}$;
    - telescope equality on $(\vec{p}_1, \vec{p}_2)$ (or $\top_s$ if 0 params) when all levels are $\mathsf{Equal}$.
12. **[Eq-Type-Disjoint]**: Any two distinct canonical type formers reduce to $\bot_s$; any neutral side stays neutral.

### 5.3 Type-Directed Coercion (`eval_cast_with_fuel`)
Never inspects the proof $e$:
1. **[Cast-Sort]**: $\mathsf{cast}\ s\ s\ e\ v \rightsquigarrow v$ (when $s_1 = s_2$).
2. **[Cast-Ind-0]**: $\mathsf{cast}\ (I.\{\vec{\ell}\})\ (I.\{\vec{\ell}\})\ e\ v \rightsquigarrow v$ (parameterless, identical levels).
3. **[Cast-Ind-Ctor]**: $\mathsf{cast}\ (I.\{\vec{\ell}\}\ \vec{p}_1)\ (I.\{\vec{\ell}\}\ \vec{p}_2)\ e\ (C_i\ \vec{p}_1\ \vec{f}) \rightsquigarrow C_i\ \vec{p}_2\ \vec{f}'$, transporting each field via `transport_val` along a genuine `SubstS` congruence proof built over the packed parameter+field Sigma telescope.
4. **[Cast-Pi]**: $\mathsf{cast}\ (\Pi_{s_1, \mathsf{Type}} A_1\ B_1)\ (\Pi_{s_2, \mathsf{Type}} A_2\ B_2)\ e\ f \rightsquigarrow \lambda(x' : A_2),\ \mathsf{cast}(B_1\ x, B_2\ x', e.2\ x', f\ x)$ where $x = \mathsf{transport}(s_1 \sqcup s_2, A_2, A_1, e.1, x')$.
5. **[Cast-Sigma]**: $\mathsf{cast}\ (\Sigma A_1\ B_1)\ (\Sigma A_2\ B_2)\ e\ p \rightsquigarrow \langle p_1', p_2' \rangle$ where $p_1' = \mathsf{transport}(s_1 \sqcup s_1', A_1, A_2, e.1, p.1)$ and $p_2' = \mathsf{transport}(s_2 \sqcup s_2', B_1\ p.1, B_2\ p_1', e.2\ p.1, p.2)$.
6. **[Cast-Quot]**: $\mathsf{cast}\ (\mathsf{Quot}\ A_1\ R_1)\ (\mathsf{Quot}\ A_2\ R_2)\ e\ \llbracket a \rrbracket \rightsquigarrow \llbracket \mathsf{cast}\ A_1\ A_2\ e.1\ a \rrbracket$.
7. **[Cast-Neutral]**: Otherwise remains neutral `Neutral::Cast`.

### 5.4 Eliminator Computation
- **[Beta-QuotRec]**: $\mathsf{Quot.rec}\ P\ f\ \mathit{resp}\ \llbracket a \rrbracket \rightsquigarrow f\ a$.
- **[Beta-IndRec]**: $\mathsf{Ind.rec}\ \vec{p}\ P\ \vec{b}\ (C_i\ \vec{p}\ \vec{f}) \rightsquigarrow b_i\ f_0\ [\mathit{ih}_0]\ \dots$ where for higher-order recursive field $f_j : \Pi(\vec{z}:\vec{D}), I\ \vec{p}$, $\mathit{ih}_j = \lambda\vec{z}.\ \mathsf{Ind.rec}\ \vec{p}\ P\ \vec{b}\ (f_j\ \vec{z})$.
- **Opaque Theorems**: `is_theorem = true` constants live in `SProp` and do not unfold during NbE.

---

## 6. Conversion & Proof Irrelevance (`nbe::conv_*`)

1. **[Conv-SProp-Irrel]**: If $\Gamma \vdash A : \mathsf{SProp}$ (`is_sprop_type`), then $\Gamma \vdash v_1 \equiv v_2 : A$ holds unconditionally for any $v_1, v_2$.
2. **[Conv-Eta-Pi / Sigma]**: Type-directed η-expansion on `Val::Pi` and `Val::Sigma`, plus guarded one-sided η on `(Val::Lam, other)` only when `other` is callable (`Neutral` / `PartialInd` / `PartialCtor`).
3. **[Conv-Cumul]**: Subtyping `allow_cumul = true` is covariant in `Sort` (`s1.leq(s2)`), `Pi` codomain, `Sigma` components, and `Quot` base type/level; invariant in `Pi` domain and `Ind` parameters.
4. **[Conv-Typed-App / Ind]**: Neutral function applications (`Neutral::App`) and inductive parameters/fields infer the expected domain type and delegate to `conv_typed_with_fuel`, ensuring `SProp` arguments/fields/motive-branches are proof-irrelevant inside computational terms.

---

## 7. Key Metatheorems (Formalization Targets)

1. **Universe Substitution**: $\Gamma \vdash t : A \implies \Gamma[\sigma] \vdash t[\sigma] : A[\sigma]$ and $\mathsf{eval}(t)[\sigma] \equiv \mathsf{eval}(t[\sigma])$.
2. **Weakening & Term Substitution**: $\Gamma, x:A \vdash t : B \land \Gamma \vdash a : A \implies \Gamma \vdash t[a/x] : B[a/x]$.
3. **Subject Reduction**: $\Gamma \vdash t : A \land t \rightsquigarrow^* t' \implies \Gamma \vdash t' : A$.
4. **Conversion Equivalence**: $\equiv_A$ is reflexive, symmetric, transitive, and stable under substitution.
5. **Logical Consistency**: $\neg \exists t,\ \emptyset \vdash t : \bot_s$.
