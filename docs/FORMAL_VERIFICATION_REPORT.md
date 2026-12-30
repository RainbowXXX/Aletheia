# Aletheia-Reset Formal Verification & TCB Audit Report

- **Date**: 2026-12-30
- **Lean Toolchain**: `leanprover/lean4:v4.36.0`
- **Rust Edition**: Rust 2024 (zero external dependencies)
- **Methodology**: **Formal-First → 1-to-1 Rust Implementation**

---

## 1. Executive Summary

`aletheia-reset` is a ground-up redesign of the Aletheia mathematical proof kernel built by first sealing a complete, executable, formally verified kernel in Lean 4 (`formal/`) and then deriving a 1-to-1 structurally isomorphic zero-dependency Rust kernel (`src/`).

### Key Architectural Choices
1. **Minimal Core Calculus (37 Fixed-Arity Constructors)**:
   - Core λ-calculus (`Π`, `Σ` with η), strict proof-irrelevant propositions (`SProp`, `UnitS`, `EmptyS`, `exfalso`), finite base types in `Type 0` (`Unit`, `Empty`, `Bool`), well-founded trees (`WType` / `sup` / `wRec`), native effective quotients (`Quot` / `quotMk` / `quotRec`), and full structural Observational Type Theory (`ObsEq`, `refl`, `substS`, `cast`, `castRefl`).
   - **No `InductiveDecl`**, **no nested `List Term`**, and **no strict positivity checker** in the kernel.
2. **Polymorphic Universes Without Implicit Cumulativity**:
   - `Type u` with `zero / succ / max / param` and an algebraic three-valued decision procedure (`Level.decideEq : equal | disjoint | unknown`).
   - Cross-level lifting is explicit via `ULift u v A` / `uliftMk` / `uliftDown`; `DefEq` is a pure equivalence relation without subtyping.
3. **Pure Syntactic WHNF & Type-Directed Conversion**:
   - Both the Lean reference checker (`formal/Aletheia/Check.lean`) and the Rust kernel (`src/check.rs`) operate directly on `Term` with explicit depth-indexed `fuel`.
   - Zero parallel `Val`/`Closure` domain and zero unproved semantic bridge assumptions (`NbESemModel`).
4. **Full Structural OTT**:
   - Value-level `ObsEq` reduces structurally across `SProp` (proof irrelevance), `PropExt`, `FunExt`, `Σ`, `Unit`/`Empty`/`Bool`, `W`, effective `Quot` (`ObsEq (Quot A R E) (quotMk a) (quotMk b) ↦ R a b`), and `ULift`.
   - Type-level `ObsEq (Type u) A B` performs structural decomposition and constructor discrimination (`Bool ~ Unit ↦ EmptyS`, `Π ~ Σ ↦ EmptyS`), guarded by `Level.decideEq` so polymorphic `Type u ~ Type v` stays strictly neutral.

---

## 2. Formal-First Payoff: Real Kernel Bug Caught Before Rust Implementation

During the formal proof of `denotesTy_wStepType` in `formal/Aletheia/Proofs/OTTConsistency.lean`, Lean caught a real De Bruijn index bug in `formal/Aletheia/Syntax.lean`:

- In `Term.wStepType`, under the two binders `a : A` (index `1`) and `f : B a → W u A B` (index `0`), the domain of the induction hypothesis `ihDom` had been written `(.app (B.shift 2 0) (.var 0))` (indexing `f`) instead of `(.app (B.shift 2 0) (.var 1))` (indexing `a`).
- Fixing this single index in `Syntax.lean` propagated cleanly across `Spec.lean`, `Check.lean`, all 5 Lean proof modules, and the Rust mirror `Term::w_step_type` **before a single line of Rust was written**.
- A dedicated regression test (`adv_16_wrec_bad_step_regression` in `tests/differential.rs`) verifies that both Lean and Rust reject the old buggy `ihDom` shape.

---

## 3. Lean 4 Formalization Inventory (`formal/`)

Build & audit command:
```bash
cd formal && lake build Aletheia Aletheia.Proofs.Audit aletheia-check
```
- **Build result**: `Build completed successfully (47 jobs)`, **0 errors**, **0 warnings**.
- **Static audit** (`grep -rnE '\b(sorry|admit|partial|opaque|native_decide)\b|^\s*axiom\b' Aletheia/ Main.lean`): **0 matches in code** (only doc comments stating zero usage).

| Module | Lines | Role / Key Proven Theorems |
|---|---:|---|
| `Aletheia/Level.lean` | 199 | Universe level algebra, `LevelEq`, `USort`, `decompose`, `leq`, `eqv`, `decideEq`, `mkMax` |
| `Aletheia/Syntax.lean` | 631 | 37 fixed-arity `Term` constructors, `KernelError`, `mapTerm`/`shift`/`subst`/`substLevels`, all canonical OTT/`W`/`Quot` macros, `Env` |
| `Aletheia/SExpr.lean` | 224 | Total (0-`partial`) `.alecore` v2 tokenizer, parser, and AST decoder |
| `Aletheia/Spec.lean` | 688 | Declarative non-mutual `ParRed`/`ParRedStar` and mutual `HasType`/`DefEq`/`DefEqNeu`, `WfCtx`, `WfEnv` |
| `Aletheia/Check.lean` | 714 | Total (0-`partial`) executable `whnf`, `isDefEq`, `isDefEqNeu`, `checkType`, `check`, `infer`, `checkDecl`, `checkDecls` |
| `Main.lean` | 50 | Reference Lean CLI (`aletheia-check [--verified-small] <file.alecore>`, `defaultFuel = 10000`): default mode preserves full language & `valid_08` output parity; `--verified-small` routes directly through Lean-verified `checkVerifiedSmallSource` with distinct exit codes (`0` OK, `1` `KERNEL ERROR`, `2` `Usage`, `3` `PARSE ERROR`, `4` `FRAGMENT ERROR`) |
| `Proofs/LevelSoundness.lean` | 905 | `leq_iff_eval`, `eqv_iff_eval`, `decideEq_equal_sound`, `decideEq_disjoint_sound` |
| `Proofs/Confluence.lean` | 1,946 | Complete De Bruijn algebra + Takahashi `parRedStar_confluence` |
| `Proofs/CheckerSoundness.lean` | 1,418 | Unconditional zero-assumption `whnf_sound`, `isDefEq_sound`, `isDefEqNeu_sound`, `checkType_sound`, `check_sound`, `infer_sound`, `checkDecl_sound`, `checkDecls_sound`, `whnf_fuel_mono`, `whnf_deterministic`, `checkDecl_no_redef`, `checkDecl_theorem_must_be_sprop`, `whnf_obsEq_sort_poly_neutral` |
| `Proofs/MetaTheory.lean` | 1,022 | `hasType_ren`, `defEq_ren`, `defEqNeu_ren`, `hasType_weaken`, `defEq_weaken`, `parRed_substLevels`, `parRedStar_substLevels`, `parRedStar_sort_inj`, `obsEq_bool_disj_not_unitS`, `obsEq_ty_disj_not_unitS` |
| `Proofs/OTTConsistency.lean` | 6,782 | Tarski-OTT denotational model directly on real `Aletheia.Term`: `parRed_denotes`, `parRedStar_denotes`, `boolRecType0` large elimination into `Type 0`, `HasTypeSmall.weakenClosed`, `convSmall`/`convSortEqv`, `hasTypeSmall_sound`, `hasTypeSmall_to_hasType`, `ott_real_term_consistency`, `ott_real_term_empty_uninhabited`, `ott_real_term_bool_disj`, `ott_real_term_ty_disj`, `ott_real_term_sprop_bool_disj`, `ott_real_term_pi_sigma_disj`, and concrete W-type `Nat` coverage (`natTy_check_ok`, `natTy_hasTypeSmall`, `natZero_hasTypeSmall`, `ott_real_term_nat_zero_neq_one`) |
| `Proofs/ExecutableConsistency.lean` | 4,462 | Direct bridge from executable `Check.check` / `Check.infer` / `Check.checkType` / `Check.isDefEq` / `Check.isDefEqNeu` AND multi-declaration `Check.checkDecl` / `Check.checkDecls` over independent computable syntactic predicates `isSmallTermIn` / `isSmallTyIn` / `isSmallDecl` / `isSmallDecls` (with bottom-up delta-expansion `expandEnv` and `WfSmallEnv`) to `HasTypeSmall`, semantic interpretation `SemHasType`, and semantic consistency (`executable_check_small_sound`, `executable_ott_consistency`, `checkDecl_wfSmallEnv`, `checkDecls_wfSmallEnv`, `executable_checkDecls_sound`, `executable_checkDecls_no_false_decl`, `executable_checkDecls_no_emptyS_decl`, `executable_checkDecls_no_empty_decl`, `executable_checkDecls_no_bool_disj_decl`), plus concrete non-vacuousness witnesses (`exPolyId_*`, `exBoolNeqUnit_*`, `exCastRefl_*`, `exEmptyS_candidates_in_fragment`) and full `valid_08` (`id_bool → id_true`) multi-declaration witnesses (`valid08_*`) |
| `Proofs/VerifiedSmallCLI.lean` | 230 | Verified pure CLI entry points `checkVerifiedSmallDecls` and `checkVerifiedSmallSource` (`VerifiedSmallError` separating `.parseError`, `.outsideSmallFragment`, `.kernelError`), direct caller-premise-free soundness & consistency (`checkVerifiedSmallDecls_wfSmallEnv`, `checkVerifiedSmallDecls_sound`, `checkVerifiedSmallDecls_no_false_decl`, `checkVerifiedSmallDecls_no_emptyS_decl`, `checkVerifiedSmallSource_sound`, `checkVerifiedSmallSource_no_false_decl`), plus concrete `rfl` witnesses (`valid08_verifiedSmall_ok`, 3-layer chain `chain3_verifiedSmall_ok`, `polyId_normal_ok` / `polyId_verifiedSmall_outside`, `badSmallMismatch_verifiedSmall_kernelError`, `brokenSrc_verifiedSmall_parseError`) |
| `Proofs/Audit.lean` | 441 | Explicit non-vacuous type-signature pins + `#print axioms` for all 74 flagship theorems |

### Axiom Audit (`Aletheia/Proofs/Audit.lean`)
All **74** pinned flagship theorems depend **solely** on Lean 4's standard axioms:
```text
[propext, Classical.choice, Quot.sound]
```
Zero custom axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `partial`, zero `opaque`.

---

## 4. 1-to-1 Rust Kernel & TCB Static Audit (`src/`)

| Lean Module | Rust Mirror | Lines |
|---|---|---:|
| `formal/Aletheia/Level.lean` | `src/level.rs` | 323 |
| `formal/Aletheia/Syntax.lean` | `src/syntax.rs` | 1,665 |
| `formal/Aletheia/SExpr.lean` | `src/sexpr.rs` | 715 |
| `formal/Aletheia/Check.lean` | `src/check.rs` | 1,494 |
| `formal/Main.lean` | `src/lib.rs` + `src/main.rs` | 83 |
| **Total Rust Kernel (`src/`)** | | **4,280** |

### Rust TCB Hygiene Audit
- **External crate dependencies (`Cargo.toml`)**: **0** (`[dependencies]` empty).
- **`unsafe`**: **0** (`#![forbid(unsafe_code)]` enabled at crate roots `src/lib.rs` and `src/main.rs`).
- **`HashMap` / `HashSet`**: **0** (all lookups use deterministic ordered `Vec`s matching Lean's `List`).
- **Panicking macros / methods** (`panic!`, `.unwrap()`, `.expect()`, `assert!`, `unreachable!`, `todo!`, `unimplemented!`): **0** across all of `src/`.
- **Compiler & Clippy diagnostics** (`cargo check --all-targets && cargo clippy --all-targets -- -D warnings`): **0 errors, 0 warnings**.

---

## 5. Whitebox & Cross-Kernel Differential Test Suite (`tests/`)

Executed via `cargo test`:
- **Whitebox unit tests (`tests/whitebox.rs`, 666 lines)**: **10 / 10 passed**
  - Level algebra (`leq`, `eqv`, `decide_eq`, `mk_max`, sort rules)
  - `SProp` proof irrelevance & `PropExt`
  - Explicit `ULift` (β, η) & rejection of implicit cumulativity (`Bool : Type 1`, `Type 0 : Type 2`)
  - `Π`, `Σ`, `Unit`, `Empty` η-conversion
  - `W`-type `Nat` encoding, `isZero`, and `add` (`add 2 1 == 3`, `add 1 1 != 3`)
  - Effective `Quot` + `quotRec` (collapsed quotient proof + rejection of non-respecting elimination)
  - Full structural OTT (`FunExt`, `Bool != Unit`, `Π != Σ`, `Cast`, `CastRefl`)
  - Polymorphic `Type u ~ Type v` neutrality
  - All declaration guards (`Redefinition`, `DuplicateUnivParam`, `UnboundUnivParam`, `TheoremNotSProp`, `NoncomputableTaint`, `FuelExhausted`)
  - `.alecore` v2 S-expression encode/decode round-trip
- **Cross-kernel differential & adversarial tests (`tests/differential.rs`, 1,527 lines)**: **11 / 11 test functions passed** (running identical `.alecore` v2 programs through **both** the Rust kernel and the compiled Lean 4 binary `formal/.lake/build/bin/aletheia-check`):
  - **10 valid differential & CLI suites**: universe polymorphism + `ULift`, `SProp` + `PropExt`, `W`-type `Nat` + `add` + `2 + 1 = 3`, effective `Quot` (collapsed & diagonal `quotMk btrue ≠ quotMk bfalse`), OTT (`Bool ≠ Unit`, `FunExt`, `Cast`, `CastRefl`), noncomputable rules, structural `Cast` across `Σ`/`ULift`/`W` + `unitRec`, exact Rust-vs-Lean CLI stdout parity (`OK (N declarations verified)`), neutral `ULift` definitional equality (`f (id btrue) == f btrue` & neutral vs η-expanded), and Lean `--verified-small` CLI end-to-end verification (`valid_08`, 3-layer chain `id_bool → not_bool → not_not_true`, and distinct exit-code + stderr-prefix assertions for `FRAGMENT ERROR` [exit 4], `KERNEL ERROR` [exit 1], `PARSE ERROR` [exit 3], and `Usage` [exit 2]).
  - **21 adversarial / negative cases**: bogus `EmptyS`, `btrue ~ bfalse`, `Bool ~ Unit`, `Π ~ Σ`, polymorphic `Type u ~ Type v` collapse, implicit cumulativity (`Bool : Type 1`, `Type 0 : Type 2`), non-`SProp` `theorem`, computable ref to `noncomputable` axiom, redefinition, duplicate/unbound universe params, universe arity mismatch, unbound variable, unknown constant, `wRec` De Bruijn regression, non-respecting `quotRec`, distinct neutral `ULift` terms (`f btrue ≠ f bfalse`), and malformed `.alecore` v1/syntax inputs — **all rejected by both kernels**.

---

## 6. Explicit Scope Boundaries & Honest Limitations

1. **Fuel-Bounded Partial Correctness**:
   - Both the Lean executable checker (`Check.lean`) and the Rust kernel (`src/check.rs`) are total via explicit `fuel`. Exhausting fuel returns `KernelError::FuelExhausted` and **never** produces a false accept (proved unconditionally in `CheckerSoundness.lean`). Strong normalization / completeness for arbitrary fuel bounds is not claimed.
2. **Universe-Bounded Semantic Consistency & Multi-Declaration Executable Bridge (Gödel Boundary)**:
   - In `OTTConsistency.lean`, `ott_real_term_consistency`, `ott_real_term_empty_uninhabited`, `ott_real_term_bool_disj`, `ott_real_term_ty_disj`, `ott_real_term_sprop_bool_disj`, `ott_real_term_pi_sigma_disj`, and `ott_real_term_nat_zero_neq_one` are formally proved directly on real `Aletheia.Term` for the closed `{SProp, Type 0}` + `Type 0 : Type 1` fragment (`HasTypeSmall`, including `boolRecType0` large elimination of `Bool` into `Type 0` so the concrete W-type `Nat` encoding `natTy` / `natZero` is directly covered, embedded into `Spec.HasType` via `hasTypeSmall_to_hasType`).
   - In `ExecutableConsistency.lean`, the executable bridge covers **both**:
     1. Single-term checking on `Env.empty`: `executable_check_small_sound` and `executable_ott_consistency` (`∀ fuel t, isSmallTerm t = true → Check.check fuel Env.empty [] t .emptyS ≠ .ok ()`, plus `Empty`, `true ≠ false`, `Bool ≠ Unit`, `SProp ≠ Bool`, `Π ≠ Σ`).
     2. Multi-declaration checking via real `Check.checkDecls` from `Env.empty` with forward references to earlier definitions: over the purely syntactic, decidable, axiom-free, monomorphic, forward-scoped declaration-list predicate `isSmallDecls : List RawDecl → Bool` (built on `isSmallTermIn` / `isSmallTyIn` / `isSmallDecl`), `checkDecls_wfSmallEnv` and `executable_checkDecls_sound` prove that every accepted declaration admits a type-preserving bottom-up delta-expansion `expandEnv env` into `HasTypeSmall []` and a direct semantic interpretation `SemHasType`, yielding `executable_checkDecls_no_false_decl` (no accepted declaration's type can reduce via `ParRedStar env` to `EmptyS`), `executable_checkDecls_no_emptyS_decl`, `executable_checkDecls_no_empty_decl`, and `executable_checkDecls_no_bool_disj_decl`. The full `tests/differential.rs` `valid_08` declaration sequence (`id_bool → id_true`, keeping `.const "id_bool" []`) is machine-verified end-to-end (`valid08_idTrue_outside_empty_fragment`, `valid08_in_fragment`, `valid08_checkDecls_ok`, `valid08_wfSmallEnv`) alongside non-vacuous false candidates (`valid08_false_candidates_in_fragment`, `valid08_false_candidate_id_bool_rejected`).
     3. Optional restricted Lean CLI mode (`aletheia-check --verified-small <file.alecore>`): routes directly through the Lean-verified pure function `checkVerifiedSmallSource` (parsing once via `SExpr.parseDecls` and running both `isSmallDecls` and `Check.checkDecls` on the exact same `ds`). Its theorems (`checkVerifiedSmallSource_sound`, `checkVerifiedSmallSource_no_false_decl`, `checkVerifiedSmallDecls_sound`, `checkVerifiedSmallDecls_no_false_decl`, `checkVerifiedSmallDecls_no_emptyS_decl`) require **no external fragment proof** from the caller and apply strictly to the **parsed declaration list `ds`** (`SExpr.parseDecls src = .ok ds`), without extrapolating to human-intended semantics of raw surface text, compiled native binaries / Lean runtime, or Rust equivalence. The Rust CLI (`aletheia-reset`) intentionally does **not** expose an unverified `--verified-small` clone so the Lean-proven path and the fast Rust checker remain unambiguously distinguished.
   - **Explicit inclusions of `isSmallTermIn` / `isSmallDecls`**: `var`, monomorphic `.const c []` where `c` was introduced by an earlier `.defDecl` in the same declaration list (`names.contains c`), `SProp`, `ULift 0 0`, small `Π`/`Σ`/`W`/`Quot`, `lam` with `Type 0` or small domain, `app`/`pair`/`fst`/`snd`, `UnitS`/`ttS`/`EmptyS`/`exfalso`, `Unit`/`tt`/`unitRec`, `Empty`/`emptyRec`, `Bool`/`btrue`/`bfalse`/`boolRec` (small motive), `sup`/`wRec`, `quotMk`/`quotRec`, and full structural OTT (`ObsEq`/`refl`/`substS`/`cast`/`castRefl` at small types and at `Type 0 : Type 1`); `isSmallDecls` requires every declaration to be a fresh-named monomorphic `.defDecl name [] ty body isThm isNc` whose `ty` satisfies `isSmallTyIn names` and `body` satisfies `isSmallTermIn names` over previously declared names `names`.
   - **Explicit exclusions of `isSmallTermIn` / `isSmallDecls`**: `.axiomDecl` (axiom environments — arbitrary axioms can break consistency), universe-polymorphic definitions (`ups ≠ []`) and universe-instantiated constants (`.const c ls` with `ls ≠ []`), large `boolRec` motive `Type 1` (`boolRecType0` is proved sound in `HasTypeSmall` in `OTTConsistency.lean` for W-type `Nat`, while `isSmallTermIn` restricts `boolRec` motives to `isSmallSort0`), `Type 0` as a standalone non-domain term, `Type ≥ 1`, `ULift` with `level0 u > 0` or `level0 v > 0`, and large `Σ` into `Type 1`. Consistent with Gödel's Second Incompleteness Theorem, full unbounded polymorphic universe hierarchy consistency cannot be proved inside Lean 4 without stronger large-cardinal axioms.
3. **Lean-to-Rust Correspondence**:
   - Equivalence between `formal/Aletheia/` and `src/` is established by line-by-line 1-to-1 structural isomorphism (same 37 constructors, same macros, same fuel decrements, same error variants) backed by cross-kernel differential & adversarial testing, rather than a mechanically verified Lean-to-Rust compiler.
4. **Surface Language Deferred**:
   - This milestone seals the trusted core kernel and `.alecore` v2 interchange format; surface syntax, elaborator, tactic engine, and standard library sit outside the TCB and belong to subsequent phases.
