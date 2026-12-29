# Aletheia (Ἀλήθεια)

> *"Unconcealment — truth revealed directly by mathematical structure."*

**Aletheia** is a mathematical proof language and proof checker built on **Observational Dependent Type Theory (OTT)** with:

- **Strict Propositions (`SProp`)**: Impredicative, definitionally proof-irrelevant proposition universe (zero UIP / proof-irrelevance boilerplate, zero-cost erasure).
- **Structural Observational Equality (`~`)**: Type-directed observational equality that computes directly on function types (`funext`), `SProp` (`propext`), inductive constructors (`0 ≠ 1`), pairs, and quotients—without blocking computation via axioms.
- **Type-Directed `cast`**: Coercion between observationally equal types computes on type structure rather than inspecting proof terms.
- **Native Quotient Types (`Quot A R`)**: First-class `quotient` and `lift` declarations with definitional quotient equality `⟦a⟧ ~ ⟦b⟧ ≡ R a b` and computational $\beta$-reduction.
- **Isolated Classical Logic**: Excluded middle (`em`) lives purely inside `SProp`; `Classical.choice` is explicitly tracked with `noncomputable` taint propagation.
- **Small Trusted Kernel (de Bruijn Criterion)**: All surface syntax, implicit argument unification, typeclasses, `match`, `calc`, and proof tactics (`intro`, `rw`, `simp`, `induction`, `omega`, `em`, …) elaborate down to minimal core terms verified by an independent kernel.

## Quick Start

```bash
# Build
cargo build --release

# Run all examples
cargo run -- check examples/01_observational_eq.ale
cargo run -- check examples/02_integers_quotient.ale
cargo run -- check examples/03_classical_and_sprop.ale
cargo run -- check examples/04_typeclasses_and_structures.ale
cargo run -- check examples/05_wtypes_and_wellfounded.ale

# Start interactive REPL
cargo run -- repl

# Run full test suite
cargo test
```

## Architecture

| Module | Responsibility |
| :--- | :--- |
| `src/level.rs` | Universe levels (`0`, `u + 1`, `max u v`, params), cumulativity, `SProp` / `Type u` sorts |
| `src/core.rs` | De Bruijn Core AST, inductive & environment definitions, pretty-printer |
| `src/nbe.rs` | Normalization by Evaluation (NbE), OTT structural `~` & `cast` reduction, proof-irrelevant conversion checking |
| `src/kernel.rs` | Independent trusted kernel type-checker & `noncomputable` taint verifier |
| `src/lexer.rs` / `src/parser.rs` | Unicode + ASCII surface syntax parser (`∀`, `→`, `~`, `⟦a⟧`, `quotient`, `lift`, `class`, `calc`, `by`) |
| `src/elab.rs` | Bidirectional elaborator, metavariable unification, typeclass resolution, `match`/`structure`/`quotient` desugaring |
| `src/tactic.rs` | Proof-producing tactic engine (`intro`, `exact`, `apply`, `refl`, `rw`, `simp`, `induction`, `cases`, `omega`, `em`, …) |
| `stdlib/prelude.ale` | Standard library (`Nat`, `Bool`, `List`, logic connectives, equivalence relations, classical axioms) |
