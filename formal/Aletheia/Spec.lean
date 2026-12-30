import Aletheia.Syntax

namespace Aletheia

/-!
# Declarative Specification of Aletheia-Reset (`Spec.lean`)

Defines the formal mathematical specification directly over `Aletheia.Term`:
1. `ParRed env t t'` — parallel single-step β/ι/δ/OTT reduction (Takahashi confluent).
2. `ParRedStar env t t'` — reflexive-transitive closure of `ParRed env`.
3. `HasType env Γ t A`, `DefEq env Γ t1 t2 A`, `DefEqNeu env Γ n1 n2 A` —
   mutually defined declarative typing and type-directed definitional equality
   (non-cumulative polymorphic `Type u` + explicit `ULift` + strict proof-irrelevant `SProp`
   + `Π`/`Σ` + `Unit`/`Empty`/`Bool` + `W`-types + native `Quot` + full structural OTT `ObsEq`/`Cast`).
4. `WfCtx env Γ` and `WfEnv env` — well-formed local contexts and append-only global environments.
-/

-- ==================== 1. Parallel Single-Step Reduction (`ParRed`) ====================

/-- Parallel single-step reduction directly on `Aletheia.Term`, covering:
    - δ-unfolding of validated `defDecl`s in `env`,
    - β/ι-reductions for `Π`, `Σ`, `ULift`, `Unit`, `Bool`, `W`, `Quot`,
    - full structural OTT `ObsEq` (value-level & type-level) and `Cast` reductions.
    Notice: no nested `List Term` exists in `Term`, so `ParRed` is a single non-mutual inductive! -/
inductive ParRed (env : Env) : Term → Term → Prop where
  -- Structural congruences
  | var (i : Ix) : ParRed env (.var i) (.var i)
  | const (n : String) (ls : List Level) : ParRed env (.const n ls) (.const n ls)
  | delta {n : String} {ls : List Level} {ups : List String} {ty body : Term} {isThm isNc : Bool} :
      env.lookup n = some (.defDecl ups ty body isThm isNc) →
      ups.length = ls.length →
      ParRed env (.const n ls) (body.substLevels (Env.levelMap ups ls))
  | sort (s : USort) : ParRed env (.sort s) (.sort s)
  | ulift {u v : Level} {t t' : Term} :
      ParRed env t t' → ParRed env (.ulift u v t) (.ulift u v t')
  | uliftMk {u v : Level} {t t' x x' : Term} :
      ParRed env t t' → ParRed env x x' → ParRed env (.uliftMk u v t x) (.uliftMk u v t' x')
  | uliftDown {u v : Level} {t t' x x' : Term} :
      ParRed env t t' → ParRed env x x' → ParRed env (.uliftDown u v t x) (.uliftDown u v t' x')
  | betaULift {u1 v1 u2 v2 : Level} {t1 t2 x x' : Term} :
      ParRed env x x' → ParRed env (.uliftDown u1 v1 t1 (.uliftMk u2 v2 t2 x)) x'
  | pi {nm : String} {ds cs : USort} {d d' c c' : Term} :
      ParRed env d d' → ParRed env c c' → ParRed env (.pi nm ds cs d c) (.pi nm ds cs d' c')
  | lam {nm : String} {d d' b b' : Term} :
      ParRed env d d' → ParRed env b b' → ParRed env (.lam nm d b) (.lam nm d' b')
  | app {f f' a a' : Term} :
      ParRed env f f' → ParRed env a a' → ParRed env (.app f a) (.app f' a')
  | betaPi {nm : String} {dom body body' arg arg' : Term} :
      ParRed env body body' → ParRed env arg arg' →
      ParRed env (.app (.lam nm dom body) arg) (body'.subst 0 arg')
  | sigma {nm : String} {fs ss : USort} {a a' b b' : Term} :
      ParRed env a a' → ParRed env b b' → ParRed env (.sigma nm fs ss a b) (.sigma nm fs ss a' b')
  | pair {a a' b b' s s' : Term} :
      ParRed env a a' → ParRed env b b' → ParRed env s s' → ParRed env (.pair a b s) (.pair a' b' s')
  | fst {p p' : Term} : ParRed env p p' → ParRed env (.fst p) (.fst p')
  | betaFst {a a' b s : Term} : ParRed env a a' → ParRed env (.fst (.pair a b s)) a'
  | snd {p p' : Term} : ParRed env p p' → ParRed env (.snd p) (.snd p')
  | betaSnd {a b b' s : Term} : ParRed env b b' → ParRed env (.snd (.pair a b s)) b'
  | unitS : ParRed env .unitS .unitS
  | ttS : ParRed env .ttS .ttS
  | emptyS : ParRed env .emptyS .emptyS
  | exfalso {t t' p p' : Term} :
      ParRed env t t' → ParRed env p p' → ParRed env (.exfalso t p) (.exfalso t' p')
  | unit : ParRed env .unit .unit
  | tt : ParRed env .tt .tt
  | unitRec {ms : USort} {m m' o o' sc sc' : Term} :
      ParRed env m m' → ParRed env o o' → ParRed env sc sc' →
      ParRed env (.unitRec ms m o sc) (.unitRec ms m' o' sc')
  | betaUnitRec {ms : USort} {m o o' : Term} :
      ParRed env o o' → ParRed env (.unitRec ms m o .tt) o'
  | empty : ParRed env .empty .empty
  | emptyRec {ms : USort} {m m' sc sc' : Term} :
      ParRed env m m' → ParRed env sc sc' → ParRed env (.emptyRec ms m sc) (.emptyRec ms m' sc')
  | bool : ParRed env .bool .bool
  | btrue : ParRed env .btrue .btrue
  | bfalse : ParRed env .bfalse .bfalse
  | boolRec {ms : USort} {m m' t t' f f' sc sc' : Term} :
      ParRed env m m' → ParRed env t t' → ParRed env f f' → ParRed env sc sc' →
      ParRed env (.boolRec ms m t f sc) (.boolRec ms m' t' f' sc')
  | betaBoolTrue {ms : USort} {m t t' f : Term} :
      ParRed env t t' → ParRed env (.boolRec ms m t f .btrue) t'
  | betaBoolFalse {ms : USort} {m t f f' : Term} :
      ParRed env f f' → ParRed env (.boolRec ms m t f .bfalse) f'
  | wType {u : Level} {a a' b b' : Term} :
      ParRed env a a' → ParRed env b b' → ParRed env (.wType u a b) (.wType u a' b')
  | sup {u : Level} {a a' b b' x x' f f' : Term} :
      ParRed env a a' → ParRed env b b' → ParRed env x x' → ParRed env f f' →
      ParRed env (.sup u a b x f) (.sup u a' b' x' f')
  | wRec {u : Level} {a a' b b' : Term} {ms : USort} {m m' st st' sc sc' : Term} :
      ParRed env a a' → ParRed env b b' → ParRed env m m' → ParRed env st st' → ParRed env sc sc' →
      ParRed env (.wRec u a b ms m st sc) (.wRec u a' b' ms m' st' sc')
  | betaWRec {u u' : Level} {a a' b b' a2 b2 : Term} {ms : USort} {m m' st st' x x' f f' : Term} :
      ParRed env a a' → ParRed env b b' → ParRed env m m' → ParRed env st st' →
      ParRed env x x' → ParRed env f f' →
      ParRed env (.wRec u a b ms m st (.sup u' a2 b2 x f))
        (Term.wRecSupRHS u a' b' ms m' st' x' f')
  | quot {u : Level} {t t' r r' e e' : Term} :
      ParRed env t t' → ParRed env r r' → ParRed env e e' → ParRed env (.quot u t r e) (.quot u t' r' e')
  | quotMk {u : Level} {t t' r r' e e' v v' : Term} :
      ParRed env t t' → ParRed env r r' → ParRed env e e' → ParRed env v v' →
      ParRed env (.quotMk u t r e v) (.quotMk u t' r' e' v')
  | quotRec {u : Level} {t t' r r' e e' : Term} {ms : USort} {m m' o o' rp rp' sc sc' : Term} :
      ParRed env t t' → ParRed env r r' → ParRed env e e' →
      ParRed env m m' → ParRed env o o' → ParRed env rp rp' → ParRed env sc sc' →
      ParRed env (.quotRec u t r e ms m o rp sc) (.quotRec u t' r' e' ms m' o' rp' sc')
  | betaQuotRec {u u' : Level} {t r e t2 r2 e2 : Term} {ms : USort} {m o o' rp x x' : Term} :
      ParRed env o o' → ParRed env x x' →
      ParRed env (.quotRec u t r e ms m o rp (.quotMk u' t2 r2 e2 x)) (.app o' x')
  -- OTT `obsEq` congruence & value-level structural reductions
  | obsEq {s : USort} {t t' l l' r r' : Term} :
      ParRed env t t' → ParRed env l l' → ParRed env r r' →
      ParRed env (.obsEq s t l r) (.obsEq s t' l' r')
  | obsEqSProp (t l r : Term) :
      ParRed env (.obsEq .sprop t l r) .unitS
  | obsEqPropExt {u : Level} {P P' Q Q' : Term} :
      u.eqv .zero = true →
      ParRed env P P' → ParRed env Q Q' →
      ParRed env (.obsEq (.type u) (.sort .sprop) P Q) (Term.andS (Term.impS P' Q') (Term.impS Q' P'))
  | obsEqULiftVal {lu u v : Level} {A A' x x' y y' : Term} :
      ParRed env A A' → ParRed env x x' → ParRed env y y' →
      ParRed env (.obsEq (.type lu) (.ulift u v A) x y)
        (.obsEq (.type u) A' (.uliftDown u v A' x') (.uliftDown u v A' y'))
  | obsEqPiVal {lu : Level} {nm : String} {ds cs : USort} {A A' B B' f f' g g' : Term} :
      cs.isSProp = false →
      ParRed env A A' → ParRed env B B' → ParRed env f f' → ParRed env g g' →
      ParRed env (.obsEq (.type lu) (.pi nm ds cs A B) f g)
        (Term.obsEqPiValRHS nm ds cs A' B' f' g')
  | obsEqSigmaVal {lu : Level} {nm : String} {fs ss : USort} {A A' B B' p p' q q' : Term} :
      (fs.isSProp && ss.isSProp) = false →
      ParRed env A A' → ParRed env B B' → ParRed env p p' → ParRed env q q' →
      ParRed env (.obsEq (.type lu) (.sigma nm fs ss A B) p q)
        (Term.obsEqSigmaValRHS fs ss A' B' p' q')
  | obsEqUnitVal {lu : Level} (x y : Term) :
      ParRed env (.obsEq (.type lu) .unit x y) .unitS
  | obsEqEmptyVal {lu : Level} (x y : Term) :
      ParRed env (.obsEq (.type lu) .empty x y) .unitS
  | obsEqBoolTT {lu : Level} : ParRed env (.obsEq (.type lu) .bool .btrue .btrue) .unitS
  | obsEqBoolFF {lu : Level} : ParRed env (.obsEq (.type lu) .bool .bfalse .bfalse) .unitS
  | obsEqBoolTF {lu : Level} : ParRed env (.obsEq (.type lu) .bool .btrue .bfalse) .emptyS
  | obsEqBoolFT {lu : Level} : ParRed env (.obsEq (.type lu) .bool .bfalse .btrue) .emptyS
  | obsEqWVal {lu u u1 u2 : Level} {A A' B B' A1 B1 A2 B2 a1 a1' f1 f1' a2 a2' f2 f2' : Term} :
      ParRed env A A' → ParRed env B B' →
      ParRed env a1 a1' → ParRed env f1 f1' → ParRed env a2 a2' → ParRed env f2 f2' →
      ParRed env (.obsEq (.type lu) (.wType u A B) (.sup u1 A1 B1 a1 f1) (.sup u2 A2 B2 a2 f2))
        (Term.obsEqWValRHS u A' B' a1' f1' a2' f2')
  | obsEqQuotVal {lu u u1 u2 : Level} {A R R' E A1 R1 E1 A2 R2 E2 a a' b b' : Term} :
      ParRed env R R' → ParRed env a a' → ParRed env b b' →
      ParRed env (.obsEq (.type lu) (.quot u A R E) (.quotMk u1 A1 R1 E1 a) (.quotMk u2 A2 R2 E2 b))
        (.app (.app R' a') b')
  -- OTT `obsEq` type-level structural decomposition & discrimination in `Type u`
  | obsEqSortEq {lu u : Level} {s1 s2 : USort} :
      lu.eqv (.succ u) = true → s1.decideEq s2 = .equal →
      ParRed env (.obsEq (.type lu) (.sort (.type u)) (.sort s1) (.sort s2)) .unitS
  | obsEqSortDisj {lu u : Level} {s1 s2 : USort} :
      lu.eqv (.succ u) = true → s1.decideEq s2 = .disjoint →
      ParRed env (.obsEq (.type lu) (.sort (.type u)) (.sort s1) (.sort s2)) .emptyS
  | obsEqUnitTy {lu u : Level} :
      lu.eqv (.succ u) = true →
      ParRed env (.obsEq (.type lu) (.sort (.type u)) .unit .unit) .unitS
  | obsEqEmptyTy {lu u : Level} :
      lu.eqv (.succ u) = true →
      ParRed env (.obsEq (.type lu) (.sort (.type u)) .empty .empty) .unitS
  | obsEqBoolTy {lu u : Level} :
      lu.eqv (.succ u) = true →
      ParRed env (.obsEq (.type lu) (.sort (.type u)) .bool .bool) .unitS
  | obsEqULiftTyEq {lu u u1 v1 u2 v2 : Level} {A1 A1' A2 A2' : Term} :
      lu.eqv (.succ u) = true →
      u1.decideEq u2 = .equal → v1.decideEq v2 = .equal →
      ParRed env A1 A1' → ParRed env A2 A2' →
      ParRed env (.obsEq (.type lu) (.sort (.type u)) (.ulift u1 v1 A1) (.ulift u2 v2 A2))
        (.obsEq (.type (.succ u1)) (.sort (.type u1)) A1' A2')
  | obsEqULiftTyDisj {lu u u1 v1 u2 v2 : Level} {A1 A2 : Term} :
      lu.eqv (.succ u) = true →
      (u1.decideEq u2 = .disjoint ∨ v1.decideEq v2 = .disjoint) →
      ParRed env (.obsEq (.type lu) (.sort (.type u)) (.ulift u1 v1 A1) (.ulift u2 v2 A2)) .emptyS
  | obsEqPiTyEq {lu u : Level} {n1 n2 : String} {ds1 cs1 ds2 cs2 : USort} {A1 A1' B1 B1' A2 A2' B2 B2' : Term} :
      lu.eqv (.succ u) = true →
      ds1.decideEq ds2 = .equal → cs1.decideEq cs2 = .equal →
      ParRed env A1 A1' → ParRed env B1 B1' → ParRed env A2 A2' → ParRed env B2 B2' →
      ParRed env (.obsEq (.type lu) (.sort (.type u)) (.pi n1 ds1 cs1 A1 B1) (.pi n2 ds2 cs2 A2 B2))
        (Term.obsEqPiTyRHS ds1 cs1 A1' B1' A2' B2')
  | obsEqPiTyDisj {lu u : Level} {n1 n2 : String} {ds1 cs1 ds2 cs2 : USort} {A1 B1 A2 B2 : Term} :
      lu.eqv (.succ u) = true →
      (ds1.decideEq ds2 = .disjoint ∨ cs1.decideEq cs2 = .disjoint) →
      ParRed env (.obsEq (.type lu) (.sort (.type u)) (.pi n1 ds1 cs1 A1 B1) (.pi n2 ds2 cs2 A2 B2)) .emptyS
  | obsEqSigmaTyEq {lu u : Level} {n1 n2 : String} {fs1 ss1 fs2 ss2 : USort} {A1 A1' B1 B1' A2 A2' B2 B2' : Term} :
      lu.eqv (.succ u) = true →
      fs1.decideEq fs2 = .equal → ss1.decideEq ss2 = .equal →
      ParRed env A1 A1' → ParRed env B1 B1' → ParRed env A2 A2' → ParRed env B2 B2' →
      ParRed env (.obsEq (.type lu) (.sort (.type u)) (.sigma n1 fs1 ss1 A1 B1) (.sigma n2 fs2 ss2 A2 B2))
        (Term.obsEqSigmaTyRHS fs1 ss1 A1' B1' A2' B2')
  | obsEqSigmaTyDisj {lu u : Level} {n1 n2 : String} {fs1 ss1 fs2 ss2 : USort} {A1 B1 A2 B2 : Term} :
      lu.eqv (.succ u) = true →
      (fs1.decideEq fs2 = .disjoint ∨ ss1.decideEq ss2 = .disjoint) →
      ParRed env (.obsEq (.type lu) (.sort (.type u)) (.sigma n1 fs1 ss1 A1 B1) (.sigma n2 fs2 ss2 A2 B2)) .emptyS
  | obsEqWTyEq {lu u u1 u2 : Level} {A1 A1' B1 B1' A2 A2' B2 B2' : Term} :
      lu.eqv (.succ u) = true → u1.decideEq u2 = .equal →
      ParRed env A1 A1' → ParRed env B1 B1' → ParRed env A2 A2' → ParRed env B2 B2' →
      ParRed env (.obsEq (.type lu) (.sort (.type u)) (.wType u1 A1 B1) (.wType u2 A2 B2))
        (Term.obsEqWTyRHS u1 A1' B1' A2' B2')
  | obsEqWTyDisj {lu u u1 u2 : Level} {A1 B1 A2 B2 : Term} :
      lu.eqv (.succ u) = true → u1.decideEq u2 = .disjoint →
      ParRed env (.obsEq (.type lu) (.sort (.type u)) (.wType u1 A1 B1) (.wType u2 A2 B2)) .emptyS
  | obsEqQuotTyEq {lu u u1 u2 : Level} {A1 A1' R1 R1' E1 A2 A2' R2 R2' E2 : Term} :
      lu.eqv (.succ u) = true → u1.decideEq u2 = .equal →
      ParRed env A1 A1' → ParRed env R1 R1' → ParRed env A2 A2' → ParRed env R2 R2' →
      ParRed env (.obsEq (.type lu) (.sort (.type u)) (.quot u1 A1 R1 E1) (.quot u2 A2 R2 E2))
        (Term.obsEqQuotTyRHS u1 A1' R1' A2' R2')
  | obsEqQuotTyDisj {lu u u1 u2 : Level} {A1 R1 E1 A2 R2 E2 : Term} :
      lu.eqv (.succ u) = true → u1.decideEq u2 = .disjoint →
      ParRed env (.obsEq (.type lu) (.sort (.type u)) (.quot u1 A1 R1 E1) (.quot u2 A2 R2 E2)) .emptyS
  | obsEqTyDisj {lu u : Level} {A B : Term} {t1 t2 : Term.TypeHeadTag} :
      lu.eqv (.succ u) = true →
      Term.typeHeadTag? A = some t1 → Term.typeHeadTag? B = some t2 → t1 ≠ t2 →
      ParRed env (.obsEq (.type lu) (.sort (.type u)) A B) .emptyS
  -- OTT `refl`, `substS`, `castRefl`, and structural `cast`
  | refl {s : USort} {t t' v v' : Term} :
      ParRed env t t' → ParRed env v v' → ParRed env (.refl s t v) (.refl s t' v')
  | substS {s : USort} {t t' m m' l l' r r' e e' p p' : Term} :
      ParRed env t t' → ParRed env m m' → ParRed env l l' →
      ParRed env r r' → ParRed env e e' → ParRed env p p' →
      ParRed env (.substS s t m l r e p) (.substS s t' m' l' r' e' p')
  | cast {u : Level} {f f' t t' e e' v v' : Term} :
      ParRed env f f' → ParRed env t t' → ParRed env e e' → ParRed env v v' →
      ParRed env (.cast u f t e v) (.cast u f' t' e' v')
  | castSort {u : Level} {s1 s2 : USort} {e v v' : Term} :
      s1.eqv s2 = true → ParRed env v v' →
      ParRed env (.cast u (.sort s1) (.sort s2) e v) v'
  | castUnit {u : Level} {e v v' : Term} :
      ParRed env v v' → ParRed env (.cast u .unit .unit e v) v'
  | castEmpty {u : Level} {e v v' : Term} :
      ParRed env v v' → ParRed env (.cast u .empty .empty e v) v'
  | castBool {u : Level} {e v v' : Term} :
      ParRed env v v' → ParRed env (.cast u .bool .bool e v) v'
  | castULift {u u1 v1 u2 v2 : Level} {A1 A1' A2 A2' e e' v v' : Term} :
      u1.eqv u2 = true → v1.eqv v2 = true →
      ParRed env A1 A1' → ParRed env A2 A2' → ParRed env e e' → ParRed env v v' →
      ParRed env (.cast u (.ulift u1 v1 A1) (.ulift u2 v2 A2) e v)
        (.uliftMk u2 v2 A2' (.cast u1 A1' A2' e' (.uliftDown u1 v1 A1' v')))
  | castPi {u : Level} {n1 n2 : String} {ds1 cs1 ds2 cs2 : USort} {A1 A1' B1 B1' A2 A2' B2 B2' e e' f f' : Term} :
      ds1.eqv ds2 = true → cs1.eqv cs2 = true →
      ParRed env A1 A1' → ParRed env B1 B1' → ParRed env A2 A2' → ParRed env B2 B2' →
      ParRed env e e' → ParRed env f f' →
      ParRed env (.cast u (.pi n1 ds1 cs1 A1 B1) (.pi n2 ds2 cs2 A2 B2) e f)
        (Term.castPiRHS n1 ds1 cs1 A1' B1' A2' B2' e' f')
  | castSigma {u : Level} {n1 n2 : String} {fs1 ss1 fs2 ss2 : USort} {A1 A1' B1 B1' A2 A2' B2 B2' e e' p p' : Term} :
      fs1.eqv fs2 = true → ss1.eqv ss2 = true →
      ParRed env A1 A1' → ParRed env B1 B1' → ParRed env A2 A2' → ParRed env B2 B2' →
      ParRed env e e' → ParRed env p p' →
      ParRed env (.cast u (.sigma n1 fs1 ss1 A1 B1) (.sigma n2 fs2 ss2 A2 B2) e p)
        (Term.castSigmaRHS n1 fs1 ss1 A1' B1' A2' B2' e' p')
  | castW {u u1 u2 u3 : Level} {A1 A1' B1 B1' A2 A2' B2 B2' A3 B3 e e' a a' f f' : Term} :
      u1.eqv u2 = true →
      ParRed env A1 A1' → ParRed env B1 B1' → ParRed env A2 A2' → ParRed env B2 B2' →
      ParRed env e e' → ParRed env a a' → ParRed env f f' →
      ParRed env (.cast u (.wType u1 A1 B1) (.wType u2 A2 B2) e (.sup u3 A3 B3 a f))
        (Term.castWRHS u u1 u2 A1' B1' A2' B2' e' a' f')
  | castQuot {u u1 u2 u3 : Level} {A1 A1' R1 E1 A2 A2' R2 R2' E2 E2' A3 R3 E3 e e' a a' : Term} :
      u1.eqv u2 = true →
      ParRed env A1 A1' → ParRed env A2 A2' → ParRed env R2 R2' → ParRed env E2 E2' →
      ParRed env e e' → ParRed env a a' →
      ParRed env (.cast u (.quot u1 A1 R1 E1) (.quot u2 A2 R2 E2) e (.quotMk u3 A3 R3 E3 a))
        (Term.castQuotRHS u1 u2 A1' A2' R2' E2' e' a')
  | castRefl {u : Level} {t t' e e' v v' : Term} :
      ParRed env t t' → ParRed env e e' → ParRed env v v' →
      ParRed env (.castRefl u t e v) (.castRefl u t' e' v')

/-- Reflexive-transitive closure of `ParRed env`. -/
inductive ParRedStar (env : Env) : Term → Term → Prop where
  | refl (t : Term) : ParRedStar env t t
  | step {a b c : Term} : ParRed env a b → ParRedStar env b c → ParRedStar env a c

theorem parRed_refl (env : Env) : ∀ t : Term, ParRed env t t
  | .var i => .var i
  | .const n ls => .const n ls
  | .sort s => .sort s
  | .ulift _ _ t => .ulift (parRed_refl env t)
  | .uliftMk _ _ t x => .uliftMk (parRed_refl env t) (parRed_refl env x)
  | .uliftDown _ _ t x => .uliftDown (parRed_refl env t) (parRed_refl env x)
  | .pi _ _ _ d c => .pi (parRed_refl env d) (parRed_refl env c)
  | .lam _ d b => .lam (parRed_refl env d) (parRed_refl env b)
  | .app f a => .app (parRed_refl env f) (parRed_refl env a)
  | .sigma _ _ _ a b => .sigma (parRed_refl env a) (parRed_refl env b)
  | .pair a b s => .pair (parRed_refl env a) (parRed_refl env b) (parRed_refl env s)
  | .fst p => .fst (parRed_refl env p)
  | .snd p => .snd (parRed_refl env p)
  | .unitS => .unitS
  | .ttS => .ttS
  | .emptyS => .emptyS
  | .exfalso t p => .exfalso (parRed_refl env t) (parRed_refl env p)
  | .unit => .unit
  | .tt => .tt
  | .unitRec _ m o sc => .unitRec (parRed_refl env m) (parRed_refl env o) (parRed_refl env sc)
  | .empty => .empty
  | .emptyRec _ m sc => .emptyRec (parRed_refl env m) (parRed_refl env sc)
  | .bool => .bool
  | .btrue => .btrue
  | .bfalse => .bfalse
  | .boolRec _ m t f sc =>
    .boolRec (parRed_refl env m) (parRed_refl env t) (parRed_refl env f) (parRed_refl env sc)
  | .wType _ a b => .wType (parRed_refl env a) (parRed_refl env b)
  | .sup _ a b x f => .sup (parRed_refl env a) (parRed_refl env b) (parRed_refl env x) (parRed_refl env f)
  | .wRec _ a b _ m st sc =>
    .wRec (parRed_refl env a) (parRed_refl env b) (parRed_refl env m) (parRed_refl env st) (parRed_refl env sc)
  | .quot _ t r e => .quot (parRed_refl env t) (parRed_refl env r) (parRed_refl env e)
  | .quotMk _ t r e v =>
    .quotMk (parRed_refl env t) (parRed_refl env r) (parRed_refl env e) (parRed_refl env v)
  | .quotRec _ t r e _ m o rp sc =>
    .quotRec (parRed_refl env t) (parRed_refl env r) (parRed_refl env e)
      (parRed_refl env m) (parRed_refl env o) (parRed_refl env rp) (parRed_refl env sc)
  | .obsEq _ t l r => .obsEq (parRed_refl env t) (parRed_refl env l) (parRed_refl env r)
  | .refl _ t v => .refl (parRed_refl env t) (parRed_refl env v)
  | .substS _ t m l r e p =>
    .substS (parRed_refl env t) (parRed_refl env m) (parRed_refl env l)
      (parRed_refl env r) (parRed_refl env e) (parRed_refl env p)
  | .cast _ f t e v =>
    .cast (parRed_refl env f) (parRed_refl env t) (parRed_refl env e) (parRed_refl env v)
  | .castRefl _ t e v => .castRefl (parRed_refl env t) (parRed_refl env e) (parRed_refl env v)

theorem parRedStar_single {env : Env} {a b : Term} (h : ParRed env a b) : ParRedStar env a b :=
  .step h (.refl b)

theorem parRedStar_trans {env : Env} {a b c : Term}
    (h1 : ParRedStar env a b) (h2 : ParRedStar env b c) : ParRedStar env a c := by
  induction h1 with
  | refl _ => exact h2
  | step hab _ ih => exact .step hab (ih h2)

/-- List of levels are algebraically equal pointwise. -/
def LevelsEqv : List Level → List Level → Prop
  | [], [] => True
  | l1 :: ls1, l2 :: ls2 => l1.eqv l2 = true ∧ LevelsEqv ls1 ls2
  | _, _ => False

-- ==================== 2. Mutually Defined Declarative Typing & Type-Directed Conversion ====================

/-- Local context: head is De Bruijn index `0` (innermost binder). -/
abbrev Ctx := List Term

mutual

/-- Declarative typing judgment `env; Γ ⊢ t : A` directly on `Aletheia.Term`.
    Non-cumulative polymorphic `Type u` with explicit `ULift`, strict proof-irrelevant `SProp`,
    `Π`/`Σ`, `Unit`/`Empty`/`Bool`, `W`-types, native `Quot`, and full structural OTT. -/
inductive HasType (env : Env) : Ctx → Term → Term → Prop where
  | var {Γ : Ctx} {ix : Ix} {A : Term} :
      Γ[ix]? = some A →
      HasType env Γ (.var ix) (A.shift (ix + 1) 0)
  | const {Γ : Ctx} {name : String} {ls : List Level} {d : Decl} :
      env.lookup name = some d →
      (Env.declUnivParams d).length = ls.length →
      HasType env Γ (.const name ls) ((Env.declType d).substLevels (Env.levelMap (Env.declUnivParams d) ls))
  | sort (Γ : Ctx) (s : USort) :
      HasType env Γ (.sort s) (.sort s.sortOf)
  -- Explicit universe lifting
  | ulift {Γ : Ctx} {u v : Level} {A : Term} :
      HasType env Γ A (.sort (.type u)) →
      HasType env Γ (.ulift u v A) (.sort (.type (Level.mkMax u v)))
  | uliftMk {Γ : Ctx} {u v : Level} {A x : Term} :
      HasType env Γ A (.sort (.type u)) →
      HasType env Γ x A →
      HasType env Γ (.uliftMk u v A x) (.ulift u v A)
  | uliftDown {Γ : Ctx} {u v : Level} {A x : Term} :
      HasType env Γ A (.sort (.type u)) →
      HasType env Γ x (.ulift u v A) →
      HasType env Γ (.uliftDown u v A x) A
  -- Dependent functions (Π)
  | pi {Γ : Ctx} {nm : String} {ds cs : USort} {A B : Term} :
      HasType env Γ A (.sort ds) →
      HasType env (A :: Γ) B (.sort cs) →
      HasType env Γ (.pi nm ds cs A B) (.sort (USort.piSort ds cs))
  | lam {Γ : Ctx} {nm : String} {ds cs : USort} {A B body : Term} :
      HasType env Γ A (.sort ds) →
      HasType env (A :: Γ) body B →
      HasType env (A :: Γ) B (.sort cs) →
      HasType env Γ (.lam nm A body) (.pi nm ds cs A B)
  | app {Γ : Ctx} {nm : String} {ds cs : USort} {A B f a : Term} :
      HasType env Γ f (.pi nm ds cs A B) →
      HasType env Γ a A →
      HasType env Γ (.app f a) (B.subst 0 a)
  -- Dependent pairs (Σ)
  | sigma {Γ : Ctx} {nm : String} {fs ss : USort} {A B : Term} :
      HasType env Γ A (.sort fs) →
      HasType env (A :: Γ) B (.sort ss) →
      HasType env Γ (.sigma nm fs ss A B) (.sort (USort.sigmaSort fs ss))
  | pair {Γ : Ctx} {nm : String} {fs ss : USort} {A B a b : Term} :
      HasType env Γ (.sigma nm fs ss A B) (.sort (USort.sigmaSort fs ss)) →
      HasType env Γ a A →
      HasType env Γ b (B.subst 0 a) →
      HasType env Γ (.pair a b (.sigma nm fs ss A B)) (.sigma nm fs ss A B)
  | fst {Γ : Ctx} {nm : String} {fs ss : USort} {A B p : Term} :
      HasType env Γ p (.sigma nm fs ss A B) →
      HasType env Γ (.fst p) A
  | snd {Γ : Ctx} {nm : String} {fs ss : USort} {A B p : Term} :
      HasType env Γ p (.sigma nm fs ss A B) →
      HasType env Γ (.snd p) (B.subst 0 (.fst p))
  -- Strict proof-irrelevant `SProp` primitives
  | unitS (Γ : Ctx) : HasType env Γ .unitS (.sort .sprop)
  | ttS (Γ : Ctx) : HasType env Γ .ttS .unitS
  | emptyS (Γ : Ctx) : HasType env Γ .emptyS (.sort .sprop)
  | exfalso {Γ : Ctx} {s : USort} {A p : Term} :
      HasType env Γ A (.sort s) →
      HasType env Γ p .emptyS →
      HasType env Γ (.exfalso A p) A
  -- Finite base types in `Type 0`
  | unit (Γ : Ctx) : HasType env Γ .unit (.sort .type0)
  | tt (Γ : Ctx) : HasType env Γ .tt .unit
  | unitRec {Γ : Ctx} {ms : USort} {m onTt sc : Term} :
      HasType env Γ m (.pi "_" .type0 ms.sortOf .unit (.sort ms)) →
      HasType env Γ onTt (.app m .tt) →
      HasType env Γ sc .unit →
      HasType env Γ (.unitRec ms m onTt sc) (.app m sc)
  | empty (Γ : Ctx) : HasType env Γ .empty (.sort .type0)
  | emptyRec {Γ : Ctx} {ms : USort} {m sc : Term} :
      HasType env Γ m (.pi "_" .type0 ms.sortOf .empty (.sort ms)) →
      HasType env Γ sc .empty →
      HasType env Γ (.emptyRec ms m sc) (.app m sc)
  | bool (Γ : Ctx) : HasType env Γ .bool (.sort .type0)
  | btrue (Γ : Ctx) : HasType env Γ .btrue .bool
  | bfalse (Γ : Ctx) : HasType env Γ .bfalse .bool
  | boolRec {Γ : Ctx} {ms : USort} {m onT onF sc : Term} :
      HasType env Γ m (.pi "_" .type0 ms.sortOf .bool (.sort ms)) →
      HasType env Γ onT (.app m .btrue) →
      HasType env Γ onF (.app m .bfalse) →
      HasType env Γ sc .bool →
      HasType env Γ (.boolRec ms m onT onF sc) (.app m sc)
  -- Well-founded trees (`W`-types in `Type u`)
  | wType {Γ : Ctx} {u : Level} {A B : Term} :
      HasType env Γ A (.sort (.type u)) →
      HasType env Γ B (.pi "_" (.type u) (.type (.succ u)) A (.sort (.type u))) →
      HasType env Γ (.wType u A B) (.sort (.type u))
  | sup {Γ : Ctx} {u : Level} {A B a f : Term} :
      HasType env Γ (.wType u A B) (.sort (.type u)) →
      HasType env Γ a A →
      HasType env Γ f (.pi "_" (.type u) (.type u) (.app B a) ((Term.wType u A B).shift 1 0)) →
      HasType env Γ (.sup u A B a f) (.wType u A B)
  | wRec {Γ : Ctx} {u : Level} {A B : Term} {ms : USort} {m step sc : Term} :
      HasType env Γ (.wType u A B) (.sort (.type u)) →
      HasType env Γ m (.pi "_" (.type u) ms.sortOf (.wType u A B) (.sort ms)) →
      HasType env Γ step (Term.wStepType u A B ms m) →
      HasType env Γ sc (.wType u A B) →
      HasType env Γ (.wRec u A B ms m step sc) (.app m sc)
  -- Native effective quotients (`Quot` in `Type u`)
  | quot {Γ : Ctx} {u : Level} {A R E : Term} :
      HasType env Γ A (.sort (.type u)) →
      HasType env Γ R (.pi "_" (.type u) (.type u) A (.pi "_" (.type u) (.type .zero) (A.shift 1 0) (.sort .sprop))) →
      HasType env Γ E (Term.isEquivType u A R) →
      HasType env Γ (.quot u A R E) (.sort (.type u))
  | quotMk {Γ : Ctx} {u : Level} {A R E a : Term} :
      HasType env Γ (.quot u A R E) (.sort (.type u)) →
      HasType env Γ a A →
      HasType env Γ (.quotMk u A R E a) (.quot u A R E)
  | quotRec {Γ : Ctx} {u : Level} {A R E : Term} {ms : USort} {m onMk resp sc : Term} :
      HasType env Γ (.quot u A R E) (.sort (.type u)) →
      HasType env Γ m (.pi "_" (.type u) ms.sortOf (.quot u A R E) (.sort ms)) →
      HasType env Γ onMk (Term.quotOnMkType u A R E ms m) →
      HasType env Γ resp (Term.quotRespType u A R E ms m onMk) →
      HasType env Γ sc (.quot u A R E) →
      HasType env Γ (.quotRec u A R E ms m onMk resp sc) (.app m sc)
  -- Full structural OTT (`ObsEq`, `Refl`, `SubstS`, `Cast`, `CastRefl`)
  | obsEq {Γ : Ctx} {s : USort} {A a b : Term} :
      HasType env Γ A (.sort s) →
      HasType env Γ a A →
      HasType env Γ b A →
      HasType env Γ (.obsEq s A a b) (.sort .sprop)
  | refl {Γ : Ctx} {s : USort} {A a : Term} :
      HasType env Γ A (.sort s) →
      HasType env Γ a A →
      HasType env Γ (.refl s A a) (.obsEq s A a a)
  | substS {Γ : Ctx} {s : USort} {A P a b e p : Term} :
      HasType env Γ A (.sort s) →
      HasType env Γ P (.pi "_" s (.type .zero) A (.sort .sprop)) →
      HasType env Γ a A →
      HasType env Γ b A →
      HasType env Γ e (.obsEq s A a b) →
      HasType env Γ p (.app P a) →
      HasType env Γ (.substS s A P a b e p) (.app P b)
  | cast {Γ : Ctx} {u : Level} {A B e v : Term} :
      HasType env Γ A (.sort (.type u)) →
      HasType env Γ B (.sort (.type u)) →
      HasType env Γ e (.obsEq (.type (.succ u)) (.sort (.type u)) A B) →
      HasType env Γ v A →
      HasType env Γ (.cast u A B e v) B
  | castRefl {Γ : Ctx} {u : Level} {A e v : Term} :
      HasType env Γ A (.sort (.type u)) →
      HasType env Γ e (.obsEq (.type (.succ u)) (.sort (.type u)) A A) →
      HasType env Γ v A →
      HasType env Γ (.castRefl u A e v) (.obsEq (.type u) A (.cast u A A e v) v)
  -- Conversion (strict non-cumulative type equality at a common sort `s`)
  | conv {Γ : Ctx} {s : USort} {t A B : Term} :
      HasType env Γ t A →
      HasType env Γ B (.sort s) →
      DefEq env Γ A B (.sort s) →
      HasType env Γ t B
  -- Forward WHNF reduction of a synthesized type (always preserves denotation via `parRed_sound`)
  | convRed {Γ : Ctx} {t A A' : Term} :
      HasType env Γ t A →
      ParRedStar env A A' →
      HasType env Γ t A'

/-- Type-directed definitional equality `env; Γ ⊢ t1 ≡ t2 : A`.
    Every rule corresponds directly to a semantically exact identity in the tagged Tarski-OTT model
    AND to an executable branch in `Check.isDefEq` (ZERO untyped intermediate expansion!). -/
inductive DefEq (env : Env) : Ctx → Term → Term → Term → Prop where
  | refl (Γ : Ctx) (t A : Term) : DefEq env Γ t t A
  | redL {Γ : Ctx} {t1 t1' t2 A : Term} :
      ParRedStar env t1 t1' → DefEq env Γ t1' t2 A → DefEq env Γ t1 t2 A
  | redR {Γ : Ctx} {t1 t2 t2' A : Term} :
      ParRedStar env t2 t2' → DefEq env Γ t1 t2' A → DefEq env Γ t1 t2 A
  | redTy {Γ : Ctx} {t1 t2 A A' : Term} :
      ParRedStar env A A' → DefEq env Γ t1 t2 A' → DefEq env Γ t1 t2 A
  -- Strict proof irrelevance for `SProp`
  | spropIrrel {Γ : Ctx} {t1 t2 A : Term} :
      HasType env Γ A (.sort .sprop) → DefEq env Γ t1 t2 A
  -- Type-directed η-rules (`Π`, `Σ`, `ULift`, `Unit`, `Empty`)
  | etaPi {Γ : Ctx} {nm : String} {ds cs : USort} {A B f g : Term} :
      DefEq env (A :: Γ) (.app (f.shift 1 0) (.var 0)) (.app (g.shift 1 0) (.var 0)) B →
      DefEq env Γ f g (.pi nm ds cs A B)
  | etaSigma {Γ : Ctx} {nm : String} {fs ss : USort} {A B p q : Term} :
      DefEq env Γ (.fst p) (.fst q) A →
      DefEq env Γ (.snd p) (.snd q) (B.subst 0 (.fst p)) →
      DefEq env Γ p q (.sigma nm fs ss A B)
  | etaULift {Γ : Ctx} {u v : Level} {A x y : Term} :
      DefEq env Γ (.uliftDown u v A x) (.uliftDown u v A y) A →
      DefEq env Γ x y (.ulift u v A)
  | etaUnit {Γ : Ctx} (x y : Term) : DefEq env Γ x y .unit
  | etaEmpty {Γ : Ctx} (x y : Term) : DefEq env Γ x y .empty
  -- Canonical value structural equality (`Bool`, `W.sup`, `Quot.quotMk`)
  | btrueEq (Γ : Ctx) : DefEq env Γ .btrue .btrue .bool
  | bfalseEq (Γ : Ctx) : DefEq env Γ .bfalse .bfalse .bool
  | supEq {Γ : Ctx} {u u1 u2 : Level} {A B A1 B1 A2 B2 a1 f1 a2 f2 : Term} :
      DefEq env Γ a1 a2 A →
      DefEq env Γ f1 f2 (.pi "_" (.type u) (.type u) (.app B a1) ((Term.wType u A B).shift 1 0)) →
      DefEq env Γ (.sup u1 A1 B1 a1 f1) (.sup u2 A2 B2 a2 f2) (.wType u A B)
  | quotMkEq {Γ : Ctx} {u u1 u2 : Level} {A R E A1 R1 E1 A2 R2 E2 a1 a2 : Term} :
      DefEq env Γ a1 a2 A →
      DefEq env Γ (.quotMk u1 A1 R1 E1 a1) (.quotMk u2 A2 R2 E2 a2) (.quot u A R E)
  -- Canonical type structural equality (at `.sort s`)
  | sortEq {Γ : Ctx} {s1 s2 s : USort} :
      s1.eqv s2 = true → DefEq env Γ (.sort s1) (.sort s2) (.sort s)
  | uliftEq {Γ : Ctx} {u1 v1 u2 v2 : Level} {A1 A2 : Term} {s : USort} :
      u1.eqv u2 = true → v1.eqv v2 = true →
      DefEq env Γ A1 A2 (.sort (.type u1)) →
      DefEq env Γ (.ulift u1 v1 A1) (.ulift u2 v2 A2) (.sort s)
  | piEq {Γ : Ctx} {n1 n2 : String} {ds1 cs1 ds2 cs2 s : USort} {A1 B1 A2 B2 : Term} :
      ds1.eqv ds2 = true → cs1.eqv cs2 = true →
      DefEq env Γ A1 A2 (.sort ds1) →
      DefEq env (A1 :: Γ) B1 B2 (.sort cs1) →
      DefEq env Γ (.pi n1 ds1 cs1 A1 B1) (.pi n2 ds2 cs2 A2 B2) (.sort s)
  | sigmaEq {Γ : Ctx} {n1 n2 : String} {fs1 ss1 fs2 ss2 s : USort} {A1 B1 A2 B2 : Term} :
      fs1.eqv fs2 = true → ss1.eqv ss2 = true →
      DefEq env Γ A1 A2 (.sort fs1) →
      DefEq env (A1 :: Γ) B1 B2 (.sort ss1) →
      DefEq env Γ (.sigma n1 fs1 ss1 A1 B1) (.sigma n2 fs2 ss2 A2 B2) (.sort s)
  | unitSEq (Γ : Ctx) (s : USort) : DefEq env Γ .unitS .unitS (.sort s)
  | emptySEq (Γ : Ctx) (s : USort) : DefEq env Γ .emptyS .emptyS (.sort s)
  | unitEq (Γ : Ctx) (s : USort) : DefEq env Γ .unit .unit (.sort s)
  | emptyEq (Γ : Ctx) (s : USort) : DefEq env Γ .empty .empty (.sort s)
  | boolEq (Γ : Ctx) (s : USort) : DefEq env Γ .bool .bool (.sort s)
  | wTypeEq {Γ : Ctx} {u1 u2 : Level} {A1 B1 A2 B2 : Term} {s : USort} :
      u1.eqv u2 = true →
      DefEq env Γ A1 A2 (.sort (.type u1)) →
      DefEq env Γ B1 B2 (.pi "_" (.type u1) (.type (.succ u1)) A1 (.sort (.type u1))) →
      DefEq env Γ (.wType u1 A1 B1) (.wType u2 A2 B2) (.sort s)
  | quotEq {Γ : Ctx} {u1 u2 : Level} {A1 R1 E1 A2 R2 E2 : Term} {s : USort} :
      u1.eqv u2 = true →
      DefEq env Γ A1 A2 (.sort (.type u1)) →
      DefEq env Γ R1 R2 (.pi "_" (.type u1) (.type u1) A1 (.pi "_" (.type u1) (.type .zero) (A1.shift 1 0) (.sort .sprop))) →
      DefEq env Γ (.quot u1 A1 R1 E1) (.quot u2 A2 R2 E2) (.sort s)
  | obsEqCong {Γ : Ctx} {s1 s2 s : USort} {A1 l1 r1 A2 l2 r2 : Term} :
      s1.eqv s2 = true →
      DefEq env Γ A1 A2 (.sort s1) →
      DefEq env Γ l1 l2 A1 →
      DefEq env Γ r1 r2 A1 →
      DefEq env Γ (.obsEq s1 A1 l1 r1) (.obsEq s2 A2 l2 r2) (.sort s)
  -- Neutral equality lifted to typed `DefEq`
  | neu {Γ : Ctx} {n1 n2 A T : Term} :
      DefEqNeu env Γ n1 n2 T → DefEq env Γ n1 n2 A

/-- Structural equality on neutral terms, synthesizing their common type `T`. -/
inductive DefEqNeu (env : Env) : Ctx → Term → Term → Term → Prop where
  | var {Γ : Ctx} {ix : Ix} {A : Term} :
      Γ[ix]? = some A → DefEqNeu env Γ (.var ix) (.var ix) (A.shift (ix + 1) 0)
  | const {Γ : Ctx} {name : String} {ls1 ls2 : List Level} {d : Decl} :
      env.lookup name = some d →
      (Env.declUnivParams d).length = ls1.length →
      LevelsEqv ls1 ls2 →
      DefEqNeu env Γ (.const name ls1) (.const name ls2)
        ((Env.declType d).substLevels (Env.levelMap (Env.declUnivParams d) ls1))
  | app {Γ : Ctx} {nm : String} {ds cs : USort} {f1 f2 a1 a2 fTy A B : Term} :
      DefEqNeu env Γ f1 f2 fTy →
      ParRedStar env fTy (.pi nm ds cs A B) →
      DefEq env Γ a1 a2 A →
      DefEqNeu env Γ (.app f1 a1) (.app f2 a2) (B.subst 0 a1)
  | fst {Γ : Ctx} {nm : String} {fs ss : USort} {p1 p2 pTy A B : Term} :
      DefEqNeu env Γ p1 p2 pTy →
      ParRedStar env pTy (.sigma nm fs ss A B) →
      DefEqNeu env Γ (.fst p1) (.fst p2) A
  | snd {Γ : Ctx} {nm : String} {fs ss : USort} {p1 p2 pTy A B : Term} :
      DefEqNeu env Γ p1 p2 pTy →
      ParRedStar env pTy (.sigma nm fs ss A B) →
      DefEqNeu env Γ (.snd p1) (.snd p2) (B.subst 0 (.fst p1))
  | uliftDown {Γ : Ctx} {u1 v1 u2 v2 : Level} {A1 A2 x1 x2 : Term} :
      u1.eqv u2 = true → v1.eqv v2 = true →
      DefEq env Γ A1 A2 (.sort (.type u1)) →
      DefEq env Γ x1 x2 (.ulift u1 v1 A1) →
      DefEqNeu env Γ (.uliftDown u1 v1 A1 x1) (.uliftDown u2 v2 A2 x2) A1
  | exfalso {Γ : Ctx} {s : USort} {A1 p1 A2 p2 : Term} :
      HasType env Γ A1 (.sort s) →
      DefEq env Γ A1 A2 (.sort s) →
      DefEqNeu env Γ (.exfalso A1 p1) (.exfalso A2 p2) A1
  | unitRec {Γ : Ctx} {ms1 ms2 : USort} {m1 o1 sc1 m2 o2 sc2 : Term} :
      ms1.eqv ms2 = true →
      DefEq env Γ m1 m2 (.pi "_" .type0 ms1.sortOf .unit (.sort ms1)) →
      DefEq env Γ o1 o2 (.app m1 .tt) →
      DefEq env Γ sc1 sc2 .unit →
      DefEqNeu env Γ (.unitRec ms1 m1 o1 sc1) (.unitRec ms2 m2 o2 sc2) (.app m1 sc1)
  | emptyRec {Γ : Ctx} {ms1 ms2 : USort} {m1 sc1 m2 sc2 : Term} :
      ms1.eqv ms2 = true →
      DefEq env Γ m1 m2 (.pi "_" .type0 ms1.sortOf .empty (.sort ms1)) →
      DefEq env Γ sc1 sc2 .empty →
      DefEqNeu env Γ (.emptyRec ms1 m1 sc1) (.emptyRec ms2 m2 sc2) (.app m1 sc1)
  | boolRec {Γ : Ctx} {ms1 ms2 : USort} {m1 t1 f1 sc1 m2 t2 f2 sc2 : Term} :
      ms1.eqv ms2 = true →
      DefEq env Γ m1 m2 (.pi "_" .type0 ms1.sortOf .bool (.sort ms1)) →
      DefEq env Γ t1 t2 (.app m1 .btrue) →
      DefEq env Γ f1 f2 (.app m1 .bfalse) →
      DefEq env Γ sc1 sc2 .bool →
      DefEqNeu env Γ (.boolRec ms1 m1 t1 f1 sc1) (.boolRec ms2 m2 t2 f2 sc2) (.app m1 sc1)
  | wRec {Γ : Ctx} {u1 u2 : Level} {A1 B1 A2 B2 : Term} {ms1 ms2 : USort}
      {m1 st1 sc1 m2 st2 sc2 : Term} :
      u1.eqv u2 = true → ms1.eqv ms2 = true →
      DefEq env Γ A1 A2 (.sort (.type u1)) →
      DefEq env Γ B1 B2 (.pi "_" (.type u1) (.type (.succ u1)) A1 (.sort (.type u1))) →
      DefEq env Γ m1 m2 (.pi "_" (.type u1) ms1.sortOf (.wType u1 A1 B1) (.sort ms1)) →
      DefEq env Γ st1 st2 (Term.wStepType u1 A1 B1 ms1 m1) →
      DefEq env Γ sc1 sc2 (.wType u1 A1 B1) →
      DefEqNeu env Γ (.wRec u1 A1 B1 ms1 m1 st1 sc1) (.wRec u2 A2 B2 ms2 m2 st2 sc2) (.app m1 sc1)
  | quotRec {Γ : Ctx} {u1 u2 : Level} {A1 R1 E1 A2 R2 E2 : Term} {ms1 ms2 : USort}
      {m1 o1 rp1 sc1 m2 o2 rp2 sc2 : Term} :
      u1.eqv u2 = true → ms1.eqv ms2 = true →
      DefEq env Γ A1 A2 (.sort (.type u1)) →
      DefEq env Γ R1 R2 (.pi "_" (.type u1) (.type u1) A1 (.pi "_" (.type u1) (.type .zero) (A1.shift 1 0) (.sort .sprop))) →
      DefEq env Γ m1 m2 (.pi "_" (.type u1) ms1.sortOf (.quot u1 A1 R1 E1) (.sort ms1)) →
      DefEq env Γ o1 o2 (Term.quotOnMkType u1 A1 R1 E1 ms1 m1) →
      DefEq env Γ sc1 sc2 (.quot u1 A1 R1 E1) →
      DefEqNeu env Γ (.quotRec u1 A1 R1 E1 ms1 m1 o1 rp1 sc1)
        (.quotRec u2 A2 R2 E2 ms2 m2 o2 rp2 sc2) (.app m1 sc1)
  | cast {Γ : Ctx} {u1 u2 : Level} {f1 t1 e1 v1 f2 t2 e2 v2 : Term} :
      u1.eqv u2 = true →
      DefEq env Γ f1 f2 (.sort (.type u1)) →
      DefEq env Γ t1 t2 (.sort (.type u1)) →
      DefEq env Γ v1 v2 f1 →
      DefEqNeu env Γ (.cast u1 f1 t1 e1 v1) (.cast u2 f2 t2 e2 v2) t1

end

-- ==================== 3. Well-Formed Contexts & Append-Only Global Environments ====================

inductive WfCtx (env : Env) : Ctx → Prop where
  | nil : WfCtx env []
  | cons {Γ : Ctx} {A : Term} {s : USort} :
      WfCtx env Γ → HasType env Γ A (.sort s) → WfCtx env (A :: Γ)

inductive WfEnv : Env → Prop where
  | empty : WfEnv []
  | axiomDecl {env : Env} {name : String} {ups : List String} {ty : Term} {s : USort} {isNc : Bool} :
      WfEnv env →
      env.lookup name = none →
      ups.Nodup →
      (∀ u ∈ ty.collectUnivParams, u ∈ ups) →
      HasType env [] ty (.sort s) →
      WfEnv ((name, .axiomDecl ups ty isNc) :: env)
  | defDecl {env : Env} {name : String} {ups : List String} {ty body : Term} {s : USort}
      {isThm isNc : Bool} :
      WfEnv env →
      env.lookup name = none →
      ups.Nodup →
      (∀ u ∈ ty.collectUnivParams, u ∈ ups) →
      (∀ u ∈ body.collectUnivParams, u ∈ ups) →
      HasType env [] ty (.sort s) →
      HasType env [] body ty →
      (isThm = true → s = .sprop) →
      (isNc = false → isThm = false →
        ∀ c ∈ body.collectConsts, env.isNoncomputable c = false) →
      WfEnv ((name, .defDecl ups ty body isThm isNc) :: env)

end Aletheia
