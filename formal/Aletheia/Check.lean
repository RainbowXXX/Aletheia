import Aletheia.Spec

namespace Aletheia.Check

/-!
# Total Syntactic Type Checker & WHNF Engine (`Check.lean`)

100% total (0 `partial`, 0 `for` loops), operating directly on `Aletheia.Term` with explicit
depth-indexed `fuel : Nat`. Designed to mirror the Rust kernel 1-to-1 and satisfy
unconditional soundness w.r.t. `Spec.lean` (`HasType`, `DefEq`, `DefEqNeu`, `ParRedStar`, `WfEnv`)
with ZERO semantic assumptions.
-/

-- ==================== 1. Pure Syntactic WHNF Reducer ====================

/-- Weak-head normal form reduction directly on `Aletheia.Term`.
    Every single reduction step is a genuine `ParRed env` step (proved unconditionally in `whnf_sound`). -/
def whnf : Nat → Env → Term → KResult Term
  | 0, _, _ => .error .fuelExhausted
  | fuel + 1, env, t =>
    match t with
    | .const name ls =>
      match env.lookup name with
      | some (.defDecl ups _ body _ _) =>
        if ups.length == ls.length then
          whnf fuel env (body.substLevels (Env.levelMap ups ls))
        else
          .ok (.const name ls)
      | _ => .ok (.const name ls)
    | .uliftDown u v A x => do
      let x' ← whnf fuel env x
      match x' with
      | .uliftMk _ _ _ val => whnf fuel env val
      | _ => .ok (.uliftDown u v A x')
    | .app f a => do
      let f' ← whnf fuel env f
      match f' with
      | .lam _ _ body => whnf fuel env (body.subst 0 a)
      | _ => .ok (.app f' a)
    | .fst p => do
      let p' ← whnf fuel env p
      match p' with
      | .pair a _ _ => whnf fuel env a
      | _ => .ok (.fst p')
    | .snd p => do
      let p' ← whnf fuel env p
      match p' with
      | .pair _ b _ => whnf fuel env b
      | _ => .ok (.snd p')
    | .unitRec ms m o sc => do
      let sc' ← whnf fuel env sc
      match sc' with
      | .tt => whnf fuel env o
      | _ => .ok (.unitRec ms m o sc')
    | .boolRec ms m onT onF sc => do
      let sc' ← whnf fuel env sc
      match sc' with
      | .btrue => whnf fuel env onT
      | .bfalse => whnf fuel env onF
      | _ => .ok (.boolRec ms m onT onF sc')
    | .wRec u A B ms m st sc => do
      let sc' ← whnf fuel env sc
      match sc' with
      | .sup _ _ _ a f => whnf fuel env (Term.wRecSupRHS u A B ms m st a f)
      | _ => .ok (.wRec u A B ms m st sc')
    | .quotRec u A R E ms m onMk resp sc => do
      let sc' ← whnf fuel env sc
      match sc' with
      | .quotMk _ _ _ _ a => whnf fuel env (.app onMk a)
      | _ => .ok (.quotRec u A R E ms m onMk resp sc')
    | .obsEq s ty l r =>
      match s with
      | .sprop => .ok .unitS
      | .type lu => do
        let ty' ← whnf fuel env ty
        match ty' with
        | .sort .sprop =>
          if lu.eqv .zero then
            whnf fuel env (Term.andS (Term.impS l r) (Term.impS r l))
          else
            .ok (.obsEq (.type lu) ty' l r)
        | .ulift u v A =>
          whnf fuel env (.obsEq (.type u) A (.uliftDown u v A l) (.uliftDown u v A r))
        | .pi nm ds cs A B =>
          if !cs.isSProp then
            whnf fuel env (Term.obsEqPiValRHS nm ds cs A B l r)
          else
            .ok (.obsEq (.type lu) ty' l r)
        | .sigma _ fs ss A B =>
          if !(fs.isSProp && ss.isSProp) then
            whnf fuel env (Term.obsEqSigmaValRHS fs ss A B l r)
          else
            .ok (.obsEq (.type lu) ty' l r)
        | .unit => .ok .unitS
        | .empty => .ok .unitS
        | .bool => do
          let l' ← whnf fuel env l
          let r' ← whnf fuel env r
          match l', r' with
          | .btrue, .btrue => .ok .unitS
          | .bfalse, .bfalse => .ok .unitS
          | .btrue, .bfalse => .ok .emptyS
          | .bfalse, .btrue => .ok .emptyS
          | _, _ => .ok (.obsEq (.type lu) .bool l' r')
        | .wType u A B => do
          let l' ← whnf fuel env l
          let r' ← whnf fuel env r
          match l', r' with
          | .sup _ _ _ a1 f1, .sup _ _ _ a2 f2 =>
            whnf fuel env (Term.obsEqWValRHS u A B a1 f1 a2 f2)
          | _, _ => .ok (.obsEq (.type lu) (.wType u A B) l' r')
        | .quot u A R E => do
          let l' ← whnf fuel env l
          let r' ← whnf fuel env r
          match l', r' with
          | .quotMk _ _ _ _ a, .quotMk _ _ _ _ b =>
            whnf fuel env (.app (.app R a) b)
          | _, _ => .ok (.obsEq (.type lu) (.quot u A R E) l' r')
        | .sort (.type u) =>
          if lu.eqv (.succ u) then do
            let l' ← whnf fuel env l
            let r' ← whnf fuel env r
            match l', r' with
            | .sort s1, .sort s2 =>
              match s1.decideEq s2 with
              | .equal => .ok .unitS
              | .disjoint => .ok .emptyS
              | .unknown => .ok (.obsEq (.type lu) (.sort (.type u)) l' r')
            | .unit, .unit => .ok .unitS
            | .empty, .empty => .ok .unitS
            | .bool, .bool => .ok .unitS
            | .ulift u1 v1 A1, .ulift u2 v2 A2 =>
              match u1.decideEq u2, v1.decideEq v2 with
              | .equal, .equal => whnf fuel env (.obsEq (.type (.succ u1)) (.sort (.type u1)) A1 A2)
              | .disjoint, _ => .ok .emptyS
              | _, .disjoint => .ok .emptyS
              | _, _ => .ok (.obsEq (.type lu) (.sort (.type u)) l' r')
            | .pi _ ds1 cs1 A1 B1, .pi _ ds2 cs2 A2 B2 =>
              match ds1.decideEq ds2, cs1.decideEq cs2 with
              | .equal, .equal => whnf fuel env (Term.obsEqPiTyRHS ds1 cs1 A1 B1 A2 B2)
              | .disjoint, _ => .ok .emptyS
              | _, .disjoint => .ok .emptyS
              | _, _ => .ok (.obsEq (.type lu) (.sort (.type u)) l' r')
            | .sigma _ fs1 ss1 A1 B1, .sigma _ fs2 ss2 A2 B2 =>
              match fs1.decideEq fs2, ss1.decideEq ss2 with
              | .equal, .equal => whnf fuel env (Term.obsEqSigmaTyRHS fs1 ss1 A1 B1 A2 B2)
              | .disjoint, _ => .ok .emptyS
              | _, .disjoint => .ok .emptyS
              | _, _ => .ok (.obsEq (.type lu) (.sort (.type u)) l' r')
            | .wType u1 A1 B1, .wType u2 A2 B2 =>
              match u1.decideEq u2 with
              | .equal => whnf fuel env (Term.obsEqWTyRHS u1 A1 B1 A2 B2)
              | .disjoint => .ok .emptyS
              | .unknown => .ok (.obsEq (.type lu) (.sort (.type u)) l' r')
            | .quot u1 A1 R1 _, .quot u2 A2 R2 _ =>
              match u1.decideEq u2 with
              | .equal => whnf fuel env (Term.obsEqQuotTyRHS u1 A1 R1 A2 R2)
              | .disjoint => .ok .emptyS
              | .unknown => .ok (.obsEq (.type lu) (.sort (.type u)) l' r')
            | _, _ =>
              match Term.typeHeadTag? l', Term.typeHeadTag? r' with
              | some t1, some t2 =>
                if t1 != t2 then .ok .emptyS
                else .ok (.obsEq (.type lu) (.sort (.type u)) l' r')
              | _, _ => .ok (.obsEq (.type lu) (.sort (.type u)) l' r')
          else
            .ok (.obsEq (.type lu) ty' l r)
        | _ => .ok (.obsEq (.type lu) ty' l r)
    | .cast u fTy tTy eq val => do
      let f' ← whnf fuel env fTy
      let t' ← whnf fuel env tTy
      match f', t' with
      | .sort s1, .sort s2 =>
        if s1.eqv s2 then whnf fuel env val else .ok (.cast u f' t' eq val)
      | .unit, .unit => whnf fuel env val
      | .empty, .empty => whnf fuel env val
      | .bool, .bool => whnf fuel env val
      | .ulift u1 v1 A1, .ulift u2 v2 A2 =>
        if u1.eqv u2 && v1.eqv v2 then
          whnf fuel env (.uliftMk u2 v2 A2 (.cast u1 A1 A2 eq (.uliftDown u1 v1 A1 val)))
        else
          .ok (.cast u f' t' eq val)
      | .pi nm ds1 cs1 A1 B1, .pi _ ds2 cs2 A2 B2 =>
        if ds1.eqv ds2 && cs1.eqv cs2 then
          whnf fuel env (Term.castPiRHS nm ds1 cs1 A1 B1 A2 B2 eq val)
        else
          .ok (.cast u f' t' eq val)
      | .sigma nm fs1 ss1 A1 B1, .sigma _ fs2 ss2 A2 B2 =>
        if fs1.eqv fs2 && ss1.eqv ss2 then
          whnf fuel env (Term.castSigmaRHS nm fs1 ss1 A1 B1 A2 B2 eq val)
        else
          .ok (.cast u f' t' eq val)
      | .wType u1 A1 B1, .wType u2 A2 B2 =>
        if u1.eqv u2 then do
          let v' ← whnf fuel env val
          match v' with
          | .sup _ _ _ a f => whnf fuel env (Term.castWRHS u u1 u2 A1 B1 A2 B2 eq a f)
          | _ => .ok (.cast u f' t' eq v')
        else
          .ok (.cast u f' t' eq val)
      | .quot u1 A1 _ _, .quot u2 A2 R2 E2 =>
        if u1.eqv u2 then do
          let v' ← whnf fuel env val
          match v' with
          | .quotMk _ _ _ _ a => whnf fuel env (Term.castQuotRHS u1 u2 A1 A2 R2 E2 eq a)
          | _ => .ok (.cast u f' t' eq v')
        else
          .ok (.cast u f' t' eq val)
      | _, _ => .ok (.cast u f' t' eq val)
    | other => .ok other

/-- Pointwise algebraic equality on level lists. -/
def levelsEqvBool : List Level → List Level → Bool
  | [], [] => true
  | l1 :: ls1, l2 :: ls2 => l1.eqv l2 && levelsEqvBool ls1 ls2
  | _, _ => false

-- ==================== 2. Mutually Recursive Type-Directed Conversion & Bidirectional Checker ====================

mutual

/-- Type-directed definitional equality `isDefEq fuel env Γ t1 t2 ty`:
    returns `.ok true` ONLY when `DefEq env Γ t1 t2 ty` holds! -/
def isDefEq : Nat → Env → Ctx → Term → Term → Term → KResult Bool
  | 0, _, _, _, _, _ => .error .fuelExhausted
  | fuel + 1, env, Γ, t1, t2, ty => do
    -- Fast path: exact syntactic identity (`DecidableEq Term`)
    if t1 = t2 then
      return true
    -- Strict `SProp` proof irrelevance: if `ty : SProp`, any two terms at `ty` are equal!
    match checkType fuel env Γ ty with
    | .ok .sprop => return true
    | _ =>
      let tyW ← whnf fuel env ty
      match tyW with
      | .pi _ _ _ A B =>
        isDefEq fuel env (A :: Γ)
          (.app (t1.shift 1 0) (.var 0))
          (.app (t2.shift 1 0) (.var 0))
          B
      | .sigma _ _ _ A B => do
        let ok1 ← isDefEq fuel env Γ (.fst t1) (.fst t2) A
        if !ok1 then return false
        isDefEq fuel env Γ (.snd t1) (.snd t2) (B.subst 0 (.fst t1))
      | .ulift u v A =>
        isDefEq fuel env Γ (.uliftDown u v A t1) (.uliftDown u v A t2) A
      | .unit => return true
      | .empty => return true
      | _ => do
        let w1 ← whnf fuel env t1
        let w2 ← whnf fuel env t2
        if w1 = w2 then
          return true
        match tyW with
        | .bool =>
          match w1, w2 with
          | .btrue, .btrue => return true
          | .bfalse, .bfalse => return true
          | _, _ =>
            match isDefEqNeu fuel env Γ w1 w2 with
            | .ok _ => return true
            | .error .fuelExhausted => .error .fuelExhausted
            | .error _ => return false
        | .wType u A B =>
          match w1, w2 with
          | .sup _ _ _ a1 f1, .sup _ _ _ a2 f2 => do
            let okA ← isDefEq fuel env Γ a1 a2 A
            if !okA then return false
            isDefEq fuel env Γ f1 f2
              (.pi "_" (.type u) (.type u) (.app B a1) ((Term.wType u A B).shift 1 0))
          | _, _ =>
            match isDefEqNeu fuel env Γ w1 w2 with
            | .ok _ => return true
            | .error .fuelExhausted => .error .fuelExhausted
            | .error _ => return false
        | .quot _ A _ _ =>
          match w1, w2 with
          | .quotMk _ _ _ _ a1, .quotMk _ _ _ _ a2 =>
            isDefEq fuel env Γ a1 a2 A
          | _, _ =>
            match isDefEqNeu fuel env Γ w1 w2 with
            | .ok _ => return true
            | .error .fuelExhausted => .error .fuelExhausted
            | .error _ => return false
        | .sort _ =>
          match w1, w2 with
          | .sort s1, .sort s2 => return s1.eqv s2
          | .ulift u1 v1 A1, .ulift u2 v2 A2 =>
            if u1.eqv u2 && v1.eqv v2 then
              isDefEq fuel env Γ A1 A2 (.sort (.type u1))
            else return false
          | .pi _ ds1 cs1 A1 B1, .pi _ ds2 cs2 A2 B2 =>
            if ds1.eqv ds2 && cs1.eqv cs2 then do
              let okA ← isDefEq fuel env Γ A1 A2 (.sort ds1)
              if !okA then return false
              isDefEq fuel env (A1 :: Γ) B1 B2 (.sort cs1)
            else return false
          | .sigma _ fs1 ss1 A1 B1, .sigma _ fs2 ss2 A2 B2 =>
            if fs1.eqv fs2 && ss1.eqv ss2 then do
              let okA ← isDefEq fuel env Γ A1 A2 (.sort fs1)
              if !okA then return false
              isDefEq fuel env (A1 :: Γ) B1 B2 (.sort ss1)
            else return false
          | .unitS, .unitS => return true
          | .emptyS, .emptyS => return true
          | .unit, .unit => return true
          | .empty, .empty => return true
          | .bool, .bool => return true
          | .wType u1 A1 B1, .wType u2 A2 B2 =>
            if u1.eqv u2 then do
              let okA ← isDefEq fuel env Γ A1 A2 (.sort (.type u1))
              if !okA then return false
              isDefEq fuel env Γ B1 B2 (.pi "_" (.type u1) (.type (.succ u1)) A1 (.sort (.type u1)))
            else return false
          | .quot u1 A1 R1 _, .quot u2 A2 R2 _ =>
            if u1.eqv u2 then do
              let okA ← isDefEq fuel env Γ A1 A2 (.sort (.type u1))
              if !okA then return false
              isDefEq fuel env Γ R1 R2
                (.pi "_" (.type u1) (.type u1) A1
                  (.pi "_" (.type u1) (.type .zero) (A1.shift 1 0) (.sort .sprop)))
            else return false
          | .obsEq s1 A1 l1 r1, .obsEq s2 A2 l2 r2 =>
            if s1.eqv s2 then do
              let okA ← isDefEq fuel env Γ A1 A2 (.sort s1)
              if !okA then return false
              let okL ← isDefEq fuel env Γ l1 l2 A1
              if !okL then return false
              isDefEq fuel env Γ r1 r2 A1
            else return false
          | _, _ =>
            match isDefEqNeu fuel env Γ w1 w2 with
            | .ok _ => return true
            | .error .fuelExhausted => .error .fuelExhausted
            | .error _ => return false
        | _ =>
          match isDefEqNeu fuel env Γ w1 w2 with
          | .ok _ => return true
          | .error .fuelExhausted => .error .fuelExhausted
          | .error _ => return false

/-- Structural comparison of neutral terms, synthesizing their common type `T`.
    Returns `.ok T` ONLY when `DefEqNeu env Γ n1 n2 T` holds! -/
def isDefEqNeu : Nat → Env → Ctx → Term → Term → KResult Term
  | 0, _, _, _, _ => .error .fuelExhausted
  | fuel + 1, env, Γ, n1, n2 =>
    match n1, n2 with
    | .var i1, .var i2 =>
      if i1 == i2 then
        match Γ[i1]? with
        | some A => .ok (A.shift (i1 + 1) 0)
        | none => .error (.unboundVar i1)
      else .error (.typeMismatch n1 n2)
    | .const c1 ls1, .const c2 ls2 =>
      if c1 == c2 && levelsEqvBool ls1 ls2 then
        match env.lookup c1 with
        | some d =>
          let ups := Env.declUnivParams d
          if ups.length == ls1.length then
            .ok ((Env.declType d).substLevels (Env.levelMap ups ls1))
          else .error (.univArityMismatch c1 ups.length ls1.length)
        | none => .error (.unknownConst c1)
      else .error (.typeMismatch n1 n2)
    | .app f1 a1, .app f2 a2 => do
      let fTy ← isDefEqNeu fuel env Γ f1 f2
      let fTyW ← whnf fuel env fTy
      match fTyW with
      | .pi _ _ _ A B => do
        let okA ← isDefEq fuel env Γ a1 a2 A
        if okA then .ok (B.subst 0 a1) else .error (.typeMismatch a1 a2)
      | _ => .error (.expectedPi fTyW)
    | .fst p1, .fst p2 => do
      let pTy ← isDefEqNeu fuel env Γ p1 p2
      let pTyW ← whnf fuel env pTy
      match pTyW with
      | .sigma _ _ _ A _ => .ok A
      | _ => .error (.expectedSigma pTyW)
    | .snd p1, .snd p2 => do
      let pTy ← isDefEqNeu fuel env Γ p1 p2
      let pTyW ← whnf fuel env pTy
      match pTyW with
      | .sigma _ _ _ _ B => .ok (B.subst 0 (.fst p1))
      | _ => .error (.expectedSigma pTyW)
    | .uliftDown u1 v1 A1 x1, .uliftDown u2 v2 A2 x2 =>
      if u1.eqv u2 && v1.eqv v2 then do
        let okA ← isDefEq fuel env Γ A1 A2 (.sort (.type u1))
        if !okA then .error (.typeMismatch A1 A2)
        else do
          let okX ← isDefEq fuel env Γ x1 x2 (.ulift u1 v1 A1)
          if okX then .ok A1 else .error (.typeMismatch x1 x2)
      else .error (.typeMismatch n1 n2)
    | .exfalso A1 _, .exfalso A2 _ => do
      let s ← checkType fuel env Γ A1
      let okA ← isDefEq fuel env Γ A1 A2 (.sort s)
      if okA then .ok A1 else .error (.typeMismatch A1 A2)
    | .unitRec ms1 m1 o1 sc1, .unitRec ms2 m2 o2 sc2 =>
      if ms1.eqv ms2 then do
        let okM ← isDefEq fuel env Γ m1 m2 (.pi "_" .type0 ms1.sortOf .unit (.sort ms1))
        if !okM then .error (.typeMismatch m1 m2)
        else do
          let okO ← isDefEq fuel env Γ o1 o2 (.app m1 .tt)
          if !okO then .error (.typeMismatch o1 o2)
          else do
            let okS ← isDefEq fuel env Γ sc1 sc2 .unit
            if okS then .ok (.app m1 sc1) else .error (.typeMismatch sc1 sc2)
      else .error (.typeMismatch n1 n2)
    | .emptyRec ms1 m1 sc1, .emptyRec ms2 m2 sc2 =>
      if ms1.eqv ms2 then do
        let okM ← isDefEq fuel env Γ m1 m2 (.pi "_" .type0 ms1.sortOf .empty (.sort ms1))
        if !okM then .error (.typeMismatch m1 m2)
        else do
          let okS ← isDefEq fuel env Γ sc1 sc2 .empty
          if okS then .ok (.app m1 sc1) else .error (.typeMismatch sc1 sc2)
      else .error (.typeMismatch n1 n2)
    | .boolRec ms1 m1 t1 f1 sc1, .boolRec ms2 m2 t2 f2 sc2 =>
      if ms1.eqv ms2 then do
        let okM ← isDefEq fuel env Γ m1 m2 (.pi "_" .type0 ms1.sortOf .bool (.sort ms1))
        if !okM then .error (.typeMismatch m1 m2)
        else do
          let okT ← isDefEq fuel env Γ t1 t2 (.app m1 .btrue)
          if !okT then .error (.typeMismatch t1 t2)
          else do
            let okF ← isDefEq fuel env Γ f1 f2 (.app m1 .bfalse)
            if !okF then .error (.typeMismatch f1 f2)
            else do
              let okS ← isDefEq fuel env Γ sc1 sc2 .bool
              if okS then .ok (.app m1 sc1) else .error (.typeMismatch sc1 sc2)
      else .error (.typeMismatch n1 n2)
    | .wRec u1 A1 B1 ms1 m1 st1 sc1, .wRec u2 A2 B2 ms2 m2 st2 sc2 =>
      if u1.eqv u2 && ms1.eqv ms2 then do
        let okA ← isDefEq fuel env Γ A1 A2 (.sort (.type u1))
        if !okA then .error (.typeMismatch A1 A2)
        else do
          let okB ← isDefEq fuel env Γ B1 B2 (.pi "_" (.type u1) (.type (.succ u1)) A1 (.sort (.type u1)))
          if !okB then .error (.typeMismatch B1 B2)
          else do
            let okM ← isDefEq fuel env Γ m1 m2 (.pi "_" (.type u1) ms1.sortOf (.wType u1 A1 B1) (.sort ms1))
            if !okM then .error (.typeMismatch m1 m2)
            else do
              let okSt ← isDefEq fuel env Γ st1 st2 (Term.wStepType u1 A1 B1 ms1 m1)
              if !okSt then .error (.typeMismatch st1 st2)
              else do
                let okSc ← isDefEq fuel env Γ sc1 sc2 (.wType u1 A1 B1)
                if okSc then .ok (.app m1 sc1) else .error (.typeMismatch sc1 sc2)
      else .error (.typeMismatch n1 n2)
    | .quotRec u1 A1 R1 E1 ms1 m1 o1 _ sc1, .quotRec u2 A2 R2 _ ms2 m2 o2 _ sc2 =>
      if u1.eqv u2 && ms1.eqv ms2 then do
        let okA ← isDefEq fuel env Γ A1 A2 (.sort (.type u1))
        if !okA then .error (.typeMismatch A1 A2)
        else do
          let okR ← isDefEq fuel env Γ R1 R2
            (.pi "_" (.type u1) (.type u1) A1
              (.pi "_" (.type u1) (.type .zero) (A1.shift 1 0) (.sort .sprop)))
          if !okR then .error (.typeMismatch R1 R2)
          else do
            let okM ← isDefEq fuel env Γ m1 m2 (.pi "_" (.type u1) ms1.sortOf (.quot u1 A1 R1 E1) (.sort ms1))
            if !okM then .error (.typeMismatch m1 m2)
            else do
              let okO ← isDefEq fuel env Γ o1 o2 (Term.quotOnMkType u1 A1 R1 E1 ms1 m1)
              if !okO then .error (.typeMismatch o1 o2)
              else do
                let okSc ← isDefEq fuel env Γ sc1 sc2 (.quot u1 A1 R1 E1)
                if okSc then .ok (.app m1 sc1) else .error (.typeMismatch sc1 sc2)
      else .error (.typeMismatch n1 n2)
    | .cast u1 f1 t1 _ v1, .cast u2 f2 t2 _ v2 =>
      if u1.eqv u2 then do
        let okF ← isDefEq fuel env Γ f1 f2 (.sort (.type u1))
        if !okF then .error (.typeMismatch f1 f2)
        else do
          let okT ← isDefEq fuel env Γ t1 t2 (.sort (.type u1))
          if !okT then .error (.typeMismatch t1 t2)
          else do
            let okV ← isDefEq fuel env Γ v1 v2 f1
            if okV then .ok t1 else .error (.typeMismatch v1 v2)
      else .error (.typeMismatch n1 n2)
    | _, _ => .error (.typeMismatch n1 n2)

/-- Type-checking a term as a sort: returns `.ok s` ONLY when `HasType env Γ A (.sort s)` holds! -/
def checkType : Nat → Env → Ctx → Term → KResult USort
  | 0, _, _, _ => .error .fuelExhausted
  | fuel + 1, env, Γ, A => do
    let ty ← infer fuel env Γ A
    let tyW ← whnf fuel env ty
    match tyW with
    | .sort s => .ok s
    | _ => .error (.expectedSort A)

/-- Checking a term against an expected type: returns `.ok ()` ONLY when `HasType env Γ t expected` holds! -/
def check : Nat → Env → Ctx → Term → Term → KResult Unit
  | 0, _, _, _, _ => .error .fuelExhausted
  | fuel + 1, env, Γ, t, expected => do
    let inferred ← infer fuel env Γ t
    let s ← checkType fuel env Γ expected
    let ok ← isDefEq fuel env Γ inferred expected (.sort s)
    if ok then .ok () else .error (.typeMismatch expected inferred)

/-- Bidirectional type synthesis covering all 37 fixed-arity constructors of `Term`.
    Returns `.ok A` ONLY when `HasType env Γ t A` holds! -/
def infer : Nat → Env → Ctx → Term → KResult Term
  | 0, _, _, _ => .error .fuelExhausted
  | fuel + 1, env, Γ, t =>
    match t with
    | .var ix =>
      match Γ[ix]? with
      | some A => .ok (A.shift (ix + 1) 0)
      | none => .error (.unboundVar ix)
    | .const name ls =>
      match env.lookup name with
      | some d =>
        let ups := Env.declUnivParams d
        if ups.length == ls.length then
          .ok ((Env.declType d).substLevels (Env.levelMap ups ls))
        else .error (.univArityMismatch name ups.length ls.length)
      | none => .error (.unknownConst name)
    | .sort s => .ok (.sort s.sortOf)
    | .ulift u v A => do
      check fuel env Γ A (.sort (.type u))
      .ok (.sort (.type (Level.mkMax u v)))
    | .uliftMk u v A x => do
      check fuel env Γ A (.sort (.type u))
      check fuel env Γ x A
      .ok (.ulift u v A)
    | .uliftDown u v A x => do
      check fuel env Γ A (.sort (.type u))
      check fuel env Γ x (.ulift u v A)
      .ok A
    | .pi _ ds cs A B => do
      check fuel env Γ A (.sort ds)
      check fuel env (A :: Γ) B (.sort cs)
      .ok (.sort (USort.piSort ds cs))
    | .lam nm A body => do
      let ds ← checkType fuel env Γ A
      let B ← infer fuel env (A :: Γ) body
      let cs ← checkType fuel env (A :: Γ) B
      .ok (.pi nm ds cs A B)
    | .app f a => do
      let fTy ← infer fuel env Γ f
      let fTyW ← whnf fuel env fTy
      match fTyW with
      | .pi _ _ _ A B => do
        check fuel env Γ a A
        .ok (B.subst 0 a)
      | _ => .error (.expectedPi fTyW)
    | .sigma _ fs ss A B => do
      check fuel env Γ A (.sort fs)
      check fuel env (A :: Γ) B (.sort ss)
      .ok (.sort (USort.sigmaSort fs ss))
    | .pair a b sigTy =>
      match sigTy with
      | .sigma nm fs ss A B => do
        check fuel env Γ (.sigma nm fs ss A B) (.sort (USort.sigmaSort fs ss))
        check fuel env Γ a A
        check fuel env Γ b (B.subst 0 a)
        .ok (.sigma nm fs ss A B)
      | _ => .error (.expectedSigma sigTy)
    | .fst p => do
      let pTy ← infer fuel env Γ p
      let pTyW ← whnf fuel env pTy
      match pTyW with
      | .sigma _ _ _ A _ => .ok A
      | _ => .error (.expectedSigma pTyW)
    | .snd p => do
      let pTy ← infer fuel env Γ p
      let pTyW ← whnf fuel env pTy
      match pTyW with
      | .sigma _ _ _ _ B => .ok (B.subst 0 (.fst p))
      | _ => .error (.expectedSigma pTyW)
    | .unitS => .ok (.sort .sprop)
    | .ttS => .ok .unitS
    | .emptyS => .ok (.sort .sprop)
    | .exfalso A p => do
      let _ ← checkType fuel env Γ A
      check fuel env Γ p .emptyS
      .ok A
    | .unit => .ok (.sort .type0)
    | .tt => .ok .unit
    | .unitRec ms m onTt sc => do
      check fuel env Γ m (.pi "_" .type0 ms.sortOf .unit (.sort ms))
      check fuel env Γ onTt (.app m .tt)
      check fuel env Γ sc .unit
      .ok (.app m sc)
    | .empty => .ok (.sort .type0)
    | .emptyRec ms m sc => do
      check fuel env Γ m (.pi "_" .type0 ms.sortOf .empty (.sort ms))
      check fuel env Γ sc .empty
      .ok (.app m sc)
    | .bool => .ok (.sort .type0)
    | .btrue => .ok .bool
    | .bfalse => .ok .bool
    | .boolRec ms m onT onF sc => do
      check fuel env Γ m (.pi "_" .type0 ms.sortOf .bool (.sort ms))
      check fuel env Γ onT (.app m .btrue)
      check fuel env Γ onF (.app m .bfalse)
      check fuel env Γ sc .bool
      .ok (.app m sc)
    | .wType u A B => do
      check fuel env Γ A (.sort (.type u))
      check fuel env Γ B (.pi "_" (.type u) (.type (.succ u)) A (.sort (.type u)))
      .ok (.sort (.type u))
    | .sup u A B a f => do
      check fuel env Γ (.wType u A B) (.sort (.type u))
      check fuel env Γ a A
      check fuel env Γ f (.pi "_" (.type u) (.type u) (.app B a) ((Term.wType u A B).shift 1 0))
      .ok (.wType u A B)
    | .wRec u A B ms m step sc => do
      check fuel env Γ (.wType u A B) (.sort (.type u))
      check fuel env Γ m (.pi "_" (.type u) ms.sortOf (.wType u A B) (.sort ms))
      check fuel env Γ step (Term.wStepType u A B ms m)
      check fuel env Γ sc (.wType u A B)
      .ok (.app m sc)
    | .quot u A R E => do
      check fuel env Γ A (.sort (.type u))
      check fuel env Γ R
        (.pi "_" (.type u) (.type u) A
          (.pi "_" (.type u) (.type .zero) (A.shift 1 0) (.sort .sprop)))
      check fuel env Γ E (Term.isEquivType u A R)
      .ok (.sort (.type u))
    | .quotMk u A R E a => do
      check fuel env Γ (.quot u A R E) (.sort (.type u))
      check fuel env Γ a A
      .ok (.quot u A R E)
    | .quotRec u A R E ms m onMk resp sc => do
      check fuel env Γ (.quot u A R E) (.sort (.type u))
      check fuel env Γ m (.pi "_" (.type u) ms.sortOf (.quot u A R E) (.sort ms))
      check fuel env Γ onMk (Term.quotOnMkType u A R E ms m)
      check fuel env Γ resp (Term.quotRespType u A R E ms m onMk)
      check fuel env Γ sc (.quot u A R E)
      .ok (.app m sc)
    | .obsEq s A l r => do
      check fuel env Γ A (.sort s)
      check fuel env Γ l A
      check fuel env Γ r A
      .ok (.sort .sprop)
    | .refl s A a => do
      check fuel env Γ A (.sort s)
      check fuel env Γ a A
      .ok (.obsEq s A a a)
    | .substS s A P a b e p => do
      check fuel env Γ A (.sort s)
      check fuel env Γ P (.pi "_" s (.type .zero) A (.sort .sprop))
      check fuel env Γ a A
      check fuel env Γ b A
      check fuel env Γ e (.obsEq s A a b)
      check fuel env Γ p (.app P a)
      .ok (.app P b)
    | .cast u A B e v => do
      check fuel env Γ A (.sort (.type u))
      check fuel env Γ B (.sort (.type u))
      check fuel env Γ e (.obsEq (.type (.succ u)) (.sort (.type u)) A B)
      check fuel env Γ v A
      .ok B
    | .castRefl u A e v => do
      check fuel env Γ A (.sort (.type u))
      check fuel env Γ e (.obsEq (.type (.succ u)) (.sort (.type u)) A A)
      check fuel env Γ v A
      .ok (.obsEq (.type u) A (.cast u A A e v) v)

end

-- ==================== 3. Global Declaration Checking (Append-Only `Env`) ====================

def checkNoDup : List String → KResult Unit
  | [] => .ok ()
  | x :: xs =>
    if xs.contains x then .error (.duplicateUnivParam x)
    else checkNoDup xs

def checkParamsInScope (ups : List String) : List String → KResult Unit
  | [] => .ok ()
  | p :: ps =>
    if ups.contains p then checkParamsInScope ups ps
    else .error (.unboundUnivParam p)

def checkNoNoncompRefs (env : Env) (declName : String) : List String → KResult Unit
  | [] => .ok ()
  | c :: cs =>
    if env.isNoncomputable c then .error (.noncomputableTaint declName c)
    else checkNoNoncompRefs env declName cs

def checkDecl (fuel : Nat) (env : Env) : RawDecl → KResult Env
  | .axiomDecl name ups ty isNc => do
    match env.lookup name with
    | some _ => .error (.redefinition name)
    | none =>
      checkNoDup ups
      checkParamsInScope ups ty.collectUnivParams
      let _ ← checkType fuel env [] ty
      .ok ((name, .axiomDecl ups ty isNc) :: env)
  | .defDecl name ups ty body isThm isNc => do
    match env.lookup name with
    | some _ => .error (.redefinition name)
    | none =>
      checkNoDup ups
      checkParamsInScope ups ty.collectUnivParams
      checkParamsInScope ups body.collectUnivParams
      let s ← checkType fuel env [] ty
      if isThm && !s.isSProp then
        .error (.theoremNotSProp name s)
      else do
        if !isNc && !isThm then
          checkNoNoncompRefs env name body.collectConsts
        check fuel env [] body ty
        .ok ((name, .defDecl ups ty body isThm isNc) :: env)

def checkDeclsAux (fuel : Nat) (env : Env) : List RawDecl → KResult Env
  | [] => .ok env
  | d :: ds => do
    let env' ← checkDecl fuel env d
    checkDeclsAux fuel env' ds

def checkDecls (fuel : Nat) (decls : List RawDecl) : KResult Env :=
  checkDeclsAux fuel Env.empty decls

end Aletheia.Check
