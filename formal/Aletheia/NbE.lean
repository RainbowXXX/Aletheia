import Aletheia.Syntax

namespace Aletheia

/-- De Bruijn level (`0` = outermost variable in scope). -/
abbrev Lvl := Nat

/-- Default structural fuel depth for independent external checking. -/
def defaultFuel : Nat := 10000

/-- Panic-free checker result monad. -/
abbrev CheckM := Except String

mutual
inductive Closure where
  | term (env : List Val) (body : Term)
  | const (v : Val)
  | obsEqPi (codUSort : USort) (cod : Closure) (lhs rhs : Val)
  | obsEqSigma (fstUSort sndUSort : USort) (dom : Val) (cod : Closure) (lhs1 rhs1 lhs2 rhs2 : Val)
  | obsEqTypePiOuter (domUSort codUSort : USort) (dom1 : Val) (cod1 : Closure) (dom2 : Val) (cod2 : Closure)
  | obsEqTypePiInner (domUSort codUSort : USort) (dom1 : Val) (cod1 : Closure) (dom2 : Val) (cod2 : Closure) (eqDom : Val)
  | obsEqTypeSigmaOuter (fstUSort sndUSort : USort) (fst1 : Val) (snd1 : Closure) (fst2 : Val) (snd2 : Closure)
  | obsEqTypeSigmaInner (fstUSort sndUSort : USort) (fst1 : Val) (snd1 : Closure) (fst2 : Val) (snd2 : Closure) (eqFst : Val)
  | obsEqTypeQuotOuter (level : Level) (ty1 rel1 ty2 rel2 : Val)
  | obsEqTypeQuotX (level : Level) (ty1 rel1 ty2 rel2 eqTy : Val)
  | obsEqTypeQuotY (level : Level) (ty1 rel1 ty2 rel2 eqTy x : Val)
  | castPi (domUSort : USort) (codLevel : Level) (dom1 : Val) (cod1 : Closure) (dom2 : Val) (cod2 : Closure) (eq funVal : Val)
  | indRecIH (indName : String) (levels : List Level) (motiveUSort : USort) (params : List Val)
      (motive : Val) (branches : List Val) (fieldFn : Val)
      (remainingDoms : List (String × Term)) (domEnv : List Val)
  | unpackTupleEval (prefixEnv : List Val) (arity : Nat) (body : Term)
  | congMotive (codUSort : USort) (codTy funLhs : Val) (funCl : Closure)

inductive Neutral where
  | var (lvl : Lvl)
  | const (name : String) (levels : List Level)
  | app (f : Neutral) (a : Val)
  | fst (p : Neutral)
  | snd (p : Neutral)
  | exfalso (targetTy proof : Val)
  | obsEq (tyUSort : USort) (ty lhs rhs : Val)
  | refl (tyUSort : USort) (ty val : Val)
  | substS (tyUSort : USort) (ty motive lhs rhs eq proof : Val)
  | cast (level : Level) (fromTy toTy eq val : Val)
  | castRefl (level : Level) (ty eq val : Val)
  | quotRec (level : Level) (ty rel equiv : Val) (motiveUSort : USort)
      (motive onMk resp : Val) (scrut : Neutral)
  | indRec (indName : String) (levels : List Level) (motiveUSort : USort)
      (params : List Val) (motive : Val) (branches : List Val) (scrut : Neutral)

inductive Val where
  | neu (n : Neutral)
  | sort (s : USort)
  | pi (name : String) (domUSort codUSort : USort) (dom : Val) (cod : Closure)
  | lam (name : String) (dom : Val) (body : Closure)
  | sigma (name : String) (fstUSort sndUSort : USort) (fst : Val) (snd : Closure)
  | pair (fst snd sigmaTy : Val)
  | unitS
  | ttS
  | emptyS
  | quot (level : Level) (ty rel equiv : Val)
  | quotMk (level : Level) (ty rel equiv val : Val)
  | ind (name : String) (levels : List Level) (params : List Val)
  | partialInd (name : String) (levels : List Level) (arity : Nat) (args : List Val)
  | ctor (indName : String) (ctorIdx : Nat) (levels : List Level) (params fields : List Val)
  | partialCtor (indName : String) (ctorIdx : Nat) (levels : List Level)
      (nParams totalArity : Nat) (args : List Val)
end

namespace Val

def var (l : Lvl) : Val := .neu (.var l)

def andS (a b : Val) : Val :=
  .sigma "_" .sprop .sprop a (.const b)

end Val

namespace NbE

def projFst : Val → CheckM Val
  | .pair fst _ _ => .ok fst
  | .neu n => .ok (.neu (.fst n))
  | _ => .error "NbE projFst: attempted `.1` on a non-pair value"

def projSnd : Val → CheckM Val
  | .pair _ snd _ => .ok snd
  | .neu n => .ok (.neu (.snd n))
  | _ => .error "NbE projSnd: attempted `.2` on a non-pair value"

def neutralTypeEq (level : Level) (lhs rhs : Val) : Val :=
  .neu (.obsEq (.type (.succ level)) (.sort (.type level)) lhs rhs)

def makeCongVal
    (domUSort : USort) (domTy : Val) (codUSort : USort) (codTy : Val)
    (funCl : Closure) (lhs rhs funLhs eq : Val) : Val :=
  let motive := Val.lam "z" domTy (.congMotive codUSort codTy funLhs funCl)
  let refl := Val.neu (.refl codUSort codTy funLhs)
  .neu (.substS domUSort domTy motive lhs rhs eq refl)

def packLeftTuple (vals sigmaTypes : List Val) : CheckM Val := do
  match vals, sigmaTypes with
  | v0 :: vs, _ :: ts =>
    if vs.length != ts.length then
      .error "internal NbE error: mismatched telescope tuple lengths"
    else
      let rec go (acc : Val) : List Val → List Val → Val
        | v :: vr, st :: str => go (.pair acc v st) vr str
        | _, _ => acc
      .ok (go v0 vs ts)
  | _, _ => .error "internal NbE error: empty telescope tuple"

def unpackLeftTuple (val : Val) (arity : Nat) : CheckM (List Val) := do
  if arity == 0 then .ok []
  else if arity == 1 then .ok [val]
  else
    let rec go (k : Nat) (cur : Val) (acc : List Val) : CheckM (List Val) := do
      match k with
      | 0 => .ok (cur :: acc)
      | k' + 1 =>
        let s ← projSnd cur
        let f ← projFst cur
        go k' f (s :: acc)
    go (arity - 1) val []

def isCallable : Val → Bool
  | .neu _ | .partialInd .. | .partialCtor .. => true
  | _ => false

def ctorNameOf (genv : Env) (indName : String) (ctorIdx : Nat) : String :=
  match genv.getInductive indName with
  | some ind =>
    match ind.ctors[ctorIdx]? with
    | some c => c.name
    | none => s!"{indName}.ctor{ctorIdx}"
  | none => s!"{indName}.ctor{ctorIdx}"

/-- Classify a list of universe level pairs under 3-valued `Level.decideEq`. -/
def decideLevelListEq : List Level → List Level → LevelEq
  | [], [] => .equal
  | l1 :: r1, l2 :: r2 =>
    match Level.decideEq l1 l2 with
    | .disjoint => .disjoint
    | .unknown =>
      match decideLevelListEq r1 r2 with
      | .disjoint => .disjoint
      | _ => .unknown
    | .equal => decideLevelListEq r1 r2
  | _, _ => .disjoint

-- ==================== 100% Total Fuel-Indexed OTT NbE ====================

mutual

def eval : Nat → Env → List Val → Term → CheckM Val
  | 0, _, _, _ => .error "evaluation fuel exhausted"
  | fuel + 1, genv, venv, term =>
    match term with
    | .var ix =>
      if ix >= venv.length then
        .error s!"NbE eval: de Bruijn index #{ix} out of scope (env len {venv.length})"
      else
        match venv[venv.length - 1 - ix]? with
        | some v => .ok v
        | none => .error "NbE eval: variable lookup out of bounds"
    | .const name levels => evalConst fuel genv name levels
    | .sort s => .ok (.sort s)
    | .pi name ds cs dom cod => do
      .ok (.pi name ds cs (← eval fuel genv venv dom) (.term venv cod))
    | .lam name dom body => do
      .ok (.lam name (← eval fuel genv venv dom) (.term venv body))
    | .app f a => do
      let fv ← eval fuel genv venv f
      let av ← eval fuel genv venv a
      apply fuel genv fv av
    | .sigma name fs ss fst snd => do
      .ok (.sigma name fs ss (← eval fuel genv venv fst) (.term venv snd))
    | .pair fst snd sigTy => do
      .ok (.pair (← eval fuel genv venv fst) (← eval fuel genv venv snd) (← eval fuel genv venv sigTy))
    | .fst p => do projFst (← eval fuel genv venv p)
    | .snd p => do projSnd (← eval fuel genv venv p)
    | .unitS => .ok .unitS
    | .ttS => .ok .ttS
    | .emptyS => .ok .emptyS
    | .exfalso target proof => do
      .ok (.neu (.exfalso (← eval fuel genv venv target) (← eval fuel genv venv proof)))
    | .obsEq s ty lhs rhs => do
      evalObsEq fuel genv s (← eval fuel genv venv ty) (← eval fuel genv venv lhs) (← eval fuel genv venv rhs)
    | .refl s ty val => do
      .ok (.neu (.refl s (← eval fuel genv venv ty) (← eval fuel genv venv val)))
    | .substS s ty m l r e p => do
      .ok (.neu (.substS s (← eval fuel genv venv ty) (← eval fuel genv venv m)
        (← eval fuel genv venv l) (← eval fuel genv venv r) (← eval fuel genv venv e) (← eval fuel genv venv p)))
    | .cast lvl f t e v => do
      evalCast fuel genv lvl (← eval fuel genv venv f) (← eval fuel genv venv t) (← eval fuel genv venv e) (← eval fuel genv venv v)
    | .castRefl lvl ty e v => do
      .ok (.neu (.castRefl lvl (← eval fuel genv venv ty) (← eval fuel genv venv e) (← eval fuel genv venv v)))
    | .quot lvl ty rel eqv => do
      .ok (.quot lvl (← eval fuel genv venv ty) (← eval fuel genv venv rel) (← eval fuel genv venv eqv))
    | .quotMk lvl ty rel eqv v => do
      .ok (.quotMk lvl (← eval fuel genv venv ty) (← eval fuel genv venv rel) (← eval fuel genv venv eqv) (← eval fuel genv venv v))
    | .quotRec lvl ty rel eqv ms m onMk resp sc => do
      evalQuotRec fuel genv lvl (← eval fuel genv venv ty) (← eval fuel genv venv rel) (← eval fuel genv venv eqv)
        ms (← eval fuel genv venv m) (← eval fuel genv venv onMk) (← eval fuel genv venv resp) (← eval fuel genv venv sc)
    | .indRec indName levels ms params m branches sc => do
      let pvs ← evalList fuel genv venv params
      let mv ← eval fuel genv venv m
      let bvs ← evalList fuel genv venv branches
      let sv ← eval fuel genv venv sc
      evalIndRec fuel genv indName levels ms pvs mv bvs sv

def evalList : Nat → Env → List Val → List Term → CheckM (List Val)
  | 0, _, _, _ => .error "evaluation fuel exhausted"
  | _, _, _, [] => .ok []
  | fuel + 1, genv, venv, t :: ts => do
    let v ← eval fuel genv venv t
    let vs ← evalList fuel genv venv ts
    .ok (v :: vs)

def evalConst : Nat → Env → String → List Level → CheckM Val
  | 0, _, _, _ => .error "evaluation fuel exhausted"
  | fuel + 1, genv, name, levels =>
    match genv.get name with
    | some (.defn univParams _ _ body isTheorem _) =>
      if isTheorem then
        .ok (.neu (.const name levels))
      else
        let lmap := univParams.zip levels
        eval fuel genv [] (body.substLevels lmap)
    | some (.inductiveDecl ind) =>
      if ind.params.isEmpty then
        .ok (.ind ind.name levels [])
      else
        .ok (.partialInd ind.name levels ind.params.length [])
    | some (.ctorDecl indName ctorIdx _ _ _) =>
      match genv.getInductive indName with
      | some ind =>
        match ind.ctors[ctorIdx]? with
        | none => .error s!"constructor index {ctorIdx} out of range for `{indName}`"
        | some ctor =>
          let nParams := ind.params.length
          let total := nParams + ctor.fields.length
          if total == 0 then
            .ok (.ctor indName ctorIdx levels [] [])
          else
            .ok (.partialCtor indName ctorIdx levels nParams total [])
      | none => .ok (.neu (.const name levels))
    | _ => .ok (.neu (.const name levels))

def transportVal : Nat → Env → USort → Val → Val → Val → Val → CheckM Val
  | 0, _, _, _, _, _, _ => .error "evaluation fuel exhausted"
  | fuel + 1, genv, sort, fromTy, toTy, eq, val =>
    match sort with
    | .sprop => do
      let fwd ← projFst eq
      apply fuel genv fwd val
    | .type lvl =>
      evalCast fuel genv lvl fromTy toTy eq val

def applyClosure : Nat → Env → Closure → Val → CheckM Val
  | 0, _, _, _ => .error "evaluation fuel exhausted"
  | fuel + 1, genv, cl, arg =>
    match cl with
    | .term env body => eval fuel genv (env ++ [arg]) body
    | .const v => .ok v
    | .obsEqPi codUSort cod lhs rhs => do
      let codX ← applyClosure fuel genv cod arg
      let lx ← apply fuel genv lhs arg
      let rx ← apply fuel genv rhs arg
      evalObsEq fuel genv codUSort codX lx rx
    | .obsEqSigma fstUSort sndUSort dom cod lhs1 rhs1 lhs2 rhs2 =>
      match sndUSort with
      | .sprop => .ok .unitS
      | .type sndLvl => do
        let bLhs ← applyClosure fuel genv cod lhs1
        let bRhs ← applyClosure fuel genv cod rhs1
        let congE := makeCongVal fstUSort dom (.type (.succ sndLvl)) (.sort (.type sndLvl))
          cod lhs1 rhs1 bLhs arg
        let casted ← evalCast fuel genv sndLvl bLhs bRhs congE lhs2
        evalObsEq fuel genv sndUSort bRhs casted rhs2
    | .obsEqTypePiOuter domUSort codUSort dom1 cod1 dom2 cod2 =>
      .ok (.pi "x" domUSort .sprop dom2 (.obsEqTypePiInner domUSort codUSort dom1 cod1 dom2 cod2 arg))
    | .obsEqTypePiInner domUSort codUSort dom1 cod1 dom2 cod2 eqDom => do
      let x1 ← transportVal fuel genv domUSort dom2 dom1 eqDom arg
      let c1 ← applyClosure fuel genv cod1 x1
      let c2 ← applyClosure fuel genv cod2 arg
      evalObsEq fuel genv codUSort.sortOf (.sort codUSort) c1 c2
    | .obsEqTypeSigmaOuter fstUSort sndUSort fst1 snd1 fst2 snd2 =>
      .ok (.pi "x" fstUSort .sprop fst1 (.obsEqTypeSigmaInner fstUSort sndUSort fst1 snd1 fst2 snd2 arg))
    | .obsEqTypeSigmaInner fstUSort sndUSort fst1 snd1 fst2 snd2 eqFst => do
      let x2 ← transportVal fuel genv fstUSort fst1 fst2 eqFst arg
      let s1 ← applyClosure fuel genv snd1 arg
      let s2 ← applyClosure fuel genv snd2 x2
      evalObsEq fuel genv sndUSort.sortOf (.sort sndUSort) s1 s2
    | .obsEqTypeQuotOuter lvl ty1 rel1 ty2 rel2 =>
      .ok (.pi "x" (.type lvl) .sprop ty1 (.obsEqTypeQuotX lvl ty1 rel1 ty2 rel2 arg))
    | .obsEqTypeQuotX lvl ty1 rel1 ty2 rel2 eqTy =>
      .ok (.pi "y" (.type lvl) .sprop ty1 (.obsEqTypeQuotY lvl ty1 rel1 ty2 rel2 eqTy arg))
    | .obsEqTypeQuotY lvl ty1 rel1 ty2 rel2 eqTy x => do
      let r1x ← apply fuel genv rel1 x
      let lhs ← apply fuel genv r1x arg
      let x2 ← evalCast fuel genv lvl ty1 ty2 eqTy x
      let y2 ← evalCast fuel genv lvl ty1 ty2 eqTy arg
      let r2x ← apply fuel genv rel2 x2
      let rhs ← apply fuel genv r2x y2
      evalObsEq fuel genv USort.type0 (.sort .sprop) lhs rhs
    | .castPi domUSort codLevel dom1 cod1 dom2 cod2 eq funVal => do
      let eqDom ← projFst eq
      let eqCodFn ← projSnd eq
      let x1 ← transportVal fuel genv domUSort dom2 dom1 eqDom arg
      let c1 ← applyClosure fuel genv cod1 x1
      let c2 ← applyClosure fuel genv cod2 arg
      let eqCod ← apply fuel genv eqCodFn arg
      let fx ← apply fuel genv funVal x1
      evalCast fuel genv codLevel c1 c2 eqCod fx
    | .indRecIH indName levels motiveUSort params motive branches fieldFn remainingDoms domEnv => do
      let nextFn ← apply fuel genv fieldFn arg
      match remainingDoms with
      | [] => evalIndRec fuel genv indName levels motiveUSort params motive branches nextFn
      | (nextName, nextDomT) :: restDoms => do
        let nextEnv := domEnv ++ [arg]
        let nextDomV ← eval fuel genv nextEnv nextDomT
        .ok (.lam nextName nextDomV
          (.indRecIH indName levels motiveUSort params motive branches nextFn restDoms nextEnv))
    | .unpackTupleEval prefixEnv arity body => do
      let unpacked ← unpackLeftTuple arg arity
      eval fuel genv (prefixEnv ++ unpacked) body
    | .congMotive codUSort codTy funLhs funCl => do
      let fz ← applyClosure fuel genv funCl arg
      evalObsEq fuel genv codUSort codTy funLhs fz

def apply : Nat → Env → Val → Val → CheckM Val
  | 0, _, _, _ => .error "evaluation fuel exhausted"
  | fuel + 1, genv, f, a =>
    match f with
    | .lam _ _ body => applyClosure fuel genv body a
    | .partialInd name levels arity args =>
      if args.length >= arity then
        .error "NbE apply: malformed PartialInd arity"
      else
        let next := args ++ [a]
        if next.length == arity then
          .ok (.ind name levels next)
        else
          .ok (.partialInd name levels arity next)
    | .partialCtor indName ctorIdx levels nParams totalArity args =>
      if nParams > totalArity || args.length >= totalArity then
        .error "NbE apply: malformed PartialCtor arity"
      else
        let next := args ++ [a]
        if next.length == totalArity then
          .ok (.ctor indName ctorIdx levels (next.take nParams) (next.drop nParams))
        else
          .ok (.partialCtor indName ctorIdx levels nParams totalArity next)
    | .neu n => .ok (.neu (.app n a))
    | _ => .error "NbE apply: attempted to apply a non-function value"

def packTelescopeStages : Nat → Env → List Val → List (String × USort × Term) → CheckM (List USort × List Val)
  | 0, _, _, _ => .error "evaluation fuel exhausted"
  | fuel + 1, genv, prefixEnv, specs =>
    match specs with
    | [] => .error "internal NbE error: empty telescope specs"
    | (_, s0, t0) :: rest => do
      let ty0 ← eval fuel genv prefixEnv t0
      let rec go (k : Nat) (curSort : USort) (curTy : Val)
          (sorts : List USort) (tys : List Val) : List (String × USort × Term) → List USort × List Val
        | [] => (sorts, tys)
        | (_, sk, tk) :: rem =>
          let nextSort := USort.sigmaSort curSort sk
          let nextTy := Val.sigma s!"_p{k}" curSort sk curTy (.unpackTupleEval prefixEnv k tk)
          go (k + 1) nextSort nextTy (sorts ++ [nextSort]) (tys ++ [nextTy]) rem
      .ok (go 1 s0 ty0 [s0] [ty0] rest)

def evalObsEqTelescope : Nat → Env → List Val → List (String × USort × Term) → List Val → List Val → CheckM Val
  | 0, _, _, _, _, _ => .error "evaluation fuel exhausted"
  | fuel + 1, genv, prefixEnv, specs, v1, v2 => do
    let (sorts, stages) ← packTelescopeStages fuel genv prefixEnv specs
    match sorts.getLast?, stages.getLast? with
    | some packUSort, some packTy =>
      let lhsPack ← packLeftTuple v1 stages
      let rhsPack ← packLeftTuple v2 stages
      evalObsEq fuel genv packUSort packTy lhsPack rhsPack
    | _, _ => .error "empty telescope"

def evalObsEq : Nat → Env → USort → Val → Val → Val → CheckM Val
  | 0, _, _, _, _, _ => .error "evaluation fuel exhausted"
  | fuel + 1, genv, tyUSort, ty, lhs, rhs =>
    if tyUSort.isSProp then
      .ok .unitS
    else
      match ty with
      | .sort .sprop =>
        let fwd := Val.pi "_" .sprop .sprop lhs (.const rhs)
        let bwd := Val.pi "_" .sprop .sprop rhs (.const lhs)
        .ok (Val.andS fwd bwd)
      | .pi name ds cs dom cod =>
        .ok (.pi name ds .sprop dom (.obsEqPi cs cod lhs rhs))
      | .sigma _ fs ss fst snd => do
        let lhs1 ← projFst lhs
        let rhs1 ← projFst rhs
        let lhs2 ← projSnd lhs
        let rhs2 ← projSnd rhs
        let eq1 ← evalObsEq fuel genv fs fst lhs1 rhs1
        .ok (.sigma "e" .sprop .sprop eq1 (.obsEqSigma fs ss fst snd lhs1 rhs1 lhs2 rhs2))
      | .quot _ _ rel _ =>
        match lhs, rhs with
        | .quotMk _ _ _ _ a, .quotMk _ _ _ _ b => do
          let ra ← apply fuel genv rel a
          apply fuel genv ra b
        | _, _ => .ok (.neu (.obsEq tyUSort ty lhs rhs))
      | .ind name levels params =>
        match lhs, rhs with
        | .ctor n1 ci _ _ f1, .ctor n2 cj _ _ f2 =>
          if n1 == name && n2 == name then
            if ci != cj then
              .ok .emptyS
            else
              match genv.getInductive name with
              | some ind =>
                match ind.ctors[ci]? with
                | none => .error s!"invalid constructor index {ci} for `{name}`"
                | some ctor =>
                  if ctor.fields.isEmpty then
                    .ok .unitS
                  else
                    let lmap := ind.levelMap levels
                    let specs := ctor.fields.map fun f => (f.name, f.sort.subst lmap, f.ty.substLevels lmap)
                    evalObsEqTelescope fuel genv params specs f1 f2
              | none => .ok (.neu (.obsEq tyUSort ty lhs rhs))
          else
            .ok (.neu (.obsEq tyUSort ty lhs rhs))
        | _, _ => .ok (.neu (.obsEq tyUSort ty lhs rhs))
      | .sort (.type u) => evalObsEqType fuel genv u lhs rhs
      | _ => .ok (.neu (.obsEq tyUSort ty lhs rhs))

def evalObsEqType : Nat → Env → Level → Val → Val → CheckM Val
  | 0, _, _, _, _ => .error "evaluation fuel exhausted"
  | fuel + 1, genv, level, lhs, rhs =>
    match lhs, rhs with
    | .sort s1, .sort s2 =>
      match s1.decideEq s2 with
      | .equal => .ok .unitS
      | .disjoint => .ok .emptyS
      | .unknown => .ok (neutralTypeEq level lhs rhs)
    | .unitS, .unitS => .ok .unitS
    | .emptyS, .emptyS => .ok .unitS
    | .pi _ ds1 cs1 dom1 cod1, .pi _ ds2 cs2 dom2 cod2 =>
      match USort.join ds1 ds2, USort.join cs1 cs2 with
      | some ds, some cs => do
        let eqDom ← evalObsEq fuel genv ds.sortOf (.sort ds) dom2 dom1
        .ok (.sigma "eA" .sprop .sprop eqDom (.obsEqTypePiOuter ds cs dom1 cod1 dom2 cod2))
      | _, _ => .ok .emptyS
    | .sigma _ fs1 ss1 fst1 snd1, .sigma _ fs2 ss2 fst2 snd2 =>
      match USort.join fs1 fs2, USort.join ss1 ss2 with
      | some fs, some ss => do
        let eqFst ← evalObsEq fuel genv fs.sortOf (.sort fs) fst1 fst2
        .ok (.sigma "eA" .sprop .sprop eqFst (.obsEqTypeSigmaOuter fs ss fst1 snd1 fst2 snd2))
      | _, _ => .ok .emptyS
    | .quot l1 ty1 rel1 _, .quot l2 ty2 rel2 _ => do
      let ql := Level.mkMax l1 l2
      let eqTy ← evalObsEq fuel genv (.type (.succ ql)) (.sort (.type ql)) ty1 ty2
      .ok (.sigma "eA" .sprop .sprop eqTy (.obsEqTypeQuotOuter ql ty1 rel1 ty2 rel2))
    | .ind n1 ls1 p1, .ind n2 ls2 p2 =>
      if n1 != n2 || ls1.length != ls2.length || p1.length != p2.length then
        .ok .emptyS
      else
        match decideLevelListEq ls1 ls2 with
        | .disjoint => .ok .emptyS
        | .unknown => .ok (neutralTypeEq level lhs rhs)
        | .equal =>
          if p1.isEmpty then .ok .unitS
          else
            match genv.getInductive n1 with
            | some ind =>
              let lmap := ind.levelMap ls1
              let specs := ind.params.map fun p => (p.name, p.sort.subst lmap, p.ty.substLevels lmap)
              evalObsEqTelescope fuel genv [] specs p1 p2
            | none => .ok .unitS
    | .neu _, _ => .ok (neutralTypeEq level lhs rhs)
    | _, .neu _ => .ok (neutralTypeEq level lhs rhs)
    | _, _ => .ok .emptyS

def evalCast : Nat → Env → Level → Val → Val → Val → Val → CheckM Val
  | 0, _, _, _, _, _, _ => .error "evaluation fuel exhausted"
  | fuel + 1, genv, level, fromTy, toTy, eq, val =>
    match fromTy, toTy with
    | .sort s1, .sort s2 =>
      if s1 == s2 then .ok val
      else .ok (.neu (.cast level fromTy toTy eq val))
    | .ind n1 ls1 [], .ind n2 ls2 [] =>
      if n1 == n2 && ls1 == ls2 then .ok val
      else .ok (.neu (.cast level fromTy toTy eq val))
    | .ind n1 ls1 p1, .ind n2 ls2 p2 =>
      if n1 == n2 && ls1 == ls2 then do
        match ← evalCastIndCtor fuel genv n1 ls1 ls2 p1 p2 eq val with
        | some res => .ok res
        | none => .ok (.neu (.cast level fromTy toTy eq val))
      else
        .ok (.neu (.cast level fromTy toTy eq val))
    | .pi name ds1 (.type cl1) dom1 cod1, .pi _ ds2 (.type cl2) dom2 cod2 =>
      match USort.join ds1 ds2 with
      | some ds =>
        .ok (.lam name dom2 (.castPi ds (Level.mkMax cl1 cl2) dom1 cod1 dom2 cod2 eq val))
      | none => .ok (.neu (.cast level fromTy toTy eq val))
    | .sigma _ fs1 ss1 fst1 snd1, .sigma _ fs2 ss2 fst2 snd2 =>
      match USort.join fs1 fs2, USort.join ss1 ss2 with
      | some fs, some ss =>
        if !fs.isSProp || !ss.isSProp then do
          let p1 ← projFst val
          let p2 ← projSnd val
          let eq1 ← projFst eq
          let eq2Fn ← projSnd eq
          let newP1 ← transportVal fuel genv fs fst1 fst2 eq1 p1
          let b1 ← applyClosure fuel genv snd1 p1
          let b2 ← applyClosure fuel genv snd2 newP1
          let eq2 ← apply fuel genv eq2Fn p1
          let newP2 ← transportVal fuel genv ss b1 b2 eq2 p2
          .ok (.pair newP1 newP2 toTy)
        else
          .ok (.neu (.cast level fromTy toTy eq val))
      | _, _ => .ok (.neu (.cast level fromTy toTy eq val))
    | .quot ql1 ty1 _ _, .quot ql2 ty2 rel2 equiv2 =>
      match val with
      | .quotMk _ _ _ _ a => do
        let ql := Level.mkMax ql1 ql2
        let newA ← evalCast fuel genv ql ty1 ty2 (← projFst eq) a
        .ok (.quotMk ql2 ty2 rel2 equiv2 newA)
      | _ => .ok (.neu (.cast level fromTy toTy eq val))
    | _, _ => .ok (.neu (.cast level fromTy toTy eq val))

def evalCastIndCtorLoop : Nat → Env → String → List (String × Level) → Nat → List Val →
    List (FieldDecl × Nat) → List (String × USort × Term) → List USort → List Val →
    Val → Val → Val → List Val → List Val → List Val → CheckM (List Val)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => .error "evaluation fuel exhausted"
  | _, _, _, _, _, _, [], _, _, _, _, _, _, _, _, newFields => .ok newFields
  | fuel + 1, genv, ctorName, lmap, totalFields, fields, (field, i) :: rest,
      specs, stageUSorts, stageTys, pack1, pack2, curEq, env1, env2, newFields => do
    let some fval := fields[i]? | .error s!"constructor `{ctorName}` arity mismatch"
    let ftyT := field.ty.substLevels lmap
    let fty1 ← eval fuel genv env1 ftyT
    let fty2 ← eval fuel genv env2 ftyT
    let fsort := field.sort.subst lmap
    let some packUSort := stageUSorts.getLast? | .error "empty stage sorts"
    let some packTy := stageTys.getLast? | .error "empty stage types"
    let ftyCl := Closure.unpackTupleEval [] specs.length ftyT
    let fieldEq := makeCongVal packUSort packTy fsort.sortOf (.sort fsort)
      ftyCl pack1 pack2 fty1 curEq
    let newF ← transportVal fuel genv fsort fty1 fty2 fieldEq fval
    if i + 1 < totalFields then
      let nextUSort := USort.sigmaSort packUSort fsort
      let nextTy := Val.sigma s!"_f{i}" packUSort fsort packTy (.unpackTupleEval [] specs.length ftyT)
      let pack1' := Val.pair pack1 fval nextTy
      let pack2' := Val.pair pack2 newF nextTy
      let sndEq := if fsort.isSProp then .ttS else .neu (.refl fsort fty2 newF)
      let eqSigTy ← evalObsEq fuel genv nextUSort nextTy pack1' pack2'
      let curEq' := Val.pair curEq sndEq eqSigTy
      evalCastIndCtorLoop fuel genv ctorName lmap totalFields fields rest
        (specs ++ [(field.name, fsort, ftyT)]) (stageUSorts ++ [nextUSort]) (stageTys ++ [nextTy])
        pack1' pack2' curEq' (env1 ++ [fval]) (env2 ++ [newF]) (newFields ++ [newF])
    else
      evalCastIndCtorLoop fuel genv ctorName lmap totalFields fields rest
        specs stageUSorts stageTys pack1 pack2 curEq (env1 ++ [fval]) (env2 ++ [newF]) (newFields ++ [newF])

def evalCastIndCtor : Nat → Env → String → List Level → List Level → List Val → List Val → Val → Val → CheckM (Option Val)
  | 0, _, _, _, _, _, _, _, _ => .error "evaluation fuel exhausted"
  | fuel + 1, genv, n1, ls1, ls2, p1, p2, eq, val => do
    let .ctor indName ctorIdx _ _ fields := val | return none
    if indName != n1 then return none
    let some ind := genv.getInductive n1 | return none
    let some ctor := ind.ctors[ctorIdx]? | .error s!"invalid ctorIdx {ctorIdx} for `{n1}`"
    let lmap := ind.levelMap ls1
    let specs := ind.params.map fun p => (p.name, p.sort.subst lmap, p.ty.substLevels lmap)
    let (stageUSorts, stageTys) ← packTelescopeStages fuel genv [] specs
    let pack1 ← packLeftTuple p1 stageTys
    let pack2 ← packLeftTuple p2 stageTys
    let newFields ← evalCastIndCtorLoop fuel genv ctor.name lmap ctor.fields.length fields
      ctor.fields.zipIdx specs stageUSorts stageTys pack1 pack2 eq p1 p2 []
    .ok (some (.ctor indName ctorIdx ls2 p2 newFields))

def evalQuotRec : Nat → Env → Level → Val → Val → Val → USort → Val → Val → Val → Val → CheckM Val
  | 0, _, _, _, _, _, _, _, _, _, _ => .error "evaluation fuel exhausted"
  | fuel + 1, genv, level, ty, rel, equiv, motiveUSort, motive, onMk, resp, scrut =>
    match scrut with
    | .quotMk _ _ _ _ v => apply fuel genv onMk v
    | .neu n => .ok (.neu (.quotRec level ty rel equiv motiveUSort motive onMk resp n))
    | _ => .error "NbE QuotRec: scrutinee is neither a quotient element nor neutral"

def evalIndRecLoop : Nat → Env → String → String → List Level → USort →
    List Val → Val → List Val → List (String × Level) → List Val →
    List (FieldDecl × Nat) → Val → List Val → CheckM Val
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => .error "evaluation fuel exhausted"
  | _, _, _, _, _, _, _, _, _, _, _, [], acc, _ => .ok acc
  | fuel + 1, genv, indName, ctorName, levels, motiveUSort, params, motive, branches, lmap, fields,
      (field, i) :: rest, acc, fenv => do
    let some fv := fields[i]? | .error s!"constructor `{ctorName}` field count mismatch"
    let acc1 ← apply fuel genv acc fv
    let acc2 ← match field.recShape with
      | .nonRec => .ok acc1
      | .recField [] => do
        let ih ← evalIndRec fuel genv indName levels motiveUSort params motive branches fv
        apply fuel genv acc1 ih
      | .recField ((firstName, _, firstDomT) :: restDoms) => do
        let firstDomV ← eval fuel genv fenv (firstDomT.substLevels lmap)
        let instRest := restDoms.map fun (zn, _, zt) => (zn, zt.substLevels lmap)
        let ih := Val.lam firstName firstDomV
          (.indRecIH indName levels motiveUSort params motive branches fv instRest fenv)
        apply fuel genv acc1 ih
    evalIndRecLoop fuel genv indName ctorName levels motiveUSort params motive branches lmap fields
      rest acc2 (fenv ++ [fv])

def evalIndRec : Nat → Env → String → List Level → USort → List Val → Val → List Val → Val → CheckM Val
  | 0, _, _, _, _, _, _, _, _ => .error "evaluation fuel exhausted"
  | fuel + 1, genv, indName, levels, motiveUSort, params, motive, branches, scrut =>
    match scrut with
    | .ctor cn ctorIdx _ _ fields => do
      if cn != indName then
        .error s!"NbE IndRec (`{indName}`): mismatched constructor from `{cn}`"
      else
        let some ind := genv.getInductive indName
          | .error s!"unknown inductive `{indName}` in IndRec"
        let some ctor := ind.ctors[ctorIdx]?
          | .error s!"invalid constructor index {ctorIdx} for `{indName}`"
        let some branch := branches[ctorIdx]?
          | .error s!"missing branch {ctorIdx} for `{indName}`"
        let lmap := ind.levelMap levels
        evalIndRecLoop fuel genv indName ctor.name levels motiveUSort params motive branches
          lmap fields ctor.fields.zipIdx branch params
    | .neu n => .ok (.neu (.indRec indName levels motiveUSort params motive branches n))
    | _ => .error s!"NbE IndRec (`{indName}`): scrutinee is neither a matching constructor nor neutral"

-- ==================== Quotation ====================

def quoteHeadApps : Nat → Env → Lvl → String → List Level → List Val → CheckM Term
  | 0, _, _, _, _, _ => .error "evaluation fuel exhausted"
  | fuel + 1, genv, lvl, head, levels, args => do
    let qArgs ← quoteList fuel genv lvl args
    .ok (Term.apps (.const head levels) qArgs)

def quoteList : Nat → Env → Lvl → List Val → CheckM (List Term)
  | 0, _, _, _ => .error "evaluation fuel exhausted"
  | _, _, _, [] => .ok []
  | fuel + 1, genv, lvl, v :: vs => do
    let t ← quote fuel genv lvl v
    let ts ← quoteList fuel genv lvl vs
    .ok (t :: ts)

def quote : Nat → Env → Lvl → Val → CheckM Term
  | 0, _, _, _ => .error "evaluation fuel exhausted"
  | fuel + 1, genv, lvl, val =>
    match val with
    | .neu n => quoteNeutral fuel genv lvl n
    | .sort s => .ok (.sort s)
    | .pi name ds cs dom cod => do
      let domT ← quote fuel genv lvl dom
      let codV ← applyClosure fuel genv cod (Val.var lvl)
      let codT ← quote fuel genv (lvl + 1) codV
      .ok (.pi name ds cs domT codT)
    | .lam name dom body => do
      let domT ← quote fuel genv lvl dom
      let bodyV ← applyClosure fuel genv body (Val.var lvl)
      let bodyT ← quote fuel genv (lvl + 1) bodyV
      .ok (.lam name domT bodyT)
    | .sigma name fs ss fst snd => do
      let fstT ← quote fuel genv lvl fst
      let sndV ← applyClosure fuel genv snd (Val.var lvl)
      let sndT ← quote fuel genv (lvl + 1) sndV
      .ok (.sigma name fs ss fstT sndT)
    | .pair fst snd sigTy => do
      .ok (.pair (← quote fuel genv lvl fst) (← quote fuel genv lvl snd) (← quote fuel genv lvl sigTy))
    | .unitS => .ok .unitS
    | .ttS => .ok .ttS
    | .emptyS => .ok .emptyS
    | .quot lvl' ty rel eqv => do
      .ok (.quot lvl' (← quote fuel genv lvl ty) (← quote fuel genv lvl rel) (← quote fuel genv lvl eqv))
    | .quotMk lvl' ty rel eqv v => do
      .ok (.quotMk lvl' (← quote fuel genv lvl ty) (← quote fuel genv lvl rel) (← quote fuel genv lvl eqv) (← quote fuel genv lvl v))
    | .ind name ls ps => quoteHeadApps fuel genv lvl name ls ps
    | .partialInd name ls _ args => quoteHeadApps fuel genv lvl name ls args
    | .ctor indName ci ls ps fs =>
      quoteHeadApps fuel genv lvl (ctorNameOf genv indName ci) ls (ps ++ fs)
    | .partialCtor indName ci ls _ _ args =>
      quoteHeadApps fuel genv lvl (ctorNameOf genv indName ci) ls args

def quoteNeutral : Nat → Env → Lvl → Neutral → CheckM Term
  | 0, _, _, _ => .error "evaluation fuel exhausted"
  | fuel + 1, genv, lvl, n =>
    match n with
    | .var l =>
      if lvl <= l then .error s!"NbE quote: de Bruijn level {l} out of scope (current lvl {lvl})"
      else .ok (.var (lvl - l - 1))
    | .const name ls => .ok (.const name ls)
    | .app f a => do .ok (.app (← quoteNeutral fuel genv lvl f) (← quote fuel genv lvl a))
    | .fst p => do .ok (.fst (← quoteNeutral fuel genv lvl p))
    | .snd p => do .ok (.snd (← quoteNeutral fuel genv lvl p))
    | .exfalso t p => do .ok (.exfalso (← quote fuel genv lvl t) (← quote fuel genv lvl p))
    | .obsEq s t l r => do .ok (.obsEq s (← quote fuel genv lvl t) (← quote fuel genv lvl l) (← quote fuel genv lvl r))
    | .refl s t v => do .ok (.refl s (← quote fuel genv lvl t) (← quote fuel genv lvl v))
    | .substS s t m l r e p => do
      .ok (.substS s (← quote fuel genv lvl t) (← quote fuel genv lvl m) (← quote fuel genv lvl l)
        (← quote fuel genv lvl r) (← quote fuel genv lvl e) (← quote fuel genv lvl p))
    | .cast l f t e v => do
      .ok (.cast l (← quote fuel genv lvl f) (← quote fuel genv lvl t) (← quote fuel genv lvl e) (← quote fuel genv lvl v))
    | .castRefl l t e v => do
      .ok (.castRefl l (← quote fuel genv lvl t) (← quote fuel genv lvl e) (← quote fuel genv lvl v))
    | .quotRec l t r e ms m o rp sc => do
      .ok (.quotRec l (← quote fuel genv lvl t) (← quote fuel genv lvl r) (← quote fuel genv lvl e) ms
        (← quote fuel genv lvl m) (← quote fuel genv lvl o) (← quote fuel genv lvl rp) (← quoteNeutral fuel genv lvl sc))
    | .indRec ind ls ms ps m bs sc => do
      .ok (.indRec ind ls ms (← quoteList fuel genv lvl ps) (← quote fuel genv lvl m)
        (← quoteList fuel genv lvl bs) (← quoteNeutral fuel genv lvl sc))

-- ==================== Neutral Type Inference & Conversion ====================

def inferNeutralTy : Nat → Env → List Val → Neutral → CheckM (Option Val)
  | 0, _, _, _ => .error "evaluation fuel exhausted"
  | fuel + 1, genv, varTypes, n =>
    match n with
    | .var lvl => .ok varTypes[lvl]?
    | .const name levels =>
      match genv.get name with
      | none => .ok none
      | some entry =>
        let (ups, ty) := match entry with
          | .defn ups ty _ _ _ _ => (ups, ty)
          | .axiomDecl ups ty _ _ => (ups, ty)
          | .ctorDecl _ _ ups ty _ => (ups, ty)
          | .inductiveDecl ind => (ind.univParams, (Env.indType ind).1)
        if ups.length != levels.length then .ok none
        else do .ok (some (← eval fuel genv [] (ty.substLevels (ups.zip levels))))
    | .app f a => do
      match ← inferNeutralTy fuel genv varTypes f with
      | some (.pi _ _ _ _ cod) => .ok (some (← applyClosure fuel genv cod a))
      | _ => .ok none
    | .fst p => do
      match ← inferNeutralTy fuel genv varTypes p with
      | some (.sigma _ _ _ fst _) => .ok (some fst)
      | _ => .ok none
    | .snd p => do
      match ← inferNeutralTy fuel genv varTypes p with
      | some (.sigma _ _ _ _ snd) => .ok (some (← applyClosure fuel genv snd (.neu (.fst p))))
      | _ => .ok none
    | .exfalso targetTy _ => .ok (some targetTy)
    | .obsEq .. => .ok (some (.sort .sprop))
    | .refl s ty val => do .ok (some (← evalObsEq fuel genv s ty val val))
    | .substS _ _ motive _ rhs _ _ => do .ok (some (← apply fuel genv motive rhs))
    | .cast _ _ toTy _ _ => .ok (some toTy)
    | .castRefl lvl ty eq val => do
      let casted ← evalCast fuel genv lvl ty ty eq val
      .ok (some (← evalObsEq fuel genv (.type lvl) ty casted val))
    | .quotRec _ _ _ _ _ motive _ _ scrut => do .ok (some (← apply fuel genv motive (.neu scrut)))
    | .indRec _ _ _ _ motive _ scrut => do .ok (some (← apply fuel genv motive (.neu scrut)))

def isSPropType : Nat → Env → List Val → Val → CheckM Bool
  | 0, _, _, _ => .error "evaluation fuel exhausted"
  | fuel + 1, genv, varTypes, ty =>
    match ty with
    | .unitS | .emptyS => .ok true
    | .pi _ _ codUSort _ _ => .ok codUSort.isSProp
    | .sigma _ fs ss _ _ => .ok (fs.isSProp && ss.isSProp)
    | .ind name _ _ =>
      .ok (match genv.getInductive name with | some i => i.sort.isSProp | none => false)
    | .neu n => do
      match ← inferNeutralTy fuel genv varTypes n with
      | some (.sort .sprop) => .ok true
      | _ => .ok false
    | _ => .ok false

def convTyped : Nat → Env → Lvl → List Val → Val → Val → Val → CheckM Bool
  | 0, _, _, _, _, _, _ => .error "evaluation fuel exhausted"
  | fuel + 1, genv, lvl, varTypes, ty, v1, v2 => do
    if ← isSPropType fuel genv varTypes ty then
      return true
    match ty with
    | .pi _ _ _ dom cod => do
      let x := Val.var lvl
      let codX ← applyClosure fuel genv cod x
      let app1 ← apply fuel genv v1 x
      let app2 ← apply fuel genv v2 x
      convTyped fuel genv (lvl + 1) (varTypes ++ [dom]) codX app1 app2
    | .sigma _ _ _ fst snd => do
      let a1 ← projFst v1
      let a2 ← projFst v2
      if !(← convTyped fuel genv lvl varTypes fst a1 a2) then return false
      let bTy ← applyClosure fuel genv snd a1
      let b1 ← projSnd v1
      let b2 ← projSnd v2
      convTyped fuel genv lvl varTypes bTy b1 b2
    | _ => convVal fuel genv lvl varTypes v1 v2 false

def convVal : Nat → Env → Lvl → List Val → Val → Val → Bool → CheckM Bool
  | 0, _, _, _, _, _, _ => .error "evaluation fuel exhausted"
  | fuel + 1, genv, lvl, varTypes, v1, v2, allowCumul =>
    match v1, v2 with
    | .sort s1, .sort s2 => .ok (if allowCumul then s1.leq s2 else s1 == s2)
    | .unitS, .unitS | .ttS, .ttS | .emptyS, .emptyS => .ok true
    | .pi _ ds1 cs1 d1 c1, .pi _ ds2 cs2 d2 c2 => do
      if ds1.isSProp != ds2.isSProp || cs1.isSProp != cs2.isSProp then return false
      if !(← convVal fuel genv lvl varTypes d1 d2 false) then return false
      let x := Val.var lvl
      let b1 ← applyClosure fuel genv c1 x
      let b2 ← applyClosure fuel genv c2 x
      convVal fuel genv (lvl + 1) (varTypes ++ [d1]) b1 b2 allowCumul
    | .lam _ dom b1, .lam _ _ b2 => do
      let x := Val.var lvl
      let r1 ← applyClosure fuel genv b1 x
      let r2 ← applyClosure fuel genv b2 x
      convVal fuel genv (lvl + 1) (varTypes ++ [dom]) r1 r2 false
    | .lam _ dom body, other => do
      if isCallable other then
        let x := Val.var lvl
        let r1 ← applyClosure fuel genv body x
        let r2 ← apply fuel genv other x
        convVal fuel genv (lvl + 1) (varTypes ++ [dom]) r1 r2 false
      else .ok false
    | other, .lam _ dom body => do
      if isCallable other then
        let x := Val.var lvl
        let r1 ← apply fuel genv other x
        let r2 ← applyClosure fuel genv body x
        convVal fuel genv (lvl + 1) (varTypes ++ [dom]) r1 r2 false
      else .ok false
    | .sigma _ fs1 ss1 f1 s1, .sigma _ fs2 ss2 f2 s2 => do
      if fs1.isSProp != fs2.isSProp || ss1.isSProp != ss2.isSProp then return false
      if !(← convVal fuel genv lvl varTypes f1 f2 allowCumul) then return false
      let x := Val.var lvl
      let b1 ← applyClosure fuel genv s1 x
      let b2 ← applyClosure fuel genv s2 x
      convVal fuel genv (lvl + 1) (varTypes ++ [f1]) b1 b2 allowCumul
    | .pair a1 b1 sigTy, .pair a2 b2 _ => do
      match sigTy with
      | .sigma _ _ _ fst snd =>
        if !(← convTyped fuel genv lvl varTypes fst a1 a2) then return false
        let bTy ← applyClosure fuel genv snd a1
        convTyped fuel genv lvl varTypes bTy b1 b2
      | _ =>
        if !(← convVal fuel genv lvl varTypes a1 a2 false) then return false
        convVal fuel genv lvl varTypes b1 b2 false
    | .quot l1 t1 r1 _, .quot l2 t2 r2 _ => do
      let lvlOk := if allowCumul then l1.leq l2 else l1 == l2
      if !lvlOk then return false
      if !(← convVal fuel genv lvl varTypes t1 t2 allowCumul) then return false
      convVal fuel genv lvl varTypes r1 r2 false
    | .quotMk _ t1 r1 _ x1, .quotMk _ t2 r2 _ x2 => do
      if !(← convVal fuel genv lvl varTypes t1 t2 false) then return false
      if !(← convVal fuel genv lvl varTypes r1 r2 false) then return false
      convTyped fuel genv lvl varTypes t1 x1 x2
    | .ind n1 ls1 p1, .ind n2 ls2 p2 =>
      if n1 != n2 || ls1 != ls2 then .ok false
      else convIndParams fuel genv lvl varTypes n1 ls1 p1 p2
    | .partialInd n1 ls1 _ p1, .partialInd n2 ls2 _ p2 =>
      if n1 != n2 || ls1 != ls2 then .ok false
      else convIndParams fuel genv lvl varTypes n1 ls1 p1 p2
    | .ctor n1 c1 ls1 p1 f1, .ctor n2 c2 ls2 p2 f2 => do
      if n1 != n2 || c1 != c2 || ls1 != ls2 || p1.length != p2.length || f1.length != f2.length then
        return false
      if !(← convIndParams fuel genv lvl varTypes n1 ls1 p1 p2) then return false
      convCtorFields fuel genv lvl varTypes n1 c1 ls1 p1 f1 f2 true
    | .partialCtor n1 c1 ls1 nParams _ a1, .partialCtor n2 c2 ls2 _ _ a2 => do
      if n1 != n2 || c1 != c2 || ls1 != ls2 || a1.length != a2.length then return false
      let pLen := Nat.min nParams a1.length
      if !(← convIndParams fuel genv lvl varTypes n1 ls1 (a1.take pLen) (a2.take pLen)) then return false
      if a1.length <= pLen then return true
      convCtorFields fuel genv lvl varTypes n1 c1 ls1 (a1.take pLen) (a1.drop pLen) (a2.drop pLen) false
    | .neu n1, .neu n2 => convNeutral fuel genv lvl varTypes n1 n2
    | _, _ => .ok false

def convValPairs : Nat → Env → Lvl → List Val → List (Val × Val) → CheckM Bool
  | 0, _, _, _, _ => .error "evaluation fuel exhausted"
  | _, _, _, _, [] => .ok true
  | fuel + 1, genv, lvl, varTypes, (x, y) :: rest => do
    if !(← convVal fuel genv lvl varTypes x y false) then return false
    convValPairs fuel genv lvl varTypes rest

def convTypedSpecPairs : Nat → Env → Lvl → List Val → List (String × Level) →
    List Val → List ((USort × Term) × (Val × Val)) → CheckM Bool
  | 0, _, _, _, _, _, _ => .error "evaluation fuel exhausted"
  | _, _, _, _, _, _, [] => .ok true
  | fuel + 1, genv, lvl, varTypes, lmap, env, ((s, t), (x, y)) :: rest => do
    if (s.subst lmap).isSProp then
      convTypedSpecPairs fuel genv lvl varTypes lmap (env ++ [x]) rest
    else
      let ty ← eval fuel genv env (t.substLevels lmap)
      if !(← convTyped fuel genv lvl varTypes ty x y) then return false
      convTypedSpecPairs fuel genv lvl varTypes lmap (env ++ [x]) rest

def convIndParams : Nat → Env → Lvl → List Val → String → List Level → List Val → List Val → CheckM Bool
  | 0, _, _, _, _, _, _, _ => .error "evaluation fuel exhausted"
  | fuel + 1, genv, lvl, varTypes, indName, levels, p1, p2 =>
    if p1.length != p2.length then .ok false
    else
      match genv.getInductive indName with
      | some ind =>
        let lmap := ind.levelMap levels
        let specs := ind.params.map fun p => (p.sort, p.ty)
        convTypedSpecPairs fuel genv lvl varTypes lmap [] (specs.zip (p1.zip p2))
      | none => convValPairs fuel genv lvl varTypes (p1.zip p2)

def convCtorFields : Nat → Env → Lvl → List Val → String → Nat → List Level → List Val → List Val → List Val → Bool → CheckM Bool
  | 0, _, _, _, _, _, _, _, _, _, _ => .error "evaluation fuel exhausted"
  | fuel + 1, genv, lvl, varTypes, indName, ctorIdx, levels, params, f1, f2, requireExactArity =>
    match genv.getInductive indName with
    | some ind =>
      match ind.ctors[ctorIdx]? with
      | none => .ok false
      | some ctor =>
        if requireExactArity && f1.length != ctor.fields.length then .ok false
        else if f1.length != f2.length then .ok false
        else
          let lmap := ind.levelMap levels
          let specs := ctor.fields.map fun f => (f.sort, f.ty)
          convTypedSpecPairs fuel genv lvl varTypes lmap params (specs.zip (f1.zip f2))
    | none => convValPairs fuel genv lvl varTypes (f1.zip f2)

def convNeutral : Nat → Env → Lvl → List Val → Neutral → Neutral → CheckM Bool
  | 0, _, _, _, _, _ => .error "evaluation fuel exhausted"
  | fuel + 1, genv, lvl, varTypes, n1, n2 =>
    match n1, n2 with
    | .var l1, .var l2 => .ok (l1 == l2)
    | .const c1 ls1, .const c2 ls2 => .ok (c1 == c2 && ls1 == ls2)
    | .app f1 a1, .app f2 a2 => do
      if !(← convNeutral fuel genv lvl varTypes f1 f2) then return false
      match ← inferNeutralTy fuel genv varTypes f1 with
      | some (.pi _ _ _ dom _) => convTyped fuel genv lvl varTypes dom a1 a2
      | _ => convVal fuel genv lvl varTypes a1 a2 false
    | .fst p1, .fst p2 | .snd p1, .snd p2 => convNeutral fuel genv lvl varTypes p1 p2
    | .exfalso t1 _, .exfalso t2 _ => convVal fuel genv lvl varTypes t1 t2 false
    | .obsEq s1 t1 l1 r1, .obsEq s2 t2 l2 r2 => do
      if s1.isSProp != s2.isSProp then return false
      if !(← convVal fuel genv lvl varTypes t1 t2 false) then return false
      if !(← convTyped fuel genv lvl varTypes t1 l1 l2) then return false
      convTyped fuel genv lvl varTypes t1 r1 r2
    | .cast l1 f1 t1 _ v1, .cast l2 f2 t2 _ v2 => do
      if l1 != l2 then return false
      if !(← convVal fuel genv lvl varTypes f1 f2 false) then return false
      if !(← convVal fuel genv lvl varTypes t1 t2 false) then return false
      convTyped fuel genv lvl varTypes f1 v1 v2
    | .quotRec _ t1 r1 _ ms1 m1 f1 _ s1, .quotRec _ t2 r2 _ ms2 m2 f2 _ s2 => do
      if ms1.isSProp != ms2.isSProp then return false
      if !(← convVal fuel genv lvl varTypes t1 t2 false) then return false
      if !(← convVal fuel genv lvl varTypes r1 r2 false) then return false
      if !(← convVal fuel genv lvl varTypes m1 m2 false) then return false
      if !(← convNeutral fuel genv lvl varTypes s1 s2) then return false
      if ms1.isSProp then return true
      convVal fuel genv lvl varTypes f1 f2 false
    | .indRec i1 ls1 ms1 p1 m1 b1 s1, .indRec i2 ls2 ms2 p2 m2 b2 s2 => do
      if i1 != i2 || ls1 != ls2 || b1.length != b2.length || ms1.isSProp != ms2.isSProp then return false
      if !(← convIndParams fuel genv lvl varTypes i1 ls1 p1 p2) then return false
      if !(← convVal fuel genv lvl varTypes m1 m2 false) then return false
      if !(← convNeutral fuel genv lvl varTypes s1 s2) then return false
      if ms1.isSProp then return true
      convValPairs fuel genv lvl varTypes (b1.zip b2)
    | .refl s1 t1 v1, .refl s2 t2 v2 => do
      if s1.isSProp != s2.isSProp then return false
      if !(← convVal fuel genv lvl varTypes t1 t2 false) then return false
      convTyped fuel genv lvl varTypes t1 v1 v2
    | .substS s1 t1 m1 l1 r1 _ _, .substS s2 t2 m2 l2 r2 _ _ => do
      if s1.isSProp != s2.isSProp then return false
      if !(← convVal fuel genv lvl varTypes t1 t2 false) then return false
      if !(← convVal fuel genv lvl varTypes m1 m2 false) then return false
      if !(← convTyped fuel genv lvl varTypes t1 l1 l2) then return false
      convTyped fuel genv lvl varTypes t1 r1 r2
    | .castRefl l1 t1 _ v1, .castRefl l2 t2 _ v2 => do
      if l1 != l2 then return false
      if !(← convVal fuel genv lvl varTypes t1 t2 false) then return false
      convTyped fuel genv lvl varTypes t1 v1 v2
    | _, _ => .ok false

end

def convSubtype (fuel : Nat) (genv : Env) (lvl : Lvl) (varTypes : List Val) (v1 v2 : Val) : CheckM Bool :=
  convVal fuel genv lvl varTypes v1 v2 true

end NbE

end Aletheia
