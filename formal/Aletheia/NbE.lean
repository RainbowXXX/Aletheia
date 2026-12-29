import Aletheia.Syntax

namespace Aletheia

/-- De Bruijn level (`0` = outermost variable in scope). -/
abbrev Lvl := Nat

/-- Default fuel budget for independent external checking. -/
def defaultFuel : Nat := 10000000

/-- Fuel-bounded, panic-free checker monad. -/
abbrev CheckM := StateT Nat (Except String)

def tick : CheckM Unit := do
  let f ← get
  if f == 0 then
    throw "evaluation fuel exhausted"
  set (f - 1)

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
  | .pair fst _ _ => pure fst
  | .neu n => pure (.neu (.fst n))
  | _ => throw "NbE projFst: attempted `.1` on a non-pair value"

def projSnd : Val → CheckM Val
  | .pair _ snd _ => pure snd
  | .neu n => pure (.neu (.snd n))
  | _ => throw "NbE projSnd: attempted `.2` on a non-pair value"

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
      throw "internal NbE error: mismatched telescope tuple lengths"
    let rec go (acc : Val) : List Val → List Val → Val
      | v :: vr, st :: str => go (.pair acc v st) vr str
      | _, _ => acc
    pure (go v0 vs ts)
  | _, _ => throw "internal NbE error: empty telescope tuple"

def unpackLeftTuple (val : Val) (arity : Nat) : CheckM (List Val) := do
  if arity == 0 then pure []
  else if arity == 1 then pure [val]
  else
    let rec go (k : Nat) (cur : Val) (acc : List Val) : CheckM (List Val) := do
      match k with
      | 0 => pure (cur :: acc)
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

mutual

partial def eval (genv : Env) (venv : List Val) (term : Term) : CheckM Val := do
  tick
  match term with
  | .var ix =>
    if ix >= venv.length then
      throw s!"NbE eval: de Bruijn index #{ix} out of scope (env len {venv.length})"
    match venv[venv.length - 1 - ix]? with
    | some v => pure v
    | none => throw "NbE eval: variable lookup out of bounds"
  | .const name levels => evalConst genv name levels
  | .sort s => pure (.sort s)
  | .pi name ds cs dom cod =>
    pure (.pi name ds cs (← eval genv venv dom) (.term venv cod))
  | .lam name dom body =>
    pure (.lam name (← eval genv venv dom) (.term venv body))
  | .app f a => do
    let fv ← eval genv venv f
    let av ← eval genv venv a
    apply genv fv av
  | .sigma name fs ss fst snd =>
    pure (.sigma name fs ss (← eval genv venv fst) (.term venv snd))
  | .pair fst snd sigTy =>
    pure (.pair (← eval genv venv fst) (← eval genv venv snd) (← eval genv venv sigTy))
  | .fst p => projFst (← eval genv venv p)
  | .snd p => projSnd (← eval genv venv p)
  | .unitS => pure .unitS
  | .ttS => pure .ttS
  | .emptyS => pure .emptyS
  | .exfalso target proof =>
    pure (.neu (.exfalso (← eval genv venv target) (← eval genv venv proof)))
  | .obsEq s ty lhs rhs =>
    evalObsEq genv s (← eval genv venv ty) (← eval genv venv lhs) (← eval genv venv rhs)
  | .refl s ty val =>
    pure (.neu (.refl s (← eval genv venv ty) (← eval genv venv val)))
  | .substS s ty m l r e p =>
    pure (.neu (.substS s (← eval genv venv ty) (← eval genv venv m)
      (← eval genv venv l) (← eval genv venv r) (← eval genv venv e) (← eval genv venv p)))
  | .cast lvl f t e v =>
    evalCast genv lvl (← eval genv venv f) (← eval genv venv t) (← eval genv venv e) (← eval genv venv v)
  | .castRefl lvl ty e v =>
    pure (.neu (.castRefl lvl (← eval genv venv ty) (← eval genv venv e) (← eval genv venv v)))
  | .quot lvl ty rel eqv =>
    pure (.quot lvl (← eval genv venv ty) (← eval genv venv rel) (← eval genv venv eqv))
  | .quotMk lvl ty rel eqv v =>
    pure (.quotMk lvl (← eval genv venv ty) (← eval genv venv rel) (← eval genv venv eqv) (← eval genv venv v))
  | .quotRec lvl ty rel eqv ms m onMk resp sc =>
    evalQuotRec genv lvl (← eval genv venv ty) (← eval genv venv rel) (← eval genv venv eqv)
      ms (← eval genv venv m) (← eval genv venv onMk) (← eval genv venv resp) (← eval genv venv sc)
  | .indRec indName levels ms params m branches sc => do
    let pvs ← params.mapM (eval genv venv)
    let mv ← eval genv venv m
    let bvs ← branches.mapM (eval genv venv)
    let sv ← eval genv venv sc
    evalIndRec genv indName levels ms pvs mv bvs sv

partial def evalConst (genv : Env) (name : String) (levels : List Level) : CheckM Val := do
  match genv.get name with
  | some (.defn univParams _ _ body isTheorem _) =>
    if isTheorem then
      pure (.neu (.const name levels))
    else
      let lmap := univParams.zip levels
      eval genv [] (body.substLevels lmap)
  | some (.inductiveDecl ind) =>
    if ind.params.isEmpty then
      pure (.ind ind.name levels [])
    else
      pure (.partialInd ind.name levels ind.params.length [])
  | some (.ctorDecl indName ctorIdx _ _ _) =>
    match genv.getInductive indName with
    | some ind =>
      match ind.ctors[ctorIdx]? with
      | none => throw s!"constructor index {ctorIdx} out of range for `{indName}`"
      | some ctor =>
        let nParams := ind.params.length
        let total := nParams + ctor.fields.length
        if total == 0 then
          pure (.ctor indName ctorIdx levels [] [])
        else
          pure (.partialCtor indName ctorIdx levels nParams total [])
    | none => pure (.neu (.const name levels))
  | _ => pure (.neu (.const name levels))

partial def transportVal (genv : Env) (sort : USort) (fromTy toTy eq val : Val) : CheckM Val := do
  match sort with
  | .sprop =>
    let fwd ← projFst eq
    apply genv fwd val
  | .type lvl =>
    evalCast genv lvl fromTy toTy eq val

partial def applyClosure (genv : Env) (cl : Closure) (arg : Val) : CheckM Val := do
  tick
  match cl with
  | .term env body => eval genv (env ++ [arg]) body
  | .const v => pure v
  | .obsEqPi codUSort cod lhs rhs => do
    let codX ← applyClosure genv cod arg
    let lx ← apply genv lhs arg
    let rx ← apply genv rhs arg
    evalObsEq genv codUSort codX lx rx
  | .obsEqSigma fstUSort sndUSort dom cod lhs1 rhs1 lhs2 rhs2 =>
    match sndUSort with
    | .sprop => pure .unitS
    | .type sndLvl => do
      let bLhs ← applyClosure genv cod lhs1
      let bRhs ← applyClosure genv cod rhs1
      let congE := makeCongVal fstUSort dom (.type (.succ sndLvl)) (.sort (.type sndLvl))
        cod lhs1 rhs1 bLhs arg
      let casted ← evalCast genv sndLvl bLhs bRhs congE lhs2
      evalObsEq genv sndUSort bRhs casted rhs2
  | .obsEqTypePiOuter domUSort codUSort dom1 cod1 dom2 cod2 =>
    pure (.pi "x" domUSort .sprop dom2 (.obsEqTypePiInner domUSort codUSort dom1 cod1 dom2 cod2 arg))
  | .obsEqTypePiInner domUSort codUSort dom1 cod1 dom2 cod2 eqDom => do
    let x1 ← transportVal genv domUSort dom2 dom1 eqDom arg
    let c1 ← applyClosure genv cod1 x1
    let c2 ← applyClosure genv cod2 arg
    evalObsEq genv codUSort.sortOf (.sort codUSort) c1 c2
  | .obsEqTypeSigmaOuter fstUSort sndUSort fst1 snd1 fst2 snd2 =>
    pure (.pi "x" fstUSort .sprop fst1 (.obsEqTypeSigmaInner fstUSort sndUSort fst1 snd1 fst2 snd2 arg))
  | .obsEqTypeSigmaInner fstUSort sndUSort fst1 snd1 fst2 snd2 eqFst => do
    let x2 ← transportVal genv fstUSort fst1 fst2 eqFst arg
    let s1 ← applyClosure genv snd1 arg
    let s2 ← applyClosure genv snd2 x2
    evalObsEq genv sndUSort.sortOf (.sort sndUSort) s1 s2
  | .obsEqTypeQuotOuter lvl ty1 rel1 ty2 rel2 =>
    pure (.pi "x" (.type lvl) .sprop ty1 (.obsEqTypeQuotX lvl ty1 rel1 ty2 rel2 arg))
  | .obsEqTypeQuotX lvl ty1 rel1 ty2 rel2 eqTy =>
    pure (.pi "y" (.type lvl) .sprop ty1 (.obsEqTypeQuotY lvl ty1 rel1 ty2 rel2 eqTy arg))
  | .obsEqTypeQuotY lvl ty1 rel1 ty2 rel2 eqTy x => do
    let r1x ← apply genv rel1 x
    let lhs ← apply genv r1x arg
    let x2 ← evalCast genv lvl ty1 ty2 eqTy x
    let y2 ← evalCast genv lvl ty1 ty2 eqTy arg
    let r2x ← apply genv rel2 x2
    let rhs ← apply genv r2x y2
    evalObsEq genv USort.type0 (.sort .sprop) lhs rhs
  | .castPi domUSort codLevel dom1 cod1 dom2 cod2 eq funVal => do
    let eqDom ← projFst eq
    let eqCodFn ← projSnd eq
    let x1 ← transportVal genv domUSort dom2 dom1 eqDom arg
    let c1 ← applyClosure genv cod1 x1
    let c2 ← applyClosure genv cod2 arg
    let eqCod ← apply genv eqCodFn arg
    let fx ← apply genv funVal x1
    evalCast genv codLevel c1 c2 eqCod fx
  | .indRecIH indName levels motiveUSort params motive branches fieldFn remainingDoms domEnv => do
    let nextFn ← apply genv fieldFn arg
    match remainingDoms with
    | [] => evalIndRec genv indName levels motiveUSort params motive branches nextFn
    | (nextName, nextDomT) :: restDoms => do
      let nextEnv := domEnv ++ [arg]
      let nextDomV ← eval genv nextEnv nextDomT
      pure (.lam nextName nextDomV
        (.indRecIH indName levels motiveUSort params motive branches nextFn restDoms nextEnv))
  | .unpackTupleEval prefixEnv arity body => do
    let unpacked ← unpackLeftTuple arg arity
    eval genv (prefixEnv ++ unpacked) body
  | .congMotive codUSort codTy funLhs funCl => do
    let fz ← applyClosure genv funCl arg
    evalObsEq genv codUSort codTy funLhs fz

partial def apply (genv : Env) (f a : Val) : CheckM Val := do
  tick
  match f with
  | .lam _ _ body => applyClosure genv body a
  | .partialInd name levels arity args =>
    if args.length >= arity then
      throw "NbE apply: malformed PartialInd arity"
    let next := args ++ [a]
    if next.length == arity then
      pure (.ind name levels next)
    else
      pure (.partialInd name levels arity next)
  | .partialCtor indName ctorIdx levels nParams totalArity args =>
    if nParams > totalArity || args.length >= totalArity then
      throw "NbE apply: malformed PartialCtor arity"
    let next := args ++ [a]
    if next.length == totalArity then
      pure (.ctor indName ctorIdx levels (next.take nParams) (next.drop nParams))
    else
      pure (.partialCtor indName ctorIdx levels nParams totalArity next)
  | .neu n => pure (.neu (.app n a))
  | _ => throw "NbE apply: attempted to apply a non-function value"

partial def packTelescopeStages
    (genv : Env) (prefixEnv : List Val) (specs : List (String × USort × Term))
    : CheckM (List USort × List Val) := do
  match specs with
  | [] => throw "internal NbE error: empty telescope specs"
  | (_, s0, t0) :: rest =>
    let ty0 ← eval genv prefixEnv t0
    let mut sorts : List USort := [s0]
    let mut tys : List Val := [ty0]
    let mut curUSort := s0
    let mut curTy := ty0
    let mut k := 1
    for (_, sk, tk) in rest do
      let nextUSort := USort.sigmaSort curUSort sk
      curTy := .sigma s!"_p{k}" curUSort sk curTy (.unpackTupleEval prefixEnv k tk)
      curUSort := nextUSort
      sorts := sorts ++ [curUSort]
      tys := tys ++ [curTy]
      k := k + 1
    pure (sorts, tys)

partial def evalObsEqTelescope
    (genv : Env) (prefixEnv : List Val) (specs : List (String × USort × Term))
    (v1 v2 : List Val) : CheckM Val := do
  let (sorts, stages) ← packTelescopeStages genv prefixEnv specs
  match sorts.getLast?, stages.getLast? with
  | some packUSort, some packTy =>
    let lhsPack ← packLeftTuple v1 stages
    let rhsPack ← packLeftTuple v2 stages
    evalObsEq genv packUSort packTy lhsPack rhsPack
  | _, _ => throw "empty telescope"

partial def evalObsEq (genv : Env) (tyUSort : USort) (ty lhs rhs : Val) : CheckM Val := do
  tick
  if tyUSort.isSProp then
    return .unitS
  match ty with
  | .sort .sprop =>
    let fwd := Val.pi "_" .sprop .sprop lhs (.const rhs)
    let bwd := Val.pi "_" .sprop .sprop rhs (.const lhs)
    pure (Val.andS fwd bwd)
  | .pi name ds cs dom cod =>
    pure (.pi name ds .sprop dom (.obsEqPi cs cod lhs rhs))
  | .sigma _ fs ss fst snd => do
    let lhs1 ← projFst lhs
    let rhs1 ← projFst rhs
    let lhs2 ← projSnd lhs
    let rhs2 ← projSnd rhs
    let eq1 ← evalObsEq genv fs fst lhs1 rhs1
    pure (.sigma "e" .sprop .sprop eq1 (.obsEqSigma fs ss fst snd lhs1 rhs1 lhs2 rhs2))
  | .quot _ _ rel _ =>
    match lhs, rhs with
    | .quotMk _ _ _ _ a, .quotMk _ _ _ _ b =>
      let ra ← apply genv rel a
      apply genv ra b
    | _, _ => pure (.neu (.obsEq tyUSort ty lhs rhs))
  | .ind name levels params =>
    match lhs, rhs with
    | .ctor n1 ci _ _ f1, .ctor n2 cj _ _ f2 =>
      if n1 == name && n2 == name then
        if ci != cj then
          pure .emptyS
        else
          match genv.getInductive name with
          | some ind =>
            match ind.ctors[ci]? with
            | none => throw s!"invalid constructor index {ci} for `{name}`"
            | some ctor =>
              if ctor.fields.isEmpty then
                pure .unitS
              else
                let lmap := ind.levelMap levels
                let specs := ctor.fields.map fun f => (f.name, f.sort.subst lmap, f.ty.substLevels lmap)
                evalObsEqTelescope genv params specs f1 f2
          | none => pure (.neu (.obsEq tyUSort ty lhs rhs))
      else
        pure (.neu (.obsEq tyUSort ty lhs rhs))
    | _, _ => pure (.neu (.obsEq tyUSort ty lhs rhs))
  | .sort (.type u) => evalObsEqType genv u lhs rhs
  | _ => pure (.neu (.obsEq tyUSort ty lhs rhs))

partial def evalObsEqType (genv : Env) (level : Level) (lhs rhs : Val) : CheckM Val := do
  tick
  match lhs, rhs with
  | .sort s1, .sort s2 =>
    match s1.decideEq s2 with
    | .equal => pure .unitS
    | .disjoint => pure .emptyS
    | .unknown => pure (neutralTypeEq level lhs rhs)
  | .unitS, .unitS => pure .unitS
  | .emptyS, .emptyS => pure .unitS
  | .pi _ ds1 cs1 dom1 cod1, .pi _ ds2 cs2 dom2 cod2 =>
    match USort.join ds1 ds2, USort.join cs1 cs2 with
    | some ds, some cs => do
      let eqDom ← evalObsEq genv ds.sortOf (.sort ds) dom2 dom1
      pure (.sigma "eA" .sprop .sprop eqDom (.obsEqTypePiOuter ds cs dom1 cod1 dom2 cod2))
    | _, _ => pure .emptyS
  | .sigma _ fs1 ss1 fst1 snd1, .sigma _ fs2 ss2 fst2 snd2 =>
    match USort.join fs1 fs2, USort.join ss1 ss2 with
    | some fs, some ss => do
      let eqFst ← evalObsEq genv fs.sortOf (.sort fs) fst1 fst2
      pure (.sigma "eA" .sprop .sprop eqFst (.obsEqTypeSigmaOuter fs ss fst1 snd1 fst2 snd2))
    | _, _ => pure .emptyS
  | .quot l1 ty1 rel1 _, .quot l2 ty2 rel2 _ => do
    let ql := Level.mkMax l1 l2
    let eqTy ← evalObsEq genv (.type (.succ ql)) (.sort (.type ql)) ty1 ty2
    pure (.sigma "eA" .sprop .sprop eqTy (.obsEqTypeQuotOuter ql ty1 rel1 ty2 rel2))
  | .ind n1 ls1 p1, .ind n2 ls2 p2 =>
    if n1 != n2 || ls1.length != ls2.length || p1.length != p2.length then
      pure .emptyS
    else
      let mut hasDisjoint := false
      let mut hasUnknown := false
      for (l1, l2) in ls1.zip ls2 do
        match Level.decideEq l1 l2 with
        | .equal => pure ()
        | .disjoint => hasDisjoint := true
        | .unknown => hasUnknown := true
      if hasDisjoint then pure .emptyS
      else if hasUnknown then pure (neutralTypeEq level lhs rhs)
      else if p1.isEmpty then pure .unitS
      else
        match genv.getInductive n1 with
        | some ind =>
          let lmap := ind.levelMap ls1
          let specs := ind.params.map fun p => (p.name, p.sort.subst lmap, p.ty.substLevels lmap)
          evalObsEqTelescope genv [] specs p1 p2
        | none => pure .unitS
  | .neu _, _ => pure (neutralTypeEq level lhs rhs)
  | _, .neu _ => pure (neutralTypeEq level lhs rhs)
  | _, _ => pure .emptyS

partial def evalCast (genv : Env) (level : Level) (fromTy toTy eq val : Val) : CheckM Val := do
  tick
  match fromTy, toTy with
  | .sort s1, .sort s2 =>
    if s1 == s2 then pure val
    else pure (.neu (.cast level fromTy toTy eq val))
  | .ind n1 ls1 [], .ind n2 ls2 [] =>
    if n1 == n2 && ls1 == ls2 then pure val
    else pure (.neu (.cast level fromTy toTy eq val))
  | .ind n1 ls1 p1, .ind n2 ls2 p2 =>
    if n1 == n2 && ls1 == ls2 then
      match ← evalCastIndCtor genv n1 ls1 ls2 p1 p2 eq val with
      | some res => pure res
      | none => pure (.neu (.cast level fromTy toTy eq val))
    else
      pure (.neu (.cast level fromTy toTy eq val))
  | .pi name ds1 (.type cl1) dom1 cod1, .pi _ ds2 (.type cl2) dom2 cod2 =>
    match USort.join ds1 ds2 with
    | some ds =>
      pure (.lam name dom2 (.castPi ds (Level.mkMax cl1 cl2) dom1 cod1 dom2 cod2 eq val))
    | none => pure (.neu (.cast level fromTy toTy eq val))
  | .sigma _ fs1 ss1 fst1 snd1, .sigma _ fs2 ss2 fst2 snd2 =>
    match USort.join fs1 fs2, USort.join ss1 ss2 with
    | some fs, some ss =>
      if !fs.isSProp || !ss.isSProp then do
        let p1 ← projFst val
        let p2 ← projSnd val
        let eq1 ← projFst eq
        let eq2Fn ← projSnd eq
        let newP1 ← transportVal genv fs fst1 fst2 eq1 p1
        let b1 ← applyClosure genv snd1 p1
        let b2 ← applyClosure genv snd2 newP1
        let eq2 ← apply genv eq2Fn p1
        let newP2 ← transportVal genv ss b1 b2 eq2 p2
        pure (.pair newP1 newP2 toTy)
      else
        pure (.neu (.cast level fromTy toTy eq val))
    | _, _ => pure (.neu (.cast level fromTy toTy eq val))
  | .quot ql1 ty1 _ _, .quot ql2 ty2 rel2 equiv2 =>
    match val with
    | .quotMk _ _ _ _ a => do
      let ql := Level.mkMax ql1 ql2
      let newA ← evalCast genv ql ty1 ty2 (← projFst eq) a
      pure (.quotMk ql2 ty2 rel2 equiv2 newA)
    | _ => pure (.neu (.cast level fromTy toTy eq val))
  | _, _ => pure (.neu (.cast level fromTy toTy eq val))

partial def evalCastIndCtor
    (genv : Env) (n1 : String) (ls1 ls2 : List Level) (p1 p2 : List Val)
    (eq val : Val) : CheckM (Option Val) := do
  let .ctor indName ctorIdx _ _ fields := val | return none
  if indName != n1 then return none
  let some ind := genv.getInductive n1 | return none
  let some ctor := ind.ctors[ctorIdx]? | throw s!"invalid ctorIdx {ctorIdx} for `{n1}`"
  let lmap := ind.levelMap ls1
  let mut specs := ind.params.map fun p => (p.name, p.sort.subst lmap, p.ty.substLevels lmap)
  let (stageUSorts0, stageTys0) ← packTelescopeStages genv [] specs
  let mut stageUSorts := stageUSorts0
  let mut stageTys := stageTys0
  let mut pack1 ← packLeftTuple p1 stageTys
  let mut pack2 ← packLeftTuple p2 stageTys
  let mut curEq := eq
  let mut newFields : List Val := []
  let mut env1 := p1
  let mut env2 := p2
  let totalFields := ctor.fields.length
  for (field, i) in ctor.fields.zipIdx do
    let some fval := fields[i]? | throw s!"constructor `{ctor.name}` arity mismatch"
    let ftyT := field.ty.substLevels lmap
    let fty1 ← eval genv env1 ftyT
    let fty2 ← eval genv env2 ftyT
    let fsort := field.sort.subst lmap
    let some packUSort := stageUSorts.getLast? | throw "empty stage sorts"
    let some packTy := stageTys.getLast? | throw "empty stage types"
    let ftyCl := Closure.unpackTupleEval [] specs.length ftyT
    let fieldEq := makeCongVal packUSort packTy fsort.sortOf (.sort fsort)
      ftyCl pack1 pack2 fty1 curEq
    let newF ← transportVal genv fsort fty1 fty2 fieldEq fval
    if i + 1 < totalFields then
      let nextUSort := USort.sigmaSort packUSort fsort
      let nextTy := Val.sigma s!"_f{i}" packUSort fsort packTy (.unpackTupleEval [] specs.length ftyT)
      specs := specs ++ [(field.name, fsort, ftyT)]
      stageUSorts := stageUSorts ++ [nextUSort]
      stageTys := stageTys ++ [nextTy]
      pack1 := .pair pack1 fval nextTy
      pack2 := .pair pack2 newF nextTy
      let sndEq := if fsort.isSProp then .ttS else .neu (.refl fsort fty2 newF)
      let eqSigTy ← evalObsEq genv nextUSort nextTy pack1 pack2
      curEq := .pair curEq sndEq eqSigTy
    env1 := env1 ++ [fval]
    env2 := env2 ++ [newF]
    newFields := newFields ++ [newF]
  pure (some (.ctor indName ctorIdx ls2 p2 newFields))

partial def evalQuotRec
    (genv : Env) (level : Level) (ty rel equiv : Val) (motiveUSort : USort)
    (motive onMk resp scrut : Val) : CheckM Val := do
  tick
  match scrut with
  | .quotMk _ _ _ _ v => apply genv onMk v
  | .neu n => pure (.neu (.quotRec level ty rel equiv motiveUSort motive onMk resp n))
  | _ => throw "NbE QuotRec: scrutinee is neither a quotient element nor neutral"

partial def evalIndRec
    (genv : Env) (indName : String) (levels : List Level) (motiveUSort : USort)
    (params : List Val) (motive : Val) (branches : List Val) (scrut : Val) : CheckM Val := do
  tick
  match scrut with
  | .ctor cn ctorIdx _ _ fields =>
    if cn != indName then
      throw s!"NbE IndRec (`{indName}`): mismatched constructor from `{cn}`"
    let some ind := genv.getInductive indName
      | throw s!"unknown inductive `{indName}` in IndRec"
    let some ctor := ind.ctors[ctorIdx]?
      | throw s!"invalid constructor index {ctorIdx} for `{indName}`"
    let some branch := branches[ctorIdx]?
      | throw s!"missing branch {ctorIdx} for `{indName}`"
    let lmap := ind.levelMap levels
    let mut acc := branch
    let mut fenv := params
    for (field, i) in ctor.fields.zipIdx do
      let some fv := fields[i]? | throw s!"constructor `{ctor.name}` field count mismatch"
      acc ← apply genv acc fv
      match field.recShape with
      | .nonRec => pure ()
      | .recField [] =>
        let ih ← evalIndRec genv indName levels motiveUSort params motive branches fv
        acc ← apply genv acc ih
      | .recField ((firstName, _, firstDomT) :: restDoms) =>
        let firstDomV ← eval genv fenv (firstDomT.substLevels lmap)
        let instRest := restDoms.map fun (zn, _, zt) => (zn, zt.substLevels lmap)
        let ih := Val.lam firstName firstDomV
          (.indRecIH indName levels motiveUSort params motive branches fv instRest fenv)
        acc ← apply genv acc ih
      fenv := fenv ++ [fv]
    pure acc
  | .neu n => pure (.neu (.indRec indName levels motiveUSort params motive branches n))
  | _ => throw s!"NbE IndRec (`{indName}`): scrutinee is neither a matching constructor nor neutral"

-- ==================== Quotation ====================

partial def quoteHeadApps (genv : Env) (lvl : Lvl) (head : String) (levels : List Level)
    (args : List Val) : CheckM Term := do
  let mut t := Term.const head levels
  for v in args do
    t := .app t (← quote genv lvl v)
  pure t

partial def quote (genv : Env) (lvl : Lvl) (val : Val) : CheckM Term := do
  tick
  match val with
  | .neu n => quoteNeutral genv lvl n
  | .sort s => pure (.sort s)
  | .pi name ds cs dom cod => do
    let domT ← quote genv lvl dom
    let codV ← applyClosure genv cod (Val.var lvl)
    let codT ← quote genv (lvl + 1) codV
    pure (.pi name ds cs domT codT)
  | .lam name dom body => do
    let domT ← quote genv lvl dom
    let bodyV ← applyClosure genv body (Val.var lvl)
    let bodyT ← quote genv (lvl + 1) bodyV
    pure (.lam name domT bodyT)
  | .sigma name fs ss fst snd => do
    let fstT ← quote genv lvl fst
    let sndV ← applyClosure genv snd (Val.var lvl)
    let sndT ← quote genv (lvl + 1) sndV
    pure (.sigma name fs ss fstT sndT)
  | .pair fst snd sigTy =>
    pure (.pair (← quote genv lvl fst) (← quote genv lvl snd) (← quote genv lvl sigTy))
  | .unitS => pure .unitS
  | .ttS => pure .ttS
  | .emptyS => pure .emptyS
  | .quot lvl' ty rel eqv =>
    pure (.quot lvl' (← quote genv lvl ty) (← quote genv lvl rel) (← quote genv lvl eqv))
  | .quotMk lvl' ty rel eqv v =>
    pure (.quotMk lvl' (← quote genv lvl ty) (← quote genv lvl rel) (← quote genv lvl eqv) (← quote genv lvl v))
  | .ind name ls ps => quoteHeadApps genv lvl name ls ps
  | .partialInd name ls _ args => quoteHeadApps genv lvl name ls args
  | .ctor indName ci ls ps fs =>
    quoteHeadApps genv lvl (ctorNameOf genv indName ci) ls (ps ++ fs)
  | .partialCtor indName ci ls _ _ args =>
    quoteHeadApps genv lvl (ctorNameOf genv indName ci) ls args

partial def quoteNeutral (genv : Env) (lvl : Lvl) (n : Neutral) : CheckM Term := do
  tick
  match n with
  | .var l =>
    if lvl <= l then throw s!"NbE quote: de Bruijn level {l} out of scope (current lvl {lvl})"
    pure (.var (lvl - l - 1))
  | .const name ls => pure (.const name ls)
  | .app f a => pure (.app (← quoteNeutral genv lvl f) (← quote genv lvl a))
  | .fst p => pure (.fst (← quoteNeutral genv lvl p))
  | .snd p => pure (.snd (← quoteNeutral genv lvl p))
  | .exfalso t p => pure (.exfalso (← quote genv lvl t) (← quote genv lvl p))
  | .obsEq s t l r => pure (.obsEq s (← quote genv lvl t) (← quote genv lvl l) (← quote genv lvl r))
  | .refl s t v => pure (.refl s (← quote genv lvl t) (← quote genv lvl v))
  | .substS s t m l r e p =>
    pure (.substS s (← quote genv lvl t) (← quote genv lvl m) (← quote genv lvl l)
      (← quote genv lvl r) (← quote genv lvl e) (← quote genv lvl p))
  | .cast l f t e v =>
    pure (.cast l (← quote genv lvl f) (← quote genv lvl t) (← quote genv lvl e) (← quote genv lvl v))
  | .castRefl l t e v =>
    pure (.castRefl l (← quote genv lvl t) (← quote genv lvl e) (← quote genv lvl v))
  | .quotRec l t r e ms m o rp sc =>
    pure (.quotRec l (← quote genv lvl t) (← quote genv lvl r) (← quote genv lvl e) ms
      (← quote genv lvl m) (← quote genv lvl o) (← quote genv lvl rp) (← quoteNeutral genv lvl sc))
  | .indRec ind ls ms ps m bs sc =>
    pure (.indRec ind ls ms (← ps.mapM (quote genv lvl)) (← quote genv lvl m)
      (← bs.mapM (quote genv lvl)) (← quoteNeutral genv lvl sc))

-- ==================== Neutral Type Inference & Conversion ====================

partial def inferNeutralTy (genv : Env) (varTypes : List Val) (n : Neutral) : CheckM (Option Val) := do
  tick
  match n with
  | .var lvl => pure varTypes[lvl]?
  | .const name levels =>
    match genv.get name with
    | none => pure none
    | some entry =>
      let (ups, ty) := match entry with
        | .defn ups ty _ _ _ _ => (ups, ty)
        | .axiomDecl ups ty _ _ => (ups, ty)
        | .ctorDecl _ _ ups ty _ => (ups, ty)
        | .inductiveDecl ind => (ind.univParams, (Env.indType ind).1)
      if ups.length != levels.length then pure none
      else pure (some (← eval genv [] (ty.substLevels (ups.zip levels))))
  | .app f a =>
    match ← inferNeutralTy genv varTypes f with
    | some (.pi _ _ _ _ cod) => pure (some (← applyClosure genv cod a))
    | _ => pure none
  | .fst p =>
    match ← inferNeutralTy genv varTypes p with
    | some (.sigma _ _ _ fst _) => pure (some fst)
    | _ => pure none
  | .snd p =>
    match ← inferNeutralTy genv varTypes p with
    | some (.sigma _ _ _ _ snd) => pure (some (← applyClosure genv snd (.neu (.fst p))))
    | _ => pure none
  | .exfalso targetTy _ => pure (some targetTy)
  | .obsEq .. => pure (some (.sort .sprop))
  | .refl s ty val => pure (some (← evalObsEq genv s ty val val))
  | .substS _ _ motive _ rhs _ _ => pure (some (← apply genv motive rhs))
  | .cast _ _ toTy _ _ => pure (some toTy)
  | .castRefl lvl ty eq val => do
    let casted ← evalCast genv lvl ty ty eq val
    pure (some (← evalObsEq genv (.type lvl) ty casted val))
  | .quotRec _ _ _ _ _ motive _ _ scrut => pure (some (← apply genv motive (.neu scrut)))
  | .indRec _ _ _ _ motive _ scrut => pure (some (← apply genv motive (.neu scrut)))

partial def isSPropType (genv : Env) (varTypes : List Val) (ty : Val) : CheckM Bool := do
  tick
  match ty with
  | .unitS | .emptyS => pure true
  | .pi _ _ codUSort _ _ => pure codUSort.isSProp
  | .sigma _ fs ss _ _ => pure (fs.isSProp && ss.isSProp)
  | .ind name _ _ =>
    pure (match genv.getInductive name with | some i => i.sort.isSProp | none => false)
  | .neu n =>
    match ← inferNeutralTy genv varTypes n with
    | some (.sort .sprop) => pure true
    | _ => pure false
  | _ => pure false

partial def convTyped (genv : Env) (lvl : Lvl) (varTypes : List Val) (ty v1 v2 : Val) : CheckM Bool := do
  tick
  if ← isSPropType genv varTypes ty then
    return true
  match ty with
  | .pi _ _ _ dom cod => do
    let x := Val.var lvl
    let codX ← applyClosure genv cod x
    let app1 ← apply genv v1 x
    let app2 ← apply genv v2 x
    convTyped genv (lvl + 1) (varTypes ++ [dom]) codX app1 app2
  | .sigma _ _ _ fst snd => do
    let a1 ← projFst v1
    let a2 ← projFst v2
    if !(← convTyped genv lvl varTypes fst a1 a2) then return false
    let bTy ← applyClosure genv snd a1
    let b1 ← projSnd v1
    let b2 ← projSnd v2
    convTyped genv lvl varTypes bTy b1 b2
  | _ => convVal genv lvl varTypes v1 v2 false

partial def convSubtype (genv : Env) (lvl : Lvl) (varTypes : List Val) (v1 v2 : Val) : CheckM Bool :=
  convVal genv lvl varTypes v1 v2 true

partial def convVal (genv : Env) (lvl : Lvl) (varTypes : List Val) (v1 v2 : Val) (allowCumul : Bool) : CheckM Bool := do
  tick
  match v1, v2 with
  | .sort s1, .sort s2 => pure (if allowCumul then s1.leq s2 else s1 == s2)
  | .unitS, .unitS | .ttS, .ttS | .emptyS, .emptyS => pure true
  | .pi _ ds1 cs1 d1 c1, .pi _ ds2 cs2 d2 c2 =>
    if ds1.isSProp != ds2.isSProp || cs1.isSProp != cs2.isSProp then return false
    if !(← convVal genv lvl varTypes d1 d2 false) then return false
    let x := Val.var lvl
    let b1 ← applyClosure genv c1 x
    let b2 ← applyClosure genv c2 x
    convVal genv (lvl + 1) (varTypes ++ [d1]) b1 b2 allowCumul
  | .lam _ dom b1, .lam _ _ b2 => do
    let x := Val.var lvl
    let r1 ← applyClosure genv b1 x
    let r2 ← applyClosure genv b2 x
    convVal genv (lvl + 1) (varTypes ++ [dom]) r1 r2 false
  | .lam _ dom body, other =>
    if isCallable other then do
      let x := Val.var lvl
      let r1 ← applyClosure genv body x
      let r2 ← apply genv other x
      convVal genv (lvl + 1) (varTypes ++ [dom]) r1 r2 false
    else pure false
  | other, .lam _ dom body =>
    if isCallable other then do
      let x := Val.var lvl
      let r1 ← apply genv other x
      let r2 ← applyClosure genv body x
      convVal genv (lvl + 1) (varTypes ++ [dom]) r1 r2 false
    else pure false
  | .sigma _ fs1 ss1 f1 s1, .sigma _ fs2 ss2 f2 s2 =>
    if fs1.isSProp != fs2.isSProp || ss1.isSProp != ss2.isSProp then return false
    if !(← convVal genv lvl varTypes f1 f2 allowCumul) then return false
    let x := Val.var lvl
    let b1 ← applyClosure genv s1 x
    let b2 ← applyClosure genv s2 x
    convVal genv (lvl + 1) (varTypes ++ [f1]) b1 b2 allowCumul
  | .pair a1 b1 sigTy, .pair a2 b2 _ =>
    match sigTy with
    | .sigma _ _ _ fst snd =>
      if !(← convTyped genv lvl varTypes fst a1 a2) then return false
      let bTy ← applyClosure genv snd a1
      convTyped genv lvl varTypes bTy b1 b2
    | _ =>
      if !(← convVal genv lvl varTypes a1 a2 false) then return false
      convVal genv lvl varTypes b1 b2 false
  | .quot l1 t1 r1 _, .quot l2 t2 r2 _ =>
    let lvlOk := if allowCumul then l1.leq l2 else l1 == l2
    if !lvlOk then return false
    if !(← convVal genv lvl varTypes t1 t2 allowCumul) then return false
    convVal genv lvl varTypes r1 r2 false
  | .quotMk _ t1 r1 _ x1, .quotMk _ t2 r2 _ x2 =>
    if !(← convVal genv lvl varTypes t1 t2 false) then return false
    if !(← convVal genv lvl varTypes r1 r2 false) then return false
    convTyped genv lvl varTypes t1 x1 x2
  | .ind n1 ls1 p1, .ind n2 ls2 p2 =>
    if n1 != n2 || ls1 != ls2 then return false
    convIndParams genv lvl varTypes n1 ls1 p1 p2
  | .partialInd n1 ls1 _ p1, .partialInd n2 ls2 _ p2 =>
    if n1 != n2 || ls1 != ls2 then return false
    convIndParams genv lvl varTypes n1 ls1 p1 p2
  | .ctor n1 c1 ls1 p1 f1, .ctor n2 c2 ls2 p2 f2 =>
    if n1 != n2 || c1 != c2 || ls1 != ls2 || p1.length != p2.length || f1.length != f2.length then
      return false
    if !(← convIndParams genv lvl varTypes n1 ls1 p1 p2) then return false
    convCtorFields genv lvl varTypes n1 c1 ls1 p1 f1 f2 true
  | .partialCtor n1 c1 ls1 nParams _ a1, .partialCtor n2 c2 ls2 _ _ a2 =>
    if n1 != n2 || c1 != c2 || ls1 != ls2 || a1.length != a2.length then return false
    let pLen := Nat.min nParams a1.length
    if !(← convIndParams genv lvl varTypes n1 ls1 (a1.take pLen) (a2.take pLen)) then return false
    if a1.length <= pLen then return true
    convCtorFields genv lvl varTypes n1 c1 ls1 (a1.take pLen) (a1.drop pLen) (a2.drop pLen) false
  | .neu n1, .neu n2 => convNeutral genv lvl varTypes n1 n2
  | _, _ => pure false

partial def convIndParams
    (genv : Env) (lvl : Lvl) (varTypes : List Val) (indName : String)
    (levels : List Level) (p1 p2 : List Val) : CheckM Bool := do
  if p1.length != p2.length then return false
  match genv.getInductive indName with
  | some ind =>
    let lmap := ind.levelMap levels
    let mut penv : List Val := []
    for (param, (x, y)) in ind.params.zip (p1.zip p2) do
      if (param.sort.subst lmap).isSProp then
        penv := penv ++ [x]
      else
        let pty ← eval genv penv (param.ty.substLevels lmap)
        if !(← convTyped genv lvl varTypes pty x y) then return false
        penv := penv ++ [x]
    pure true
  | none =>
    for (x, y) in p1.zip p2 do
      if !(← convVal genv lvl varTypes x y false) then return false
    pure true

partial def convCtorFields
    (genv : Env) (lvl : Lvl) (varTypes : List Val) (indName : String)
    (ctorIdx : Nat) (levels : List Level) (params f1 f2 : List Val)
    (requireExactArity : Bool) : CheckM Bool := do
  match genv.getInductive indName with
  | some ind =>
    let some ctor := ind.ctors[ctorIdx]? | return false
    if requireExactArity && f1.length != ctor.fields.length then return false
    if f1.length != f2.length then return false
    let lmap := ind.levelMap levels
    let mut fenv := params
    for (field, (x, y)) in ctor.fields.zip (f1.zip f2) do
      if (field.sort.subst lmap).isSProp then
        fenv := fenv ++ [x]
      else
        let fty ← eval genv fenv (field.ty.substLevels lmap)
        if !(← convTyped genv lvl varTypes fty x y) then return false
        fenv := fenv ++ [x]
    pure true
  | none =>
    for (x, y) in f1.zip f2 do
      if !(← convVal genv lvl varTypes x y false) then return false
    pure true

partial def convNeutral (genv : Env) (lvl : Lvl) (varTypes : List Val) (n1 n2 : Neutral) : CheckM Bool := do
  tick
  match n1, n2 with
  | .var l1, .var l2 => pure (l1 == l2)
  | .const c1 ls1, .const c2 ls2 => pure (c1 == c2 && ls1 == ls2)
  | .app f1 a1, .app f2 a2 =>
    if !(← convNeutral genv lvl varTypes f1 f2) then return false
    match ← inferNeutralTy genv varTypes f1 with
    | some (.pi _ _ _ dom _) => convTyped genv lvl varTypes dom a1 a2
    | _ => convVal genv lvl varTypes a1 a2 false
  | .fst p1, .fst p2 | .snd p1, .snd p2 => convNeutral genv lvl varTypes p1 p2
  | .exfalso t1 _, .exfalso t2 _ => convVal genv lvl varTypes t1 t2 false
  | .obsEq s1 t1 l1 r1, .obsEq s2 t2 l2 r2 =>
    if s1.isSProp != s2.isSProp then return false
    if !(← convVal genv lvl varTypes t1 t2 false) then return false
    if !(← convTyped genv lvl varTypes t1 l1 l2) then return false
    convTyped genv lvl varTypes t1 r1 r2
  | .cast l1 f1 t1 _ v1, .cast l2 f2 t2 _ v2 =>
    if l1 != l2 then return false
    if !(← convVal genv lvl varTypes f1 f2 false) then return false
    if !(← convVal genv lvl varTypes t1 t2 false) then return false
    convTyped genv lvl varTypes f1 v1 v2
  | .quotRec _ t1 r1 _ ms1 m1 f1 _ s1, .quotRec _ t2 r2 _ ms2 m2 f2 _ s2 =>
    if ms1.isSProp != ms2.isSProp then return false
    if !(← convVal genv lvl varTypes t1 t2 false) then return false
    if !(← convVal genv lvl varTypes r1 r2 false) then return false
    if !(← convVal genv lvl varTypes m1 m2 false) then return false
    if !(← convNeutral genv lvl varTypes s1 s2) then return false
    if ms1.isSProp then return true
    convVal genv lvl varTypes f1 f2 false
  | .indRec i1 ls1 ms1 p1 m1 b1 s1, .indRec i2 ls2 ms2 p2 m2 b2 s2 =>
    if i1 != i2 || ls1 != ls2 || b1.length != b2.length || ms1.isSProp != ms2.isSProp then return false
    if !(← convIndParams genv lvl varTypes i1 ls1 p1 p2) then return false
    if !(← convVal genv lvl varTypes m1 m2 false) then return false
    if !(← convNeutral genv lvl varTypes s1 s2) then return false
    if ms1.isSProp then return true
    for (a, b) in b1.zip b2 do
      if !(← convVal genv lvl varTypes a b false) then return false
    pure true
  | .refl s1 t1 v1, .refl s2 t2 v2 =>
    if s1.isSProp != s2.isSProp then return false
    if !(← convVal genv lvl varTypes t1 t2 false) then return false
    convTyped genv lvl varTypes t1 v1 v2
  | .substS s1 t1 m1 l1 r1 _ _, .substS s2 t2 m2 l2 r2 _ _ =>
    if s1.isSProp != s2.isSProp then return false
    if !(← convVal genv lvl varTypes t1 t2 false) then return false
    if !(← convVal genv lvl varTypes m1 m2 false) then return false
    if !(← convTyped genv lvl varTypes t1 l1 l2) then return false
    convTyped genv lvl varTypes t1 r1 r2
  | .castRefl l1 t1 _ v1, .castRefl l2 t2 _ v2 =>
    if l1 != l2 then return false
    if !(← convVal genv lvl varTypes t1 t2 false) then return false
    convTyped genv lvl varTypes t1 v1 v2
  | _, _ => pure false

end

end NbE

end Aletheia
