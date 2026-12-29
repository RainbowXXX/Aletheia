import Aletheia.NbE

namespace Aletheia

namespace Check

/-- Local typing context for bidirectional verification. -/
structure LocalCtx where
  types : List Val := []
  vals : List Val := []

namespace LocalCtx

def empty : LocalCtx := {}

def lvl (ctx : LocalCtx) : Lvl := ctx.vals.length

def push (ctx : LocalCtx) (ty : Val) : LocalCtx :=
  let l := ctx.vals.length
  { types := ctx.types ++ [ty], vals := ctx.vals ++ [Val.var l] }

end LocalCtx

/-- Construct core term for `(∀ x:A, R x x) ∧ ((∀ x y:A, R x y → R y x) ∧ (∀ x y z:A, R x y → R y z → R x z))`. -/
def buildIsEquivRelType (level : Level) (ty rel : Term) : Term :=
  let su := USort.type level
  let reflP := Term.pi "x" su .sprop ty (Term.apps (rel.shift 1 0) [.var 0, .var 0])
  let symP := Term.pi "x" su .sprop ty
    (Term.pi "y" su .sprop (ty.shift 1 0)
      (Term.pi "h" .sprop .sprop (Term.apps (rel.shift 2 0) [.var 1, .var 0])
        (Term.apps (rel.shift 3 0) [.var 1, .var 2])))
  let transP := Term.pi "x" su .sprop ty
    (Term.pi "y" su .sprop (ty.shift 1 0)
      (Term.pi "z" su .sprop (ty.shift 2 0)
        (Term.pi "h1" .sprop .sprop (Term.apps (rel.shift 3 0) [.var 2, .var 1])
          (Term.pi "h2" .sprop .sprop (Term.apps (rel.shift 4 0) [.var 2, .var 1])
            (Term.apps (rel.shift 5 0) [.var 4, .var 2])))))
  Term.andS reflP (Term.andS symP transP)

def buildDepQuotRespBody
    (level : Level) (ty rel equiv : Term) (mvLvl : Level) (motiveUSort : USort)
    (motive mkA mkB pA pB fa fb : Term) : Term :=
  let quotTy3 := Term.quot level (ty.shift 3 0) (rel.shift 3 0) (equiv.shift 3 0)
  let congMotive := Term.lam "q" quotTy3
    (.obsEq (.type (.succ mvLvl)) (.sort (.type mvLvl))
      (pA.shift 1 0) (.app (motive.shift 4 0) (.var 0)))
  let congE := Term.substS (.type level) quotTy3 congMotive mkA mkB (.var 0)
    (.refl (.type (.succ mvLvl)) (.sort (.type mvLvl)) pA)
  let castedFa := Term.cast mvLvl pA pB congE fa
  .obsEq motiveUSort pB castedFa fb

def buildQuotRespType
    (level : Level) (ty rel equiv : Term) (motiveUSort : USort) (motive onMk : Term) : Term :=
  let su := USort.type level
  let mkA := Term.quotMk level (ty.shift 3 0) (rel.shift 3 0) (equiv.shift 3 0) (.var 2)
  let mkB := Term.quotMk level (ty.shift 3 0) (rel.shift 3 0) (equiv.shift 3 0) (.var 1)
  let pA := Term.app (motive.shift 3 0) mkA
  let pB := Term.app (motive.shift 3 0) mkB
  let fa := Term.app (onMk.shift 3 0) (.var 2)
  let fb := Term.app (onMk.shift 3 0) (.var 1)
  let body := match motiveUSort with
    | .sprop => Term.unitS
    | .type mvLvl =>
      match motive with
      | .lam _ _ mbody =>
        if !mbody.mentions 0 then
          let bTy := (mbody.shift (-1) 0).shift 3 0
          .obsEq motiveUSort bTy fa fb
        else
          buildDepQuotRespBody level ty rel equiv mvLvl motiveUSort motive mkA mkB pA pB fa fb
      | _ =>
        buildDepQuotRespBody level ty rel equiv mvLvl motiveUSort motive mkA mkB pA pB fa fb
  Term.pi "a" su .sprop ty
    (Term.pi "b" su .sprop (ty.shift 1 0)
      (Term.pi "r" .sprop .sprop (Term.apps (rel.shift 2 0) [.var 1, .var 0]) body))

mutual

partial def checkType (genv : Env) (ctx : LocalCtx) (term : Term) : CheckM USort := do
  let ty ← synth genv ctx term
  match ty with
  | .sort s => pure s
  | _ => throw "expected a type (USort)"

partial def check (genv : Env) (ctx : LocalCtx) (term : Term) (expected : Val) : CheckM Unit := do
  let inferred ← synth genv ctx term
  if !(← NbE.convSubtype genv ctx.lvl ctx.types inferred expected) then
    throw "type mismatch during bidirectional check"

partial def checkQuotParts (genv : Env) (ctx : LocalCtx) (level : Level) (ty rel equiv : Term)
    : CheckM (Val × Val × Val) := do
  let sortU := USort.type level
  let actualS ← checkType genv ctx ty
  if !actualS.leq sortU then
    throw s!"Quot base type must inhabit <= {sortU}, got {actualS}"
  let tyV ← NbE.eval genv ctx.vals ty
  let relTy := Val.pi "_" sortU USort.type0 tyV
    (.const (.pi "_" sortU USort.type0 tyV (.const (.sort .sprop))))
  check genv ctx rel relTy
  let relV ← NbE.eval genv ctx.vals rel
  let equivTyVal ← NbE.eval genv ctx.vals (buildIsEquivRelType level ty rel)
  check genv ctx equiv equivTyVal
  let equivV ← NbE.eval genv ctx.vals equiv
  pure (tyV, relV, equivV)

partial def synth (genv : Env) (ctx : LocalCtx) (term : Term) : CheckM Val := do
  tick
  match term with
  | .var ix =>
    if ix < ctx.types.length then
      match ctx.types[ctx.types.length - 1 - ix]? with
      | some ty => pure ty
      | none => throw "de Bruijn index out of bounds"
    else
      throw s!"de Bruijn index #{ix} out of scope (ctx len {ctx.types.length})"
  | .const name levels =>
    let some entry := genv.get name | throw s!"unknown constant `{name}`"
    let (ups, ty) := match entry with
      | .defn ups ty _ _ _ _ => (ups, ty)
      | .axiomDecl ups ty _ _ => (ups, ty)
      | .ctorDecl _ _ ups ty _ => (ups, ty)
      | .inductiveDecl ind => (ind.univParams, (Env.indType ind).1)
    if ups.length != levels.length then
      throw s!"constant `{name}` expects {ups.length} universe levels, got {levels.length}"
    NbE.eval genv [] (ty.substLevels (ups.zip levels))
  | .sort s => pure (.sort s.sortOf)
  | .pi _ domUSort codUSort dom cod => do
    let actualDs ← checkType genv ctx dom
    if !actualDs.leq domUSort then
      throw s!"Pi domain sort mismatch: expected <= {domUSort}, got {actualDs}"
    let domV ← NbE.eval genv ctx.vals dom
    let actualCs ← checkType genv (ctx.push domV) cod
    if !actualCs.leq codUSort then
      throw s!"Pi codomain sort mismatch: expected <= {codUSort}, got {actualCs}"
    pure (.sort (USort.piSort domUSort codUSort))
  | .lam name dom body => do
    let domUSort ← checkType genv ctx dom
    let domV ← NbE.eval genv ctx.vals dom
    let ctx' := ctx.push domV
    let bodyTy ← synth genv ctx' body
    let bodyTyTerm ← NbE.quote genv ctx'.lvl bodyTy
    let codUSort ← checkType genv ctx' bodyTyTerm
    pure (.pi name domUSort codUSort domV (.term ctx.vals bodyTyTerm))
  | .app f a =>
    match ← synth genv ctx f with
    | .pi _ _ _ dom cod => do
      check genv ctx a dom
      let aV ← NbE.eval genv ctx.vals a
      NbE.applyClosure genv cod aV
    | _ => throw "expected function type in application"
  | .sigma _ fstUSort sndUSort fst snd => do
    let actualFs ← checkType genv ctx fst
    if !actualFs.leq fstUSort then
      throw s!"Sigma fst sort mismatch: expected <= {fstUSort}, got {actualFs}"
    let fstV ← NbE.eval genv ctx.vals fst
    let actualSs ← checkType genv (ctx.push fstV) snd
    if !actualSs.leq sndUSort then
      throw s!"Sigma snd sort mismatch: expected <= {sndUSort}, got {actualSs}"
    pure (.sort (USort.sigmaSort fstUSort sndUSort))
  | .pair fst snd sigTy => do
    let _ ← checkType genv ctx sigTy
    let sigV ← NbE.eval genv ctx.vals sigTy
    match sigV with
    | .sigma _ _ _ aTy bCl => do
      check genv ctx fst aTy
      let fstV ← NbE.eval genv ctx.vals fst
      let bTy ← NbE.applyClosure genv bCl fstV
      check genv ctx snd bTy
      pure sigV
    | _ => throw "Pair annotation is not a Sigma type"
  | .fst p =>
    match ← synth genv ctx p with
    | .sigma _ _ _ fst _ => pure fst
    | _ => throw "expected Sigma type for `.1`"
  | .snd p =>
    match ← synth genv ctx p with
    | .sigma _ _ _ _ snd => do
      let pV ← NbE.eval genv ctx.vals p
      NbE.applyClosure genv snd (← NbE.projFst pV)
    | _ => throw "expected Sigma type for `.2`"
  | .unitS | .emptyS => pure (.sort .sprop)
  | .ttS => pure .unitS
  | .exfalso targetTy proof => do
    let _ ← checkType genv ctx targetTy
    check genv ctx proof .emptyS
    NbE.eval genv ctx.vals targetTy
  | .obsEq tyUSort ty lhs rhs => do
    let actualS ← checkType genv ctx ty
    if !actualS.leq tyUSort then
      throw s!"ObsEq type sort mismatch: expected <= {tyUSort}, got {actualS}"
    let tyV ← NbE.eval genv ctx.vals ty
    check genv ctx lhs tyV
    check genv ctx rhs tyV
    pure (.sort .sprop)
  | .refl tyUSort ty val => do
    let actualS ← checkType genv ctx ty
    if !actualS.leq tyUSort then
      throw s!"Refl type sort mismatch: expected <= {tyUSort}, got {actualS}"
    let tyV ← NbE.eval genv ctx.vals ty
    check genv ctx val tyV
    let valV ← NbE.eval genv ctx.vals val
    NbE.evalObsEq genv tyUSort tyV valV valV
  | .substS tyUSort ty motive lhs rhs eq proof => do
    if !(← checkType genv ctx ty).leq tyUSort then
      throw "SubstS type sort mismatch"
    let tyV ← NbE.eval genv ctx.vals ty
    check genv ctx lhs tyV
    check genv ctx rhs tyV
    let motiveTy := Val.pi "_" tyUSort USort.type0 tyV (.const (.sort .sprop))
    check genv ctx motive motiveTy
    let lhsV ← NbE.eval genv ctx.vals lhs
    let rhsV ← NbE.eval genv ctx.vals rhs
    let eqTy ← NbE.evalObsEq genv tyUSort tyV lhsV rhsV
    check genv ctx eq eqTy
    let motiveV ← NbE.eval genv ctx.vals motive
    let pLhs ← NbE.apply genv motiveV lhsV
    check genv ctx proof pLhs
    NbE.apply genv motiveV rhsV
  | .cast level fromTy toTy eq val => do
    let sortU := USort.type level
    let fromS ← checkType genv ctx fromTy
    let toS ← checkType genv ctx toTy
    if !fromS.leq sortU || !toS.leq sortU then
      throw s!"Cast types must inhabit <= {sortU}, got {fromS} and {toS}"
    let fromV ← NbE.eval genv ctx.vals fromTy
    let toV ← NbE.eval genv ctx.vals toTy
    let eqTy ← NbE.evalObsEq genv (.type (.succ level)) (.sort sortU) fromV toV
    check genv ctx eq eqTy
    check genv ctx val fromV
    pure toV
  | .castRefl level ty eq val => do
    let sortU := USort.type level
    if !(← checkType genv ctx ty).leq sortU then
      throw "CastRefl type sort mismatch"
    let tyV ← NbE.eval genv ctx.vals ty
    let eqTy ← NbE.evalObsEq genv (.type (.succ level)) (.sort sortU) tyV tyV
    check genv ctx eq eqTy
    check genv ctx val tyV
    let eqV ← NbE.eval genv ctx.vals eq
    let valV ← NbE.eval genv ctx.vals val
    let casted ← NbE.evalCast genv level tyV tyV eqV valV
    NbE.evalObsEq genv sortU tyV casted valV
  | .quot level ty rel equiv => do
    let _ ← checkQuotParts genv ctx level ty rel equiv
    pure (.sort (.type level))
  | .quotMk level ty rel equiv val => do
    let (tyV, relV, equivV) ← checkQuotParts genv ctx level ty rel equiv
    check genv ctx val tyV
    pure (.quot level tyV relV equivV)
  | .quotRec level ty rel equiv motiveUSort motive onMk resp scrut => do
    let (tyV, relV, equivV) ← checkQuotParts genv ctx level ty rel equiv
    let quotTy := Val.quot level tyV relV equivV
    let motiveTy := Val.pi "_" (.type level) motiveUSort.sortOf quotTy (.const (.sort motiveUSort))
    check genv ctx motive motiveTy
    let motiveV ← NbE.eval genv ctx.vals motive
    let quotMkTerm := Term.quotMk level (ty.shift 1 0) (rel.shift 1 0) (equiv.shift 1 0) (.var 0)
    let onMkTy := Val.pi "a" (.type level) motiveUSort tyV (.term ctx.vals (.app (motive.shift 1 0) quotMkTerm))
    check genv ctx onMk onMkTy
    let respTyVal ← NbE.eval genv ctx.vals (buildQuotRespType level ty rel equiv motiveUSort motive onMk)
    check genv ctx resp respTyVal
    check genv ctx scrut quotTy
    let scrutV ← NbE.eval genv ctx.vals scrut
    NbE.apply genv motiveV scrutV
  | .indRec indName levels motiveUSort params motive branches scrut => do
    let some ind := genv.getInductive indName | throw s!"unknown inductive `{indName}`"
    if ind.univParams.length != levels.length then
      throw s!"IndRec `{indName}` universe arity mismatch"
    if ind.params.length != params.length then
      throw s!"IndRec `{indName}` parameter arity mismatch"
    if ind.ctors.length != branches.length then
      throw s!"IndRec `{indName}` expects {ind.ctors.length} branches, got {branches.length}"
    let lmap := ind.levelMap levels
    let indUSort := ind.sort.subst lmap
    if indUSort.isSProp && !motiveUSort.isSProp && !ind.ctors.isEmpty then
      throw s!"cannot eliminate SProp inductive `{indName}` into computational sort `{motiveUSort}`"
    let mut paramVals : List Val := []
    for (pDecl, pTerm) in ind.params.zip params do
      let expectedTy ← NbE.eval genv paramVals (pDecl.ty.substLevels lmap)
      check genv ctx pTerm expectedTy
      paramVals := paramVals ++ [← NbE.eval genv ctx.vals pTerm]
    let indVal := Val.ind indName levels paramVals
    let motiveTy := Val.pi "_" indUSort motiveUSort.sortOf indVal (.const (.sort motiveUSort))
    check genv ctx motive motiveTy
    let motiveV ← NbE.eval genv ctx.vals motive
    for (branch, ci) in branches.zipIdx do
      let some branchTyTerm := Env.indBranchType ind levels params motiveUSort motive ci
        | throw s!"internal error computing branch {ci} type for `{indName}`"
      let branchTyVal ← NbE.eval genv ctx.vals branchTyTerm
      check genv ctx branch branchTyVal
    check genv ctx scrut indVal
    let scrutV ← NbE.eval genv ctx.vals scrut
    NbE.apply genv motiveV scrutV

end

-- ==================== Strict Positivity & Declaration Replay ====================

def mentionsConst (name : String) (term : Term) : Bool :=
  term.collectConsts.any (· == name)

/-- Independently verify strict positivity and uniform parameters, deriving `RecShape` from scratch. -/
def verifyStrictPositivityAndShape
    (indName : String) (expectedLevels : List Level) (nParams nPrevFields : Nat)
    (term : Term) : Except String RecShape := do
  if !mentionsConst indName term then
    return .nonRec
  let rec peelPis (t : Term) (acc : List (String × USort × Term))
      : Except String (List (String × USort × Term) × Term) :=
    match t with
    | .pi name domUSort _ dom cod =>
      if mentionsConst indName dom then
        .error s!"negative occurrence of `{indName}` in domain of function field"
      else
        peelPis cod (acc ++ [(name, domUSort, dom)])
    | other => .ok (acc, other)
  let (doms, body) ← peelPis term []
  let rec peelApps (t : Term) (acc : List Term) : Term × List Term :=
    match t with
    | .app f a => peelApps f (a :: acc)
    | head => (head, acc)
  let (head, args) := peelApps body []
  match head with
  | .const n ls =>
    if n != indName then
      .error s!"`{indName}` occurs inside a non-strictly-positive or nested type constructor"
    else if ls != expectedLevels then
      .error s!"non-uniform universe instantiation in recursive occurrence of `{indName}`"
    else if args.length != nParams then
      .error s!"expected {nParams} parameter arguments to `{indName}`, got {args.length}"
    else
      let k := doms.length
      for (arg, p) in args.zipIdx do
        let expectedIx := k + nPrevFields + (nParams - 1 - p)
        match arg with
        | .var ix =>
          if ix != expectedIx then
            throw s!"non-uniform parameter #{p} in recursive occurrence of `{indName}`"
        | _ =>
          throw s!"non-uniform parameter #{p} in recursive occurrence of `{indName}`"
      .ok (.recField doms)
  | _ => .error s!"`{indName}` occurs inside a non-strictly-positive or nested type constructor"

def checkUniqueUnivParams (declName : String) (ups : List String) : Except String Unit := do
  let mut seen : List String := []
  for p in ups do
    if seen.contains p then
      throw s!"duplicate universe parameter `{p}` in `{declName}`"
    seen := p :: seen

def checkTermUnivScope (declName : String) (allowed : List String) (t : Term) : Except String Unit := do
  for p in t.collectLevelParams do
    if !allowed.contains p then
      throw s!"unbound universe parameter `{p}` in `{declName}`"

def checkUSortUnivScope (declName : String) (allowed : List String) (s : USort) : Except String Unit := do
  for p in s.collectParams do
    if !allowed.contains p then
      throw s!"unbound universe parameter `{p}` in `{declName}`"

def checkAxiom (genv : Env) (name : String) (ups : List String) (ty : Term) (nc : Bool) : CheckM Env := do
  if (genv.get name).isSome then
    throw s!"cannot redefine existing declaration `{name}`"
  match checkUniqueUnivParams name ups with
  | .error e => throw e
  | .ok () => pure ()
  match checkTermUnivScope name ups ty with
  | .error e => throw e
  | .ok () => pure ()
  let tyUSort ← checkType genv LocalCtx.empty ty
  pure (genv.insert name (.axiomDecl ups ty tyUSort nc))

def checkDef (genv : Env) (name : String) (ups : List String) (ty body : Term)
    (isTheorem markedNc : Bool) : CheckM Env := do
  if (genv.get name).isSome then
    throw s!"cannot redefine existing declaration `{name}`"
  match checkUniqueUnivParams name ups with
  | .error e => throw e
  | .ok () => pure ()
  match checkTermUnivScope name ups ty with
  | .error e => throw e
  | .ok () => pure ()
  match checkTermUnivScope name ups body with
  | .error e => throw e
  | .ok () => pure ()
  let tyUSort ← checkType genv LocalCtx.empty ty
  if isTheorem && !tyUSort.isSProp then
    throw s!"theorem `{name}` must have type in SProp, got `{tyUSort}`"
  let tyVal ← NbE.eval genv [] ty
  check genv LocalCtx.empty body tyVal
  let usesNc := body.collectConsts.any genv.isNoncomputable
  if !isTheorem && !tyUSort.isSProp && usesNc && !markedNc then
    throw s!"definition `{name}` uses a noncomputable axiom and must be marked `noncomputable`"
  pure (genv.insert name (.defn ups ty tyUSort body isTheorem (markedNc || usesNc)))

def checkInductive (genv : Env) (name : String) (ups : List String)
    (params : List ParamDecl) (sort : USort)
    (rawCtors : List (String × List (String × Term × USort))) : CheckM Env := do
  if (genv.get name).isSome then
    throw s!"cannot redefine existing declaration `{name}`"
  match checkUniqueUnivParams name ups with
  | .error e => throw e
  | .ok () => pure ()
  match checkUSortUnivScope name ups sort with
  | .error e => throw e
  | .ok () => pure ()
  let mut seenCtors : List String := []
  for (cname, _) in rawCtors do
    if cname == name || seenCtors.contains cname || (genv.get cname).isSome then
      throw s!"duplicate or conflicting constructor name `{cname}` in inductive `{name}`"
    seenCtors := cname :: seenCtors
  let mut ctx := LocalCtx.empty
  for p in params do
    match checkTermUnivScope name ups p.ty with
    | .error e => throw e
    | .ok () => pure ()
    match checkUSortUnivScope name ups p.sort with
    | .error e => throw e
    | .ok () => pure ()
    if !(← checkType genv ctx p.ty).leq p.sort then
      throw s!"inductive `{name}` parameter `{p.name}` sort mismatch"
    let pv ← NbE.eval genv ctx.vals p.ty
    ctx := ctx.push pv
  let nParams := params.length
  let expectedLevels := ups.map Level.param
  -- Temporary header for checking constructor field types
  let tempInd : InductiveDecl := { name, univParams := ups, params, sort, ctors := [] }
  let checkEnv := genv.insert name (.inductiveDecl tempInd)
  let mut verifiedCtors : List CtorDecl := []
  for (cname, rawFields) in rawCtors do
    let mut fctx := ctx
    let mut fields : List FieldDecl := []
    for ((fname, fty, fsort), fi) in rawFields.zipIdx do
      match checkTermUnivScope cname ups fty with
      | .error e => throw e
      | .ok () => pure ()
      match checkUSortUnivScope cname ups fsort with
      | .error e => throw e
      | .ok () => pure ()
      let recShape ← match verifyStrictPositivityAndShape name expectedLevels nParams fi fty with
        | .ok r => pure r
        | .error e => throw s!"strict positivity violation in constructor `{cname}` field `{fname}`: {e}"
      let fs ← checkType checkEnv fctx fty
      if !fs.leq fsort then
        throw s!"constructor `{cname}` field `{fname}` sort mismatch: expected <= {fsort}, got {fs}"
      match sort, fsort with
      | .type indU, .type fU =>
        if !fU.leq indU then
          throw s!"universe inconsistency in inductive `{name}`: field `{fname}` lives in Type {fU} > Type {indU}"
      | _, _ => pure ()
      let fv ← NbE.eval checkEnv fctx.vals fty
      fctx := fctx.push fv
      fields := fields ++ [{ name := fname, ty := fty, sort := fsort, recShape }]
    verifiedCtors := verifiedCtors ++ [{ name := cname, fields }]
  let fullInd : InductiveDecl := { name, univParams := ups, params, sort, ctors := verifiedCtors }
  let mut nextEnv := genv.insert name (.inductiveDecl fullInd)
  for (ctor, ci) in verifiedCtors.zipIdx do
    let some (ctorTy, ctorUSort) := Env.ctorType fullInd ci
      | throw s!"internal error constructing type of constructor `{ctor.name}`"
    nextEnv := nextEnv.insert ctor.name (.ctorDecl name ci ups ctorTy ctorUSort)
  pure nextEnv

/-- Replay and independently verify every declaration from a `.alecore` file. -/
def checkDecls (decls : List RawDecl) (fuelLimit : Nat := defaultFuel) : Except String (Env × Nat) := do
  let mut env := Env.empty
  let mut count := 0
  for d in decls do
    let declName := match d with
      | .axiomDecl n .. | .defn n .. | .inductiveDecl n .. => n
    let step : CheckM Env := match d with
      | .axiomDecl n ups ty nc => checkAxiom env n ups ty nc
      | .defn n ups ty body isThm nc => checkDef env n ups ty body isThm nc
      | .inductiveDecl n ups ps s cs => checkInductive env n ups ps s cs
    match (step.run fuelLimit) with
    | .ok (nextEnv, _) =>
      env := nextEnv
      count := count + 1
    | .error err =>
      throw s!"in declaration `{declName}`: {err}"
  pure (env, count)

end Check

end Aletheia
