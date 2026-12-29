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

-- ==================== 100% Total Fuel-Indexed Bidirectional Kernel ====================

mutual

def checkType : Nat → Env → LocalCtx → Term → CheckM USort
  | 0, _, _, _ => .error "typecheck fuel exhausted"
  | fuel + 1, genv, ctx, term => do
    let ty ← synth fuel genv ctx term
    match ty with
    | .sort s => .ok s
    | _ => .error "expected a type (USort)"

def check : Nat → Env → LocalCtx → Term → Val → CheckM Unit
  | 0, _, _, _, _ => .error "typecheck fuel exhausted"
  | fuel + 1, genv, ctx, term, expected => do
    let inferred ← synth fuel genv ctx term
    if !(← NbE.convSubtype fuel genv ctx.lvl ctx.types inferred expected) then
      .error "type mismatch during bidirectional check"
    else
      .ok ()

def checkIndRecParams : Nat → Env → LocalCtx → List (String × Level) →
    List Val → List (ParamDecl × Term) → CheckM (List Val)
  | 0, _, _, _, _, _ => .error "typecheck fuel exhausted"
  | _, _, _, _, paramVals, [] => .ok paramVals
  | fuel + 1, genv, ctx, lmap, paramVals, (pDecl, pTerm) :: rest => do
    let expectedTy ← NbE.eval fuel genv paramVals (pDecl.ty.substLevels lmap)
    check fuel genv ctx pTerm expectedTy
    let pv ← NbE.eval fuel genv ctx.vals pTerm
    checkIndRecParams fuel genv ctx lmap (paramVals ++ [pv]) rest

def checkIndRecBranches : Nat → Env → LocalCtx → InductiveDecl →
    List Level → List Term → USort → Term → List (Term × Nat) → CheckM Unit
  | 0, _, _, _, _, _, _, _, _ => .error "typecheck fuel exhausted"
  | _, _, _, _, _, _, _, _, [] => .ok ()
  | fuel + 1, genv, ctx, ind, levels, params, motiveUSort, motive, (branch, ci) :: rest => do
    let some branchTyTerm := Env.indBranchType ind levels params motiveUSort motive ci
      | .error s!"internal error computing branch {ci} type for `{ind.name}`"
    let branchTyVal ← NbE.eval fuel genv ctx.vals branchTyTerm
    check fuel genv ctx branch branchTyVal
    checkIndRecBranches fuel genv ctx ind levels params motiveUSort motive rest

def checkQuotParts : Nat → Env → LocalCtx → Level → Term → Term → Term → CheckM (Val × Val × Val)
  | 0, _, _, _, _, _, _ => .error "typecheck fuel exhausted"
  | fuel + 1, genv, ctx, level, ty, rel, equiv => do
    let sortU := USort.type level
    let actualS ← checkType fuel genv ctx ty
    if !actualS.leq sortU then
      .error s!"Quot base type must inhabit <= {sortU}, got {actualS}"
    else
      let tyV ← NbE.eval fuel genv ctx.vals ty
      let relTy := Val.pi "_" sortU USort.type0 tyV
        (.const (.pi "_" sortU USort.type0 tyV (.const (.sort .sprop))))
      check fuel genv ctx rel relTy
      let relV ← NbE.eval fuel genv ctx.vals rel
      let equivTyVal ← NbE.eval fuel genv ctx.vals (buildIsEquivRelType level ty rel)
      check fuel genv ctx equiv equivTyVal
      let equivV ← NbE.eval fuel genv ctx.vals equiv
      .ok (tyV, relV, equivV)

def synth : Nat → Env → LocalCtx → Term → CheckM Val
  | 0, _, _, _ => .error "typecheck fuel exhausted"
  | fuel + 1, genv, ctx, term =>
    match term with
    | .var ix =>
      if ix < ctx.types.length then
        match ctx.types[ctx.types.length - 1 - ix]? with
        | some ty => .ok ty
        | none => .error "de Bruijn index out of bounds"
      else
        .error s!"de Bruijn index #{ix} out of scope (ctx len {ctx.types.length})"
    | .const name levels =>
      match genv.get name with
      | none => .error s!"unknown constant `{name}`"
      | some entry =>
        let (ups, ty) := match entry with
          | .defn ups ty _ _ _ _ => (ups, ty)
          | .axiomDecl ups ty _ _ => (ups, ty)
          | .ctorDecl _ _ ups ty _ => (ups, ty)
          | .inductiveDecl ind => (ind.univParams, (Env.indType ind).1)
        if ups.length != levels.length then
          .error s!"constant `{name}` expects {ups.length} universe levels, got {levels.length}"
        else
          NbE.eval fuel genv [] (ty.substLevels (ups.zip levels))
    | .sort s => .ok (.sort s.sortOf)
    | .pi _ domUSort codUSort dom cod => do
      let actualDs ← checkType fuel genv ctx dom
      if !actualDs.leq domUSort then
        .error s!"Pi domain sort mismatch: expected <= {domUSort}, got {actualDs}"
      else
        let domV ← NbE.eval fuel genv ctx.vals dom
        let actualCs ← checkType fuel genv (ctx.push domV) cod
        if !actualCs.leq codUSort then
          .error s!"Pi codomain sort mismatch: expected <= {codUSort}, got {actualCs}"
        else
          .ok (.sort (USort.piSort domUSort codUSort))
    | .lam name dom body => do
      let domUSort ← checkType fuel genv ctx dom
      let domV ← NbE.eval fuel genv ctx.vals dom
      let ctx' := ctx.push domV
      let bodyTy ← synth fuel genv ctx' body
      let bodyTyTerm ← NbE.quote fuel genv ctx'.lvl bodyTy
      let codUSort ← checkType fuel genv ctx' bodyTyTerm
      .ok (.pi name domUSort codUSort domV (.term ctx.vals bodyTyTerm))
    | .app f a => do
      match ← synth fuel genv ctx f with
      | .pi _ _ _ dom cod =>
        check fuel genv ctx a dom
        let aV ← NbE.eval fuel genv ctx.vals a
        NbE.applyClosure fuel genv cod aV
      | _ => .error "expected function type in application"
    | .sigma _ fstUSort sndUSort fst snd => do
      let actualFs ← checkType fuel genv ctx fst
      if !actualFs.leq fstUSort then
        .error s!"Sigma fst sort mismatch: expected <= {fstUSort}, got {actualFs}"
      else
        let fstV ← NbE.eval fuel genv ctx.vals fst
        let actualSs ← checkType fuel genv (ctx.push fstV) snd
        if !actualSs.leq sndUSort then
          .error s!"Sigma snd sort mismatch: expected <= {sndUSort}, got {actualSs}"
        else
          .ok (.sort (USort.sigmaSort fstUSort sndUSort))
    | .pair fst snd sigTy => do
      let _ ← checkType fuel genv ctx sigTy
      let sigV ← NbE.eval fuel genv ctx.vals sigTy
      match sigV with
      | .sigma _ _ _ aTy bCl =>
        check fuel genv ctx fst aTy
        let fstV ← NbE.eval fuel genv ctx.vals fst
        let bTy ← NbE.applyClosure fuel genv bCl fstV
        check fuel genv ctx snd bTy
        .ok sigV
      | _ => .error "Pair annotation is not a Sigma type"
    | .fst p => do
      match ← synth fuel genv ctx p with
      | .sigma _ _ _ fst _ => .ok fst
      | _ => .error "expected Sigma type for `.1`"
    | .snd p => do
      match ← synth fuel genv ctx p with
      | .sigma _ _ _ _ snd =>
        let pV ← NbE.eval fuel genv ctx.vals p
        NbE.applyClosure fuel genv snd (← NbE.projFst pV)
      | _ => .error "expected Sigma type for `.2`"
    | .unitS | .emptyS => .ok (.sort .sprop)
    | .ttS => .ok .unitS
    | .exfalso targetTy proof => do
      let _ ← checkType fuel genv ctx targetTy
      check fuel genv ctx proof .emptyS
      NbE.eval fuel genv ctx.vals targetTy
    | .obsEq tyUSort ty lhs rhs => do
      let actualS ← checkType fuel genv ctx ty
      if !actualS.leq tyUSort then
        .error s!"ObsEq type sort mismatch: expected <= {tyUSort}, got {actualS}"
      else
        let tyV ← NbE.eval fuel genv ctx.vals ty
        check fuel genv ctx lhs tyV
        check fuel genv ctx rhs tyV
        .ok (.sort .sprop)
    | .refl tyUSort ty val => do
      let actualS ← checkType fuel genv ctx ty
      if !actualS.leq tyUSort then
        .error s!"Refl type sort mismatch: expected <= {tyUSort}, got {actualS}"
      else
        let tyV ← NbE.eval fuel genv ctx.vals ty
        check fuel genv ctx val tyV
        let valV ← NbE.eval fuel genv ctx.vals val
        NbE.evalObsEq fuel genv tyUSort tyV valV valV
    | .substS tyUSort ty motive lhs rhs eq proof => do
      if !(← checkType fuel genv ctx ty).leq tyUSort then
        .error "SubstS type sort mismatch"
      else
        let tyV ← NbE.eval fuel genv ctx.vals ty
        check fuel genv ctx lhs tyV
        check fuel genv ctx rhs tyV
        let motiveTy := Val.pi "_" tyUSort USort.type0 tyV (.const (.sort .sprop))
        check fuel genv ctx motive motiveTy
        let lhsV ← NbE.eval fuel genv ctx.vals lhs
        let rhsV ← NbE.eval fuel genv ctx.vals rhs
        let eqTy ← NbE.evalObsEq fuel genv tyUSort tyV lhsV rhsV
        check fuel genv ctx eq eqTy
        let motiveV ← NbE.eval fuel genv ctx.vals motive
        let pLhs ← NbE.apply fuel genv motiveV lhsV
        check fuel genv ctx proof pLhs
        NbE.apply fuel genv motiveV rhsV
    | .cast level fromTy toTy eq val => do
      let sortU := USort.type level
      let fromS ← checkType fuel genv ctx fromTy
      let toS ← checkType fuel genv ctx toTy
      if !fromS.leq sortU || !toS.leq sortU then
        .error s!"Cast types must inhabit <= {sortU}, got {fromS} and {toS}"
      else
        let fromV ← NbE.eval fuel genv ctx.vals fromTy
        let toV ← NbE.eval fuel genv ctx.vals toTy
        let eqTy ← NbE.evalObsEq fuel genv (.type (.succ level)) (.sort sortU) fromV toV
        check fuel genv ctx eq eqTy
        check fuel genv ctx val fromV
        .ok toV
    | .castRefl level ty eq val => do
      let sortU := USort.type level
      if !(← checkType fuel genv ctx ty).leq sortU then
        .error "CastRefl type sort mismatch"
      else
        let tyV ← NbE.eval fuel genv ctx.vals ty
        let eqTy ← NbE.evalObsEq fuel genv (.type (.succ level)) (.sort sortU) tyV tyV
        check fuel genv ctx eq eqTy
        check fuel genv ctx val tyV
        let eqV ← NbE.eval fuel genv ctx.vals eq
        let valV ← NbE.eval fuel genv ctx.vals val
        let casted ← NbE.evalCast fuel genv level tyV tyV eqV valV
        NbE.evalObsEq fuel genv sortU tyV casted valV
    | .quot level ty rel equiv => do
      let _ ← checkQuotParts fuel genv ctx level ty rel equiv
      .ok (.sort (.type level))
    | .quotMk level ty rel equiv val => do
      let (tyV, relV, equivV) ← checkQuotParts fuel genv ctx level ty rel equiv
      check fuel genv ctx val tyV
      .ok (.quot level tyV relV equivV)
    | .quotRec level ty rel equiv motiveUSort motive onMk resp scrut => do
      let (tyV, relV, equivV) ← checkQuotParts fuel genv ctx level ty rel equiv
      let quotTy := Val.quot level tyV relV equivV
      let motiveTy := Val.pi "_" (.type level) motiveUSort.sortOf quotTy (.const (.sort motiveUSort))
      check fuel genv ctx motive motiveTy
      let motiveV ← NbE.eval fuel genv ctx.vals motive
      let quotMkTerm := Term.quotMk level (ty.shift 1 0) (rel.shift 1 0) (equiv.shift 1 0) (.var 0)
      let onMkTy := Val.pi "a" (.type level) motiveUSort tyV (.term ctx.vals (.app (motive.shift 1 0) quotMkTerm))
      check fuel genv ctx onMk onMkTy
      let respTyVal ← NbE.eval fuel genv ctx.vals (buildQuotRespType level ty rel equiv motiveUSort motive onMk)
      check fuel genv ctx resp respTyVal
      check fuel genv ctx scrut quotTy
      let scrutV ← NbE.eval fuel genv ctx.vals scrut
      NbE.apply fuel genv motiveV scrutV
    | .indRec indName levels motiveUSort params motive branches scrut => do
      let some ind := genv.getInductive indName | .error s!"unknown inductive `{indName}`"
      if ind.univParams.length != levels.length then
        .error s!"IndRec `{indName}` universe arity mismatch"
      else if ind.params.length != params.length then
        .error s!"IndRec `{indName}` parameter arity mismatch"
      else if ind.ctors.length != branches.length then
        .error s!"IndRec `{indName}` expects {ind.ctors.length} branches, got {branches.length}"
      else
        let lmap := ind.levelMap levels
        let indUSort := ind.sort.subst lmap
        if indUSort.isSProp && !motiveUSort.isSProp && !ind.ctors.isEmpty then
          .error s!"cannot eliminate SProp inductive `{indName}` into computational sort `{motiveUSort}`"
        else do
          let paramVals ← checkIndRecParams fuel genv ctx lmap [] (ind.params.zip params)
          let indVal := Val.ind indName levels paramVals
          let motiveTy := Val.pi "_" indUSort motiveUSort.sortOf indVal (.const (.sort motiveUSort))
          check fuel genv ctx motive motiveTy
          let motiveV ← NbE.eval fuel genv ctx.vals motive
          checkIndRecBranches fuel genv ctx ind levels params motiveUSort motive branches.zipIdx
          check fuel genv ctx scrut indVal
          let scrutV ← NbE.eval fuel genv ctx.vals scrut
          NbE.apply fuel genv motiveV scrutV

end

-- ==================== Strict Positivity & Declaration Replay ====================

def mentionsConst (name : String) (term : Term) : Bool :=
  term.collectConsts.any (· == name)

def peelPis (indName : String) : Term → List (String × USort × Term) →
    Except String (List (String × USort × Term) × Term)
  | .pi name domUSort _ dom cod, acc =>
    if mentionsConst indName dom then
      .error s!"negative occurrence of `{indName}` in domain of function field"
    else
      peelPis indName cod (acc ++ [(name, domUSort, dom)])
  | other, acc => .ok (acc, other)

def peelApps : Term → List Term → Term × List Term
  | .app f a, acc => peelApps f (a :: acc)
  | head, acc => (head, acc)

def checkUniformArgs (indName : String) (k nPrevFields nParams : Nat) :
    Nat → List Term → Except String Unit
  | _, [] => .ok ()
  | p, arg :: rest =>
    let expectedIx := k + nPrevFields + (nParams - 1 - p)
    match arg with
    | .var ix =>
      if ix != expectedIx then
        .error s!"non-uniform parameter #{p} in recursive occurrence of `{indName}`"
      else
        checkUniformArgs indName k nPrevFields nParams (p + 1) rest
    | _ =>
      .error s!"non-uniform parameter #{p} in recursive occurrence of `{indName}`"

/-- Independently verify strict positivity and uniform parameters, deriving `RecShape` from scratch. -/
def verifyStrictPositivityAndShape
    (indName : String) (expectedLevels : List Level) (nParams nPrevFields : Nat)
    (term : Term) : Except String RecShape := do
  if !mentionsConst indName term then
    return .nonRec
  let (doms, body) ← peelPis indName term []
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
      checkUniformArgs indName doms.length nPrevFields nParams 0 args
      .ok (.recField doms)
  | _ => .error s!"`{indName}` occurs inside a non-strictly-positive or nested type constructor"

def checkUniqueUnivParamsAux (declName : String) : List String → List String → Except String Unit
  | _, [] => .ok ()
  | seen, p :: rest =>
    if seen.contains p then
      .error s!"duplicate universe parameter `{p}` in `{declName}`"
    else
      checkUniqueUnivParamsAux declName (p :: seen) rest

def checkUniqueUnivParams (declName : String) (ups : List String) : Except String Unit :=
  checkUniqueUnivParamsAux declName [] ups

def checkAllAllowed (declName : String) (allowed : List String) : List String → Except String Unit
  | [] => .ok ()
  | p :: rest =>
    if !allowed.contains p then
      .error s!"unbound universe parameter `{p}` in `{declName}`"
    else
      checkAllAllowed declName allowed rest

def checkTermUnivScope (declName : String) (allowed : List String) (t : Term) : Except String Unit :=
  checkAllAllowed declName allowed t.collectLevelParams

def checkUSortUnivScope (declName : String) (allowed : List String) (s : USort) : Except String Unit :=
  checkAllAllowed declName allowed s.collectParams

def checkAxiom (fuel : Nat) (genv : Env) (name : String) (ups : List String) (ty : Term) (nc : Bool) : CheckM Env := do
  if (genv.get name).isSome then
    .error s!"cannot redefine existing declaration `{name}`"
  else
    checkUniqueUnivParams name ups
    checkTermUnivScope name ups ty
    let tyUSort ← checkType fuel genv LocalCtx.empty ty
    .ok (genv.insert name (.axiomDecl ups ty tyUSort nc))

def checkDef (fuel : Nat) (genv : Env) (name : String) (ups : List String) (ty body : Term)
    (isTheorem markedNc : Bool) : CheckM Env := do
  if (genv.get name).isSome then
    .error s!"cannot redefine existing declaration `{name}`"
  else
    checkUniqueUnivParams name ups
    checkTermUnivScope name ups ty
    checkTermUnivScope name ups body
    let tyUSort ← checkType fuel genv LocalCtx.empty ty
    if isTheorem && !tyUSort.isSProp then
      .error s!"theorem `{name}` must have type in SProp, got `{tyUSort}`"
    else
      let tyVal ← NbE.eval fuel genv [] ty
      check fuel genv LocalCtx.empty body tyVal
      let usesNc := body.collectConsts.any genv.isNoncomputable
      if !isTheorem && !tyUSort.isSProp && usesNc && !markedNc then
        .error s!"definition `{name}` uses a noncomputable axiom and must be marked `noncomputable`"
      else
        .ok (genv.insert name (.defn ups ty tyUSort body isTheorem (markedNc || usesNc)))

def checkCtorNames (genv : Env) (indName : String) :
    List String → List (String × List (String × Term × USort)) → Except String Unit
  | _, [] => .ok ()
  | seen, (cname, _) :: rest =>
    if cname == indName || seen.contains cname || (genv.get cname).isSome then
      .error s!"duplicate or conflicting constructor name `{cname}` in inductive `{indName}`"
    else
      checkCtorNames genv indName (cname :: seen) rest

def checkIndParams (fuel : Nat) (genv : Env) (indName : String) (ups : List String) :
    LocalCtx → List ParamDecl → CheckM LocalCtx
  | ctx, [] => .ok ctx
  | ctx, p :: rest => do
    checkTermUnivScope indName ups p.ty
    checkUSortUnivScope indName ups p.sort
    if !(← checkType fuel genv ctx p.ty).leq p.sort then
      .error s!"inductive `{indName}` parameter `{p.name}` sort mismatch"
    else
      let pv ← NbE.eval fuel genv ctx.vals p.ty
      checkIndParams fuel genv indName ups (ctx.push pv) rest

def checkCtorFields (fuel : Nat) (checkEnv : Env) (indName cname : String)
    (ups : List String) (expectedLevels : List Level) (nParams : Nat) (indSort : USort) :
    LocalCtx → Nat → List (String × Term × USort) → CheckM (List FieldDecl)
  | _, _, [] => .ok []
  | fctx, fi, (fname, fty, fsort) :: rest => do
    checkTermUnivScope cname ups fty
    checkUSortUnivScope cname ups fsort
    let recShape ← match verifyStrictPositivityAndShape indName expectedLevels nParams fi fty with
      | .ok r => .ok r
      | .error e => .error s!"strict positivity violation in constructor `{cname}` field `{fname}`: {e}"
    let fs ← checkType fuel checkEnv fctx fty
    if !fs.leq fsort then
      .error s!"constructor `{cname}` field `{fname}` sort mismatch: expected <= {fsort}, got {fs}"
    else
      match indSort, fsort with
      | .type indU, .type fU =>
        if !fU.leq indU then
          .error s!"universe inconsistency in inductive `{indName}`: field `{fname}` lives in Type {fU} > Type {indU}"
        else do
          let fv ← NbE.eval fuel checkEnv fctx.vals fty
          let tail ← checkCtorFields fuel checkEnv indName cname ups expectedLevels nParams indSort (fctx.push fv) (fi + 1) rest
          .ok ({ name := fname, ty := fty, sort := fsort, recShape } :: tail)
      | _, _ => do
        let fv ← NbE.eval fuel checkEnv fctx.vals fty
        let tail ← checkCtorFields fuel checkEnv indName cname ups expectedLevels nParams indSort (fctx.push fv) (fi + 1) rest
        .ok ({ name := fname, ty := fty, sort := fsort, recShape } :: tail)

def checkIndCtors (fuel : Nat) (checkEnv : Env) (indName : String)
    (ups : List String) (expectedLevels : List Level) (nParams : Nat) (indSort : USort)
    (paramCtx : LocalCtx) :
    List (String × List (String × Term × USort)) → CheckM (List CtorDecl)
  | [] => .ok []
  | (cname, rawFields) :: rest => do
    let fields ← checkCtorFields fuel checkEnv indName cname ups expectedLevels nParams indSort paramCtx 0 rawFields
    let tail ← checkIndCtors fuel checkEnv indName ups expectedLevels nParams indSort paramCtx rest
    .ok ({ name := cname, fields } :: tail)

def registerCtors (fullInd : InductiveDecl) : Nat → List CtorDecl → Env → CheckM Env
  | _, [], env => .ok env
  | ci, ctor :: rest, env =>
    match Env.ctorType fullInd ci with
    | none => .error s!"internal error constructing type of constructor `{ctor.name}`"
    | some (ctorTy, ctorUSort) =>
      registerCtors fullInd (ci + 1) rest
        (env.insert ctor.name (.ctorDecl fullInd.name ci fullInd.univParams ctorTy ctorUSort))

def checkInductive (fuel : Nat) (genv : Env) (name : String) (ups : List String)
    (params : List ParamDecl) (sort : USort)
    (rawCtors : List (String × List (String × Term × USort))) : CheckM Env := do
  if (genv.get name).isSome then
    .error s!"cannot redefine existing declaration `{name}`"
  else
    checkUniqueUnivParams name ups
    checkUSortUnivScope name ups sort
    checkCtorNames genv name [] rawCtors
    let ctx ← checkIndParams fuel genv name ups LocalCtx.empty params
    let nParams := params.length
    let expectedLevels := ups.map Level.param
    let tempInd : InductiveDecl := { name, univParams := ups, params, sort, ctors := [] }
    let checkEnv := genv.insert name (.inductiveDecl tempInd)
    let verifiedCtors ← checkIndCtors fuel checkEnv name ups expectedLevels nParams sort ctx rawCtors
    let fullInd : InductiveDecl := { name, univParams := ups, params, sort, ctors := verifiedCtors }
    let nextEnv := genv.insert name (.inductiveDecl fullInd)
    registerCtors fullInd 0 verifiedCtors nextEnv

def checkDeclsAux (fuelLimit : Nat) : List RawDecl → Env → Nat → Except String (Env × Nat)
  | [], env, count => .ok (env, count)
  | d :: rest, env, count =>
    let declName := match d with
      | .axiomDecl n .. | .defn n .. | .inductiveDecl n .. => n
    let res : CheckM Env := match d with
      | .axiomDecl n ups ty nc => checkAxiom fuelLimit env n ups ty nc
      | .defn n ups ty body isThm nc => checkDef fuelLimit env n ups ty body isThm nc
      | .inductiveDecl n ups ps s cs => checkInductive fuelLimit env n ups ps s cs
    match res with
    | .ok nextEnv => checkDeclsAux fuelLimit rest nextEnv (count + 1)
    | .error err => .error s!"in declaration `{declName}`: {err}"

/-- Replay and independently verify every declaration from a `.alecore` file. -/
def checkDecls (decls : List RawDecl) (fuelLimit : Nat := defaultFuel) : Except String (Env × Nat) :=
  checkDeclsAux fuelLimit decls Env.empty 0

end Check

end Aletheia
