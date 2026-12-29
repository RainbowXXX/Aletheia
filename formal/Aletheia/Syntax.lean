import Aletheia.Level

namespace Aletheia

/-- De Bruijn index (`0` = innermost bound variable). -/
abbrev Ix := Nat

/-- Core calculus terms of Aletheia (matching `docs/KERNEL_SPEC.md` §2 1-to-1). -/
inductive Term where
  | var (ix : Ix)
  | const (name : String) (levels : List Level)
  | sort (s : USort)
  | pi (name : String) (domUSort codUSort : USort) (dom cod : Term)
  | lam (name : String) (dom body : Term)
  | app (f a : Term)
  | sigma (name : String) (fstUSort sndUSort : USort) (fst snd : Term)
  | pair (fst snd sigmaTy : Term)
  | fst (p : Term)
  | snd (p : Term)
  | unitS
  | ttS
  | emptyS
  | exfalso (targetTy proof : Term)
  | obsEq (tyUSort : USort) (ty lhs rhs : Term)
  | refl (tyUSort : USort) (ty val : Term)
  | substS (tyUSort : USort) (ty motive lhs rhs eq proof : Term)
  | cast (level : Level) (fromTy toTy eq val : Term)
  | castRefl (level : Level) (ty eq val : Term)
  | quot (level : Level) (ty rel equiv : Term)
  | quotMk (level : Level) (ty rel equiv val : Term)
  | quotRec (level : Level) (ty rel equiv : Term) (motiveUSort : USort)
      (motive onMk resp scrut : Term)
  | indRec (indName : String) (levels : List Level) (motiveUSort : USort)
      (params : List Term) (motive : Term) (branches : List Term) (scrut : Term)
  deriving Repr, Inhabited

namespace Term

def mapSort (onLevel : Level → Level) : USort → USort
  | .sprop => .sprop
  | .type l => .type (onLevel l)

def foldSort {α : Type} (onLevel : Level → α → α) (s : USort) (a : α) : α :=
  match s with
  | .sprop => a
  | .type l => onLevel l a

mutual

/-- Total structural equality on `Term` (with semantic `Level`/`USort` equality). -/
def beq : Term → Term → Bool
  | .var i, .var j => i == j
  | .const n1 ls1, .const n2 ls2 => n1 == n2 && ls1 == ls2
  | .sort s1, .sort s2 => s1 == s2
  | .pi n1 ds1 cs1 d1 c1, .pi n2 ds2 cs2 d2 c2 =>
    n1 == n2 && ds1 == ds2 && cs1 == cs2 && beq d1 d2 && beq c1 c2
  | .lam n1 d1 b1, .lam n2 d2 b2 => n1 == n2 && beq d1 d2 && beq b1 b2
  | .app f1 a1, .app f2 a2 => beq f1 f2 && beq a1 a2
  | .sigma n1 fs1 ss1 f1 s1, .sigma n2 fs2 ss2 f2 s2 =>
    n1 == n2 && fs1 == fs2 && ss1 == ss2 && beq f1 f2 && beq s1 s2
  | .pair a1 b1 s1, .pair a2 b2 s2 => beq a1 a2 && beq b1 b2 && beq s1 s2
  | .fst p1, .fst p2 => beq p1 p2
  | .snd p1, .snd p2 => beq p1 p2
  | .unitS, .unitS => true
  | .ttS, .ttS => true
  | .emptyS, .emptyS => true
  | .exfalso t1 p1, .exfalso t2 p2 => beq t1 t2 && beq p1 p2
  | .obsEq s1 t1 l1 r1, .obsEq s2 t2 l2 r2 =>
    s1 == s2 && beq t1 t2 && beq l1 l2 && beq r1 r2
  | .refl s1 t1 v1, .refl s2 t2 v2 => s1 == s2 && beq t1 t2 && beq v1 v2
  | .substS s1 t1 m1 l1 r1 e1 p1, .substS s2 t2 m2 l2 r2 e2 p2 =>
    s1 == s2 && beq t1 t2 && beq m1 m2 && beq l1 l2 && beq r1 r2 && beq e1 e2 && beq p1 p2
  | .cast l1 f1 t1 e1 v1, .cast l2 f2 t2 e2 v2 =>
    l1 == l2 && beq f1 f2 && beq t1 t2 && beq e1 e2 && beq v1 v2
  | .castRefl l1 t1 e1 v1, .castRefl l2 t2 e2 v2 =>
    l1 == l2 && beq t1 t2 && beq e1 e2 && beq v1 v2
  | .quot l1 t1 r1 e1, .quot l2 t2 r2 e2 =>
    l1 == l2 && beq t1 t2 && beq r1 r2 && beq e1 e2
  | .quotMk l1 t1 r1 e1 v1, .quotMk l2 t2 r2 e2 v2 =>
    l1 == l2 && beq t1 t2 && beq r1 r2 && beq e1 e2 && beq v1 v2
  | .quotRec l1 t1 r1 e1 ms1 m1 o1 rp1 sc1, .quotRec l2 t2 r2 e2 ms2 m2 o2 rp2 sc2 =>
    l1 == l2 && beq t1 t2 && beq r1 r2 && beq e1 e2 && ms1 == ms2 &&
    beq m1 m2 && beq o1 o2 && beq rp1 rp2 && beq sc1 sc2
  | .indRec i1 ls1 ms1 ps1 m1 bs1 sc1, .indRec i2 ls2 ms2 ps2 m2 bs2 sc2 =>
    i1 == i2 && ls1 == ls2 && ms1 == ms2 && beqTermList ps1 ps2 &&
    beq m1 m2 && beqTermList bs1 bs2 && beq sc1 sc2
  | _, _ => false

def beqTermList : List Term → List Term → Bool
  | [], [] => true
  | x :: xs, y :: ys => beq x y && beqTermList xs ys
  | _, _ => false

end

instance : BEq Term where
  beq := Term.beq

def apps (f : Term) (args : List Term) : Term :=
  args.foldl Term.app f

mutual

/-- Total single canonical binder-aware map over variables and universe levels/sorts. -/
def mapTerm (onVar : Ix → Nat → Term) (onLevel : Level → Level)
    (depth : Nat) : Term → Term
  | .var i => onVar i depth
  | .const n ls => .const n (ls.map onLevel)
  | .sort s => .sort (mapSort onLevel s)
  | .pi n ds cs dom cod =>
    .pi n (mapSort onLevel ds) (mapSort onLevel cs)
      (mapTerm onVar onLevel depth dom) (mapTerm onVar onLevel (depth + 1) cod)
  | .lam n dom body =>
    .lam n (mapTerm onVar onLevel depth dom) (mapTerm onVar onLevel (depth + 1) body)
  | .app f a => .app (mapTerm onVar onLevel depth f) (mapTerm onVar onLevel depth a)
  | .sigma n fs ss a b =>
    .sigma n (mapSort onLevel fs) (mapSort onLevel ss)
      (mapTerm onVar onLevel depth a) (mapTerm onVar onLevel (depth + 1) b)
  | .pair a b sigTy =>
    .pair (mapTerm onVar onLevel depth a) (mapTerm onVar onLevel depth b) (mapTerm onVar onLevel depth sigTy)
  | .fst p => .fst (mapTerm onVar onLevel depth p)
  | .snd p => .snd (mapTerm onVar onLevel depth p)
  | .unitS => .unitS
  | .ttS => .ttS
  | .emptyS => .emptyS
  | .exfalso target proof =>
    .exfalso (mapTerm onVar onLevel depth target) (mapTerm onVar onLevel depth proof)
  | .obsEq s ty l r =>
    .obsEq (mapSort onLevel s) (mapTerm onVar onLevel depth ty)
      (mapTerm onVar onLevel depth l) (mapTerm onVar onLevel depth r)
  | .refl s ty v =>
    .refl (mapSort onLevel s) (mapTerm onVar onLevel depth ty) (mapTerm onVar onLevel depth v)
  | .substS s ty m l r e p =>
    .substS (mapSort onLevel s) (mapTerm onVar onLevel depth ty) (mapTerm onVar onLevel depth m)
      (mapTerm onVar onLevel depth l) (mapTerm onVar onLevel depth r)
      (mapTerm onVar onLevel depth e) (mapTerm onVar onLevel depth p)
  | .cast lvl f t e v =>
    .cast (onLevel lvl) (mapTerm onVar onLevel depth f) (mapTerm onVar onLevel depth t)
      (mapTerm onVar onLevel depth e) (mapTerm onVar onLevel depth v)
  | .castRefl lvl ty e v =>
    .castRefl (onLevel lvl) (mapTerm onVar onLevel depth ty)
      (mapTerm onVar onLevel depth e) (mapTerm onVar onLevel depth v)
  | .quot lvl ty rel eqv =>
    .quot (onLevel lvl) (mapTerm onVar onLevel depth ty)
      (mapTerm onVar onLevel depth rel) (mapTerm onVar onLevel depth eqv)
  | .quotMk lvl ty rel eqv v =>
    .quotMk (onLevel lvl) (mapTerm onVar onLevel depth ty) (mapTerm onVar onLevel depth rel)
      (mapTerm onVar onLevel depth eqv) (mapTerm onVar onLevel depth v)
  | .quotRec lvl ty rel eqv ms m onMk resp sc =>
    .quotRec (onLevel lvl) (mapTerm onVar onLevel depth ty) (mapTerm onVar onLevel depth rel)
      (mapTerm onVar onLevel depth eqv) (mapSort onLevel ms)
      (mapTerm onVar onLevel depth m) (mapTerm onVar onLevel depth onMk)
      (mapTerm onVar onLevel depth resp) (mapTerm onVar onLevel depth sc)
  | .indRec ind ls ms ps m bs sc =>
    .indRec ind (ls.map onLevel) (mapSort onLevel ms)
      (mapTermList onVar onLevel depth ps) (mapTerm onVar onLevel depth m)
      (mapTermList onVar onLevel depth bs) (mapTerm onVar onLevel depth sc)

def mapTermList (onVar : Ix → Nat → Term) (onLevel : Level → Level)
    (depth : Nat) : List Term → List Term
  | [] => []
  | t :: ts => mapTerm onVar onLevel depth t :: mapTermList onVar onLevel depth ts

end

def shift (delta : Int) (cutoff : Nat) (t : Term) : Term :=
  if delta == 0 then t
  else mapTerm
    (fun i d =>
      if i >= cutoff + d then .var ((Int.ofNat i + delta).toNat)
      else .var i)
    id 0 t

/-- Single capture-avoiding substitution `t[val / ix]` (matching Rust `src/core.rs`). -/
def subst (t : Term) (ix : Nat) (val : Term) : Term :=
  mapTerm
    (fun i d =>
      if i == ix + d then val.shift (Int.ofNat d) 0
      else if i > ix + d then .var (i - 1)
      else .var i)
    id 0 t

def andS (a b : Term) : Term :=
  .sigma "_" .sprop .sprop a (b.shift 1 0)

def substLevels (env : List (String × Level)) (t : Term) : Term :=
  if env.isEmpty then t
  else mapTerm (fun i _ => .var i) (Level.subst env) 0 t

mutual

/-- Total single canonical read-only fold over variables, constants, and universe levels. -/
def foldTerm {α : Type}
    (onVar : Ix → Nat → α → α)
    (onConst : String → α → α)
    (onLevel : Level → α → α)
    (depth : Nat) (acc : α) : Term → α
  | .var i => onVar i depth acc
  | .const n ls => ls.foldl (fun a l => onLevel l a) (onConst n acc)
  | .sort s => foldSort onLevel s acc
  | .pi _ ds cs dom cod =>
    let a := foldSort onLevel ds (foldSort onLevel cs acc)
    let a := foldTerm onVar onConst onLevel depth a dom
    foldTerm onVar onConst onLevel (depth + 1) a cod
  | .lam _ dom body =>
    let a := foldTerm onVar onConst onLevel depth acc dom
    foldTerm onVar onConst onLevel (depth + 1) a body
  | .app f x => foldTerm onVar onConst onLevel depth (foldTerm onVar onConst onLevel depth acc f) x
  | .sigma _ fs ss a b =>
    let acc1 := foldSort onLevel fs (foldSort onLevel ss acc)
    let acc2 := foldTerm onVar onConst onLevel depth acc1 a
    foldTerm onVar onConst onLevel (depth + 1) acc2 b
  | .pair a b sigTy =>
    foldTerm onVar onConst onLevel depth
      (foldTerm onVar onConst onLevel depth (foldTerm onVar onConst onLevel depth acc a) b) sigTy
  | .fst p => foldTerm onVar onConst onLevel depth acc p
  | .snd p => foldTerm onVar onConst onLevel depth acc p
  | .unitS | .ttS | .emptyS => acc
  | .exfalso target proof =>
    foldTerm onVar onConst onLevel depth (foldTerm onVar onConst onLevel depth acc target) proof
  | .obsEq s ty l r =>
    foldTerm onVar onConst onLevel depth
      (foldTerm onVar onConst onLevel depth
        (foldTerm onVar onConst onLevel depth (foldSort onLevel s acc) ty) l) r
  | .refl s ty v =>
    foldTerm onVar onConst onLevel depth
      (foldTerm onVar onConst onLevel depth (foldSort onLevel s acc) ty) v
  | .substS s ty m l r e p =>
    let a := foldSort onLevel s acc
    let a := foldTerm onVar onConst onLevel depth a ty
    let a := foldTerm onVar onConst onLevel depth a m
    let a := foldTerm onVar onConst onLevel depth a l
    let a := foldTerm onVar onConst onLevel depth a r
    let a := foldTerm onVar onConst onLevel depth a e
    foldTerm onVar onConst onLevel depth a p
  | .cast lvl f t e v =>
    let a := onLevel lvl acc
    let a := foldTerm onVar onConst onLevel depth a f
    let a := foldTerm onVar onConst onLevel depth a t
    let a := foldTerm onVar onConst onLevel depth a e
    foldTerm onVar onConst onLevel depth a v
  | .castRefl lvl ty e v =>
    let a := onLevel lvl acc
    let a := foldTerm onVar onConst onLevel depth a ty
    let a := foldTerm onVar onConst onLevel depth a e
    foldTerm onVar onConst onLevel depth a v
  | .quot lvl ty rel eqv =>
    let a := onLevel lvl acc
    let a := foldTerm onVar onConst onLevel depth a ty
    let a := foldTerm onVar onConst onLevel depth a rel
    foldTerm onVar onConst onLevel depth a eqv
  | .quotMk lvl ty rel eqv v =>
    let a := onLevel lvl acc
    let a := foldTerm onVar onConst onLevel depth a ty
    let a := foldTerm onVar onConst onLevel depth a rel
    let a := foldTerm onVar onConst onLevel depth a eqv
    foldTerm onVar onConst onLevel depth a v
  | .quotRec lvl ty rel eqv ms m onMk resp sc =>
    let a := foldSort onLevel ms (onLevel lvl acc)
    let a := foldTerm onVar onConst onLevel depth a ty
    let a := foldTerm onVar onConst onLevel depth a rel
    let a := foldTerm onVar onConst onLevel depth a eqv
    let a := foldTerm onVar onConst onLevel depth a m
    let a := foldTerm onVar onConst onLevel depth a onMk
    let a := foldTerm onVar onConst onLevel depth a resp
    foldTerm onVar onConst onLevel depth a sc
  | .indRec _ ls ms ps m bs sc =>
    let a := ls.foldl (fun a l => onLevel l a) (foldSort onLevel ms acc)
    let a := foldTermList onVar onConst onLevel depth a ps
    let a := foldTerm onVar onConst onLevel depth a m
    let a := foldTermList onVar onConst onLevel depth a bs
    foldTerm onVar onConst onLevel depth a sc

def foldTermList {α : Type}
    (onVar : Ix → Nat → α → α)
    (onConst : String → α → α)
    (onLevel : Level → α → α)
    (depth : Nat) (acc : α) : List Term → α
  | [] => acc
  | t :: ts => foldTermList onVar onConst onLevel depth (foldTerm onVar onConst onLevel depth acc t) ts

end

def mentions (varIx : Nat) (t : Term) : Bool :=
  foldTerm (fun i d b => b || i == d) (fun _ b => b) (fun _ b => b) varIx false t

def collectConsts (t : Term) : List String :=
  foldTerm (fun _ _ acc => acc) (fun n acc => n :: acc) (fun _ acc => acc) 0 [] t

def collectLevelParams (t : Term) : List String :=
  foldTerm (fun _ _ acc => acc) (fun _ acc => acc) (fun l acc => l.collectParams ++ acc) 0 [] t

end Term

/-- Recursion shape of an inductive constructor field (independently computed by the checker). -/
inductive RecShape where
  | nonRec
  | recField (doms : List (String × USort × Term))
  deriving Repr

structure ParamDecl where
  name : String
  ty : Term
  sort : USort
  deriving Repr

structure FieldDecl where
  name : String
  ty : Term
  sort : USort
  recShape : RecShape
  deriving Repr

structure CtorDecl where
  name : String
  fields : List FieldDecl
  deriving Repr

structure InductiveDecl where
  name : String
  univParams : List String
  params : List ParamDecl
  sort : USort
  ctors : List CtorDecl
  deriving Repr

namespace InductiveDecl

def levelMap (ind : InductiveDecl) (levels : List Level) : List (String × Level) :=
  ind.univParams.zip levels

end InductiveDecl

/-- Verified declaration entries stored in the checker's global environment. -/
inductive DeclEntry where
  | defn (univParams : List String) (ty : Term) (tySort : USort) (body : Term)
      (isTheorem : Bool) (isNoncomp : Bool)
  | axiomDecl (univParams : List String) (ty : Term) (tySort : USort) (isNoncomp : Bool)
  | inductiveDecl (ind : InductiveDecl)
  | ctorDecl (indName : String) (ctorIdx : Nat) (univParams : List String)
      (ty : Term) (tySort : USort)
  deriving Repr

/-- Raw unverified declaration parsed from a `.alecore` file (no trusted precomputed metadata). -/
inductive RawDecl where
  | axiomDecl (name : String) (univParams : List String) (ty : Term) (isNoncomp : Bool)
  | defn (name : String) (univParams : List String) (ty : Term) (body : Term)
      (isTheorem : Bool) (isNoncomp : Bool)
  | inductiveDecl (name : String) (univParams : List String) (params : List ParamDecl)
      (sort : USort) (ctors : List (String × List (String × Term × USort)))
  deriving Repr

/-- Append-only global environment of verified declarations. -/
structure Env where
  decls : List (String × DeclEntry) := []
  deriving Repr

namespace Env

def empty : Env := { decls := [] }

def get (env : Env) (name : String) : Option DeclEntry :=
  match env.decls.find? (fun (k, _) => k == name) with
  | some (_, e) => some e
  | none => none

def getInductive (env : Env) (name : String) : Option InductiveDecl :=
  match env.get name with
  | some (.inductiveDecl ind) => some ind
  | _ => none

def isNoncomputable (env : Env) (name : String) : Bool :=
  match env.get name with
  | some (.defn _ _ _ _ _ nc) => nc
  | some (.axiomDecl _ _ _ nc) => nc
  | _ => false

def insert (env : Env) (name : String) (entry : DeclEntry) : Env :=
  { decls := (name, entry) :: env.decls }

/-- Build the full type of an inductive type former: `Π params, ind.sort`. -/
def indType (ind : InductiveDecl) : Term × USort :=
  ind.params.reverse.foldl
    (fun (ty, curUSort) p =>
      let nextUSort := USort.piSort p.sort curUSort
      (.pi p.name p.sort curUSort p.ty ty, nextUSort))
    (.sort ind.sort, ind.sort.sortOf)

/-- Build the full type of constructor `ctorIdx` of `ind`: `Π params, Π fields, Ind params`. -/
def ctorType (ind : InductiveDecl) (ctorIdx : Nat) : Option (Term × USort) := do
  let ctor ← ind.ctors[ctorIdx]?
  let univLevels := ind.univParams.map Level.param
  let nParams := ind.params.length
  let nFields := ctor.fields.length
  let ret := (List.range nParams).foldl
    (fun acc i => Term.app acc (.var ((nParams - 1 - i) + nFields)))
    (.const ind.name univLevels)
  let (ty1, s1) := ctor.fields.reverse.foldl
    (fun (ty, curUSort) f =>
      let nextUSort := USort.piSort f.sort curUSort
      (.pi f.name f.sort curUSort f.ty ty, nextUSort))
    (ret, ind.sort)
  let (ty2, s2) := ind.params.reverse.foldl
    (fun (ty, curUSort) p =>
      let nextUSort := USort.piSort p.sort curUSort
      (.pi p.name p.sort curUSort p.ty ty, nextUSort))
    (ty1, s1)
  return (ty2, s2)

/-- Remap variables in `ty` (living in `[params..., prev_fields..., inner...]`)
    into an outer context extended with `currentDepth` binders. -/
def remapIndFieldTy
    (ty : Term)
    (initialInner nParams nPrevFields : Nat)
    (params : List Term)
    (fieldBinderPos : List Nat)
    (currentDepth : Nat) : Term :=
  Term.mapTerm
    (fun i inner =>
      if i < inner then .var i
      else
        let rel := i - inner
        if rel < nPrevFields then
          let pos := fieldBinderPos[nPrevFields - 1 - rel]?.getD 0
          .var (inner + (currentDepth - 1 - pos))
        else if rel < nPrevFields + nParams then
          let paramIdx := nParams - 1 - (rel - nPrevFields)
          match params[paramIdx]? with
          | some p => p.shift (Int.ofNat (currentDepth + inner)) 0
          | none => .var i
        else .var i)
    id initialInner ty

/-- Build the expected type of `branch[ctorIdx]` in `IndRec`. -/
def indBranchType
    (ind : InductiveDecl)
    (levels : List Level)
    (params : List Term)
    (motiveUSort : USort)
    (motive : Term)
    (ctorIdx : Nat) : Option Term := do
  let ctor ← ind.ctors[ctorIdx]?
  let lmap := ind.levelMap levels
  let nParams := ind.params.length
  let mut binders : List (String × USort × Term) := []
  let mut fieldBinderPos : List Nat := []
  for (j, field) in ctor.fields.zipIdx.map (fun (f, i) => (i, f)) do
    let tyLvl := field.ty.substLevels lmap
    let fTy := remapIndFieldTy tyLvl 0 nParams j params fieldBinderPos binders.length
    let fUSort := field.sort.subst lmap
    let thisPos := binders.length
    fieldBinderPos := fieldBinderPos ++ [thisPos]
    binders := binders ++ [(field.name, fUSort, fTy)]
    match field.recShape with
    | .nonRec => pure ()
    | .recField doms =>
      let depth := binders.length
      let k := doms.length
      let mut remappedDoms : List (String × USort × Term) := []
      for (r, (zName, zUSort, zTy)) in doms.zipIdx.map (fun (d, i) => (i, d)) do
        let zTyLvl := zTy.substLevels lmap
        let zTyRemapped := remapIndFieldTy zTyLvl r nParams j params fieldBinderPos depth
        remappedDoms := remappedDoms ++ [(zName, zUSort.subst lmap, zTyRemapped)]
      let fApp := (List.range k).foldl
        (fun acc r => Term.app acc (.var (k - 1 - r)))
        (.var k)
      let ihInit := Term.app (motive.shift (Int.ofNat (depth + k)) 0) fApp
      let (ihTy, ihUSort) := remappedDoms.reverse.foldl
        (fun (ty, curS) (zName, zUSort, zTy) =>
          let nextS := USort.piSort zUSort curS
          (.pi zName zUSort curS zTy ty, nextS))
        (ihInit, motiveUSort)
      binders := binders ++ [(s!"ih_{field.name}", ihUSort, ihTy)]
  let depth := binders.length
  let ctorApp0 := params.foldl
    (fun acc p => Term.app acc (p.shift (Int.ofNat depth) 0))
    (.const ctor.name levels)
  let ctorApp := fieldBinderPos.foldl
    (fun acc pos => Term.app acc (.var (depth - 1 - pos)))
    ctorApp0
  let resInit := Term.app (motive.shift (Int.ofNat depth) 0) ctorApp
  let (res, _) := binders.reverse.foldl
    (fun (ty, curS) (bName, bUSort, bTy) =>
      let nextS := USort.piSort bUSort curS
      (.pi bName bUSort curS bTy ty, nextS))
    (resInit, motiveUSort)
  return res

end Env

end Aletheia
