/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Json
public meta import Lean.Elab.Deriving.Basic
public meta import Lean.Elab.Deriving.Util

public section

namespace Json.Deriving

open Lean Elab Command Term Meta Parser.Term
open Lean.Elab.Deriving

/-!
Handlers for `deriving ToJson, FromJson`.

Neither generated function is `partial`. An encoder recurses on the value, which is structural.
A decoder for a recursive type recurses on the text, where nothing tells Lean that a field is
smaller than the value it came out of, so it takes a count instead, and the instance passes the
depth of what it was handed. That count is never what stops it: every step descends at least one
level, so it cannot run out before the value does. A type that cannot recurse gets neither the
count nor the traversal that works out what it should be.
-/

/--
`@[json_deny_unknown_fields]` on a type makes its derived decoder refuse a field it does not
know, in the structure's object and in each payload of named constructor fields, rather than
ignore it.
-/
meta initialize denyUnknownFieldsAttr : TagAttribute ←
  registerTagAttribute `json_deny_unknown_fields
    "the derived JSON decoder refuses a field the type does not have" fun declName => do
      unless (← isInductive declName) do
        throwError "@[json_deny_unknown_fields] applies to a structure or an inductive type, \
not to {declName}"

/-- A function this package generated: the type, the class it implements, and its name. -/
structure CodecFun where
  typeName : Name
  className : Name
  funName : Name
deriving Inhabited

private meta def addCodecFun (s : NameMap (NameMap Name)) (e : CodecFun) : NameMap (NameMap Name) :=
  s.insert e.typeName ((s.find? e.typeName).getD {} |>.insert e.className e.funName)

/--
The encoder and decoder generated for each type, which a derived proof has to unfold by name. The
names are chosen to avoid whatever else is in scope, so they cannot be recomputed later.
-/
meta initialize codecFunExt : SimplePersistentEnvExtension CodecFun (NameMap (NameMap Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := addCodecFun
    addImportedFn := mkStateFromImportedEntries addCodecFun {}
  }

/-- The function generated for `className` on `typeName`, if this package generated one. -/
meta def codecFun? (env : Environment) (typeName className : Name) : Option Name :=
  (codecFunExt.getState env |>.find? typeName) >>= (·.find? className)

private meta def mentions (indName : Name) (type : Expr) : Bool :=
  (type.find? (·.isConstOf indName)).isSome

private meta def containerArg? (container : Name) (type : Expr) : Option Expr :=
  if type.isAppOfArity container 1 then type.getAppArgs[0]? else none

/-- A field whose type mentions the one being derived, in a shape with no code to generate. -/
private meta def unsupportedField (indName : Name) (type : Expr) : TermElabM α :=
  throwError "cannot derive a JSON codec for {indName}: a field of type {type} refers to \
{indName} in a shape this handler does not cover. Recursion is generated through a field of \
type {indName} itself, or of `Array`, `List` or `Option` of it; anything else has to be \
written by hand."

/-- How one field becomes JSON: through the function being defined, or through an instance. -/
private meta def encodeField (indName : Name) (aux : Ident) (x : Term) (type : Expr) :
    TermElabM Term := do
  if type.isAppOf indName then
    `($aux $x)
  else if let some inner := containerArg? ``Array type then
    if inner.isAppOf indName then `(_root_.Json.arr (($x).map $aux)) else viaInstance x type
  else if let some inner := containerArg? ``List type then
    if inner.isAppOf indName then `(_root_.Json.arr ((($x).map $aux).toArray))
    else viaInstance x type
  else if let some inner := containerArg? ``Option type then
    if inner.isAppOf indName then
      -- A `match` rather than `Option.map`, because a recursive call passed as an argument
      -- defeats the structural recursion the generated encoder relies on.
      let v := mkIdent (← mkFreshUserName `v)
      `(match $x:term with | none => _root_.Json.null | some $v => $aux $v)
    else viaInstance x type
  else
    viaInstance x type
where
  viaInstance (x : Term) (type : Expr) : TermElabM Term := do
    if mentions indName type then unsupportedField indName type else `(_root_.Json.ToJson.toJson $x)

/-- How one field is read back, with whatever count the enclosing call has left. -/
private meta def decodeField (indName : Name) (aux : Ident) (fuel : Ident) (j : Term)
    (type : Expr) : TermElabM Term := do
  if type.isAppOf indName then
    `($aux $fuel $j)
  else if let some inner := containerArg? ``Array type then
    if inner.isAppOf indName then `(_root_.Json.arrayOf? ($aux $fuel) $j) else viaInstance j type
  else if let some inner := containerArg? ``List type then
    if inner.isAppOf indName then `(_root_.Json.listOf? ($aux $fuel) $j) else viaInstance j type
  else if let some inner := containerArg? ``Option type then
    if inner.isAppOf indName then `(_root_.Json.optionOf? ($aux $fuel) $j) else viaInstance j type
  else
    viaInstance j type
where
  viaInstance (j : Term) (type : Expr) : TermElabM Term := do
    if mentions indName type then unsupportedField indName type
    else `(_root_.Json.FromJson.fromJson? $j)

/-- A field named with a trailing `?` is optional, and drops out of the object when absent. -/
meta def jsonFieldName (n : Name) : TermElabM (Bool × String) := do
  let .str .anonymous s := n | throwError "cannot derive a JSON codec for the field name {n}"
  let stripped := s.dropEndWhile (· == '?') |>.copy
  return (s != stripped, stripped)

/--
Refuses fields written under one name, as `x` and `x?` are, or two constructor arguments that
share a binder name: the object would repeat a name, which the default parser refuses.
-/
private meta def distinctNames (owner : Name) (fields : Array (Name × String)) :
    TermElabM Unit := do
  let mut seen : Std.HashMap String Name := {}
  for (field, name) in fields do
    if let some earlier := seen[name]? then
      throwError "cannot derive a JSON codec for {owner}: the fields {earlier} and {field} would \
both be written as \"{name}\", and an object may not repeat a name"
    seen := seen.insert name field

private meta def checkNames (indVal : InductiveVal) : TermElabM Unit := do
  if isStructure (← getEnv) indVal.name then
    let fields := getStructureFieldsFlattened (← getEnv) indVal.name
      (includeSubobjectFields := false)
    let names ← fields.mapM fun field => return (field, (← jsonFieldName field).2)
    distinctNames indVal.name names
  else
    for ctorName in indVal.ctors do
      let ctorInfo ← getConstInfoCtor ctorName
      let named ← forallTelescopeReducing ctorInfo.type fun xs _ => do
        let mut named := #[]
        for x in xs[indVal.numParams:] do
          let userName := (← x.fvarId!.getDecl).userName
          if let .str .anonymous s := userName then
            named := named.push (userName, s)
        return named
      -- Only a constructor whose fields are all named is written as an object.
      if named.size == ctorInfo.numFields then distinctNames ctorName named

private meta def theOnlyType (ctx : Deriving.Context) (indName : Name) :
    TermElabM InductiveVal := do
  match ctx.typeInfos[0]?, ctx.typeInfos.size == 1 with
  | some indVal, true => return indVal
  | _, _ =>
    throwError "cannot derive a JSON codec for {indName}, which is defined mutually with other \
types. Write the instances by hand."

/-- The declared type of a structure field, which says whether the codec has to recurse. -/
meta def fieldType (indName : Name) (field : Name) : TermElabM Expr := do
  let indVal ← getConstInfoInduct indName
  forallTelescopeReducing indVal.type fun params _ => do
    let type := mkAppN (mkConst indName (indVal.levelParams.map mkLevelParam)) params
    -- A projection rather than the structure's own field list, which leaves out inherited fields.
    withLocalDeclD `self type fun self => do inferType (← mkProjection self field)

/-! ## Encoding -/

private meta def mkToJsonBodyForStruct (indName : Name) (aux : Ident) (header : Header) :
    TermElabM Term := do
  let target := mkIdent header.targetNames[0]!
  let fields := getStructureFieldsFlattened (← getEnv) indName (includeSubobjectFields := false)
  -- A recursive encoder takes the value apart with a pattern, not projections, so that termination
  -- sees each field as a part of the value, as it does for an inductive type.
  let isRec := (← getConstInfoInduct indName).isRec
  let bound ← fields.mapM fun field => do
    if isRec then pure (mkIdent (← mkFreshUserName `a) : Term)
    else `(($target).$(mkIdent field):ident)
  let parts ← (fields.zip bound).mapM fun (field, access) => do
    let (isOptional, name) ← jsonFieldName field
    let name := Lean.quote name
    let type ← fieldType indName field
    if isOptional then
      if let some inner := containerArg? ``Option type then
        if inner.isAppOf indName then
          let v := mkIdent (← mkFreshUserName `v)
          return ← `(match $access:term with | none => [] | some $v => [($name, $aux $v)])
      if mentions indName type then unsupportedField indName type
      else `(_root_.Json.opt $name $access)
    else
      let encoded ← encodeField indName aux access type
      `([($name, $encoded)])
  let obj ← `(_root_.Json.mkObj <| List.flatten [$parts,*])
  if !isRec then return obj
  let fieldIds := fields.map mkIdent
  `(match $target:ident with | { $[$fieldIds:ident := $bound],* } => $obj)

private meta def mkToJsonBodyForInduct (indVal : InductiveVal) (aux : Ident) (header : Header) :
    TermElabM Term := do
  let discrs ← mkDiscrs header indVal
  let alts ← mkAlts indVal fun ctor args userNames => do
    let ctorName := Lean.quote ctor.name.eraseMacroScopes.getString!
    match args, userNames with
    | #[], _ => `(_root_.Json.str $ctorName)
    | #[(x, t)], none =>
      let encoded ← encodeField indVal.name aux x t
      `(_root_.Json.mkObj [($ctorName, $encoded)])
    | xs, none =>
      let encoded ← xs.mapM fun (x, t) => encodeField indVal.name aux x t
      `(_root_.Json.mkObj [($ctorName, _root_.Json.arr #[$[$encoded:term],*])])
    | xs, some userNames =>
      let named ← xs.mapIdxM fun i (x, t) => do
        let name := Lean.quote userNames[i]!.eraseMacroScopes.getString!
        let encoded ← encodeField indVal.name aux x t
        `(($name, $encoded))
      `(_root_.Json.mkObj [($ctorName, _root_.Json.mkObj [$[$named:term],*])])
  `(match $[$discrs],* with $alts:matchAlt*)
where
  -- One alternative per constructor, each binding its fields and carrying their types along.
  mkAlts (indVal : InductiveVal)
      (rhs : ConstructorVal → Array (Ident × Expr) → Option (Array Name) → TermElabM Term) :
      TermElabM (Array (TSyntax ``matchAlt)) := do
    let mut alts := #[]
    for ctorName in indVal.ctors do
      let ctorInfo ← getConstInfoCtor ctorName
      let alt ← forallTelescopeReducing ctorInfo.type fun xs _ => do
        let mut patterns := #[]
        for _ in *...indVal.numIndices do
          patterns := patterns.push (← `(_))
        let mut ctorArgs := #[]
        for _ in *...indVal.numParams do
          ctorArgs := ctorArgs.push (← `(_))
        let mut binders := #[]
        let mut userNames := #[]
        for i in *...ctorInfo.numFields do
          let x := xs[indVal.numParams + i]!
          let localDecl ← x.fvarId!.getDecl
          if !localDecl.userName.hasMacroScopes then
            userNames := userNames.push localDecl.userName
          let a := mkIdent (← mkFreshUserName `a)
          binders := binders.push (a, localDecl.type)
          ctorArgs := ctorArgs.push a
        patterns := patterns.push (← `(@$(mkIdent ctorInfo.name):ident $ctorArgs:term*))
        let rhs ← rhs ctorInfo binders
          (if userNames.size == binders.size then some userNames else none)
        `(matchAltExpr| | $[$patterns:term],* => $rhs:term)
      alts := alts.push alt
    return alts

/-! ## Decoding -/

/--
`both` over the results, nested to the right, with the pattern that takes the nest apart; `none`
when there are no results to combine.
-/
private meta def zipAll : List (Term × Ident) → TermElabM (Option (Term × Term))
  | [] => return none
  | (r, n) :: rest => do
    match ← zipAll rest with
    | none => return some (r, n)
    | some (acc, pat) =>
      return some (← `(_root_.Json.DecodeError.both $r $acc), ← `(($n, $pat)))

/--
Every result combined, every failure kept, then `build` applied to the values. When they all
succeed the values are matched out directly; the nest of `both` is built only to gather failures,
since on success it would allocate a pair per field only to take it apart again.
-/
private meta def combine (results : Array Term) (names : Array Ident) (build : Term) :
    TermElabM Term := do
  let rs ← results.mapM fun _ => return mkIdent (← mkFreshUserName `r)
  let body ← match ← zipAll (rs.toList.map (⟨·⟩) |>.zip names.toList) with
    | none => `(Except.ok $build)
    | some (acc, pat) =>
      if results.size < 2 then `(Functor.map (fun $pat => $build) $acc)
      else
        let oks ← names.mapM fun n => `(Except.ok $n)
        let wild ← names.mapM fun _ => `(_)
        `(match $[$rs:ident],* with
          | $[$oks],* => Except.ok $build
          | $[$wild],* => Functor.map (fun $pat => $build) $acc)
  (rs.zip results).foldrM (init := body) fun (r, result) acc => `(let $r := $result; $acc)

/--
The fields of an object, each decoded from the field its name gives. With `strict`, a field
named by none of them is a problem too, reported alongside the others.
-/
private meta def mkFieldsDecoder (indName : Name) (strict : Bool) (aux : Ident) (fuel : Ident)
    (source : Term) (fields : Array (String × Expr)) (names : Array Ident) (build : Term) :
    TermElabM Term := do
  let fieldsId := mkIdent (← mkFreshUserName `fields)
  let v := mkIdent (← mkFreshUserName `v)
  let results ← fields.mapM fun (name, type) => do
    let decoded ← decodeField indName aux fuel v type
    `(_root_.Json.field? (fun $v => $decoded) $fieldsId $(Lean.quote name))
  let body ←
    if strict then
      let known : Array Term := fields.map fun (name, _) => Lean.quote name
      let check ← `(_root_.Json.onlyFields? $fieldsId #[$[$known:term],*])
      combine (results.push check) (names.push (mkIdent (← mkFreshUserName `known))) build
    else
      combine results names build
  `(match _root_.Json.getObj? $source with
    | .error e => .error e
    | .ok $fieldsId => $body)

private meta def mkFromJsonBodyForStruct (indName : Name) (strict : Bool) (aux : Ident)
    (fuel : Ident) (json : Ident) : TermElabM Term := do
  let fields := getStructureFieldsFlattened (← getEnv) indName (includeSubobjectFields := false)
  let typed ← fields.mapM fun field => do
    return ((← jsonFieldName field).2, ← fieldType indName field)
  let names := fields.map mkIdent
  mkFieldsDecoder indName strict aux fuel json typed names (← `({ $[$names:ident := $(id names)],* }))

private meta def mkFromJsonBodyForInduct (indVal : InductiveVal) (strict : Bool) (aux : Ident)
    (fuel : Ident) (json : Ident) : TermElabM Term := do
  let mut alts := #[]
  for ctorName in indVal.ctors do
    let ctorInfo ← getConstInfoCtor ctorName
    let ctorStr := ctorName.eraseMacroScopes.getString!
    let tag := Lean.quote ctorStr
    let alt ← forallTelescopeReducing ctorInfo.type fun xs _ => do
      let mut binders := #[]
      let mut userNames := #[]
      for i in *...ctorInfo.numFields do
        let x := xs[indVal.numParams + i]!
        let localDecl ← x.fvarId!.getDecl
        if !localDecl.userName.hasMacroScopes then
          userNames := userNames.push localDecl.userName.eraseMacroScopes.getString!
        binders := binders.push (mkIdent (← mkFreshUserName `a), localDecl.type)
      let names := binders.map Prod.fst
      let build ← `($(mkIdent ctorName):ident $names*)
      let body ←
        if ctorInfo.numFields == 0 then
          `(Functor.map (fun _ => $(mkIdent ctorName):ident) (_root_.Json.tagOnly? $json $tag))
        else
          let p := mkIdent (← mkFreshUserName `payload)
          let inner ←
            if userNames.size == binders.size then
              mkFieldsDecoder indVal.name strict aux fuel p
                (userNames.zipWith (fun n (_, t) => (n, t)) binders) names build
            else if binders.size == 1 then
              let results ← binders.mapM fun (_, type) => decodeField indVal.name aux fuel p type
              combine results names build
            else
              let elems := mkIdent (← mkFreshUserName `elems)
              let v := mkIdent (← mkFreshUserName `v)
              let results ← binders.mapIdxM fun i (_, type) => do
                let decoded ← decodeField indVal.name aux fuel v type
                `(_root_.Json.element? (fun $v => $decoded) $elems $(Lean.quote i))
              let combined ← combine results names build
              `(match _root_.Json.positional? $(Lean.quote binders.size) $p with
                | .error e => .error e
                | .ok $elems => $combined)
          `(Except.bind (_root_.Json.payload? $json $tag) fun $p =>
              _root_.Json.DecodeError.at? (_root_.Json.Step.field $tag) $inner)
      return (ctorStr, body, ctorInfo.numFields)
    alts := alts.push alt
  -- Constructors with fewer fields first, since those are the cheaper matches.
  let sorted := alts.qsort (fun (_, _, x) (_, _, y) => x < y)
  let tags := sorted.map fun (tag, _, _) => Lean.quote tag
  let bodies := sorted.map fun (_, body, _) => body
  let known := ", ".intercalate (indVal.ctors.map fun c => s!"\"{c.eraseMacroScopes.getString!}\"")
  let unknown := Lean.quote s!"one of {known}"
  let shape := Lean.quote
    s!"a string, or an object of one field, naming a constructor of {indVal.name}"
  `(match _root_.Json.getTag? $json with
    | some tag =>
      match tag with
      $[| $tags:term => $bodies:term]*
      | _ => Except.error (_root_.Json.DecodeError.outOfRange $unknown)
    | none => Except.error (_root_.Json.DecodeError.wrongType $shape))

/-! ## The commands -/

open TSyntax.Compat in
private meta def mkToJsonCmds (declName : Name) : TermElabM (Array Command × Name) := do
  let ctx ← mkContext ``_root_.Json.ToJson "toJson" declName
  let indVal ← theOnlyType ctx declName
  checkNames indVal
  let aux := mkIdent ctx.auxFunNames[0]!
  let header ← mkHeader ``_root_.Json.ToJson 1 indVal
  let binders := header.binders
  let body ← Term.elabBinders binders fun _ => do
    if isStructure (← getEnv) declName then
      mkToJsonBodyForStruct declName aux header
    else
      mkToJsonBodyForInduct indVal aux header
  let auxCmd ← `(def $aux:ident $binders:bracketedBinder* : _root_.Json := $body)
  return (#[auxCmd] ++ (← mkInstanceCmds ctx ``_root_.Json.ToJson #[declName]), ctx.auxFunNames[0]!)

open TSyntax.Compat in
private meta def mkFromJsonCmds (declName : Name) : TermElabM (Array Command × Name) := do
  let ctx ← mkContext ``_root_.Json.FromJson "fromJson" declName
  let indVal ← theOnlyType ctx declName
  checkNames indVal
  let aux := mkIdent ctx.auxFunNames[0]!
  let header ← mkHeader ``_root_.Json.FromJson 0 indVal
  -- Only a recursive type needs the count, and computing the depth to seed it is a traversal of
  -- its own, so a decoder that cannot recurse does not carry one.
  let counted := indVal.isRec
  let strict := denyUnknownFieldsAttr.hasTag (← getEnv) declName
  let fuel := mkIdent (← mkFreshUserName `count)
  let json := mkIdent (← mkFreshUserName `json)
  let countBinder ← `(bracketedBinderF|($fuel : Nat))
  let jsonBinder ← `(bracketedBinderF|($json : _root_.Json))
  let binders := if counted then header.binders.push countBinder else header.binders
  let binders := binders.push jsonBinder
  let resultType ← mkInductiveApp indVal header.argNames
  let body ← Term.elabBinders binders fun _ => do
    if isStructure (← getEnv) declName then
      mkFromJsonBodyForStruct declName strict aux fuel json
    else
      mkFromJsonBodyForInduct indVal strict aux fuel json
  let exhausted := Lean.quote
    s!"a value nested deeper than the derived decoder for {declName} was prepared to go"
  let auxCmd ←
    if counted then
      `(def $aux:ident $binders:bracketedBinder* : Except _root_.Json.DecodeError $resultType :=
          match $fuel:ident with
          | 0 => Except.error (_root_.Json.DecodeError.custom $exhausted)
          | $fuel:ident + 1 => $body)
    else
      `(def $aux:ident $binders:bracketedBinder* : Except _root_.Json.DecodeError $resultType := $body)
  let argNames ← mkInductArgNames indVal
  let instBinders := (← mkImplicitBinders argNames) ++
    (← mkInstImplicitBinders ``_root_.Json.FromJson indVal argNames)
  let instType ← `(_root_.Json.FromJson $(← mkInductiveApp indVal argNames))
  let instCmd ←
    if counted then
      `(instance $(mkIdent ctx.instName):ident $instBinders:bracketedBinder* : $instType :=
          ⟨fun j => $aux (_root_.Json.depth j + 1) j⟩)
    else
      `(instance $(mkIdent ctx.instName):ident $instBinders:bracketedBinder* : $instType :=
          ⟨$aux⟩)
  return (#[auxCmd, instCmd], ctx.auxFunNames[0]!)

/-- Elaborates what was generated, and records the function for a derived proof to unfold. -/
private meta def elabCodec (declName className : Name) (cmds : Array Command) (aux : Name) :
    CommandElabM Unit := do
  cmds.forM elabCommand
  let funName ← liftCoreM <| realizeGlobalConstNoOverload (mkIdent aux)
  modifyEnv (codecFunExt.addEntry · { typeName := declName, className, funName })

meta def toJsonHandler (declNames : Array Name) : CommandElabM Bool := do
  if declNames.size == 1 && (← isInductive declNames[0]!) then
    let (cmds, aux) ← liftTermElabM <| mkToJsonCmds declNames[0]!
    elabCodec declNames[0]! ``_root_.Json.ToJson cmds aux
    return true
  else
    return false

meta def fromJsonHandler (declNames : Array Name) : CommandElabM Bool := do
  if declNames.size == 1 && (← isInductive declNames[0]!) then
    let (cmds, aux) ← liftTermElabM <| mkFromJsonCmds declNames[0]!
    elabCodec declNames[0]! ``_root_.Json.FromJson cmds aux
    return true
  else
    return false

meta initialize
  registerDerivingHandler ``_root_.Json.ToJson toJsonHandler
  registerDerivingHandler ``_root_.Json.FromJson fromJsonHandler

end Json.Deriving
