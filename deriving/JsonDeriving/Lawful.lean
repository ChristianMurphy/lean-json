/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import JsonDeriving.FromTo
public meta import Lean.Elab.Deriving.Basic
public meta import Lean.Elab.Deriving.Util

public section

namespace Json.Deriving

open Lean Elab Command Term Meta Parser.Term
open Lean.Elab.Deriving

/-!
Handlers for `deriving LawfulJson, WireJson`, which prove the laws of the codec this package
derived for the same type, so they have to come after `ToJson` and `FromJson`.

A proof is generated for the code generated, not searched for: it unfolds the encoder and decoder
by name and takes one step per field, using the lemmas in `Json.Derived`. Each field's own law is
an instance argument, so `Valid` is the conjunction of the fields' `Valid`.
-/

private structure Field where
  access : Name
  json : String
  optional : Bool

private inductive Shape where
  | nullary
  | single
  | positional
  | named (names : Array String)
  /-- A structure's, written as an object of its fields with no constructor around it. -/
  | record (fields : Array Field)

/-- How a field refers to the type being derived, which decides how its law is proved. -/
private inductive Kind where
  | plain
  | self
  | array
  | list
  | option

private structure Ctor where
  name : Name
  fields : Array Ident
  shape : Shape
  kinds : Array Kind

private meta def conj (ts : List Term) : TermElabM Term :=
  match ts with
  | [] => `(True)
  | [t] => pure t
  | t :: rest => do `($t ∧ $(← conj rest))

/-- `h`, split into one hypothesis per conjunct of a `Valid` built by `conj`. -/
private meta def splitHyps (h : Ident) (hs : Array Ident) : TermElabM (Array (TSyntax `tactic)) :=
  match hs.size with
  | 0 => pure #[]
  | 1 => return #[← `(tactic| have $(hs[0]!):ident := $h:ident)]
  | _ => return #[← `(tactic| obtain ⟨$[$hs:ident],*⟩ := $h:ident)]

private meta def freshIdents (base : Name) (n : Nat) : TermElabM (Array Ident) :=
  (Array.range n).mapM fun _ => return mkIdent (← mkFreshUserName base)

private meta def kindOf (indName : Name) (type : Expr) : Kind :=
  let inner (c : Name) :=
    type.isAppOfArity c 1 && (type.getAppArgs[0]?.map (·.isAppOf indName)).getD false
  if type.isAppOf indName then .self
  else if inner ``Array then .array
  else if inner ``List then .list
  else if inner ``Option then .option
  else .plain

private meta def fieldsOf (indName : Name) : TermElabM (Array Field) := do
  let fields := getStructureFieldsFlattened (← getEnv) indName (includeSubobjectFields := false)
  fields.mapM fun field => do
    let (optional, json) ← jsonFieldName field
    return { access := field, json, optional }

private meta def ctorsOf (indVal : InductiveVal) : TermElabM (Array Ctor) := do
  -- A structure's fields are its flattened ones, those of its parents included, which are what its
  -- encoder writes and what `validCtor` binds; its constructor takes each parent whole instead.
  if let (true, [ctorName]) := (isStructure (← getEnv) indVal.name, indVal.ctors) then
    let fields ← fieldsOf indVal.name
    let kinds ← fields.mapM fun f => do
      return kindOf indVal.name (← fieldType indVal.name f.access)
    let idents ← freshIdents `a fields.size
    return #[{ name := ctorName, fields := idents, shape := .record fields, kinds }]
  indVal.ctors.toArray.mapM fun ctorName => do
    let ctorInfo ← getConstInfoCtor ctorName
    forallTelescopeReducing ctorInfo.type fun xs _ => do
      let mut names := #[]
      for x in xs[indVal.numParams:] do
        let userName := (← x.fvarId!.getDecl).userName
        if !userName.hasMacroScopes then
          names := names.push userName.eraseMacroScopes.getString!
      let n := ctorInfo.numFields
      -- The same choice of shape the decoder makes.
      let shape :=
        if n == 0 then .nullary
        else if names.size == n then .named names
        else if n == 1 then .single
        else .positional
      let kinds ← xs[indVal.numParams:].toArray.mapM fun x => return kindOf indVal.name (← inferType x)
      return { name := ctorName, fields := ← freshIdents `a n, shape, kinds }

/-- `@C _ … _ a₁ … aₙ`, the constructor applied to its fields, the parameters left to unify. -/
private meta def ctorPattern (indVal : InductiveVal) (c : Ctor) : TermElabM Term := do
  let params ← (Array.range indVal.numParams).mapM fun _ => `(_)
  `(@$(mkIdent c.name):ident $params* $(c.fields)*)

/-- The binders of the instance: each type parameter with `ToJson` and the given classes. -/
private meta def instBinders (indVal : InductiveVal) (argNames : Array Name)
    (classes : Array Name) : TermElabM (Array (TSyntax ``bracketedBinder)) := do
  let implicit ← mkImplicitBinders argNames
  let mut binders : Array (TSyntax ``bracketedBinder) := implicit.map (⟨·.raw⟩)
  let typeParams ← forallBoundedTelescope indVal.type indVal.numParams fun xs _ => do
    let mut found := #[]
    for h : i in *...xs.size do
      try
        if ← isTypeCorrect (← mkAppM ``_root_.Json.ToJson #[xs[i]]) then found := found.push i
      catch _ => pure ()
    return found
  for i in typeParams do
    let a := mkIdent argNames[i]!
    for cls in classes do
      binders := binders.push (← `(bracketedBinderF| [$(mkCIdent cls):ident $a:ident]))
  return binders

private meta def validFor (cls : Name) (indVal : InductiveVal) (x : Ident) :
    TermElabM Term := do
  let valid := mkCIdent (cls ++ `Valid)
  if isStructure (← getEnv) indVal.name then
    let fields ← fieldsOf indVal.name
    conj (← fields.toList.mapM fun f => `($valid ($x).$(mkIdent f.access):ident))
  else
    let alts ← (← ctorsOf indVal).mapM fun c => do
      let rhs ← conj (← c.fields.toList.mapM fun (a : Ident) => (`($valid $a) : TermElabM Term))
      `(matchAltExpr| | $(← ctorPattern indVal c) => $rhs)
    `(match $x:ident with $alts:matchAlt*)

private meta def requireCodec (declName cls : Name) : TermElabM Name := do
  match codecFun? (← getEnv) declName cls with
  | some f => pure f
  | none =>
    throwError "cannot derive a proof about {declName}'s JSON codec: derive {cls} for it with \
this package first, in the same `deriving` clause or before it"

private meta def checkDerivable (indVal : InductiveVal) : TermElabM Unit := do
  if indVal.all.length != 1 || indVal.numIndices != 0 then
    throwError "cannot derive a proof about {indVal.name}'s JSON codec: it is defined mutually or \
indexed. Write the instance by hand."

/-! ## `LawfulJson` -/

private meta def findLastLemmas : TermElabM Term :=
  `(by simp [_root_.Json.Derived.findLast?_cons, _root_.Json.Derived.findLast?_nil,
      _root_.Json.Derived.findLast?_append, _root_.Json.Derived.findLast?_opt])

/--
The names an encoder writes for these fields lie within all of their names, in order. An optional
field of the type itself is written by a `match` rather than `opt`, so after its case split it is
either absent or a single field, and the chain tries each.
-/
private meta def namesChain (fields : Array Field)
    (kinds : Array Kind := fields.map fun _ => .plain) : TermElabM Term := do
  (fields.zip kinds).foldrM (init := ← `(_root_.Json.Derived.names_nil)) fun (f, kind) acc =>
    if f.optional && kind matches .option then
      `(by first
        | exact _root_.Json.Derived.names_absent $(Lean.quote f.json) $acc
        | exact _root_.Json.Derived.names_single $acc)
    else if f.optional then `(_root_.Json.Derived.names_opt $acc)
    else `(_root_.Json.Derived.names_single $acc)

private meta def lawfulStructProof (indName : Name) (strict : Bool) (toAux fromAux : Ident) :
    TermElabM Term := do
  let fields ← fieldsOf indName
  let x := mkIdent (← mkFreshUserName `x)
  let h := mkIdent (← mkFreshUserName `h)
  let hs ← freshIdents `h fields.size
  let mut tacs ← splitHyps h hs
  let mut rws : Array Term := #[]
  for (f, hi) in fields.zip hs do
    let e ← `(_root_.Json.LawfulJson.fromJson?_toJson ($x).$(mkIdent f.access):ident $hi)
    let lemma := if f.optional then ``_root_.Json.Derived.field?_opt else ``_root_.Json.Derived.field?_req
    rws := rws.push (← `($(mkCIdent lemma) $e $(← findLastLemmas)))
  if strict then
    rws := rws.push (← `(_root_.Json.Derived.onlyFields?_of_names $(← namesChain fields)))
  tacs := tacs.push (← `(tactic| show $fromAux ($toAux $x) = _))
  tacs := tacs.push (← `(tactic| simp only [$fromAux:ident, $toAux:ident, _root_.Json.mkObj,
    _root_.Json.getObj?]))
  unless rws.isEmpty do
    tacs := tacs.push (← `(tactic| rw [$[$rws:term],*]))
  tacs := tacs.push (← `(tactic| all_goals rfl))
  `(fun $x $h => by $[$tacs]*)

/-- What finishes a constructor's case, given each field's round trip and what to unfold. -/
private meta def lawfulCtorTactics (strict : Bool) (unfold : Array Term) (c : Ctor)
    (es : Array Ident) : TermElabM (Array (TSyntax `tactic)) := do
  let base : Array Term := unfold ++ #[← `(_root_.Json.mkObj), ← `(_root_.Json.getTag?),
    ← `(_root_.Json.payload?), ← `(Except.bind)]
  let decoded : Array Term := #[← `(_root_.Json.DecodeError.at?), ← `(Except.mapError),
    ← `(_root_.Json.DecodeError.both)] ++ es.map (⟨·.raw⟩)
  let simpWith (ts : Array Term) : TermElabM (TSyntax `tactic) := do
    let args ← ts.mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
    `(tactic| simp [$args,*])
  match c.shape with
  | .nullary =>
    return #[← `(tactic| ($(← simpWith (unfold ++ #[← `(_root_.Json.getTag?),
      ← `(_root_.Json.tagOnly?)])) <;> rfl))]
  | .single => return #[← `(tactic| ($(← simpWith (base ++ decoded)) <;> rfl))]
  | .positional =>
    let extra : Array Term := #[← `(_root_.Json.positional?), ← `(_root_.Json.element?)]
    return #[← `(tactic| ($(← simpWith (base ++ extra ++ decoded)) <;> rfl))]
  | .named _ =>
    let mut rws : Array Term := #[]
    for e in es do
      rws := rws.push (← `(_root_.Json.Derived.field?_of $e $(← findLastLemmas)))
    if strict then
      rws := rws.push (← `(_root_.Json.Derived.onlyFields?_of_names (by simp)))
    return #[← simpWith (base.push (← `(_root_.Json.getObj?))), ← `(tactic| rw [$[$rws:term],*]),
      ← `(tactic| all_goals rfl)]
  | .record fields =>
    let args ← (unfold ++ #[← `(_root_.Json.mkObj), ← `(_root_.Json.getObj?)]).mapM fun t =>
      `(Lean.Parser.Tactic.simpLemma| $t:term)
    let mut tacs := #[← `(tactic| simp only [$args,*])]
    for ((f, kind), e) in (fields.zip c.kinds).zip es do
      let found ← findLastLemmas
      if f.optional && kind matches .option then
        tacs := tacs.push (← `(tactic| rw [_root_.Json.Derived.field?_at $e $found]))
      else if f.optional then
        tacs := tacs.push (← `(tactic| rw [_root_.Json.Derived.field?_opt $e $found]))
      else
        tacs := tacs.push (← `(tactic| rw [_root_.Json.Derived.field?_of $e $found]))
    if strict then
      tacs := tacs.push
        (← `(tactic| rw [_root_.Json.Derived.onlyFields?_of_names $(← namesChain fields c.kinds)]))
    return tacs.push (← `(tactic| all_goals rfl))

private meta def lawfulInductProof (indVal : InductiveVal) (strict : Bool) (toAux fromAux : Ident) :
    TermElabM Term := do
  let x := mkIdent (← mkFreshUserName `x)
  let h := mkIdent (← mkFreshUserName `h)
  let alts ← (← ctorsOf indVal).mapM fun c => do
    let hs ← freshIdents `h c.fields.size
    let es ← freshIdents `e c.fields.size
    let mut tacs ← splitHyps h hs
    for ((a, hi), e) in (c.fields.zip hs).zip es do
      tacs := tacs.push (← `(tactic| have $e:ident := _root_.Json.LawfulJson.fromJson?_toJson $a $hi))
    tacs := tacs.push (← `(tactic| show $fromAux ($toAux _) = _))
    tacs := tacs ++ (← lawfulCtorTactics strict #[fromAux, toAux] c es)
    `(matchAltExpr| | $(← ctorPattern indVal c), $h:ident => by $[$tacs]*)
  `(fun $x $h => match $x:ident, $h:ident with $alts:matchAlt*)

/-! ## `WireJson` -/

private meta def wireStructProof (indName : Name) (canonical : Bool) (toAux : Ident) :
    TermElabM Term := do
  let fields ← fieldsOf indName
  let x := mkIdent (← mkFreshUserName `x)
  let h := mkIdent (← mkFreshUserName `h)
  let hs ← freshIdents `h fields.size
  let law := mkCIdent
    (if canonical then ``_root_.Json.WireJson.canonicalNumbers_toJson
     else ``_root_.Json.WireJson.uniqueKeys_toJson)
  let chain ← (fields.zip hs).foldrM (init := ← `(_root_.Json.Derived.fields_nil))
    fun (f, hi) acc => do
      let fact ← `($law ($x).$(mkIdent f.access):ident $hi)
      if f.optional then `(_root_.Json.Derived.fields_opt $fact $acc)
      else `(_root_.Json.Derived.fields_single $fact $acc)
  let mut tacs ← splitHyps h hs
  if canonical then
    tacs := tacs.push (← `(tactic| show _root_.Json.CanonicalNumbers ($toAux $x)))
    tacs := tacs.push (← `(tactic| exact _root_.Json.Derived.canonicalNumbers_mkObj_flatten $chain))
  else
    tacs := tacs.push (← `(tactic| show _root_.Json.UniqueKeys ($toAux $x)))
    tacs := tacs.push (← `(tactic| exact _root_.Json.Derived.uniqueKeys_mkObj_flatten
      $(← namesChain fields) (by simp) $chain))
  `(fun $x $h => by $[$tacs]*)

private meta def wireLaw (canonical : Bool) : Ident :=
  mkCIdent (if canonical then ``_root_.Json.WireJson.canonicalNumbers_toJson
    else ``_root_.Json.WireJson.uniqueKeys_toJson)

/-- The constructor's encoding has the property, given a proof of it for each field's encoding. -/
private meta def wireCtorTerm (canonical : Bool) (c : Ctor) (facts : Array Term) :
    TermElabM Term := do
  let object (values : Term) : TermElabM Term :=
    if canonical then `(_root_.Json.canonicalNumbers_mkObj $values)
    else `(_root_.Json.uniqueKeys_mkObj (by simp) $values)
  let values (ts : Array Term) : TermElabM Term := do
    ts.foldrM (init := ← `(_root_.Json.Derived.values_nil)) fun t acc =>
      `(_root_.Json.Derived.values_cons $t $acc)
  match c.shape with
  | .nullary => `(rfl)
  | .single => object (← values facts)
  | .named _ => object (← values #[← object (← values facts)])
  | .positional =>
    let elems ← facts.foldrM (init := ← `(_root_.Json.Derived.elems_nil)) fun t acc =>
      `(_root_.Json.Derived.elems_cons $t $acc)
    let arr ←
      if canonical then `(_root_.Json.canonicalNumbers_arr $elems)
      else `(_root_.Json.uniqueKeys_arr $elems)
    object (← values #[arr])
  | .record fields =>
    let parts ← (fields.zip (facts.zip c.kinds)).foldrM
      (init := ← `(_root_.Json.Derived.fields_nil)) fun (f, fact, kind) acc =>
        if f.optional && kind matches .option then
          `(by first
            | exact _root_.Json.Derived.fields_absent $acc
            | exact _root_.Json.Derived.fields_single $fact $acc)
        else if f.optional then `(_root_.Json.Derived.fields_opt $fact $acc)
        else `(_root_.Json.Derived.fields_single $fact $acc)
    if canonical then `(_root_.Json.Derived.canonicalNumbers_mkObj_flatten $parts)
    else `(_root_.Json.Derived.uniqueKeys_mkObj_flatten $(← namesChain fields c.kinds) (by simp)
      $parts)

private meta def wireInductProof (indVal : InductiveVal) (canonical : Bool) (toAux : Ident) :
    TermElabM Term := do
  let x := mkIdent (← mkFreshUserName `x)
  let h := mkIdent (← mkFreshUserName `h)
  let alts ← (← ctorsOf indVal).mapM fun c => do
    let hs ← freshIdents `h c.fields.size
    let mut tacs ← splitHyps h hs
    let shown ←
      if canonical then `(_root_.Json.CanonicalNumbers ($toAux _))
      else `(_root_.Json.UniqueKeys ($toAux _))
    let facts ← (c.fields.zip hs).mapM fun (a, hi) => `($(wireLaw canonical) $a $hi)
    tacs := tacs.push (← `(tactic| show $shown))
    tacs := tacs.push (← `(tactic| exact $(← wireCtorTerm canonical c facts)))
    `(matchAltExpr| | $(← ctorPattern indVal c), $h:ident => by $[$tacs]*)
  `(fun $x $h => match $x:ident, $h:ident with $alts:matchAlt*)

/-! ### A recursive type

`Valid` is an inductive predicate, one constructor per constructor of the type: a field of the
type itself must be valid in turn, as must each value in a container of it. The laws are proved
by induction on it, so the recursion is structural and needs no measure, although the encoder's is
well founded. That makes the encoder irreducible, so each case unfolds it with its own equation;
the encoder's equations split on a field holding an `Option` of the type, and so does the case.
-/

/-- `∀ {a₁ … aₙ}, h₁ → … → hₙ → V (C a₁ … aₙ)`, the predicate's constructor for `c`. -/
private meta def validCtor (cls : Name) (V : Ident) (params : Array Ident) (c : Ctor) :
    TermElabM (TSyntax ``Lean.Parser.Command.ctor) := do
  let hyps ← (c.fields.zip c.kinds).mapM fun (a, kind) => do
    match kind with
    | .plain => `($(mkCIdent (cls ++ `Valid)) $a)
    | .self => `($V $a)
    | _ => `(∀ c ∈ $a, $V c)
  let concl ←
    match c.shape with
    | .record fields =>
      let names := fields.map (mkIdent ·.access)
      `($V { $[$names:ident := $(c.fields)],* })
    | _ => `($V (@$(mkCIdent c.name):ident $params* $(c.fields)*))
  let body ← hyps.foldrM (init := concl) fun hyp acc => `($hyp → $acc)
  let type ← if c.fields.isEmpty then pure body else `(∀ {$(c.fields)*}, $body)
  `(Lean.Parser.Command.ctor| | $(mkIdent (Name.mkSimple c.name.getString!)):ident : $type)

/--
The predicate `T.<cls>Valid` and a reference to it: plain fields by `cls`'s own `Valid`, fields
holding the type by the predicate.
-/
private meta def mkValidCmd (indVal : InductiveVal) (argNames : Array Name)
    (binders : Array (TSyntax ``bracketedBinder)) (cls : Name) (ctors : Array Ctor) :
    TermElabM (Command × Ident) := do
  let type ← mkInductiveApp indVal argNames
  let validName := indVal.name ++ Name.mkSimple (cls.getString! ++ "Valid")
  -- Declared from the root, since the type may sit in another namespace than the command; inside
  -- the declaration it is a local, found by its full name and not through `_root_`.
  let decl := mkIdent (`_root_ ++ validName)
  let validCtors ← ctors.mapM (validCtor cls (mkIdent validName) (argNames.map mkIdent))
  let cmd ← `(inductive $decl:ident $binders:bracketedBinder* : $type → Prop
    $validCtors:ctor*)
  return (cmd, mkCIdent validName)

/-- A field's law, from its own instance or, where it holds the type, from the induction. -/
private meta def recFact (canonical : Bool) (a hi : Ident) (ih : Option Ident) (kind : Kind) :
    TermElabM Term := do
  let some ih := ih | `($(wireLaw canonical) $a $hi)
  match kind with
  | .array =>
    if canonical then `(_root_.Json.Derived.canonicalNumbers_arr_map $ih)
    else `(_root_.Json.Derived.uniqueKeys_arr_map $ih)
  | .list =>
    if canonical then `(_root_.Json.canonicalNumbers_arr (_root_.Json.Derived.forall_mem_map $ih))
    else `(_root_.Json.uniqueKeys_arr (_root_.Json.Derived.forall_mem_map $ih))
  -- After the case split, `none` is written as `null` and `some v` as `v`.
  | .option => `(by first | exact rfl | exact $ih _ rfl)
  | _ => pure ih

private meta def wireRecProof (V : Ident) (ctors : Array Ctor) (canonical : Bool)
    (toAux : Ident) : TermElabM Term := do
  let x := mkIdent (← mkFreshUserName `x)
  let h := mkIdent (← mkFreshUserName `h)
  let cases ← ctors.mapM fun c => do
    let hs ← freshIdents `h c.fields.size
    let mut ihs : Array (Option Ident) := #[]
    for kind in c.kinds do
      let ih ← mkFreshUserName `ih
      ihs := ihs.push (if kind matches .plain then none else some (mkIdent ih))
    let facts ← ((c.fields.zip hs).zip (ihs.zip c.kinds)).mapM fun ((a, hi), (ih, kind)) =>
      recFact canonical a hi ih kind
    let term ← wireCtorTerm canonical c facts
    let mut tacs : Array (TSyntax `tactic) := #[]
    for (a, kind) in c.fields.zip c.kinds do
      if kind matches .option then tacs := tacs.push (← `(tactic| all_goals cases $a:ident))
    let shown ←
      if canonical then `(_root_.Json.CanonicalNumbers ($toAux _))
      else `(_root_.Json.UniqueKeys ($toAux _))
    tacs := tacs.push (← `(tactic| all_goals (show $shown; rw [$toAux:ident]; exact $term)))
    let names ← (c.fields ++ hs ++ ihs.filterMap id).mapM fun n => `(Lean.binderIdent| $n:ident)
    `(tactic| next $[$names]* => $[$tacs]*)
  `(fun $x ($h : $V $x) => by
      induction $h:ident
      $[$cases]*)

private meta def mkWireRecCmds (indVal : InductiveVal) (toAux : Ident) :
    TermElabM (Array Command) := do
  let argNames ← mkInductArgNames indVal
  let binders ← instBinders indVal argNames #[``_root_.Json.ToJson, ``_root_.Json.WireJson]
  let type ← mkInductiveApp indVal argNames
  let ctors ← ctorsOf indVal
  let (validCmd, V) ← mkValidCmd indVal argNames binders ``_root_.Json.WireJson ctors
  let x := mkIdent (← mkFreshUserName `x)
  let instCmd ← `(instance $binders:bracketedBinder* : _root_.Json.WireJson $type :=
      { Valid := fun $x => $V $x
        canonicalNumbers_toJson := $(← wireRecProof V ctors true toAux)
        uniqueKeys_toJson := $(← wireRecProof V ctors false toAux) })
  return #[validCmd, instCmd]

private meta def mkWireCmds (declName : Name) : TermElabM (Array Command) := do
  let indVal ← getConstInfoInduct declName
  checkDerivable indVal
  let toAux := mkCIdent (← requireCodec declName ``_root_.Json.ToJson)
  if indVal.isRec then return ← mkWireRecCmds indVal toAux
  let argNames ← mkInductArgNames indVal
  let binders ← instBinders indVal argNames #[``_root_.Json.ToJson, ``_root_.Json.WireJson]
  let type ← `(_root_.Json.WireJson $(← mkInductiveApp indVal argNames))
  let x := mkIdent (← mkFreshUserName `x)
  let valid ← validFor ``_root_.Json.WireJson indVal x
  let (canonicalProof, uniqueProof) ←
    if isStructure (← getEnv) declName then
      pure (← wireStructProof declName true toAux, ← wireStructProof declName false toAux)
    else
      pure (← wireInductProof indVal true toAux, ← wireInductProof indVal false toAux)
  return #[← `(set_option linter.unusedSimpArgs false in
    instance $binders:bracketedBinder* : $type :=
      { Valid := fun $x => $valid
        canonicalNumbers_toJson := $canonicalProof
        uniqueKeys_toJson := $uniqueProof })]

/-! ### `LawfulJson` for a recursive type

The decoder takes a count, which the instance seeds with the depth of what it is given, and each
level of the type costs one from the count and at least one level of the encoding. So the proof is
that any count above the encoding's depth suffices, by induction on `Valid`; the depth bound each
field needs is read off its constructor's encoding by `simp` and `omega`.
-/

private meta def depthBound (hn : Ident) (extra : Array Ident) : TermElabM (TSyntax `tactic) :=
  `(tactic| (simp [_root_.Json.depth, _root_.Json.depthFields, _root_.Json.depthList,
      _root_.Json.mkObj, _root_.Json.Derived.depthFields_append]
    at $hn:ident $[$extra:ident]* ⊢; omega))

/-- `e`, the round trip of one field, read back with the count `m` left after this level. -/
private meta def recRoundTrip (self : Term) (toAux fromAux hne m hn e a hi : Ident)
    (ih v : Option Ident) (kind : Kind) : TermElabM (TSyntax `tactic) := do
  let some ih := ih | `(tactic| have $e:ident := _root_.Json.LawfulJson.fromJson?_toJson $a $hi)
  let hd := mkIdent (← mkFreshUserName `hd)
  match kind with
  | .self => `(tactic| have $e:ident := $ih $m $(← `(by $(← depthBound hn #[]):tactic)))
  | .array =>
    `(tactic| have $e:ident := _root_.Json.Derived.arrayOf?_map (d := $fromAux $m) (f := $toAux)
        fun c hc => $ih c hc $m (by
          have $hd:ident := _root_.Json.depth_arr_lt (Array.mem_map_of_mem (f := $toAux) hc)
          $(← depthBound hn #[hd]):tactic))
  | .list =>
    `(tactic| have $e:ident := _root_.Json.Derived.listOf?_map (d := $fromAux $m) (f := $toAux)
        fun c hc => $ih c hc $m (by
          have $hd:ident := _root_.Json.depth_arr_lt (elems := (List.map $toAux $a).toArray)
            (j := $toAux c) (by simpa using List.mem_map_of_mem (f := $toAux) hc)
          $(← depthBound hn #[hd]):tactic))
  | _ =>
    -- After the case split, `v` names the payload of `some`; under `none` it is not in scope, and
    -- the first alternative fails to elaborate.
    let some v := v | throwError "an `Option` field reached the proof without its case split"
    `(tactic| first
      | have $e:ident := _root_.Json.Derived.optionOf?_some (d := $fromAux $m) ($hne $v)
          ($ih $v rfl $m $(← `(by $(← depthBound hn #[]):tactic)))
      | have $e:ident : _root_.Json.optionOf? ($fromAux $m) _root_.Json.null =
          .ok (none : Option $self) := rfl)

private meta def lawfulRecCase (strict : Bool) (self : Term) (toAux fromAux hne : Ident)
    (c : Ctor) : TermElabM (TSyntax `tactic) := do
  let hs ← freshIdents `h c.fields.size
  let es ← freshIdents `e c.fields.size
  let n := mkIdent (← mkFreshUserName `n)
  let m := mkIdent (← mkFreshUserName `m)
  let hn := mkIdent (← mkFreshUserName `hn)
  let mut ihs : Array (Option Ident) := #[]
  let mut vs : Array (Option Ident) := #[]
  for kind in c.kinds do
    let ih ← mkFreshUserName `ih
    let v ← mkFreshUserName `v
    ihs := ihs.push (if kind matches .plain then none else some (mkIdent ih))
    vs := vs.push (if kind matches .option then some (mkIdent v) else none)
  let mut splits : Array (TSyntax `tactic) := #[]
  for (a, v) in c.fields.zip vs do
    if let some v := v then
      splits := splits.push (← `(tactic| all_goals rcases $a:ident with _ | $v:ident))
  let mut body : Array (TSyntax `tactic) := #[← `(tactic| rw [$toAux:ident] at $hn:ident ⊢)]
  for (((a, hi), e), ((ih, v), kind)) in ((c.fields.zip hs).zip es).zip ((ihs.zip vs).zip c.kinds) do
    body := body.push (← recRoundTrip self toAux fromAux hne m hn e a hi ih v kind)
  body := body ++ (← lawfulCtorTactics strict #[fromAux] c es)
  let names ← (c.fields ++ hs ++ ihs.filterMap id).mapM fun i => `(Lean.binderIdent| $i:ident)
  let level ← `(tactic| all_goals
      intro $n:ident $hn:ident
      cases $n:ident with
      | zero => exact absurd $hn:ident (Nat.not_lt_zero _)
      | succ $m:ident => $[$body]*)
  `(tactic| next $[$names]* => $[$(splits.push level)]*)

private meta def mkLawfulRecCmds (indVal : InductiveVal) (strict : Bool) (toAuxName : Name)
    (fromAux : Ident) : TermElabM (Array Command) := do
  let toAux := mkCIdent toAuxName
  let argNames ← mkInductArgNames indVal
  let binders ← instBinders indVal argNames
    #[``_root_.Json.ToJson, ``_root_.Json.FromJson, ``_root_.Json.LawfulJson]
  let type ← mkInductiveApp indVal argNames
  let ctors ← ctorsOf indVal
  let (validCmd, V) ← mkValidCmd indVal argNames binders ``_root_.Json.LawfulJson ctors
  let x := mkIdent (← mkFreshUserName `x)
  let h := mkIdent (← mkFreshUserName `h)
  let hne := mkIdent (← mkFreshUserName `hne)
  let key := mkIdent (← mkFreshUserName `key)
  let cases ← ctors.mapM (lawfulRecCase strict type toAux fromAux hne)
  let eqDef := mkIdent (`_root_ ++ toAuxName ++ `eq_def)
  -- Every derived encoding is a string or an object, so `some` is never written as `null`.
  let neNull : Array (TSyntax `tactic) ←
    if ctors.any (·.kinds.any (· matches .option)) then
      (#[·]) <$> `(tactic| have $hne:ident : ∀ v : $type, $toAux v ≠ _root_.Json.null := by
          intro v
          rw [$eqDef:ident]
          split <;> simp [_root_.Json.mkObj])
    else pure #[]
  let keyTacs := neNull.push (← `(tactic| induction $h:ident)) ++ cases
  let proof ← `(fun $x ($h : $V $x) => by
      show $fromAux (_root_.Json.depth ($toAux $x) + 1) ($toAux $x) = _
      have $key:ident : ∀ n, _root_.Json.depth ($toAux $x) < n → $fromAux n ($toAux $x) = .ok $x := by
        $[$keyTacs]*
      exact $key:ident _ (Nat.lt_succ_self _))
  let instCmd ← `(set_option linter.unusedSimpArgs false in
    instance $binders:bracketedBinder* : _root_.Json.LawfulJson $type :=
      { Valid := fun $x => $V $x, fromJson?_toJson := $proof })
  return #[validCmd, instCmd]

private meta def mkLawfulCmds (declName : Name) : TermElabM (Array Command) := do
  let indVal ← getConstInfoInduct declName
  checkDerivable indVal
  let toAuxName ← requireCodec declName ``_root_.Json.ToJson
  let toAux := mkCIdent toAuxName
  let fromAux := mkCIdent (← requireCodec declName ``_root_.Json.FromJson)
  let strict := denyUnknownFieldsAttr.hasTag (← getEnv) declName
  if indVal.isRec then return ← mkLawfulRecCmds indVal strict toAuxName fromAux
  let argNames ← mkInductArgNames indVal
  let binders ← instBinders indVal argNames
    #[``_root_.Json.ToJson, ``_root_.Json.FromJson, ``_root_.Json.LawfulJson]
  let type ← `(_root_.Json.LawfulJson $(← mkInductiveApp indVal argNames))
  let x := mkIdent (← mkFreshUserName `x)
  let valid ← validFor ``_root_.Json.LawfulJson indVal x
  let proof ←
    if isStructure (← getEnv) declName then lawfulStructProof declName strict toAux fromAux
    else lawfulInductProof indVal strict toAux fromAux
  return #[← `(set_option linter.unusedSimpArgs false in
    instance $binders:bracketedBinder* : $type :=
      { Valid := fun $x => $valid, fromJson?_toJson := $proof })]

meta def lawfulJsonHandler (declNames : Array Name) : CommandElabM Bool := do
  if declNames.size == 1 && (← isInductive declNames[0]!) then
    (← liftTermElabM <| mkLawfulCmds declNames[0]!).forM elabCommand
    return true
  else
    return false

meta def wireJsonHandler (declNames : Array Name) : CommandElabM Bool := do
  if declNames.size == 1 && (← isInductive declNames[0]!) then
    (← liftTermElabM <| mkWireCmds declNames[0]!).forM elabCommand
    return true
  else
    return false

meta initialize
  registerDerivingHandler ``_root_.Json.LawfulJson lawfulJsonHandler
  registerDerivingHandler ``_root_.Json.WireJson wireJsonHandler

end Json.Deriving
