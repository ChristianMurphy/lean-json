/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import JsonDeriving
import Test.Runner

open Json
open Plausible (NamedBinder)

namespace Test.Codecs

structure Point where
  x : Nat
  y : Nat
deriving ToJson, FromJson, LawfulJson, WireJson, BEq, Repr

structure Person where
  name : String
  tags : Array String
  nickname? : Option String
  home : Point
deriving Json.ToJson, Json.FromJson, Json.LawfulJson, Json.WireJson, BEq, Repr

inductive Colour where
  | red
  | green
  | blue
deriving ToJson, FromJson, LawfulJson, WireJson, BEq, Repr

inductive Shape where
  | circle (radius : Nat)
  | rect (width : Nat) (height : Nat)
  | nothing
deriving ToJson, FromJson, LawfulJson, WireJson, BEq, Repr

inductive Positional where
  | pair : Nat → String → Positional
  | solo : Nat → Positional
deriving ToJson, FromJson, LawfulJson, WireJson, BEq, Repr

/-- Recursion through `Array`, which is where a derived decoder needs the count it carries. -/
inductive Tree where
  | leaf (value : Nat)
  | node (children : Array Tree)
deriving ToJson, FromJson, LawfulJson, WireJson, BEq, Repr

/-- Recursion through `List` and `Option`, the other two shapes the handler generates. -/
inductive Chain where
  | link (label : String) (next : Option Chain) (branches : List Chain)
deriving ToJson, FromJson, LawfulJson, WireJson, BEq, Repr

@[json_deny_unknown_fields]
structure Closed where
  x : Nat
  label? : Option String
deriving ToJson, FromJson, LawfulJson, WireJson, BEq, Repr

@[json_deny_unknown_fields]
inductive ClosedShape where
  | rect (width : Nat) (height : Nat)
  | pair : Nat → Nat → ClosedShape
deriving ToJson, FromJson, LawfulJson, WireJson, BEq, Repr

/-- The attribute given after the declaration, for a type derived with `deriving instance`. -/
structure Later where
  x : Nat

attribute [json_deny_unknown_fields] Later
deriving instance FromJson for Later

/--
error: @[json_deny_unknown_fields] applies to a structure or an inductive type, not to Test.Codecs.notAType
-/
#guard_msgs in
@[json_deny_unknown_fields] def notAType : Nat := 0

/--
error: cannot derive a JSON codec for Test.Codecs.Clash: the fields x and x? would both be written as "x", and an object may not repeat a name
-/
#guard_msgs in
structure Clash where
  x : Nat
  x? : Option Nat
deriving ToJson

/--
error: cannot derive a JSON codec for Test.Codecs.Twice.both: the fields a and a would both be written as "a", and an object may not repeat a name
-/
#guard_msgs in
inductive Twice where
  | both (a : Nat) (a : Nat)
deriving FromJson

/-- A parameter's laws come from its instances, so the derived laws hold for any lawful payload. -/
structure Box (α : Type) where
  val : α
  extra? : Option α
deriving ToJson, FromJson, LawfulJson, WireJson

structure Nothing where
deriving ToJson, FromJson, LawfulJson, WireJson

example : LawfulJson (Box (Option Shape)) := inferInstance
example : WireJson (Array (Box Person)) := inferInstance

/-- Inherited fields are written alongside the structure's own, as if declared in it. -/
@[json_deny_unknown_fields]
structure Point3 (α : Type) extends Point, Box α where
  z : Nat
deriving ToJson, FromJson, LawfulJson, WireJson

/-- A recursive structure extending another, whose constructor takes the parent whole. -/
structure Cell extends Point where
  kids : Array Cell
  next? : Option Cell
deriving ToJson, FromJson, LawfulJson, WireJson, BEq, Repr

structure Base where
  x : Nat
deriving BEq, Repr

structure Left extends Base where
  l : Nat
deriving BEq, Repr

structure Right extends Base where
  r? : Option Nat
deriving BEq, Repr

/-- Diamond inheritance: `x` reaches `Diamond` through both parents, and is one field of it. -/
@[json_deny_unknown_fields]
structure Diamond extends Left, Right where
  d : Nat
deriving ToJson, FromJson, LawfulJson, WireJson, BEq, Repr

structure DiamondTree extends Left, Right where
  kids : Array DiamondTree
deriving ToJson, FromJson, LawfulJson, WireJson

mutual
inductive Forest where
  | trees (ts : List Grove)
inductive Grove where
  | forest (f : Forest)
end

/--
error: cannot derive a proof about Test.Codecs.Forest's JSON codec: it is defined mutually or indexed. Write the instance by hand.
-/
#guard_msgs in
deriving instance LawfulJson for Forest

/-- A recursive structure, through every shape a field can recurse in, an optional one included. -/
structure Branch where
  label : String
  kids : Array Branch
  more : List Branch
  next : Option Branch
  alt? : Option Branch
deriving ToJson, FromJson, LawfulJson, WireJson, BEq, Repr

private def leafBranch (label : String) : Branch :=
  { label, kids := #[], more := [], next := none, alt? := none }

/-- A closed recursive structure under a parameter, with an optional field that is not recursive. -/
@[json_deny_unknown_fields]
structure Thread (α : Type) where
  val : α
  note? : Option String
  rest? : Option (Thread α)
deriving ToJson, FromJson, LawfulJson, WireJson, BEq, Repr

/--
error: cannot derive a proof about Test.Codecs.Unencoded's JSON codec: derive Json.ToJson for it with this package first, in the same `deriving` clause or before it
-/
#guard_msgs in
structure Unencoded where
  x : Nat
deriving LawfulJson

/-- Recursion written directly, positionally and by name, with a field that is not recursive. -/
inductive Expr where
  | lit : Int → Expr
  | add : Expr → Expr → Expr
  | neg (e : Expr)
  | named (x : Json) (body : Expr)
  | unit
deriving ToJson, FromJson, LawfulJson, WireJson

/-- Recursion under a parameter. -/
inductive Rose (α : Type) where
  | node (v : α) (kids : List (Rose α))
deriving ToJson, FromJson, LawfulJson, WireJson

/-- An `Option` of the type under a parameter, where only the instance's type fixes the payload's. -/
inductive Linked (α : Type) where
  | node (v : α) (next : Option (Linked α))
deriving ToJson, FromJson, LawfulJson, WireJson

/-- Two `Option`s of the type in one constructor, whose encoder has an equation per combination. -/
inductive Two where
  | pair (l : Option Two) (r : Option Two) (n : Nat)
  | stop
deriving ToJson, FromJson, LawfulJson, WireJson

/-- A recursive decoder that refuses unknown fields. -/
@[json_deny_unknown_fields]
inductive ClosedTree where
  | node (kids : Array ClosedTree) (n : Nat)
deriving ToJson, FromJson, LawfulJson, WireJson

example : WireJson (Rose (Option Expr)) := inferInstance
example : LawfulJson (Rose (Option Expr)) := inferInstance
example : LawfulJson (Thread (Linked Nat)) := inferInstance

/--
A chain written as text and read back is the chain it was, for any chain whose numbers fit the
reading's limits. A recursive type's decoder is bounded by a count, which the instance seeds from
the depth of its input; this is where that bound is shown to be enough, through every shape of
recursion the handler generates, with nothing proved about the type by hand.

`c` is any `Chain`, and `hl` and `hw` say it is admitted by the derived `Valid`s, which for this
type ask nothing beyond each label being admitted, and that holds of every `String`; both are
inductive predicates, so a proof of either follows the shape of `c`. `hdig` and `hdepth` are the
default configuration's limits, as `fromJson?_parse_compress` states them. The conclusion is that
the parse succeeds and decoding what it returns gives `c` back.
-/
theorem chain_parse_compress (c : Chain) (hl : LawfulJson.Valid c) (hw : WireJson.Valid c)
    (hdig : Spec.NumbersFit 1000 (compress (toJson c)).toList)
    (hdepth : depth (toJson c) ≤ 1024) :
    ∃ j, parse (compress (toJson c)) = .ok j ∧ fromJson? j = .ok c :=
  fromJson?_parse_compress hl hw (fun k hk => by cases hk; exact hdig)
    (fun limit hl => by cases hl; exact hdepth)

/--
Any tree whose numbers fit the default limits is printed as text the default parser reads back as
the tree's encoding. It is what a derived `WireJson` gives a recursive type: the default
configuration refuses repeated names and reads only canonical numbers, and the encoding of every
admitted tree, however deep, has neither problem.

`t` is any `Tree`, and `hw` says it is admitted, which for `Tree` asks nothing beyond each leaf's
`Nat` being admitted, and that holds of every `Nat`; it is an inductive predicate, so a proof of it
follows the shape of `t`. `hdig` and `hdepth` are the default configuration's limits. The
conclusion is that parsing the compact text gives the encoding back.
-/
theorem tree_parse_compress (t : Tree) (hw : WireJson.Valid t)
    (hdig : Spec.NumbersFit 1000 (compress (toJson t)).toList)
    (hdepth : depth (toJson t) ≤ 1024) : parse (compress (toJson t)) = .ok (toJson t) :=
  parse_compress_of_fits (fun k hk => by cases hk; exact hdig)
    (.inr (WireJson.uniqueKeys_toJson t hw)) (fun limit hl => by cases hl; exact hdepth)
    (WireJson.canonicalNumbers_toJson t hw)

/--
A person written as text and read back is the person it was, for any person whose numbers fit the
reading's limits. It is the claim the derived instances exist for: a nested structure, with an
array, an optional field and another derived structure inside it, round trips through text with
nothing proved about it by hand.

`p` is any `Person`, and `hl` and `hw` say it is admitted by the derived `Valid`s, which for this
type ask only that the coordinates of `home` be within the padding bound. `hdig` and `hdepth` are
the default configuration's limits, as `fromJson?_parse_compress` states them. The conclusion is
that the parse succeeds and decoding what it returns gives `p` back.
-/
theorem person_parse_compress (p : Person) (hl : LawfulJson.Valid p) (hw : WireJson.Valid p)
    (hdig : Spec.NumbersFit 1000 (compress (toJson p)).toList)
    (hdepth : depth (toJson p) ≤ 1024) :
    ∃ j, parse (compress (toJson p)) = .ok j ∧ fromJson? j = .ok p :=
  fromJson?_parse_compress hl hw (fun k hk => by cases hk; exact hdig)
    (fun limit hl => by cases hl; exact hdepth)

private def roundTrips [ToJson α] [FromJson α] [BEq α] [Repr α] (name : String) (v : α) :
    TestCase where
  name := name
  run :=
    match fromJson? (toJson v) with
    | .ok (w : α) => if w == v then pure () else throw (IO.userError s!"came back as {repr w}")
    | .error e => throw (IO.userError s!"failed to decode: {e}")

private def encodesTo [ToJson α] (name : String) (v : α) (expected : String) : TestCase where
  name := name
  run :=
    let got := compress (toJson v)
    if got == expected then pure () else throw (IO.userError s!"encoded as {got}")

def encoding : Array TestCase := #[
  encodesTo "a structure becomes an object of its fields" { x := 1, y := 2 : Point }
    "{\"x\":1,\"y\":2}",
  encodesTo "inherited fields are written as the structure's own"
    ({ x := 1, y := 2, val := 3, extra? := none, z := 4 } : Point3 Nat)
    "{\"x\":1,\"y\":2,\"val\":3,\"z\":4}",
  encodesTo "a field inherited twice is written once"
    ({ x := 1, l := 2, r? := some 3, d := 4 } : Diamond) "{\"x\":1,\"l\":2,\"r\":3,\"d\":4}",
  -- A name ending in `?` is optional: absent from the object rather than present as null.
  encodesTo "an absent optional field is left out"
    { name := "a", tags := #[], nickname? := none, home := { x := 0, y := 0 } : Person }
    "{\"name\":\"a\",\"tags\":[],\"home\":{\"x\":0,\"y\":0}}",
  encodesTo "a present optional field is written"
    { name := "a", tags := #["t"], nickname? := some "b", home := { x := 0, y := 0 } : Person }
    "{\"name\":\"a\",\"tags\":[\"t\"],\"nickname\":\"b\",\"home\":{\"x\":0,\"y\":0}}",
  encodesTo "a constructor with no fields is its name" Colour.green "\"green\"",
  -- A field with a name of its own keeps it, whether the constructor has one field or several.
  encodesTo "a single named field is written under its name" (Shape.circle 3)
    "{\"circle\":{\"radius\":3}}",
  encodesTo "a single unnamed field is written on its own" (Positional.solo 3) "{\"solo\":3}",
  encodesTo "named fields become an object" (Shape.rect 2 3)
    "{\"rect\":{\"width\":2,\"height\":3}}",
  encodesTo "unnamed fields become an array" (Positional.pair 1 "a")
    "{\"pair\":[1,\"a\"]}",
  encodesTo "recursion is written through the array" (Tree.node #[.leaf 1, .node #[.leaf 2]])
    ("{\"node\":{\"children\":[{\"leaf\":{\"value\":1}}," ++
      "{\"node\":{\"children\":[{\"leaf\":{\"value\":2}}]}}]}}"),
  -- In a recursive structure too, an absent `next` is null while an absent `alt?` is left out.
  encodesTo "a recursive structure's optional field is written only when present"
    { leafBranch "a" with alt? := some (leafBranch "b") }
    ("{\"label\":\"a\",\"kids\":[],\"more\":[],\"next\":null," ++
      "\"alt\":{\"label\":\"b\",\"kids\":[],\"more\":[],\"next\":null}}")
]

private def deepTree : Nat → Tree
  | 0 => .leaf 0
  | n + 1 => .node #[deepTree n]

private def chain : Nat → Chain
  | 0 => .link "end" none []
  | n + 1 => .link s!"l{n}" (some (chain n)) [.link "side" none []]

private def cell (n : Nat) : Cell := { x := n, y := n + 1, kids := #[], next? := none }

private def branch : Nat → Branch
  | 0 => leafBranch "end"
  | n + 1 =>
    { label := s!"b{n}", kids := #[branch n], more := [leafBranch "m"],
      next := if n % 2 == 0 then some (branch n) else none,
      alt? := if n % 3 == 0 then some (leafBranch "a") else none }

def decoding : Array TestCase := #[
  roundTrips "a structure" { x := 1, y := 2 : Point },
  roundTrips "a structure with an optional field absent"
    { name := "a", tags := #["x", "y"], nickname? := none, home := { x := 1, y := 2 } : Person },
  roundTrips "a structure with an optional field present"
    { name := "a", tags := #[], nickname? := some "n", home := { x := 1, y := 2 } : Person },
  roundTrips "an enumeration" Colour.blue,
  roundTrips "a constructor with no fields" Shape.nothing,
  roundTrips "a constructor with named fields" (Shape.rect 4 5),
  roundTrips "a constructor with unnamed fields" (Positional.pair 7 "s"),
  roundTrips "a constructor with one unnamed field" (Positional.solo 7),
  roundTrips "a tree" (Tree.node #[.leaf 1, .node #[.leaf 2, .leaf 3]]),
  -- The count the decoder carries is the depth of what it was handed, so nesting costs it
  -- nothing until the value itself runs out.
  roundTrips "a tree two hundred deep" (deepTree 200),
  roundTrips "recursion through a list and an option" (chain 20),
  roundTrips "a recursive structure" (branch 8),
  roundTrips "a recursive structure extending another"
    ({ cell 1 with kids := #[cell 3], next? := some (cell 5) } : Cell),
  roundTrips "a diamond" ({ x := 1, l := 2, r? := none, d := 4 } : Diamond),
  -- Everything above went through the printer and the parser, not just the two codecs.
  { name := "a value survives the text as well as the encoding"
    run :=
      let text := compress (toJson (Tree.node #[.leaf 1, .node #[.leaf 2]]))
      match Json.parse text with
      | .error e => throw (IO.userError s!"the text did not parse: {e}")
      | .ok j =>
        match fromJson? (α := Tree) j with
        | .ok t => if t == Tree.node #[.leaf 1, .node #[.leaf 2]] then pure ()
                   else throw (IO.userError s!"came back as {repr t}")
        | .error e => throw (IO.userError (toString e)) }
]

private def kindName : DecodeError.Kind → String
  | .missing => "missing"
  | .wrongType _ => "wrongType"
  | .outOfRange _ => "outOfRange"
  | .unexpected => "unexpected"
  | .custom _ => "custom"

/-- Decoding `text` fails with exactly these problems, each a JSON Pointer and a kind. -/
private def failsWith (name : String) (α : Type) [FromJson α] (text : String)
    (expected : List (String × String)) : TestCase where
  name := name
  run :=
    match Json.parse text with
    | .error e => throw (IO.userError s!"the text did not parse: {e}")
    | .ok j =>
      match fromJson? (α := α) j with
      | .ok _ => throw (IO.userError "accepted")
      | .error e =>
        let got := e.issues.toList.map fun i => (Path.toPointer i.path, kindName i.kind)
        if got == expected then pure () else throw (IO.userError s!"reported {got}")

def refusal : Array TestCase := #[
  failsWith "a missing field is missing, not a wrong null" Point "{\"x\":1}"
    [("/y", "missing")],
  failsWith "a field of the wrong type" Point "{\"x\":1,\"y\":\"two\"}" [("/y", "wrongType")],
  failsWith "every failing field is reported, not just the first" Point "{\"x\":\"a\",\"y\":\"b\"}"
    [("/x", "wrongType"), ("/y", "wrongType")],
  failsWith "an element is reported at its index" Person
    "{\"name\":\"a\",\"tags\":[\"t\",3,\"u\",4],\"home\":{\"x\":0,\"y\":0}}"
    [("/tags/1", "wrongType"), ("/tags/3", "wrongType")],
  failsWith "a nested failure is reported at its full path" Person
    "{\"name\":\"a\",\"tags\":[],\"home\":{\"x\":0}}" [("/home/y", "missing")],
  failsWith "an unknown constructor is out of range" Colour "\"purple\"" [("", "outOfRange")],
  failsWith "a named constructor field is reported under the constructor" Shape
    "{\"rect\":{\"width\":2,\"height\":\"x\"}}" [("/rect/height", "wrongType")],
  failsWith "a positional constructor field is reported at its index" Positional
    "{\"pair\":[1,2]}" [("/pair/1", "wrongType")],
  failsWith "a constructor given the wrong shape" Shape "{\"rect\":[1,2]}"
    [("/rect", "wrongType")],
  failsWith "an array where an object belongs" Person "[]" [("", "wrongType")],
  failsWith "recursion reports the path through every level" Tree
    "{\"node\":{\"children\":[{\"leaf\":{\"value\":1}},{\"leaf\":{\"value\":true}}]}}"
    [("/node/children/1/leaf/value", "wrongType")],
  failsWith "an unknown field is refused where the type denies them" Closed
    "{\"x\":1,\"extra\":2}" [("/extra", "unexpected")],
  failsWith "unknown fields are reported with every other problem, in order" Closed
    "{\"a\":0,\"x\":\"one\",\"b\":0}" [("/x", "wrongType"), ("/a", "unexpected"), ("/b", "unexpected")],
  failsWith "an unknown field of a constructor's payload is refused under it" ClosedShape
    "{\"rect\":{\"width\":1,\"height\":2,\"depth\":3}}" [("/rect/depth", "unexpected")],
  failsWith "the attribute given after the declaration is honoured" Later
    "{\"x\":1,\"y\":2}" [("/y", "unexpected")]
]

def denial : Array TestCase := #[
  roundTrips "a closed structure round trips" ({ x := 1, label? := some "a" } : Closed),
  roundTrips "a closed structure round trips without its optional field" ({ x := 1, label? := none } : Closed),
  roundTrips "a closed type's positional constructor is unaffected" (ClosedShape.pair 1 2),
  roundTrips "a closed recursive structure round trips"
    ({ val := 1, note? := some "n", rest? := some { val := 2, note? := none, rest? := none } } : Thread Nat),
  { name := "an open structure still ignores an unknown field"
    run :=
      match fromJson? (α := Point) (.obj #[("x", .num 1), ("y", .num 2), ("z", .num 3)]) with
      | .ok p => if p == { x := 1, y := 2 } then pure () else throw (IO.userError s!"{repr p}")
      | .error e => throw (IO.userError (toString e)) }
]

/-! ## Properties -/

private def pointOf (n : Nat) : Point := { x := n % 97, y := n / 7 }

private def treeOf (n : Nat) : Tree :=
  match n % 4 with
  | 0 => .leaf n
  | 1 => .node #[.leaf n, .leaf (n + 1)]
  | 2 => .node #[.node #[.leaf n], .leaf 0]
  | _ => .node #[]

private def treeFrom (ns : List Nat) : Tree := .node ((ns.map treeOf).toArray)

abbrev pointsRoundTrip : Prop :=
  NamedBinder "n" <| ∀ n : Nat,
    ((fromJson? (toJson (pointOf n))).toOption == some (pointOf n)) = true

abbrev treesRoundTrip : Prop :=
  NamedBinder "ns" <| ∀ ns : List Nat,
    ((fromJson? (toJson (treeFrom ns))).toOption == some (treeFrom ns)) = true

abbrev treesSurviveTheText : Prop :=
  NamedBinder "ns" <| ∀ ns : List Nat,
    (match Json.parse (compress (toJson (treeFrom ns))) with
      | .ok j => (fromJson? (α := Tree) j).toOption == some (treeFrom ns)
      | .error _ => false) = true

def all : Array TestCase :=
  encoding ++ decoding ++ refusal ++ denial ++ #[
    property "structures round trip" pointsRoundTrip,
    property "trees round trip" treesRoundTrip,
    property "trees survive the text" treesSurviveTheText
  ]

end Test.Codecs
