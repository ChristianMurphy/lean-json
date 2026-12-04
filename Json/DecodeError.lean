/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public section

namespace Json

@[expose] section

universe u v w

/-!
Why a value could not be read as what was asked for.

A decoder reports every problem it finds rather than the first, each at the path where it was
found, so a caller answering a request can say everything that is wrong with it at once. The count
is capped, because a hostile document can otherwise make a short text produce an error per
element.
-/

/-- One step into a value: a field of an object, or a position in an array. -/
inductive Step where
  | field (name : String)
  | index (i : Nat)
deriving DecidableEq, Repr, Inhabited

/--
Where a value sits inside another. Operations along a path recurse along the path rather than
through the value, so the depth reached is the length of the path, whatever the value it is
applied to.
-/
abbrev Path := List Step

instance : Coe String Step := ⟨.field⟩
instance : Coe Nat Step := ⟨.index⟩

/-- A field name as one RFC 6901 reference token, `~` and `/` escaped so it cannot split. -/
def Step.escapeName (name : String) : String :=
  name.foldl (init := "") fun acc c =>
    if c = '~' then acc ++ "~0" else if c = '/' then acc ++ "~1" else acc.push c

/-- The path as an RFC 6901 JSON Pointer: `[.field "items", .index 1]` is `/items/1`. -/
def Path.toPointer (p : Path) : String :=
  p.foldl (init := "") fun acc s =>
    match s with
    | .field name => acc ++ "/" ++ Step.escapeName name
    | .index i => acc ++ "/" ++ toString i

/-- What was wrong at one place. -/
inductive DecodeError.Kind where
  /-- A field or element that must be present is absent. -/
  | missing
  /-- A value of the wrong JSON type: `expected` describes what was wanted, as in `"a number"`. -/
  | wrongType (expected : String)
  /-- The right JSON type, but a value the target cannot hold, such as `-1` for a `Nat`. -/
  | outOfRange (expected : String)
  /-- A field the decoder does not know, refused rather than ignored. -/
  | unexpected
  /-- Anything else, for a hand-written decoder to describe in its own words. -/
  | custom (message : String)
deriving DecidableEq, Repr, Inhabited

def DecodeError.Kind.message : DecodeError.Kind → String
  | .missing => "missing"
  | .wrongType expected => s!"expected {expected}"
  | .outOfRange expected => s!"out of range: expected {expected}"
  | .unexpected => "unexpected"
  | .custom message => message

/-- One problem, at the path from the value being decoded to where it was found. -/
structure DecodeError.Issue where
  path : Path
  kind : DecodeError.Kind
deriving DecidableEq, Repr, Inhabited

/--
Every problem found while decoding, at least one. `truncated` says more were found than were kept,
which happens only past `DecodeError.maxIssues`.
-/
structure DecodeError where
  first : DecodeError.Issue
  rest : Array DecodeError.Issue := #[]
  truncated : Bool := false
deriving DecidableEq, Repr, Inhabited

namespace DecodeError

/-- Past this many problems a decoder stops recording them, so the report stays small. -/
def maxIssues : Nat := 100

def issues (e : DecodeError) : Array Issue := #[e.first] ++ e.rest

def ofKind (kind : Kind) : DecodeError := { first := ⟨[], kind⟩ }

def missing : DecodeError := ofKind .missing
def wrongType (expected : String) : DecodeError := ofKind (.wrongType expected)
def outOfRange (expected : String) : DecodeError := ofKind (.outOfRange expected)
def unexpected : DecodeError := ofKind .unexpected
def custom (message : String) : DecodeError := ofKind (.custom message)

/-- A message is a problem in the decoder's own words, so `.error "..."` reads as it always has. -/
instance : Coe String DecodeError := ⟨custom⟩

/-- The same problems, seen from one step further out. -/
def under (s : Step) (e : DecodeError) : DecodeError :=
  { e with
    first := { e.first with path := s :: e.first.path }
    rest := e.rest.map fun i => { i with path := s :: i.path } }

/-- Both sets of problems, in order, up to `maxIssues`. -/
def append (a b : DecodeError) : DecodeError :=
  let all := (a.rest.push b.first) ++ b.rest
  if all.size < maxIssues then
    { first := a.first, rest := all, truncated := a.truncated || b.truncated }
  else
    { first := a.first, rest := all.extract 0 (maxIssues - 1), truncated := true }

instance : Append DecodeError := ⟨append⟩

instance : ToString DecodeError where
  toString e :=
    let parts := e.issues.toList.map fun i =>
      if i.path.isEmpty then i.kind.message else s!"{Path.toPointer i.path}: {i.kind.message}"
    String.intercalate "; " parts ++ (if e.truncated then "; and more" else "")

/--
A step into a value, applied to whatever went wrong there. Containers call this on what they
decode inside them, which is how a path is built from the inside out.
-/
@[inline]
def at? {α : Type u} (s : Step) (r : Except DecodeError α) : Except DecodeError α :=
  r.mapError (under s)

/--
Folds a result into an accumulated one. Unlike `bind` it looks at both whatever happened, so a
failure in one place does not hide a failure in another.
-/
@[inline]
def accumulate {α : Type u} {β : Type v} (acc : Except DecodeError β) (r : Except DecodeError α)
    (add : β → α → β) : Except DecodeError β :=
  match acc, r with
  | .ok b, .ok a => .ok (add b a)
  | .ok _, .error e => .error e
  | .error e, .ok _ => .error e
  | .error e₁, .error e₂ => .error (e₁ ++ e₂)

/-- Both results, or the problems of whichever failed, both if both did. -/
@[inline]
def both {α : Type u} {β : Type v} (a : Except DecodeError α) (b : Except DecodeError β) :
    Except DecodeError (α × β) :=
  match a, b with
  | .ok x, .ok y => .ok (x, y)
  | .ok _, .error e => .error e
  | .error e, .ok _ => .error e
  | .error e₁, .error e₂ => .error (e₁ ++ e₂)

/--
Every element decoded, or the problems of every element that failed, each under its index. A
fold, so a long array costs no stack.
-/
@[specialize]
def each {α : Type u} {γ : Type w} (decode : γ → Except DecodeError α) (xs : Array γ) :
    Except DecodeError (Array α) :=
  (xs.foldl (init := ((.ok #[] : Except DecodeError (Array α)), 0)) fun (acc, i) x =>
    (accumulate acc (at? (.index i) (decode x)) Array.push, i + 1)).1

/--
Decoding every element of an encoded array gives back the array, when each element decodes to
what it was encoded from. It is what an array's round trip rests on: collecting every failure
rather than stopping at the first must still return the elements, in order, when there are none.

`h` says `decode` undoes `g` on every element of `xs`. The conclusion says `each` over
`xs.map g` succeeds with `xs` itself, so its length and order are part of the claim. The fold is
taken over the list, generalised over what has been gathered and the index reached, every step
taking the branch of `accumulate` in which both sides succeeded.
-/
theorem each_map {α : Type u} {γ : Type w} {decode : γ → Except DecodeError α} {g : α → γ}
    {xs : Array α} (h : ∀ x ∈ xs, decode (g x) = .ok x) : each decode (xs.map g) = .ok xs := by
  have go : ∀ (l : List α) (acc : Array α) (i : Nat), (∀ x ∈ l, decode (g x) = .ok x) →
      ((l.map g).foldl (fun (p : Except DecodeError (Array α) × Nat) x =>
        (accumulate p.1 (at? (.index p.2) (decode x)) Array.push, p.2 + 1)) (.ok acc, i)).1 =
        .ok (acc ++ l.toArray) := by
    intro l
    induction l with
    | nil => intro acc i _; simp
    | cons x rest ih =>
      intro acc i hl
      have hstep : accumulate (.ok acc) (at? (.index i) (decode (g x))) Array.push =
          .ok (acc.push x) := by
        simp [hl x (by simp), at?, Except.mapError, accumulate]
      simp only [List.map_cons, List.foldl_cons]
      rw [hstep, ih (acc.push x) (i + 1) fun y hy => hl y (by simp [hy])]
      simp
  unfold each
  rw [← Array.foldl_toList, Array.toList_map]
  simpa using go xs.toList #[] 0 fun x hx => h x (by simpa using hx)

end DecodeError

end

end Json
