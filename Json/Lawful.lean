/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Json.FromTo
public import Json.RoundTrip

public section

namespace Json

@[expose] section

universe u v

/-!
Codecs that keep their promises, as classes, so that a proof about any `α` can assume them.

`LawfulJson` says decoding undoes encoding; `WireJson` says the encoding is one the parser reads
back, its numbers canonical and its objects free of repeated names. Each holds for the values its
`Valid` admits, which is every value for most types. It is narrower where a value cannot survive:
a `Nat` past the padding bound, `some a` where `a` is written as `null`, and a `Json` built with
a repeated name. Together they give the trip through text, `fromJson?_parse_compress`.

`Float` has no `LawfulJson` instance, since nothing about its arithmetic can be proved; nor has
`String.Slice`, which decodes to a slice of a fresh string, nor `Std.TreeMap`, which is rebuilt
by insertion.
-/

/-- Decoding what was encoded gives it back, for every value `Valid` admits. -/
class LawfulJson (α : Type u) [ToJson α] [FromJson α] where
  Valid : α → Prop := fun _ => True
  fromJson?_toJson : ∀ x, Valid x → fromJson? (toJson x) = .ok x

/-- What is encoded is text the parser reads back as written, for every value `Valid` admits. -/
class WireJson (α : Type u) [ToJson α] where
  Valid : α → Prop := fun _ => True
  canonicalNumbers_toJson : ∀ x, Valid x → CanonicalNumbers (toJson x)
  uniqueKeys_toJson : ∀ x, Valid x → UniqueKeys (toJson x)

/-! ## The checks over a list -/

/--
Every value in a list holds only canonical numbers exactly when each does. A container's encoding
is canonical because its elements' are, and this is the step that says so for any number of them.

`canonicalNumbersList l = true` is the check as the recursion over an array runs it, and the right
side asks `canonicalNumbers` of each member of `l`. Both are `true` of the empty list.
-/
theorem canonicalNumbersList_iff :
    ∀ l : List Json, canonicalNumbersList l = true ↔ ∀ j ∈ l, CanonicalNumbers j
  | [] => by simp [canonicalNumbersList]
  | j :: rest => by simp [canonicalNumbersList, canonicalNumbersList_iff rest]

/--
Every value in a list is free of repeated names exactly when each is. It is the counterpart of
`canonicalNumbersList_iff` for the key check, and what lets a container inherit the property from
its elements.

`uniqueKeysList l = true` is the check the recursion runs over an array's elements, and the right
side asks `uniqueKeys` of each member of `l`. An array adds no names of its own, so nothing else
is asked.
-/
theorem uniqueKeysList_iff :
    ∀ l : List Json, uniqueKeysList l = true ↔ ∀ j ∈ l, UniqueKeys j
  | [] => by simp [uniqueKeysList]
  | j :: rest => by simp [uniqueKeysList, uniqueKeysList_iff rest]

/-! ## Scalars -/

instance : LawfulJson Json where
  fromJson?_toJson j _ := json_roundTrip j

instance : WireJson Json where
  Valid j := CanonicalNumbers j ∧ UniqueKeys j
  canonicalNumbers_toJson _ h := h.1
  uniqueKeys_toJson _ h := h.2

instance : LawfulJson Number where
  fromJson?_toJson n _ := number_roundTrip n

instance : WireJson Number where
  Valid n := n.Canonical
  canonicalNumbers_toJson n h := by
    show canonicalNumbers (num n) = true
    simpa [canonicalNumbers] using h
  uniqueKeys_toJson _ _ := rfl

instance : LawfulJson Bool where
  fromJson?_toJson b _ := bool_roundTrip b

instance : WireJson Bool where
  canonicalNumbers_toJson _ _ := rfl
  uniqueKeys_toJson _ _ := rfl

instance : LawfulJson String where
  fromJson?_toJson s _ := string_roundTrip s

instance : WireJson String where
  canonicalNumbers_toJson _ _ := rfl
  uniqueKeys_toJson _ _ := rfl

instance : LawfulJson Unit where
  fromJson?_toJson _ _ := unit_roundTrip

instance : WireJson Unit where
  canonicalNumbers_toJson _ _ := rfl
  uniqueKeys_toJson _ _ := by
    show uniqueKeys (obj #[]) = true
    simp [uniqueKeys, uniqueKeysFields, distinctNames_iff, fieldNames]

instance : LawfulJson Empty where
  fromJson?_toJson x := nomatch x

instance : WireJson Empty where
  canonicalNumbers_toJson x := nomatch x
  uniqueKeys_toJson x := nomatch x

instance : LawfulJson System.FilePath where
  fromJson?_toJson _ _ := rfl

instance : WireJson System.FilePath where
  canonicalNumbers_toJson _ _ := rfl
  uniqueKeys_toJson _ _ := rfl

instance : WireJson String.Slice where
  canonicalNumbers_toJson _ _ := rfl
  uniqueKeys_toJson _ _ := rfl

instance : WireJson USize where
  canonicalNumbers_toJson _ _ := rfl
  uniqueKeys_toJson _ _ := rfl

instance : WireJson UInt64 where
  canonicalNumbers_toJson _ _ := rfl
  uniqueKeys_toJson _ _ := rfl

instance : WireJson Float where
  canonicalNumbers_toJson x _ := by
    show canonicalNumbers (floatToJson x) = true
    unfold floatToJson
    split
    · next n h => simpa [canonicalNumbers] using Number.canonical_ofFloat h
    · rfl
  uniqueKeys_toJson x _ := by
    show uniqueKeys (floatToJson x) = true
    unfold floatToJson
    split <;> rfl

instance : LawfulJson Structured where
  fromJson?_toJson s _ := by cases s <;> rfl

instance : WireJson Structured where
  Valid s := CanonicalNumbers (toJson s) ∧ UniqueKeys (toJson s)
  canonicalNumbers_toJson _ h := h.1
  uniqueKeys_toJson _ h := h.2

/-- Within the padding bound the decoder enforces, which excludes only those ending in more than a
thousand zeros. -/
instance : LawfulJson Nat where
  Valid n := (Number.ofNat n).exponent ≤ 1000
  fromJson?_toJson _ h := nat_roundTrip h

instance : WireJson Nat where
  canonicalNumbers_toJson n _ := by
    show canonicalNumbers (num (Number.ofNat n)) = true
    simp [canonicalNumbers, Number.ofNat, Number.canonical_ofInt]
  uniqueKeys_toJson _ _ := rfl

/-- Within the padding bound, as for `Nat`. -/
instance : LawfulJson Int where
  Valid i := (Number.ofInt i).exponent ≤ 1000
  fromJson?_toJson _ h := int_roundTrip h

instance : WireJson Int where
  canonicalNumbers_toJson i _ := by
    show canonicalNumbers (num (Number.ofInt i)) = true
    simpa [canonicalNumbers] using Number.canonical_ofInt i
  uniqueKeys_toJson _ _ := rfl

/-! ## Containers -/

/-- `some a` survives when `a` does and is not written as `null`, which `none` is. -/
instance {α : Type u} [ToJson α] [FromJson α] [LawfulJson α] : LawfulJson (Option α) where
  Valid
    | none => True
    | some a => LawfulJson.Valid a ∧ toJson a ≠ null
  fromJson?_toJson
    | none, _ => option_none_roundTrip
    | some a, h => option_some_roundTrip (LawfulJson.fromJson?_toJson a h.1) h.2

instance {α : Type u} [ToJson α] [WireJson α] : WireJson (Option α) where
  Valid
    | none => True
    | some a => WireJson.Valid a
  canonicalNumbers_toJson
    | none, _ => rfl
    | some a, h => WireJson.canonicalNumbers_toJson a h
  uniqueKeys_toJson
    | none, _ => rfl
    | some a, h => WireJson.uniqueKeys_toJson a h

instance {α : Type u} {β : Type v} [ToJson α] [FromJson α] [LawfulJson α] [ToJson β]
    [FromJson β] [LawfulJson β] : LawfulJson (α × β) where
  Valid p := LawfulJson.Valid p.1 ∧ LawfulJson.Valid p.2
  fromJson?_toJson p h :=
    prod_roundTrip (LawfulJson.fromJson?_toJson p.1 h.1) (LawfulJson.fromJson?_toJson p.2 h.2)

instance {α : Type u} {β : Type v} [ToJson α] [WireJson α] [ToJson β] [WireJson β] :
    WireJson (α × β) where
  Valid p := WireJson.Valid p.1 ∧ WireJson.Valid p.2
  canonicalNumbers_toJson p h := by
    obtain ⟨a, b⟩ := p
    have ha := WireJson.canonicalNumbers_toJson a h.1
    have hb := WireJson.canonicalNumbers_toJson b h.2
    show canonicalNumbers (arr #[toJson a, toJson b]) = true
    simp_all [canonicalNumbers, canonicalNumbersList]
  uniqueKeys_toJson p h := by
    obtain ⟨a, b⟩ := p
    have ha := WireJson.uniqueKeys_toJson a h.1
    have hb := WireJson.uniqueKeys_toJson b h.2
    show uniqueKeys (arr #[toJson a, toJson b]) = true
    simp_all [uniqueKeys, uniqueKeysList]

instance {α : Type u} [ToJson α] [FromJson α] [LawfulJson α] : LawfulJson (Array α) where
  Valid a := ∀ x ∈ a, LawfulJson.Valid x
  fromJson?_toJson _ h := array_roundTrip fun x hx => LawfulJson.fromJson?_toJson x (h x hx)

instance {α : Type u} [ToJson α] [WireJson α] : WireJson (Array α) where
  Valid a := ∀ x ∈ a, WireJson.Valid x
  canonicalNumbers_toJson a h := by
    show canonicalNumbersList (a.map toJson).toList = true
    rw [canonicalNumbersList_iff]
    simp only [Array.toList_map, List.mem_map, Array.mem_toList_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact WireJson.canonicalNumbers_toJson x (h x hx)
  uniqueKeys_toJson a h := by
    show uniqueKeysList (a.map toJson).toList = true
    rw [uniqueKeysList_iff]
    simp only [Array.toList_map, List.mem_map, Array.mem_toList_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact WireJson.uniqueKeys_toJson x (h x hx)

instance {α : Type u} [ToJson α] [FromJson α] [LawfulJson α] : LawfulJson (List α) where
  Valid l := ∀ x ∈ l, LawfulJson.Valid x
  fromJson?_toJson _ h := list_roundTrip fun x hx => LawfulJson.fromJson?_toJson x (h x hx)

instance {α : Type u} [ToJson α] [WireJson α] : WireJson (List α) where
  Valid l := ∀ x ∈ l, WireJson.Valid x
  canonicalNumbers_toJson l h :=
    WireJson.canonicalNumbers_toJson (α := Array α) l.toArray fun x hx => h x (by simpa using hx)
  uniqueKeys_toJson l h :=
    WireJson.uniqueKeys_toJson (α := Array α) l.toArray fun x hx => h x (by simpa using hx)

/-! ## Encoded objects and arrays -/

/--
An object holds only canonical numbers when every value in it does. It is how an encoder that
builds an object from its fields' encodings passes canonicity on from them.

`l` is the field list `mkObj` turns into an object, and `h` asks `CanonicalNumbers` of each value
in it. The conclusion asks it of the object; names hold no numbers, so nothing is asked of them.
-/
theorem canonicalNumbers_mkObj {l : List (String × Json)} (h : ∀ p ∈ l, CanonicalNumbers p.2) :
    CanonicalNumbers (mkObj l) := by
  show canonicalNumbersFields l.toArray.toList = true
  rw [List.toList_toArray]
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [canonicalNumbersFields, Bool.and_eq_true]
    exact ⟨h p (by simp), ih fun q hq => h q (by simp [hq])⟩

/--
An object repeats no name, at any depth, when its own names are distinct and no value in it
repeats one. It is how an encoder passes the key check on from its fields' encodings.

`hn` says the names of `l`, in order, have no duplicate, which is what `distinctNames` checks at
the object itself; `h` asks `UniqueKeys` of each value. The conclusion is `UniqueKeys` of the
object `mkObj` builds from `l`.
-/
theorem uniqueKeys_mkObj {l : List (String × Json)} (hn : (l.map Prod.fst).Nodup)
    (h : ∀ p ∈ l, UniqueKeys p.2) : UniqueKeys (mkObj l) := by
  show (distinctNames l.toArray && uniqueKeysFields l.toArray.toList) = true
  rw [Bool.and_eq_true, distinctNames_iff, List.toList_toArray]
  refine ⟨by simpa [fieldNames] using hn, ?_⟩
  clear hn
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [uniqueKeysFields, Bool.and_eq_true]
    exact ⟨h p (by simp), ih fun q hq => h q (by simp [hq])⟩

/--
An array holds only canonical numbers when every element does. It is the positional counterpart of
`canonicalNumbers_mkObj`, for an encoder that writes fields as an array.

`l` is the list of elements and `h` asks `CanonicalNumbers` of each. The conclusion is about
`arr l.toArray`, which is the form `#[...]` takes.
-/
theorem canonicalNumbers_arr {l : List Json} (h : ∀ j ∈ l, CanonicalNumbers j) :
    CanonicalNumbers (arr l.toArray) := by
  show canonicalNumbersList l.toArray.toList = true
  rw [List.toList_toArray, canonicalNumbersList_iff]
  exact h

/--
An array repeats no name when no element does, an array having no names of its own. It is the
positional counterpart of `uniqueKeys_mkObj`.

`l` is the list of elements and `h` asks `UniqueKeys` of each; the conclusion is about
`arr l.toArray`.
-/
theorem uniqueKeys_arr {l : List Json} (h : ∀ j ∈ l, UniqueKeys j) : UniqueKeys (arr l.toArray) := by
  show uniqueKeysList l.toArray.toList = true
  rw [List.toList_toArray, uniqueKeysList_iff]
  exact h

/-! ## What a derived proof needs

A derived encoder writes a structure as `mkObj` of a list of parts, one per field: a single
name and value, or `opt` of an optional one. These take such a list apart a part at a time, so a
generated proof is a term with one step per field, whatever the number of optional fields; a proof
that split on each of them would be exponential in it.
-/

namespace Derived

variable {P : Json → Prop}

/--
The last field of a given name, in a list with one more field at its head, is the last such field
of the rest if it has one, and otherwise the head if that has the name. It is what lets `simp`
find a field in an encoder's literal field list, one field at a time.

`findLast? (p :: l).toArray k` is the lookup a decoder makes. On the right, `Option.or` prefers
the answer from `l`, which is what makes the lookup the last match rather than the first.
-/
theorem findLast?_cons {α : Type u} (p : String × α) (l : List (String × α)) (k : String) :
    findLast? (p :: l).toArray k = (findLast? l.toArray k).or (if p.1 = k then some p.2 else none) := by
  have go : ∀ (l : List (String × α)) (init : Option α),
      l.foldl (fun found (q : String × α) => if q.1 == k then some q.2 else found) init =
        (l.foldl (fun found (q : String × α) => if q.1 == k then some q.2 else found) none).or
          init := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih, ih (if q.1 == k then some q.2 else none)]
      split <;> simp
  obtain ⟨k', v⟩ := p
  simp only [findLast?, List.foldl_toArray', List.foldl_cons]
  rw [go l]
  simp

/--
No field of any name is found in an empty list. It ends the lookup `findLast?_cons` unrolls.

`findLast? [].toArray k` is the lookup and `none` its answer, for every `k`.
-/
theorem findLast?_nil {α : Type u} (k : String) : findLast? ([] : List (String × α)).toArray k = none :=
  rfl

/--
The last field of a given name in two lists joined is the last in the second if it has one, and
otherwise the last in the first. It is what carries a lookup past an optional field's part, which
`simp` cannot take apart into conses since whether it holds a field is not known.

`findLast? (l₁ ++ l₂).toArray k` is the lookup; on the right, `Option.or` prefers the answer from
`l₂`, the later fields, which is what makes it the last match.
-/
theorem findLast?_append {α : Type u} (l₁ l₂ : List (String × α)) (k : String) :
    findLast? (l₁ ++ l₂).toArray k = (findLast? l₂.toArray k).or (findLast? l₁.toArray k) := by
  induction l₁ with
  | nil => simp [findLast?_nil]
  | cons p rest ih => simp [findLast?_cons, ih, Option.or_assoc]

/--
Looking a name up in the part `opt` writes for an optional field finds the field's encoding when
the names agree and the field is present, and nothing otherwise. It is what lets a lookup step
over an optional field whose presence is not known.

`opt k' l` is the part, empty for `none` and one field for `some a`. On the right, `l.map toJson`
is `some (toJson a)` or `none` to match.
-/
theorem findLast?_opt {α : Type u} [ToJson α] (k' k : String) (l : Option α) :
    findLast? (opt k' l).toArray k = if k' = k then l.map toJson else none := by
  cases l <;> simp [opt, findLast?]

/--
A field the encoder wrote is decoded as the value it was written from, when that value round
trips. It is the step a derived decoder's proof takes for each required field.

`hf` says the last field named `k` in `fs` is `toJson a`, which is what a decoder finds when the
encoder wrote `a` under `k` and no other field of that name. `e` is `a`'s own round trip. The
conclusion is that `field?` decodes `a`, with no error from the path it adds.
-/
theorem field?_req {α : Type u} [ToJson α] [FromJson α] {fs : Array (String × Json)} {k : String}
    {a : α} (e : fromJson? (toJson a) = .ok a) (hf : findLast? fs k = some (toJson a)) :
    field? fromJson? fs k = .ok a := by
  simp [field?, hf, DecodeError.at?, e, Except.mapError]

/--
An optional field the encoder wrote with `opt` is decoded as the value it was written from, present
or not. It is the step for a field named with a trailing `?`, absent from the object when `none`.

`hf` says the lookup of `k` finds `l`'s encoding when `l` is `some a` and nothing when it is
`none`, which `findLast?_opt` gives. `e` is the `Option` round trip at `l`, which covers both:
`none` is decoded from `null`, as `field?` decodes an absent field, and `some a` from `toJson a`.
-/
theorem field?_opt {α : Type u} [ToJson α] [FromJson α] {fs : Array (String × Json)} {k : String}
    {l : Option α} (e : fromJson? (toJson l) = .ok l) (hf : findLast? fs k = l.map toJson) :
    field? fromJson? fs k = .ok l := by
  cases l with
  | none =>
    simp only [Option.map_none] at hf
    simp only [field?, hf]
    exact e
  | some a =>
    simp only [Option.map_some] at hf
    simp only [field?, hf]
    show DecodeError.at? _ (fromJson? (toJson (some a))) = _
    rw [e]
    rfl

/--
A field holding a given value is decoded as whatever the decoder makes of that value. It is
`field?_req` for any decoder, which a recursive type needs: its fields of its own type are read by
the function being defined, with what is left of its count, and not through an instance.

`hf` says the last field named `k` in `fs` is `v`, and `e` that `d` decodes `v` as `a`. The
conclusion is that `field?` decodes `a`, with no error from the path it adds.
-/
theorem field?_of {α : Type u} {d : Json → Except DecodeError α} {fs : Array (String × Json)}
    {k : String} {v : Json} {a : α} (e : d v = .ok a) (hf : findLast? fs k = some v) :
    field? d fs k = .ok a := by
  simp [field?, hf, DecodeError.at?, e, Except.mapError]

/--
A field is decoded as whatever the decoder makes of the value found under its name, or of `null`
when nothing is. It is the step for an optional field of a recursive structure, which its encoder
omits when `none`, so that one step serves whether the field is present or not.

`hj` says the lookup of `k` in `fs` gives `j`, with `null` standing in for an absent field, and
`e` that `d` decodes `j` as `a`. The conclusion is that `field?` decodes `a`: a present field is
decoded as it was found, and an absent one as `null`, which `field?` tries before reporting it
missing.
-/
theorem field?_at {α : Type u} {d : Json → Except DecodeError α} {fs : Array (String × Json)}
    {k : String} {j : Json} {a : α} (e : d j = .ok a) (hj : (findLast? fs k).getD null = j) :
    field? d fs k = .ok a := by
  cases hf : findLast? fs k with
  | none => simp only [hf, Option.getD_none] at hj; subst hj; simp [field?, hf, e]
  | some v => simp only [hf, Option.getD_some] at hj; subst hj; exact field?_of e hf

/--
The depth of the fields of two lists written one after the other is the greater of their depths.
It lets a depth bound be read off an object some of whose fields are not known, such as the part
`opt` writes for an optional field.

`depthFields` is the deepest value among the fields, so the depth over `l₁ ++ l₂` is the larger of
the depths over `l₁` and over `l₂`.
-/
theorem depthFields_append (l₁ l₂ : List (String × Json)) :
    depthFields (l₁ ++ l₂) = max (depthFields l₁) (depthFields l₂) := by
  induction l₁ with
  | nil => simp [depthFields]
  | cons p rest ih => obtain ⟨_, _⟩ := p; simp [depthFields, ih, Nat.max_assoc]

/--
An array encoded element by element is decoded back, when the decoder undoes the encoder on each
element. It is the step for a field holding an array of a recursive type.

`f` is the element encoder, `d` the element decoder, and `h` says `d` undoes `f` on every element
of `xs`. The conclusion is that `arrayOf? d` reads `arr (xs.map f)`, the form the encoder writes,
as `xs` itself.
-/
theorem arrayOf?_map {α : Type u} {d : Json → Except DecodeError α} {f : α → Json} {xs : Array α}
    (h : ∀ x ∈ xs, d (f x) = .ok x) : arrayOf? d (arr (xs.map f)) = .ok xs :=
  DecodeError.each_map h

/--
A list encoded element by element is decoded back, when the decoder undoes the encoder on each
element. It is the step for a field holding a list of a recursive type.

`h` says `d` undoes `f` on every element of `l`. The conclusion is that `listOf? d` reads
`arr (l.map f).toArray`, the form the encoder writes, as `l` itself.
-/
theorem listOf?_map {α : Type u} {d : Json → Except DecodeError α} {f : α → Json} {l : List α}
    (h : ∀ x ∈ l, d (f x) = .ok x) : listOf? d (arr (l.map f).toArray) = .ok l := by
  unfold listOf? arrayOf?
  simp only [← List.map_toArray]
  rw [DecodeError.each_map (fun x hx => h x (by simpa using hx))]
  rfl

/--
A value that is not `null` is decoded as an optional value by decoding it as the value itself. It
is the step for a field holding `some` of a recursive type, whose encoding is never `null`.

`hne` keeps `optionOf?` out of its `none` branch, and `h` says `d` reads `j` as `a`. The conclusion
is `some a`.
-/
theorem optionOf?_some {α : Type u} {d : Json → Except DecodeError α} {j : Json} {a : α}
    (hne : j ≠ null) (h : d j = .ok a) : optionOf? d j = .ok (some a) := by
  unfold optionOf?
  split
  · contradiction
  · simp [h]
    rfl

/--
A decoder refusing unknown fields accepts an object whose names it knows. It is the step a derived
proof takes for a type marked `@[json_deny_unknown_fields]`, whose decoder checks the names its
encoder wrote.

`h` says the names of `fs`, in order, occur within `ks`, which is what `names_single`, `names_opt`
and `names_nil` build for a structure; it implies that each name of `fs` is in `ks`, which is what
`onlyFields?` checks. The conclusion is that the check succeeds with no problem to report.
-/
theorem onlyFields?_of_names {fs : List (String × Json)} {ks : List String}
    (h : (fs.map Prod.fst).Sublist ks) : onlyFields? fs.toArray ks.toArray = .ok () := by
  have fixed : ∀ {β : Type} (f : β → String × Json → β) (l : List (String × Json)) (b : β),
      (∀ p ∈ l, f b p = b) → l.foldl f b = b := by
    intro β f l b hf
    induction l with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.foldl_cons, hf p (by simp)]
      exact ih fun q hq => hf q (by simp [hq])
  unfold onlyFields?
  rw [← Array.foldl_toList, List.toList_toArray]
  refine fixed _ _ _ fun p hp => ?_
  obtain ⟨k, v⟩ := p
  have hk : k ∈ ks := h.subset (List.mem_map_of_mem (f := Prod.fst) hp)
  simp [hk]

/--
No part, and so no value, fails a property when there are no parts. It ends a derived proof that
every value an encoder writes has a property.

The statement asks `P` of the value of every field of every part of the empty list, and nothing is
there to ask it of.
-/
theorem fields_nil : ∀ part ∈ ([] : List (List (String × Json))), ∀ p ∈ part, P p.2 := by simp

/--
A part of one field adds that field's value to what must have a property. It is the step for a
required field of a structure.

`h` asks `P` of the value `v` and `t` of every value in the remaining parts; the conclusion asks it
of every value in the list with the part `[(k, v)]` at its head.
-/
theorem fields_single {k : String} {v : Json} {parts : List (List (String × Json))} (h : P v)
    (t : ∀ part ∈ parts, ∀ p ∈ part, P p.2) : ∀ part ∈ [(k, v)] :: parts, ∀ p ∈ part, P p.2 := by
  intro part hpart p hp
  rcases List.mem_cons.mp hpart with rfl | hpart
  · simp_all
  · exact t part hpart p hp

/--
An optional field's part adds its value to what must have a property, when it is present. It is
the step for a field named with a trailing `?`.

`h` asks `P` of `toJson l`, which for `some a` is `toJson a`, the value `opt` writes; for `none`
`opt` writes nothing and `h` goes unused. `t` covers the remaining parts.
-/
theorem fields_opt {α : Type u} [ToJson α] {k : String} {l : Option α}
    {parts : List (List (String × Json))} (h : P (toJson l))
    (t : ∀ part ∈ parts, ∀ p ∈ part, P p.2) : ∀ part ∈ opt k l :: parts, ∀ p ∈ part, P p.2 := by
  intro part hpart p hp
  rcases List.mem_cons.mp hpart with rfl | hpart
  · cases l with
    | none => simp [opt] at hp
    | some a =>
      simp only [opt, List.mem_singleton] at hp
      subst hp
      exact h
  · exact t part hpart p hp

/--
An empty part adds no value to what must have a property. It is the step for an optional field of
a recursive structure holding `none`, for which the encoder writes nothing.

`t` covers the remaining parts; the conclusion covers them with the empty part at their head,
which has no field to ask `P` of.
-/
theorem fields_absent {parts : List (List (String × Json))}
    (t : ∀ part ∈ parts, ∀ p ∈ part, P p.2) : ∀ part ∈ [] :: parts, ∀ p ∈ part, P p.2 := by
  intro part hpart p hp
  rcases List.mem_cons.mp hpart with rfl | hpart
  · simp at hp
  · exact t part hpart p hp

/--
The names of no parts are a sublist of no names. It ends a derived proof that an encoder writes
no name twice.

The empty list of parts flattens to no fields, whose names are the empty list.
-/
theorem names_nil : (([] : List (List (String × Json))).flatten.map Prod.fst).Sublist [] := by simp

/--
A part of one field puts its name at the head of the names written. It is the step for a required
field.

`t` says the names of the remaining parts occur, in order, within `ks`; the conclusion says the
names with `k` before them occur within `k :: ks`.
-/
theorem names_single {k : String} {v : Json} {parts : List (List (String × Json))}
    {ks : List String} (t : (parts.flatten.map Prod.fst).Sublist ks) :
    (([(k, v)] :: parts).flatten.map Prod.fst).Sublist (k :: ks) := by
  simpa using t.cons_cons k

/--
An optional field's part writes its name or nothing, so the names written are within those that
could be. The sublist, rather than equality, is what spares a proof from knowing which optional
fields are present.

`t` covers the remaining parts against `ks`. The conclusion holds whether `l` is `some`, when `k`
is written, or `none`, when it is skipped.
-/
theorem names_opt {α : Type u} [ToJson α] {k : String} {l : Option α}
    {parts : List (List (String × Json))} {ks : List String}
    (t : (parts.flatten.map Prod.fst).Sublist ks) :
    ((opt k l :: parts).flatten.map Prod.fst).Sublist (k :: ks) := by
  cases l with
  | none => simpa [opt] using t.cons k
  | some _ => simpa [opt] using t.cons_cons k

/--
An empty part writes no name, so the names written stay within those that could be. It is the step
for an optional field of a recursive structure holding `none`, which its encoder omits.

`k` is the name the field would have been written under, and `t` covers the remaining parts
against `ks`. The conclusion is that the names, with nothing added, occur within `k :: ks`.
-/
theorem names_absent (k : String) {parts : List (List (String × Json))} {ks : List String}
    (t : (parts.flatten.map Prod.fst).Sublist ks) :
    (([] :: parts).flatten.map Prod.fst).Sublist (k :: ks) := by
  simpa using t.cons k

/--
The values of no fields all have a property. It ends a derived proof about a constructor's
field list.

The statement asks `P` of every value in the empty list.
-/
theorem values_nil : ∀ p ∈ ([] : List (String × Json)), P p.2 := by simp

/--
One more field adds its value to what must have a property. It is the step for a field of a
constructor, which is never optional.

`h` asks `P` of `v` and `t` of every value of `l`; the conclusion asks it of every value of
`(k, v) :: l`.
-/
theorem values_cons {k : String} {v : Json} {l : List (String × Json)} (h : P v)
    (t : ∀ p ∈ l, P p.2) : ∀ p ∈ (k, v) :: l, P p.2 := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h
  · exact t p hp

/--
No elements all have a property. It ends a derived proof about a constructor's positional fields.

The statement asks `P` of every member of the empty list.
-/
theorem elems_nil : ∀ j ∈ ([] : List Json), P j := by simp

/--
One more element adds itself to what must have a property. It is the step for a positional field.

`h` asks `P` of `v` and `t` of every member of `l`; the conclusion asks it of every member of
`v :: l`.
-/
theorem elems_cons {v : Json} {l : List Json} (h : P v) (t : ∀ j ∈ l, P j) : ∀ j ∈ v :: l, P j := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hj
  · exact h
  · exact t j hj

/--
An array encoded element by element holds only canonical numbers when each element's encoding
does. It is the step for a field holding an array of the type being derived, whose encoding maps
the encoder itself over the array.

`f` is the element encoder and `h` asks `CanonicalNumbers` of `f c` for each `c` in `xs`; the
conclusion is about `arr (xs.map f)`, the form the encoder writes.
-/
theorem canonicalNumbers_arr_map {α : Type u} {xs : Array α} {f : α → Json}
    (h : ∀ c ∈ xs, CanonicalNumbers (f c)) : CanonicalNumbers (arr (xs.map f)) := by
  show canonicalNumbersList (xs.map f).toList = true
  rw [canonicalNumbersList_iff]
  simpa using h

/--
An array encoded element by element repeats no name when no element's encoding does. It is the
counterpart of `canonicalNumbers_arr_map` for the key check.

`f` is the element encoder and `h` asks `UniqueKeys` of `f c` for each `c` in `xs`; an array adds
no names, so the conclusion about `arr (xs.map f)` needs nothing more.
-/
theorem uniqueKeys_arr_map {α : Type u} {xs : Array α} {f : α → Json}
    (h : ∀ c ∈ xs, UniqueKeys (f c)) : UniqueKeys (arr (xs.map f)) := by
  show uniqueKeysList (xs.map f).toList = true
  rw [uniqueKeysList_iff]
  simpa using h

/--
What holds of each element's encoding holds of every member of the encoded list. It is the step
for a field holding a list of the type being derived, which is encoded through an array of the
mapped list.

`h` asks `P` of `f c` for each `c` in `l`; the conclusion asks it of each member of `l.map f`,
which are exactly those encodings.
-/
theorem forall_mem_map {α : Type u} {l : List α} {f : α → Json} (h : ∀ c ∈ l, P (f c)) :
    ∀ j ∈ l.map f, P j := by
  simpa using h

/--
An object built from parts holds only canonical numbers when every value in every part does. It
is the claim a derived structure's `WireJson` proof ends in.

`h` is what `fields_single`, `fields_opt` and `fields_nil` build, one step per field; the
conclusion is about the object `mkObj` makes of the flattened parts.
-/
theorem canonicalNumbers_mkObj_flatten {parts : List (List (String × Json))}
    (h : ∀ part ∈ parts, ∀ p ∈ part, CanonicalNumbers p.2) : CanonicalNumbers (mkObj parts.flatten) :=
  canonicalNumbers_mkObj fun p hp => by
    obtain ⟨part, hpart, hp⟩ := List.mem_flatten.mp hp
    exact h part hpart p hp

/--
An object built from parts repeats no name when the names that could be written are distinct and
no value repeats one. It is the claim a derived structure's `WireJson` proof ends in.

`hn` says the names written occur, in order, within `ks`, which `names_single`, `names_opt` and
`names_nil` build; `hks` says `ks`, every name the structure could write, is free of duplicates,
which the deriving handler has already checked. `h` covers the values.
-/
theorem uniqueKeys_mkObj_flatten {parts : List (List (String × Json))} {ks : List String}
    (hn : (parts.flatten.map Prod.fst).Sublist ks) (hks : ks.Nodup)
    (h : ∀ part ∈ parts, ∀ p ∈ part, UniqueKeys p.2) : UniqueKeys (mkObj parts.flatten) :=
  uniqueKeys_mkObj (hks.sublist hn) fun p hp => by
    obtain ⟨part, hpart, hp⟩ := List.mem_flatten.mp hp
    exact h part hpart p hp

end Derived

/-! ## Through text -/

variable {α : Type u} [ToJson α] [FromJson α] [LawfulJson α] [WireJson α] {cfg : Config} {x : α}

/--
A value written as compact text, read back and decoded, is the value it was. This is the claim a
program exchanging values of its own types over the wire depends on, and it follows for any type
from the two classes, with no proof about the type beyond its instances.

`hl` and `hw` say `x` is a value each class's law covers. `hdig` and `hdepth` are the reading's
limits, as in `parse_compress_of_fits`: the numbers printed must fit any digit limit `cfg` sets,
and `toJson x` must sit within any nesting limit. Repeated names need no hypothesis, `WireJson`
ruling them out, which is why this holds under the default configuration and not only a relaxed
one. The conclusion says the parse succeeds, and that decoding what it returns gives `x` itself.
-/
theorem fromJson?_parse_compress (hl : LawfulJson.Valid x) (hw : WireJson.Valid x)
    (hdig : ∀ k, cfg.maxNumberDigits = some k → Spec.NumbersFit k (compress (toJson x)).toList)
    (hdepth : ∀ limit, cfg.maxDepth = some limit → depth (toJson x) ≤ limit) :
    ∃ j, parse (compress (toJson x)) cfg = .ok j ∧ fromJson? j = .ok x :=
  ⟨toJson x, parse_compress_of_fits hdig (.inr (WireJson.uniqueKeys_toJson x hw)) hdepth
    (WireJson.canonicalNumbers_toJson x hw), LawfulJson.fromJson?_toJson x hl⟩

/--
A value written as indented text, read back and decoded, is the value it was. It is
`fromJson?_parse_compress` for the other printer, which a program writing for a human reader uses.

`indent` is any number of spaces per level. `hl`, `hw`, `hdig` and `hdepth` are as in
`fromJson?_parse_compress`, `hdig` asked of the indented text since that is what is read, and so
is the conclusion.
-/
theorem fromJson?_parse_pretty {indent : Nat} (hl : LawfulJson.Valid x) (hw : WireJson.Valid x)
    (hdig : ∀ k, cfg.maxNumberDigits = some k →
      Spec.NumbersFit k (pretty (toJson x) indent).toList)
    (hdepth : ∀ limit, cfg.maxDepth = some limit → depth (toJson x) ≤ limit) :
    ∃ j, parse (pretty (toJson x) indent) cfg = .ok j ∧ fromJson? j = .ok x :=
  ⟨toJson x, parse_pretty_of_fits hdig (.inr (WireJson.uniqueKeys_toJson x hw)) hdepth
    (WireJson.canonicalNumbers_toJson x hw), LawfulJson.fromJson?_toJson x hl⟩

end

end Json
