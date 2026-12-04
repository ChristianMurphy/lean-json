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
