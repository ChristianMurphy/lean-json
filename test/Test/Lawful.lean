/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Json

open Json

namespace Test.Lawful

-- The instances compose, so a nested type has both without being named anywhere.
example : LawfulJson (Array (Option Nat × List String)) := inferInstance
example : WireJson (Array (Option Nat × List String)) := inferInstance

/--
A value admitted by `Valid` round trips, read off the class with nothing proved about the type.
It is the use the class exists for: a nested type's round trip, by instance resolution alone.

`xs` is any array of pairs of an optional natural and a string, and `h` says it is admitted,
which for this type is that each natural is within the padding bound and each `some` holds a
value not written as `null`. The conclusion is that decoding the encoding gives `xs` back.
-/
theorem nested_roundTrip (xs : Array (Option Nat × String)) (h : LawfulJson.Valid xs) :
    fromJson? (toJson xs) = .ok xs :=
  LawfulJson.fromJson?_toJson xs h

/--
`some none` is not admitted, since it is written as `null` and reads back as `none`. Were it
admitted, the law would claim a round trip that does not happen.

`LawfulJson.Valid (some (none : Option Nat))` asks of the outer `some` that its payload, `none`,
not be written as `null`; it is, so the predicate is false. This rests on the `Option` instance's
`Valid` and nothing else.
-/
theorem some_none_not_valid : ¬ LawfulJson.Valid (some (none : Option Nat)) :=
  fun h => h.2 rfl

/--
A `Json` value that repeats a name is not admitted by `WireJson`, since the parser refuses it under
the default configuration. Without this the class would promise text that cannot be read.

The value is an object with the name `"a"` twice, and `WireJson.Valid` for `Json` asks that it
hold only canonical numbers and repeat no name. The second fails, so the predicate is false.
-/
theorem repeated_name_not_valid :
    ¬ WireJson.Valid (Json.obj #[("a", .null), ("a", .null)]) := by
  intro h
  have := h.2
  simp [UniqueKeys, uniqueKeys, distinctNames_iff, fieldNames] at this

end Test.Lawful
