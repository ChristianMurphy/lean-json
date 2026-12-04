/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Json
import Test.Runner

open Json

namespace Test.DecodeError

/--
An escaped field name never contains a `/`, so in a rendered pointer every `/` is a separator and
a name holding one cannot be read back as two steps. Without this a report of a problem at the
field `"a/b"` would point at the field `b` of the field `a`.

`(Step.escapeName name).toList` is the escaped token as characters, and `'/' ∉` says none of them
is a slash, for every `name`. The fold is taken over the characters of `name`, generalised over the
text built so far: the empty start holds no slash, and each step appends either `~0`, `~1`, or a
character that is not `/`.
-/
theorem escapeName_no_slash (name : String) : '/' ∉ (Step.escapeName name).toList := by
  unfold Step.escapeName
  rw [String.foldl_eq_foldl_toList]
  suffices h : ∀ (l : List Char) (acc : String), '/' ∉ acc.toList →
      '/' ∉ (l.foldl (fun acc c => if c = '~' then acc ++ "~0" else if c = '/' then acc ++ "~1"
        else acc.push c) acc).toList from h _ _ (by simp)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons c rest ih =>
    intro acc h
    apply ih
    by_cases h1 : c = '~'
    · simp [h1, h]
    · by_cases h2 : c = '/'
      · simp [h2, h]
      · simp [h1, h2, h, Ne.symm h2]

def pointers : Array TestCase := #[
  expectEq "the empty path is the empty pointer" (Path.toPointer []) "",
  expectEq "a field and an index" (Path.toPointer [.field "items", .index 1]) "/items/1",
  -- RFC 6901 escapes `~` first, so that the `~1` written for `/` is not itself escaped.
  expectEq "a tilde is escaped apart from a slash" (Path.toPointer [.field "~1/"]) "/~01~1",
  expectEq "an empty name is an empty token" (Path.toPointer [.field "", .field "x"]) "//x"
]

private def badArray (n : Nat) : Json := .arr (Array.replicate n (.str "x"))

private def decodeNats (j : Json) : Except Json.DecodeError (Array Nat) := fromJson? j

/-- Decoding `n` bad elements keeps `kept` problems, and says whether any were dropped. -/
private def caps (name : String) (n kept : Nat) (truncated : Bool) : TestCase where
  name := name
  run :=
    match decodeNats (badArray n) with
    | .ok _ => throw (IO.userError "accepted")
    | .error e =>
      if e.issues.size == kept && e.truncated == truncated then pure ()
      else throw (IO.userError s!"kept {e.issues.size}, truncated {e.truncated}")

def cap : Array TestCase := #[
  caps "exactly the cap is kept whole" Json.DecodeError.maxIssues Json.DecodeError.maxIssues false,
  caps "one past the cap is truncated" (Json.DecodeError.maxIssues + 1)
    Json.DecodeError.maxIssues true,
  caps "a hostile array is held to the cap" 100000 Json.DecodeError.maxIssues true,
  { name := "the kept problems are the first ones, in order"
    run :=
      match decodeNats (badArray 500) with
      | .ok _ => throw (IO.userError "accepted")
      | .error e =>
        let indices := e.issues.toList.map (·.path)
        if indices == (List.range Json.DecodeError.maxIssues).map ([.index ·]) then pure ()
        else throw (IO.userError s!"kept {e}") },
  { name := "a truncated report says so"
    run :=
      match decodeNats (badArray 500) with
      | .ok _ => throw (IO.userError "accepted")
      | .error e =>
        if (toString e).endsWith "; and more" then pure ()
        else throw (IO.userError s!"rendered {e}") }
]

def rendering : Array TestCase := #[
  expect "a problem at the root has no pointer"
    (!(toString (Json.DecodeError.wrongType "a number")).contains '/'),
  { name := "each problem is rendered at its pointer, in order"
    run :=
      match decodeNats (.arr #[.num 1, .str "x", .num (-1)]) with
      | .ok _ => throw (IO.userError "accepted")
      | .error e =>
        let s := toString e
        if s.startsWith "/1: " && (s.splitOn "; /2: ").length == 2 then pure ()
        else throw (IO.userError s!"rendered {s}") }
]

def all : Array TestCase := pointers ++ cap ++ rendering

end Test.DecodeError
