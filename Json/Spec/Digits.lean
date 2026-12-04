/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Json.Spec
public import Json.Spec.Follow
public import Json.Spec.Length
public import Json.Spec.Unambiguity

public section

namespace Json.Spec

/-!
What `maxNumberDigits` bounds, stated of the text rather than of the parser: every number in it
has at most so many digits before its exponent marker and at most so many after.

The claim is about number tokens only. A string may hold any run of digits, so the text is read
token by token, a string being stepped over whole, rather than scanned character by character.
-/

@[expose] def significandDigits : List Char → Nat
  | [] => 0
  | c :: cs =>
    if c == 'e' || c == 'E' then 0 else (if isDigit c then 1 else 0) + significandDigits cs

@[expose] def exponentDigits : List Char → Nat
  | [] => 0
  | c :: cs => if c == 'e' || c == 'E' then cs.countP isDigit else exponentDigits cs

/-- A character that can begin neither a string nor a number. -/
@[expose] def isPlain (c : Char) : Bool := !(c == '"' || c == '-' || isDigit c)

/--
Reading from the first text down to the second, one token at a time, every number has at most `k`
digits in its significand and at most `k` in its exponent. A number is taken whole, up to where
`Follows` says it must end, so its digits cannot be split across two smaller tokens.
-/
inductive FitsTo (k : Nat) : List Char → List Char → Prop where
  | nil {r} : FitsTo k r r
  | plain {c s r} : isPlain c = true → FitsTo k s r → FitsTo k (c :: s) r
  | str {s v t r} : Str s v t → FitsTo k t r → FitsTo k s r
  | num {tok n t r} : Num (tok ++ t) n t → Follows t → significandDigits tok ≤ k →
      exponentDigits tok ≤ k → FitsTo k t r → FitsTo k (tok ++ t) r

/-- Every number in the text has at most `k` digits in its significand and in its exponent. -/
@[expose] def NumbersFit (k : Nat) (s : List Char) : Prop := FitsTo k s []

/--
Characters before an exponent marker add their digits to the significand and leave the exponent as
it was. Every part of a number token but the exponent is such a stretch, so this is how the count
is taken a part at a time.

`h` says no character of `a` is `'e'` or `'E'`. The conclusion is a pair of equations for the token
`a ++ b`: its significand has `a`'s digits added to `b`'s, and its exponent is `b`'s. The induction
is on `a`, each character falling into the branch of both definitions that does not stop.
-/
theorem digits_append {a b : List Char} (h : ∀ c ∈ a, (c == 'e' || c == 'E') = false) :
    significandDigits (a ++ b) = a.countP isDigit + significandDigits b ∧
      exponentDigits (a ++ b) = exponentDigits b := by
  induction a with
  | nil => simp
  | cons c cs ih =>
    have hc := h c (by simp)
    obtain ⟨ih₁, ih₂⟩ := ih fun d hd => h d (by simp [hd])
    simp only [List.cons_append, significandDigits, exponentDigits, hc, ih₁, ih₂,
      List.countP_cons]
    cases isDigit c <;> simp <;> omega

/--
A digit is not an exponent marker. The significand's digits are those before the marker, so a run
of digits can never be where the significand stops.

`h : isDigit c = true` puts `c` between `'0'` and `'9'`, and the conclusion says `c` is neither
`'e'` nor `'E'`. Each of those two lies outside that range, which `isDigit` then refutes.
-/
theorem isDigit_noMarker {c : Char} (h : isDigit c = true) : (c == 'e' || c == 'E') = false := by
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  constructor <;> intro he <;> subst he <;> simp [isDigit] at h

/--
A minus sign is neither a digit nor an exponent marker, so it adds nothing to either count. The
digit limit is a claim about digits, and a negative number must not count one more than its
magnitude.

The conclusion is a pair of equations dropping a leading `'-'` from each count. It is
`digits_append` at the one-character prefix.
-/
theorem digits_minus (tok : List Char) :
    significandDigits ('-' :: tok) = significandDigits tok ∧
      exponentDigits ('-' :: tok) = exponentDigits tok := by
  simp [significandDigits, exponentDigits, isDigit]

/--
A run of digits is all digits, and as long as its count. `Digits` records the count as a number,
and the digit limit is a claim about characters, so the two have to be tied together.

`h : Digits l v n r` is a derivation of a run from `l` leaving `r`. The conclusion produces the
run `pre` itself, with `l = pre ++ r`, every character of it a digit, and `n` its length. The
induction is on `h`, `last` being a run of one and `cons` lengthening one by a character.
-/
theorem digits_split {l : List Char} {v n : Nat} {r : List Char} (h : Digits l v n r) :
    ∃ pre, l = pre ++ r ∧ (∀ c ∈ pre, isDigit c = true) ∧ pre.length = n := by
  induction h with
  | last hc => exact ⟨[_], rfl, by simpa using hc, rfl⟩
  | cons hc _ ih =>
    obtain ⟨pre, rfl, hd, hn⟩ := ih
    refine ⟨_ :: pre, rfl, fun d hd' => ?_, by simp [hn]⟩
    rcases List.mem_cons.mp hd' with rfl | hd'
    · exact hc
    · exact hd d hd'

/--
A fraction has no exponent marker, and its digit count is the number of digits among the
characters it took. The digit limit counts a significand as integer and fraction together, and
this supplies the fraction's share.

`h : Frac l f n r` is a fraction derivation. The conclusion produces the characters it took,
`pre`, with `l = pre ++ r`, none of them `'e'` or `'E'`, and `n` digits among them. An absent
fraction takes nothing and counts zero; a present one is `'.'` followed by a run, which
`digits_split` describes.
-/
theorem frac_split {l : List Char} {f n : Nat} {r : List Char} (h : Frac l f n r) :
    ∃ pre, l = pre ++ r ∧ (∀ c ∈ pre, (c == 'e' || c == 'E') = false) ∧
      pre.countP isDigit = n := by
  cases h with
  | absent => exact ⟨[], rfl, by simp, rfl⟩
  | present hd =>
    obtain ⟨pre, rfl, hall, hn⟩ := digits_split hd
    refine ⟨'.' :: pre, rfl, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · decide
      · exact isDigit_noMarker (hall c hc)
    · rw [List.countP_cons, List.countP_eq_length.mpr hall, hn]
      simp [isDigit]

/--
Two stretches of text that each keep their numbers within the limit make one that does. The
machine is reasoned about a step at a time, and this is what joins the steps back up.

`h₁ : FitsTo k a b` reads `a` down to `b` and `h₂ : FitsTo k b c` reads on from `b` to `c`. The
conclusion `FitsTo k a c` is the whole stretch. The induction is on `h₁`, each of its steps being
put in front of `h₂` unchanged.
-/
theorem FitsTo.trans {k : Nat} {a b c : List Char} (h₁ : FitsTo k a b) (h₂ : FitsTo k b c) :
    FitsTo k a c := by
  induction h₁ with
  | nil => exact h₂
  | plain hc _ ih => exact .plain hc (ih h₂)
  | str hs _ ih => exact .str hs (ih h₂)
  | num hn hf hsig hexp _ ih => exact .num hn hf hsig hexp (ih h₂)

/--
Whitespace is plain. Every structural character in the grammar is surrounded by it, so it is the
step taken most often when reading text token by token.

`h : isWs c = true` says `c` is one of the four whitespace characters, and the conclusion says it
can begin neither a string nor a number. `eq_of_isWs` names the four, and each is checked.
-/
theorem isPlain_of_isWs {c : Char} (h : isWs c = true) : isPlain c = true := by
  rcases eq_of_isWs h with rfl | rfl | rfl | rfl <;> decide

/--
A run of whitespace holds no number, so it is within any limit. This is how the reading crosses
the space between tokens.

`h : Ws a b` says `a` is whitespace down to `b`, and the conclusion `FitsTo k a b` holds for every
`k`. Each character of the run is one `FitsTo.plain` step, by `isPlain_of_isWs`.
-/
theorem fitsTo_of_ws {k : Nat} {a b : List Char} (h : Ws a b) : FitsTo k a b := by
  induction h with
  | nil => exact .nil
  | cons hc _ ih => exact .plain (isPlain_of_isWs hc) ih

/--
A stretch of plain characters holds no number, so it is within any limit. The literals `null`,
`true` and `false` and the structural characters are crossed this way.

`h` says every character of `pre` is plain, and the conclusion reads `pre ++ r` down to `r`. The
induction is on `pre`, one `FitsTo.plain` step per character.
-/
theorem fitsTo_plains {k : Nat} {pre r : List Char} (h : ∀ c ∈ pre, isPlain c = true) :
    FitsTo k (pre ++ r) r := by
  induction pre with
  | nil => exact .nil
  | cons c cs ih =>
    exact .plain (h c (by simp)) (ih fun d hd => h d (by simp [hd]))

/--
Reading on past a plain character keeps the limit. A reading of a text that begins with one can
only have stepped over it, so what remains is read the same way.

`h : NumbersFit k (c :: s)` and `hc : isPlain c = true`; the conclusion is `NumbersFit k s`. A
string would begin with `'"'` and a number with `'-'` or a digit, by `str_head` and `num_head`,
and a plain character is neither, which leaves the `plain` step.
-/
theorem NumbersFit.of_plain {k : Nat} {c : Char} {s : List Char} (h : NumbersFit k (c :: s))
    (hc : isPlain c = true) : NumbersFit k s := by
  unfold NumbersFit at h ⊢
  generalize hl : c :: s = l at h
  cases h with
  | nil => simp at hl
  | plain _ h' =>
    injection hl with h₁ h₂
    subst h₁ h₂
    exact h'
  | str hs _ =>
    obtain ⟨u, rfl⟩ := str_head hs
    injection hl with h₁
    subst h₁
    simp [isPlain] at hc
  | num hn _ _ _ _ =>
    obtain ⟨d, u, hdu, hd⟩ := num_head hn
    rw [← hl] at hdu
    injection hdu with h₁
    subst h₁
    rcases hd with rfl | hd <;> simp_all [isPlain]

/--
Reading on past a stretch of plain characters keeps the limit. It is `NumbersFit.of_plain` once
per character, the form the literals and structural characters need.

`h : NumbersFit k (pre ++ s)` and `hp` says every character of `pre` is plain. The conclusion is
`NumbersFit k s`. The induction is on `pre`.
-/
theorem NumbersFit.of_plains {k : Nat} {pre s : List Char} (h : NumbersFit k (pre ++ s))
    (hp : ∀ c ∈ pre, isPlain c = true) : NumbersFit k s := by
  induction pre with
  | nil => exact h
  | cons c cs ih =>
    exact ih (NumbersFit.of_plain h (hp c (by simp))) fun d hd => hp d (by simp [hd])

/--
Reading on past whitespace keeps the limit. The scanner skips whitespace wherever the grammar
allows it, so this is needed between almost every pair of tokens.

`hw : Ws a b` and `h : NumbersFit k a`; the conclusion is `NumbersFit k b`. Each whitespace
character is plain, by `isPlain_of_isWs`, so it is `NumbersFit.of_plain` along the run.
-/
theorem NumbersFit.of_ws {k : Nat} {a b : List Char} (hw : Ws a b) (h : NumbersFit k a) :
    NumbersFit k b := by
  induction hw with
  | nil => exact h
  | cons hc _ ih => exact ih (NumbersFit.of_plain h (isPlain_of_isWs hc))

/--
Reading on past a string keeps the limit. The digits a string holds are characters, not a number,
and this is where the reading steps over them.

`h : NumbersFit k s` and `hs : Str s v t`; the conclusion is `NumbersFit k t`. The text begins
with `'"'`, so the reading's first step was a string, and `str_unique` says it stopped where `hs`
does. A plain character or a number cannot begin with `'"'`, by `num_head`.
-/
theorem NumbersFit.of_str {k : Nat} {s : List Char} {v : String} {t : List Char}
    (h : NumbersFit k s) (hs : Str s v t) : NumbersFit k t := by
  obtain ⟨u, rfl⟩ := str_head hs
  unfold NumbersFit at h ⊢
  generalize hl : '"' :: u = l at h
  cases h with
  | nil => simp at hl
  | plain hc _ =>
    injection hl with h₁
    subst h₁
    simp [isPlain] at hc
  | str hs' h' =>
    subst hl
    obtain ⟨-, rfl⟩ := str_unique hs hs'
    exact h'
  | num hn _ _ _ _ =>
    obtain ⟨d, w, hdw, hd⟩ := num_head hn
    rw [← hl] at hdw
    injection hdw with h₁
    subst h₁
    rcases hd with hd | hd
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)

/--
A number within a text whose numbers fit has digits within the limit, and reading on past it keeps
the limit. It is what the parser's digit test consults when it meets a number.

`h : NumbersFit k s`, `hn : Num s n t` and `hf : Follows t`. The first conjunct reads on from `t`,
and the second bounds the digits of every `tok` with `s = tok ++ t`, which is to say of the
characters the number took. The text begins with `'-'` or a digit, so the reading's first step was
a number, and `num_unique`, which needs `Follows` on both sides, says it stopped at `t`; the two
tokens are then equal by cancelling `t`. Without `hf` a number could be read as a shorter prefix of
itself, and the digit counts would say nothing about the token the parser actually takes.
-/
theorem NumbersFit.of_num {k : Nat} {s : List Char} {n : Number} {t : List Char}
    (h : NumbersFit k s) (hn : Num s n t) (hf : Follows t) :
    NumbersFit k t ∧
      ∀ tok, s = tok ++ t → significandDigits tok ≤ k ∧ exponentDigits tok ≤ k := by
  obtain ⟨d, w, hdw, hd⟩ := num_head hn
  unfold NumbersFit at h ⊢
  generalize hl : s = l at h
  cases h with
  | nil =>
    rw [hl] at hdw
    simp at hdw
  | plain hc _ =>
    rw [hl] at hdw
    injection hdw with h₁
    subst h₁
    rcases hd with rfl | hd <;> simp_all [isPlain]
  | str hs _ =>
    obtain ⟨u, rfl⟩ := str_head hs
    rw [hl] at hdw
    injection hdw with h₁
    subst h₁
    rcases hd with hd | hd
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
  | num hn' hf' hsig hexp h' =>
    subst hl
    obtain ⟨-, rfl⟩ := num_unique hn hn' hf hf'
    refine ⟨h', fun tok htok => ?_⟩
    obtain rfl := List.append_cancel_right htok
    exact ⟨hsig, hexp⟩

end Json.Spec
