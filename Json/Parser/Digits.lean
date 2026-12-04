/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Json.Parser.Soundness
public import Json.Spec.Digits

public section

namespace Json.Parser

variable {s : String}

/-!
The digit limit, tied to the text: the counts the scanner tests are the digits of the token it
took, as `Spec.significandDigits` and `Spec.exponentDigits` count them.
-/

/--
The digit test fails to fire exactly when the count is within every configured limit. The scanner
states the test as a `Bool` on the configuration, and both directions of the characterisation
need it as a bound.

`tooManyDigits cfg n = false` is the scanner's verdict on `n` digits. The right side says `n` is
at most `k` for whatever `k` the configuration sets, and holds outright when none is set, which is
the case in which the test never fires.
-/
theorem tooManyDigits_eq_false {cfg : Config} {n : Nat} :
    tooManyDigits cfg n = false ↔ ∀ k, cfg.maxNumberDigits = some k → n ≤ k := by
  rw [tooManyDigits]
  split
  · next k hk => simp [hk]
  · next hk => simp [hk]

/--
The two counts the scanner tests for a number are the digits of the token it took, before the
exponent marker and after it. This is what lets the digit limit be stated of the text.

`hi`, `hf` and `hx` are the three part scans run one after the other, as `unsignedNumber` runs
them. The conclusion produces the token `tok` taken from `p` to the end of the exponent, and says
its significand has `i.value.2 + f.value.2` digits, integer and fraction together, and its
exponent `x.value.2`. The integer and fraction hold no marker, by `Spec.isDigit_noMarker` and
`Spec.frac_split`, so `Spec.digits_append` passes over them to the exponent, which either took
nothing or begins with the marker.
-/
theorem unsignedNumber_digits {p : s.Pos} {i : Scanned (Nat × Nat) p}
    {f : Consumed (Nat × Nat) i.pos} {x : Consumed (Int × Nat) f.pos}
    (hi : intPart p = .ok i) (hf : fracPart i.pos = .ok f) (hx : expPart f.pos = .ok x) :
    ∃ tok, remaining p = tok ++ remaining x.pos ∧
      Spec.significandDigits tok = i.value.2 + f.value.2 ∧
        Spec.exponentDigits tok = x.value.2 := by
  obtain ⟨ip, hip, hid, hil⟩ := intPart_count hi
  obtain ⟨fp, hfp, hfe, hfc⟩ := Spec.frac_split (fracPart_sound hf)
  have hie : ∀ c ∈ ip, (c == 'e' || c == 'E') = false :=
    fun c hc => Spec.isDigit_noMarker (hid c hc)
  have hic : ip.countP Spec.isDigit = i.value.2 := by rw [List.countP_eq_length.mpr hid, hil]
  obtain ⟨xs, hxs, hxsig, hxexp⟩ : ∃ xs, remaining f.pos = xs ++ remaining x.pos ∧
      Spec.significandDigits xs = 0 ∧ Spec.exponentDigits xs = x.value.2 := by
    rcases expPart_count hx with ⟨hxp, hx0⟩ | ⟨e, xp, hxp, hE, hxc⟩
    · exact ⟨[], by simp [hxp], rfl, by simp [Spec.exponentDigits, hx0]⟩
    · refine ⟨e :: xp, by simpa using hxp, ?_, ?_⟩ <;>
        rcases hE with rfl | rfl <;> simp [Spec.significandDigits, Spec.exponentDigits, hxc]
  obtain ⟨hs₁, he₁⟩ := Spec.digits_append (b := fp ++ xs) hie
  obtain ⟨hs₂, he₂⟩ := Spec.digits_append (b := xs) hfe
  refine ⟨ip ++ (fp ++ xs), by rw [hip, hfp, hxs]; simp, ?_, ?_⟩
  · rw [hs₁, hs₂, hxsig, hic, hfc, Nat.add_zero]
  · rw [he₁, he₂, hxexp]

/--
An unsigned number the scanner accepts has digits within the limit. It is the converse direction
at the level of one token, the sign being dealt with by the caller.

`h` says the scan from `p` succeeded and `hk` that the limit is `k`. The conclusion produces the
token taken and bounds both of its counts by `k`. The scanner refuses unless both of its tests
answer `false`, `tooManyDigits_eq_false` turns those answers into bounds, and
`unsignedNumber_digits` says they bound the token's digits.
-/
private theorem unsignedNumber_fits {cfg : Config} {p : s.Pos} {neg : Bool}
    {res : Scanned Number p} {k : Nat} (h : unsignedNumber cfg p neg = .ok res)
    (hk : cfg.maxNumberDigits = some k) :
    ∃ tok, remaining p = tok ++ remaining res.pos ∧ Spec.significandDigits tok ≤ k ∧
      Spec.exponentDigits tok ≤ k := by
  rw [unsignedNumber] at h
  split at h
  · simp at h
  · next i hi =>
    split at h
    · simp at h
    · next f hf =>
      split at h
      · simp at h
      · next x hx =>
        split at h
        · simp at h
        · next hcond =>
          injection h with h
          subst h
          obtain ⟨tok, htok, hsig, hexp⟩ := unsignedNumber_digits hi hf hx
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hcond
          obtain ⟨h₁, h₂⟩ := hcond
          exact ⟨tok, htok, hsig ▸ tooManyDigits_eq_false.mp h₁ k hk,
            hexp ▸ tooManyDigits_eq_false.mp h₂ k hk⟩

/--
A number the scanner accepts has at most `k` digits in its significand and at most `k` in its
exponent, when the limit is `k`. It is the step of the converse at which the limit is actually
enforced, the rest of the machine only carrying it along.

`h` says the scan from `p` succeeded and `hk` that the configured limit is `k`. The conclusion
produces the token taken, sign included, and bounds both counts. A leading `'-'` adds nothing to
either, by `Spec.digits_minus`, so the unsigned case carries over.
-/
theorem number_fits {cfg : Config} {p : s.Pos} {res : Scanned Number p} {k : Nat}
    (h : number cfg p = .ok res) (hk : cfg.maxNumberDigits = some k) :
    ∃ tok, remaining p = tok ++ remaining res.pos ∧ Spec.significandDigits tok ≤ k ∧
      Spec.exponentDigits tok ≤ k := by
  rw [number] at h
  split at h
  · next q hc =>
    split at h
    · simp at h
    · next r hr =>
      injection h with h
      subst h
      obtain ⟨tok, htok, hsig, hexp⟩ := unsignedNumber_fits hr hk
      obtain ⟨hs, he⟩ := Spec.digits_minus tok
      exact ⟨'-' :: tok, by rw [remaining_step hc, htok]; rfl, hs ▸ hsig, he ▸ hexp⟩
  · exact unsignedNumber_fits h hk
  · simp at h

/-! ## Nothing accepted breaks the limit -/

/--
What the skipper passed over is whitespace, stated for a skip whose result has been taken apart.
The machine's cases name the pieces of each `skipWs` result, so the derivation is needed in that
form.

`h` says skipping from `q` stopped at `w`. The conclusion is a `Ws` derivation from the text at `q`
to the text at `w`. It is `ws_skipWs` with the result rewritten.
-/
private theorem ws_of_skipWs {q w : s.Pos} {u : Unit} {hw : w.remainingBytes ≤ q.remainingBytes}
    (h : skipWs q = ⟨u, w, hw⟩) : Spec.Ws (remaining q) (remaining w) := by
  have hws := ws_skipWs q
  rw [h] at hws
  exact hws

/--
A separator or closing bracket after whitespace is where a number may end. A continuation reads
one of these before anything else, which is how it establishes `Follows` for whatever came before.

`hw : Ws a (c :: u)` reaches the character `c`, and `hc` says it is a comma or a closing bracket.
The conclusion is `Follows a`. It is `Spec.follows_of_token` on the token `c` with nothing after it.
-/
private theorem follows_of_ws_sep {a u : List Char} {c : Char} (hw : Spec.Ws a (c :: u))
    (hc : c = ',' ∨ c = ']' ∨ c = '}') : Spec.Follows a :=
  Spec.follows_of_token (Spec.Token.mk hw Spec.Ws.nil) hc

private def ValueFits (cfg : Config) (k : Nat) (p : s.Pos) : Prop :=
  ∀ (depth : Nat) (stack : List Frame) (j : Json) (rp : s.Pos),
    value cfg p depth stack = .ok (j, rp) → Spec.Follows (remaining rp) →
      Spec.FitsTo k (remaining p) (remaining rp)

private def ContinueFits (cfg : Config) (k : Nat) (p : s.Pos) : Prop :=
  ∀ (v : Json) (depth : Nat) (stack : List Frame) (j : Json) (rp : s.Pos),
    continueWith cfg v p depth stack = .ok (j, rp) → Spec.Follows (remaining rp) →
      Spec.FitsTo k (remaining p) (remaining rp) ∧ Spec.Follows (remaining p)

private def MemberFits (cfg : Config) (k : Nat) (p : s.Pos) : Prop :=
  ∀ (depth : Nat) (fields : Array (String × Json)) (seen : Std.HashSet String)
      (stack : List Frame) (j : Json) (rp : s.Pos),
    member cfg p depth fields seen stack = .ok (j, rp) → Spec.Follows (remaining rp) →
      Spec.FitsTo k (remaining p) (remaining rp)

/--
Every accepting run of the machine keeps its numbers within the digit limit, at any point in the
run and with any stack of frames. It is the converse of completeness at the level of the machine:
where completeness says a run fitting the limit is not refused, this says a run that is not
refused fits.

`hk` says the limit is `k`. `n` bounds the bytes remaining and the induction runs on `n`, every
call being made at a strictly later position. Each conjunct takes a successful run from `p`
stopping at `rp`, together with `Follows (remaining rp)`, and reads the text from `p` down to `rp`
within the limit. `Follows` is needed because `Spec.FitsTo` takes a number only where it ends,
and the end of the last number before `rp` is known to be one only from what follows `rp`;
`ContinueFits` therefore also returns `Follows` at its own start, which is what the number case
consults. The bound cannot empty the claim, any position satisfying it at its own remaining
bytes.
-/
private theorem machine_fits {cfg : Config} {k : Nat} (hk : cfg.maxNumberDigits = some k) :
    ∀ (n : Nat) (p : s.Pos), p.remainingBytes ≤ n →
      ValueFits cfg k p ∧ ContinueFits cfg k p ∧ MemberFits cfg k p := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p hp
    refine ⟨?_, ?_, ?_⟩
    · intro depth stack j rp
      fun_cases value cfg p depth stack with
      | case1 => intro h; simp at h
      | case2 q hc _ r hr hex =>
        intro h hf
        have hlt : r.remainingBytes < n := by have := step?_lt hc; omega
        have hcont := ((ih _ hlt r (Nat.le_refl _)).2.1 .null depth stack j rp h hf).1
        have ht : remaining p = ['n', 'u', 'l', 'l'] ++ remaining r := by
          simp [remaining_step hc, expect?_eq hex]
        rw [ht]
        exact (Spec.fitsTo_plains (by decide)).trans hcont
      | case3 => intro h; simp at h
      | case4 q hc _ r hr hex =>
        intro h hf
        have hlt : r.remainingBytes < n := by have := step?_lt hc; omega
        have hcont := ((ih _ hlt r (Nat.le_refl _)).2.1 (.bool true) depth stack j rp h hf).1
        have ht : remaining p = ['t', 'r', 'u', 'e'] ++ remaining r := by
          simp [remaining_step hc, expect?_eq hex]
        rw [ht]
        exact (Spec.fitsTo_plains (by decide)).trans hcont
      | case5 => intro h; simp at h
      | case6 q hc _ r hr hex =>
        intro h hf
        have hlt : r.remainingBytes < n := by have := step?_lt hc; omega
        have hcont := ((ih _ hlt r (Nat.le_refl _)).2.1 (.bool false) depth stack j rp h hf).1
        have ht : remaining p = ['f', 'a', 'l', 's', 'e'] ++ remaining r := by
          simp [remaining_step hc, expect?_eq hex]
        rw [ht]
        exact (Spec.fitsTo_plains (by decide)).trans hcont
      | case7 => intro h; simp at h
      | case8 => intro h; simp at h
      | case9 q hc text r hr hstr =>
        intro h hf
        have hlt : r.remainingBytes < n := by have := step?_lt hc; omega
        have hcont := ((ih _ hlt r (Nat.le_refl _)).2.1 (.str text) depth stack j rp h hf).1
        exact .str (str_sound hc hstr) hcont
      | case10 => intro h; simp at h
      | case11 q hc _ _ w hw hsw after hb =>
        intro h hf
        have hlt : after.remainingBytes < n := by
          have := step?_lt hc
          have := step?_lt hb
          omega
        have hcont := ((ih _ hlt after (Nat.le_refl _)).2.1 (.arr #[]) depth stack j rp h hf).1
        rw [remaining_step hc]
        refine .plain (by decide) ((Spec.fitsTo_of_ws (ws_of_skipWs hsw)).trans ?_)
        rw [remaining_step hb]
        exact .plain (by decide) hcont
      | case12 q hc _ _ w hw hsw _ =>
        intro h hf
        have hlt : w.remainingBytes < n := by have := step?_lt hc; omega
        have hval := (ih _ hlt w (Nat.le_refl _)).1 (depth + 1) (.arr #[] :: stack) j rp h hf
        rw [remaining_step hc]
        exact .plain (by decide) ((Spec.fitsTo_of_ws (ws_of_skipWs hsw)).trans hval)
      | case13 => intro h; simp at h
      | case14 q hc _ _ w hw hsw after hb =>
        intro h hf
        have hlt : after.remainingBytes < n := by
          have := step?_lt hc
          have := step?_lt hb
          omega
        have hcont := ((ih _ hlt after (Nat.le_refl _)).2.1 (.obj #[]) depth stack j rp h hf).1
        rw [remaining_step hc]
        refine .plain (by decide) ((Spec.fitsTo_of_ws (ws_of_skipWs hsw)).trans ?_)
        rw [remaining_step hb]
        exact .plain (by decide) hcont
      | case15 q hc _ _ w hw hsw _ =>
        intro h hf
        have hlt : w.remainingBytes < n := by have := step?_lt hc; omega
        have hmem := (ih _ hlt w (Nat.le_refl _)).2.2 (depth + 1) #[] ∅ stack j rp h hf
        rw [remaining_step hc]
        exact .plain (by decide) ((Spec.fitsTo_of_ws (ws_of_skipWs hsw)).trans hmem)
      | case16 => intro h; simp at h
      | case17 _ _ _ _ _ _ _ _ hc _ m r hr hnum =>
        intro h hf
        have hlt : r.remainingBytes < n := by omega
        obtain ⟨hcont, hfr⟩ := (ih _ hlt r (Nat.le_refl _)).2.1 (.num m) depth stack j rp h hf
        obtain ⟨tok, htok, hsig, hexp⟩ := number_fits hnum hk
        have hn := number_sound hnum
        rw [htok] at hn ⊢
        exact .num hn hfr hsig hexp hcont
      | case18 => intro h; simp at h
    · intro v depth stack j rp
      fun_cases continueWith cfg v p depth stack with
      | case1 =>
        intro h hf
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2] at hf ⊢
        exact ⟨.nil, hf⟩
      | case2 elems outer _ w hw hsw after hb _ w₂ hw₂ hsw₂ =>
        intro h hf
        have hlt : w₂.remainingBytes < n := by have := step?_lt hb; omega
        have hval :=
          (ih _ hlt w₂ (Nat.le_refl _)).1 depth (.arr (elems.push v) :: outer) j rp h hf
        have hws := ws_of_skipWs hsw
        rw [remaining_step hb] at hws
        refine ⟨(Spec.fitsTo_of_ws hws).trans
          (.plain (by decide) ((Spec.fitsTo_of_ws (ws_of_skipWs hsw₂)).trans hval)), ?_⟩
        exact follows_of_ws_sep hws (by simp)
      | case3 elems outer _ w hw hsw after hb =>
        intro h hf
        have hlt : after.remainingBytes < n := by have := step?_lt hb; omega
        have hcont := ((ih _ hlt after (Nat.le_refl _)).2.1 (.arr (elems.push v)) (depth - 1)
          outer j rp h hf).1
        have hws := ws_of_skipWs hsw
        rw [remaining_step hb] at hws
        exact ⟨(Spec.fitsTo_of_ws hws).trans (.plain (by decide) hcont),
          follows_of_ws_sep hws (by simp)⟩
      | case4 => intro h; simp at h
      | case5 => intro h; simp at h
      | case6 fields seen name outer _ w hw hsw after hb _ w₂ hw₂ hsw₂ =>
        intro h hf
        have hlt : w₂.remainingBytes < n := by have := step?_lt hb; omega
        have hmem := (ih _ hlt w₂ (Nat.le_refl _)).2.2 depth (fields.push (name, v)) seen outer
          j rp h hf
        have hws := ws_of_skipWs hsw
        rw [remaining_step hb] at hws
        refine ⟨(Spec.fitsTo_of_ws hws).trans
          (.plain (by decide) ((Spec.fitsTo_of_ws (ws_of_skipWs hsw₂)).trans hmem)), ?_⟩
        exact follows_of_ws_sep hws (by simp)
      | case7 fields seen name outer _ w hw hsw after hb =>
        intro h hf
        have hlt : after.remainingBytes < n := by have := step?_lt hb; omega
        have hcont := ((ih _ hlt after (Nat.le_refl _)).2.1 (.obj (fields.push (name, v)))
          (depth - 1) outer j rp h hf).1
        have hws := ws_of_skipWs hsw
        rw [remaining_step hb] at hws
        exact ⟨(Spec.fitsTo_of_ws hws).trans (.plain (by decide) hcont),
          follows_of_ws_sep hws (by simp)⟩
      | case8 => intro h; simp at h
      | case9 => intro h; simp at h
    · intro depth fields seen stack j rp
      fun_cases member cfg p depth fields seen stack with
      | case1 => intro h; simp at h
      | case2 => intro h; simp at h
      | case3 q hc name kp hkp hstr _ _ w hw hsw after hb _ w₂ hw₂ hsw₂ =>
        intro h hf
        have hlt : w₂.remainingBytes < n := by
          have := step?_lt hc
          have := step?_lt hb
          omega
        have hval := (ih _ hlt w₂ (Nat.le_refl _)).1 depth
          (.obj fields (seen.insert name) name :: stack) j rp h hf
        have hws := ws_of_skipWs hsw
        rw [remaining_step hb] at hws
        exact .str (str_sound hc hstr) ((Spec.fitsTo_of_ws hws).trans
          (.plain (by decide) ((Spec.fitsTo_of_ws (ws_of_skipWs hsw₂)).trans hval)))
      | case4 => intro h; simp at h
      | case5 => intro h; simp at h
      | case6 => intro h; simp at h
      | case7 => intro h; simp at h

/--
Nothing a parse from `start` accepts has a number over the digit limit. It is the entry point of
the converse, the whole text from `start` being read rather than a run of the machine.

`h` says the parse succeeded and `hk` that the limit is `k`. The conclusion is
`Spec.NumbersFit k (remaining start)`. `parseFrom` skips whitespace, runs the machine with an
empty stack and then requires nothing but whitespace to the end, so the text after the machine
stops is whitespace and ends, which gives `machine_fits` the `Follows` it asks for and closes the
reading.
-/
theorem numbersFit_parseFrom {cfg : Config} {start : s.Pos} {j : Json} {k : Nat}
    (h : parseFrom cfg start = .ok j) (hk : cfg.maxNumberDigits = some k) :
    Spec.NumbersFit k (remaining start) := by
  simp only [parseFrom] at h
  split at h
  · simp at h
  · next j' p hv =>
    split at h
    · next hend =>
      have hnil : Spec.Ws (remaining p) [] := remaining_none hend ▸ ws_skipWs p
      have hfits := (machine_fits hk _ (skipWs start).pos (Nat.le_refl _)).1 0 [] j' p hv
        (Spec.follows_of_ws hnil)
      exact (Spec.fitsTo_of_ws (ws_skipWs start)).trans (hfits.trans (Spec.fitsTo_of_ws hnil))
    · simp at h

/--
Nothing the parser accepts has a number over the digit limit: every number in an accepted text has
at most `k` digits in its significand and at most `k` in its exponent. It is what the limit is
for, a long significand costing time to build, and with `parse_complete_of_fits` it says the
limit refuses exactly the texts it should.

`h` says the parse succeeded and `hk` that the limit is `k`. The conclusion is a claim about the
whole string, so it covers a byte order mark the parser set aside, which is plain and holds no
number. Without the mark the text is read from its start by `numbersFit_parseFrom`; with it, the
mark is one `FitsTo.plain` step in front.
-/
theorem numbersFit_parse {s : String} {cfg : Config} {j : Json} {k : Nat}
    (h : parse s cfg = .ok j) (hk : cfg.maxNumberDigits = some k) :
    Spec.NumbersFit k s.toList := by
  rw [← remaining_startPos]
  cases hc : step? s.startPos with
  | none =>
    simp only [parse, hc] at h
    exact numbersFit_parseFrom h hk
  | some cq =>
    obtain ⟨c, q⟩ := cq
    simp only [parse, hc] at h
    split at h
    · next hbom =>
      have hval : c.toNat = 0xFEFF := by
        simp only [Bool.and_eq_true] at hbom
        exact eq_of_beq hbom.2
      have hbomChar : c = Char.ofNat 0xFEFF := Char.toNat_inj.mp (by rw [hval]; rfl)
      rw [remaining_step hc, hbomChar]
      exact .plain (by decide) (numbersFit_parseFrom h hk)
    · exact numbersFit_parseFrom h hk

/--
Nothing `parseBytes` accepts has a number over the digit limit. It is `numbersFit_parse` with the
decoding step in front, the numbers being in the decoded text.

`h` says the parse succeeded and `hk` that the limit is `k`. The conclusion produces the text the
bytes decoded to and says its numbers fit, since a parse that succeeded decoded them first.
-/
theorem numbersFit_parseBytes {b : ByteArray} {cfg : Config} {j : Json} {k : Nat}
    (h : parseBytes b cfg = .ok j) (hk : cfg.maxNumberDigits = some k) :
    ∃ text, String.fromUTF8? b = some text ∧ Spec.NumbersFit k text.toList := by
  simp only [parseBytes] at h
  split at h
  · next text htext => exact ⟨text, htext, numbersFit_parse h hk⟩
  · simp at h

end Json.Parser
