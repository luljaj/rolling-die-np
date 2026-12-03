import DiceReduction.Printer
import DiceReduction.Encoding

namespace DiceReduction.BoardBit

open DiceReduction
open DiceReduction.Strip
open DiceReduction.Printer
open DiceReduction.Encoding

/-!
# Self-delimiting unary encodings for Strip Events, Gate Programs, and Board Printing

This module defines self-delimiting binary encodings and exact canonical decoders
for:
1. Board-printer programs `(w : Nat, gs : List Gate)` (`encodeProgram` / `decodeProgram`),
2. Strip-compiler event words `es : List Event` (`encodeEvents` / `decodeEvents`),
3. Total bit-level specifications with clean malformed-input conventions (`[]`):
   - `boardPrintBits`: prints `Encoding.input (Printer.render w wp gs)` on valid
     programs and `[]` on malformed inputs,
   - `stripCompileBits`: compiles valid event words via `Strip.compile` to
     `encodeProgram w gs` and outputs `[]` on malformed or rejected inputs,
   - `eventsToBoardBits`: the composition `boardPrintBits ∘ stripCompileBits`,
     which agrees with `(Printer.compileBoard es).map Encoding.input` on every
     encoded event word.

It also establishes the row-streaming decomposition of `(Printer.render w wp gs).digits`
into header rows, per-gate band rows, and the bottom background row.
-/

/-! ## Unary helper lemmas -/

theorem readUnary_length_lt {bs : Bits} {n : Nat} {rest : Bits}
    (h : readUnary bs = some (n, rest)) : rest.length < bs.length := by
  induction bs generalizing n rest with
  | nil => simp [readUnary] at h
  | cons b tail ih =>
      cases b with
      | false =>
          simp [readUnary] at h
          rcases h with ⟨_, rfl⟩
          simp
      | true =>
          simp [readUnary] at h
          cases hr : readUnary tail with
          | none => simp [hr] at h
          | some pair =>
              rcases pair with ⟨m, r⟩
              simp [hr] at h
              obtain ⟨_, ⟨rfl, rfl⟩, _⟩ := h
              have := ih hr
              simp; omega

theorem unary_length (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

@[simp] theorem numbers_nil : numbers [] = [] := rfl

@[simp] theorem numbers_cons (a : Nat) (as : List Nat) :
    numbers (a :: as) = unary a ++ numbers as := rfl

@[simp] theorem numbers_append (a b : List Nat) :
    numbers (a ++ b) = numbers a ++ numbers b := by
  simp [numbers, List.flatMap_append]

theorem readBoard_nil : readBoard [] = none := rfl

theorem not_language_nil : ¬ Encoding.language [] := by
  rintro ⟨b, hb, _⟩
  simp [readBoard_nil] at hb

/-! ## Gate and Board-Program Encoding -/

def encodeGate : Gate → Bits
  | .rigid a => false :: unary a
  | .switch a => true :: unary a

def encodeGates (gs : List Gate) : Bits :=
  gs.flatMap fun g => true :: encodeGate g

/-- Self-delimiting encoding of a board-printer input `(w, gs)`:
`unary w`, followed by `true`-prefixed gates, terminated by `false`. -/
def encodeProgram (w : Nat) (gs : List Gate) : Bits :=
  unary w ++ encodeGates gs ++ [false]

@[simp] theorem encodeGates_nil : encodeGates [] = [] := rfl

@[simp] theorem encodeGates_cons (g : Gate) (gs : List Gate) :
    encodeGates (g :: gs) = true :: encodeGate g ++ encodeGates gs := rfl

@[simp] theorem encodeGates_append (a b : List Gate) :
    encodeGates (a ++ b) = encodeGates a ++ encodeGates b := by
  simp [encodeGates, List.flatMap_append]

def decodeGate : Bits → Option (Gate × Bits)
  | [] => none
  | false :: rest => (readUnary rest).map fun (a, tail) => (.rigid a, tail)
  | true :: rest => (readUnary rest).map fun (a, tail) => (.switch a, tail)

@[simp] theorem decodeGate_append (g : Gate) (tail : Bits) :
    decodeGate (encodeGate g ++ tail) = some (g, tail) := by
  cases g <;> simp [encodeGate, decodeGate, List.append_assoc]

theorem decodeGate_length_lt {bs : Bits} {g : Gate} {rest : Bits}
    (h : decodeGate bs = some (g, rest)) : rest.length < bs.length := by
  cases bs with
  | nil => simp [decodeGate] at h
  | cons b tail =>
      cases b with
      | false =>
          cases hr : readUnary tail with
          | none => simp [decodeGate, hr] at h
          | some p =>
              rcases p with ⟨a, r⟩
              simp [decodeGate, hr] at h
              rcases h with ⟨_, rfl⟩
              have := readUnary_length_lt hr
              simp; omega
      | true =>
          cases hr : readUnary tail with
          | none => simp [decodeGate, hr] at h
          | some p =>
              rcases p with ⟨a, r⟩
              simp [decodeGate, hr] at h
              rcases h with ⟨_, rfl⟩
              have := readUnary_length_lt hr
              simp; omega

theorem decodeGate_canonical {bs : Bits} {g : Gate} {rest : Bits}
    (h : decodeGate bs = some (g, rest)) : bs = encodeGate g ++ rest := by
  cases bs with
  | nil => simp [decodeGate] at h
  | cons b tail =>
      cases b with
      | false =>
          cases hr : readUnary tail with
          | none => simp [decodeGate, hr] at h
          | some p =>
              rcases p with ⟨a, r⟩
              simp [decodeGate, hr] at h
              rcases h with ⟨rfl, rfl⟩
              simp [encodeGate, readUnary_sound hr]
      | true =>
          cases hr : readUnary tail with
          | none => simp [decodeGate, hr] at h
          | some p =>
              rcases p with ⟨a, r⟩
              simp [decodeGate, hr] at h
              rcases h with ⟨rfl, rfl⟩
              simp [encodeGate, readUnary_sound hr]

def decodeGatesAux : Nat → Bits → Option (List Gate × Bits)
  | 0, _ => none
  | fuel + 1, bs =>
      match bs with
      | [] => none
      | false :: rest => some ([], rest)
      | true :: rest =>
          match decodeGate rest with
          | none => none
          | some (g, rem) =>
              match decodeGatesAux fuel rem with
              | none => none
              | some (gs, tail) => some (g :: gs, tail)

def decodeGates (bs : Bits) : Option (List Gate × Bits) :=
  decodeGatesAux (bs.length + 1) bs

theorem decodeGatesAux_append (gs : List Gate) (tail : Bits) {fuel : Nat}
    (hfuel : gs.length + 1 ≤ fuel) :
    decodeGatesAux fuel (encodeGates gs ++ false :: tail) = some (gs, tail) := by
  induction gs generalizing fuel with
  | nil =>
      cases fuel with
      | zero => omega
      | succ fuel => simp [encodeGates, decodeGatesAux]
  | cons g gs ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp only [encodeGates_cons, List.cons_append, List.append_assoc,
            decodeGatesAux, decodeGate_append]
          have hrec := ih (fuel := fuel) (by simp at hfuel; omega)
          simp [hrec]

private theorem encodeGates_ge_len (gs : List Gate) : gs.length ≤ (encodeGates gs).length := by
  induction gs with
  | nil => simp [encodeGates]
  | cons g gs ih =>
      simp only [encodeGates_cons, List.cons_append, List.length_cons, List.length_append]
      omega

@[simp] theorem decodeGates_append (gs : List Gate) (tail : Bits) :
    decodeGates (encodeGates gs ++ false :: tail) = some (gs, tail) := by
  apply decodeGatesAux_append
  have := encodeGates_ge_len gs
  simp; omega

theorem decodeGatesAux_canonical {fuel : Nat} {bs : Bits} {gs : List Gate} {rest : Bits}
    (h : decodeGatesAux fuel bs = some (gs, rest)) :
    bs = encodeGates gs ++ false :: rest := by
  induction fuel generalizing bs gs rest with
  | zero => simp [decodeGatesAux] at h
  | succ fuel ih =>
      cases bs with
      | nil => simp [decodeGatesAux] at h
      | cons b tail =>
          cases b with
          | false =>
              simp [decodeGatesAux] at h
              rcases h with ⟨rfl, rfl⟩
              rfl
          | true =>
              simp [decodeGatesAux] at h
              cases hg : decodeGate tail with
              | none => simp [hg] at h
              | some p =>
                  rcases p with ⟨g, rem⟩
                  simp [hg] at h
                  cases hrec : decodeGatesAux fuel rem with
                  | none => simp [hrec] at h
                  | some p2 =>
                      rcases p2 with ⟨more, tail2⟩
                      simp [hrec] at h
                      rcases h with ⟨rfl, rfl⟩
                      rw [decodeGate_canonical hg, ih hrec]
                      simp [encodeGates, List.append_assoc]

theorem decodeGates_canonical {bs : Bits} {gs : List Gate} {rest : Bits}
    (h : decodeGates bs = some (gs, rest)) :
    bs = encodeGates gs ++ false :: rest :=
  decodeGatesAux_canonical h

/-- Decode a self-delimiting board-printer program. Requires `0 < w` and no trailing bits. -/
def decodeProgram (bs : Bits) : Option (Nat × List Gate) := do
  let (w, rest) ← readUnary bs
  let (gs, rem) ← decodeGates rest
  if 0 < w ∧ rem = [] then pure (w, gs) else none

@[simp] theorem decodeProgram_encodeProgram {w : Nat} (wp : 0 < w) (gs : List Gate) :
    decodeProgram (encodeProgram w gs) = some (w, gs) := by
  have h := decodeGates_append gs []
  simp [encodeProgram, decodeProgram, List.append_assoc, h, wp]

theorem decodeProgram_sound {bs : Bits} {w : Nat} {gs : List Gate}
    (h : decodeProgram bs = some (w, gs)) :
    0 < w ∧ bs = encodeProgram w gs := by
  unfold decodeProgram at h
  cases hr : readUnary bs with
  | none => simp [hr] at h
  | some p1 =>
      rcases p1 with ⟨w', rest⟩
      simp [hr] at h
      cases hg : decodeGates rest with
      | none => simp [hg] at h
      | some p2 =>
          rcases p2 with ⟨gs', rem⟩
          simp [hg] at h
          rcases h with ⟨⟨hw, rfl⟩, rfl, rfl⟩
          refine ⟨hw, ?_⟩
          rw [readUnary_sound hr, decodeGates_canonical hg]
          simp [encodeProgram, List.append_assoc]

theorem decodeProgram_nil : decodeProgram [] = none := rfl

/-! ## Event Word Encoding -/

def encodeEvent : Event → Bits
  | .birth i => false :: false :: unary i
  | .death i => false :: true :: unary i
  | .switch i => true :: false :: unary i

def encodeEventList (es : List Event) : Bits :=
  es.flatMap fun e => true :: encodeEvent e

/-- Self-delimiting encoding of a strip event word `es : List Event`. -/
def encodeEvents (es : List Event) : Bits :=
  encodeEventList es ++ [false]

@[simp] theorem encodeEventList_nil : encodeEventList [] = [] := rfl

@[simp] theorem encodeEventList_cons (e : Event) (es : List Event) :
    encodeEventList (e :: es) = true :: encodeEvent e ++ encodeEventList es := rfl

@[simp] theorem encodeEventList_append (a b : List Event) :
    encodeEventList (a ++ b) = encodeEventList a ++ encodeEventList b := by
  simp [encodeEventList, List.flatMap_append]

def decodeEvent : Bits → Option (Event × Bits)
  | false :: false :: rest => (readUnary rest).map fun (i, tail) => (.birth i, tail)
  | false :: true :: rest => (readUnary rest).map fun (i, tail) => (.death i, tail)
  | true :: false :: rest => (readUnary rest).map fun (i, tail) => (.switch i, tail)
  | _ => none

@[simp] theorem decodeEvent_append (e : Event) (tail : Bits) :
    decodeEvent (encodeEvent e ++ tail) = some (e, tail) := by
  cases e <;> simp [encodeEvent, decodeEvent, List.append_assoc]

theorem decodeEvent_canonical {bs : Bits} {e : Event} {rest : Bits}
    (h : decodeEvent bs = some (e, rest)) : bs = encodeEvent e ++ rest := by
  cases bs with
  | nil => simp [decodeEvent] at h
  | cons b1 t1 =>
      cases t1 with
      | nil => cases b1 <;> simp [decodeEvent] at h
      | cons b2 t2 =>
          cases b1 <;> cases b2 <;> simp [decodeEvent] at h
          · rcases h with ⟨i, hr, rfl⟩
            simp [encodeEvent, readUnary_sound hr]
          · rcases h with ⟨i, hr, rfl⟩
            simp [encodeEvent, readUnary_sound hr]
          · rcases h with ⟨i, hr, rfl⟩
            simp [encodeEvent, readUnary_sound hr]

def decodeEventsAux : Nat → Bits → Option (List Event × Bits)
  | 0, _ => none
  | fuel + 1, bs =>
      match bs with
      | [] => none
      | false :: rest => some ([], rest)
      | true :: rest =>
          match decodeEvent rest with
          | none => none
          | some (e, rem) =>
              match decodeEventsAux fuel rem with
              | none => none
              | some (es, tail) => some (e :: es, tail)

def decodeEventList (bs : Bits) : Option (List Event × Bits) :=
  decodeEventsAux (bs.length + 1) bs

theorem decodeEventsAux_append (es : List Event) (tail : Bits) {fuel : Nat}
    (hfuel : es.length + 1 ≤ fuel) :
    decodeEventsAux fuel (encodeEventList es ++ false :: tail) = some (es, tail) := by
  induction es generalizing fuel with
  | nil =>
      cases fuel with
      | zero => omega
      | succ fuel => simp [encodeEventList, decodeEventsAux]
  | cons e es ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp only [encodeEventList_cons, List.cons_append, List.append_assoc,
            decodeEventsAux, decodeEvent_append]
          have hrec := ih (fuel := fuel) (by simp at hfuel; omega)
          simp [hrec]

private theorem encodeEventList_ge_len (es : List Event) :
    es.length ≤ (encodeEventList es).length := by
  induction es with
  | nil => simp [encodeEventList]
  | cons e es ih =>
      simp only [encodeEventList_cons, List.cons_append, List.length_cons, List.length_append]
      omega

@[simp] theorem decodeEventList_append (es : List Event) (tail : Bits) :
    decodeEventList (encodeEventList es ++ false :: tail) = some (es, tail) := by
  apply decodeEventsAux_append
  have := encodeEventList_ge_len es
  simp; omega

theorem decodeEventsAux_canonical {fuel : Nat} {bs : Bits} {es : List Event} {rest : Bits}
    (h : decodeEventsAux fuel bs = some (es, rest)) :
    bs = encodeEventList es ++ false :: rest := by
  induction fuel generalizing bs es rest with
  | zero => simp [decodeEventsAux] at h
  | succ fuel ih =>
      cases bs with
      | nil => simp [decodeEventsAux] at h
      | cons b tail =>
          cases b with
          | false =>
              simp [decodeEventsAux] at h
              rcases h with ⟨rfl, rfl⟩
              rfl
          | true =>
              simp [decodeEventsAux] at h
              cases he : decodeEvent tail with
              | none => simp [he] at h
              | some p =>
                  rcases p with ⟨e, rem⟩
                  simp [he] at h
                  cases hrec : decodeEventsAux fuel rem with
                  | none => simp [hrec] at h
                  | some p2 =>
                      rcases p2 with ⟨more, tail2⟩
                      simp [hrec] at h
                      rcases h with ⟨rfl, rfl⟩
                      rw [decodeEvent_canonical he, ih hrec]
                      simp [encodeEventList, List.append_assoc]

theorem decodeEventList_canonical {bs : Bits} {es : List Event} {rest : Bits}
    (h : decodeEventList bs = some (es, rest)) :
    bs = encodeEventList es ++ false :: rest :=
  decodeEventsAux_canonical h

/-- Decode a self-delimiting strip event word. Requires no trailing bits. -/
def decodeEvents (bs : Bits) : Option (List Event) := do
  let (es, rem) ← decodeEventList bs
  if rem = [] then pure es else none

@[simp] theorem decodeEvents_encodeEvents (es : List Event) :
    decodeEvents (encodeEvents es) = some es := by
  have h := decodeEventList_append es []
  simp [encodeEvents, decodeEvents, h]

theorem decodeEvents_canonical {bs : Bits} {es : List Event}
    (h : decodeEvents bs = some es) : bs = encodeEvents es := by
  unfold decodeEvents at h
  cases hl : decodeEventList bs with
  | none => simp [hl] at h
  | some p =>
      rcases p with ⟨es', rem⟩
      simp [hl] at h
      rcases h with ⟨rfl, rfl⟩
      exact decodeEventList_canonical hl

/-! ## Total Bit-Level Specifications with Malformed-Input Convention (`[]`) -/

/-- Total board-printer bit function: outputs `Encoding.input (Printer.render w wp gs)`
on valid encoded programs and `[]` (rejected by `Encoding.readBoard`) on malformed inputs. -/
def boardPrintBits (x : Bits) : Bits :=
  match decodeProgram x with
  | none => []
  | some (w, gs) =>
      if h : 0 < w then Encoding.input (Printer.render w h gs) else []

theorem boardPrintBits_encodeProgram {w : Nat} (wp : 0 < w) (gs : List Gate) :
    boardPrintBits (encodeProgram w gs) = Encoding.input (Printer.render w wp gs) := by
  simp [boardPrintBits, wp]

theorem boardPrintBits_malformed {x : Bits} (h : decodeProgram x = none) :
    boardPrintBits x = [] := by
  simp [boardPrintBits, h]

theorem boardPrintBits_nil : boardPrintBits [] = [] := by
  simp [boardPrintBits, decodeProgram_nil]

/-- Total strip-compiler bit function: outputs `encodeProgram w gs` whenever
`decodeEvents x = some es` and `Strip.compile es = some (w, gs)`, and `[]` otherwise. -/
def stripCompileBits (x : Bits) : Bits :=
  match decodeEvents x with
  | none => []
  | some es =>
      match Strip.compile es with
      | none => []
      | some (w, gs) => encodeProgram w gs

theorem stripCompileBits_encodeEvents_some {es : List Event} {w : Nat} {gs : List Gate}
    (h : Strip.compile es = some (w, gs)) :
    stripCompileBits (encodeEvents es) = encodeProgram w gs := by
  simp [stripCompileBits, h]

theorem stripCompileBits_encodeEvents_none {es : List Event}
    (h : Strip.compile es = none) :
    stripCompileBits (encodeEvents es) = [] := by
  simp [stripCompileBits, h]

theorem stripCompileBits_malformed {x : Bits} (h : decodeEvents x = none) :
    stripCompileBits x = [] := by
  simp [stripCompileBits, h]

/-- Combined event-word to encoded-board bit function. -/
def eventsToBoardBits (x : Bits) : Bits :=
  boardPrintBits (stripCompileBits x)

theorem eventsToBoardBits_compileBoard_some {es : List Event} {b : Board}
    (h : Printer.compileBoard es = some b) :
    eventsToBoardBits (encodeEvents es) = Encoding.input b := by
  unfold Printer.compileBoard at h
  cases hc : Strip.compile es with
  | none => simp [hc] at h
  | some pair =>
      rcases pair with ⟨w, gs⟩
      simp [hc] at h
      rcases h with ⟨hw, rfl⟩
      simp [eventsToBoardBits, stripCompileBits_encodeEvents_some hc,
        boardPrintBits_encodeProgram hw gs]

theorem eventsToBoardBits_compileBoard_none {es : List Event}
    (h : Printer.compileBoard es = none) :
    eventsToBoardBits (encodeEvents es) = [] := by
  unfold Printer.compileBoard at h
  cases hc : Strip.compile es with
  | none =>
      simp [eventsToBoardBits, stripCompileBits_encodeEvents_none hc, boardPrintBits_nil]
  | some pair =>
      rcases pair with ⟨w, gs⟩
      obtain ⟨h6, _, _⟩ := Strip.compile_size hc
      have hw : 0 < w := by omega
      simp [hc, hw] at h

theorem eventsToBoardBits_malformed {x : Bits} (h : decodeEvents x = none) :
    eventsToBoardBits x = [] := by
  simp [eventsToBoardBits, stripCompileBits_malformed h, boardPrintBits_nil]

/-! ## Row-Streaming Decomposition of `Printer.render` -/

def rowDigits (w : Nat) (f : Nat → Digit) : List Nat :=
  (List.range w).map fun x => (f x).val

def rowsDigits (h w : Nat) (f : Nat → Nat → Digit) : List Nat :=
  (List.range h).flatMap fun y => rowDigits w (f y)

def headerCell (y x : Nat) : Digit :=
  if h : y < 10 ∧ x < 6 then frameDigit ⟨y, h.1⟩ ⟨x, h.2⟩ else bg y x

def headerDigits (w : Nat) : List Nat :=
  rowsDigits 12 w headerCell

def bandDigits (w : Nat) (g : Gate) : List Nat :=
  rowsDigits (span g) w (bandDigit w g)

def gatesDigits (w : Nat) (gs : List Gate) : List Nat :=
  gs.flatMap (bandDigits w)

def bottomDigits (w : Nat) : List Nat :=
  rowDigits w (bg 0)

theorem rowDigits_length (w : Nat) (f : Nat → Digit) :
    (rowDigits w f).length = w := by
  simp [rowDigits]

theorem rowsDigits_length (h w : Nat) (f : Nat → Nat → Digit) :
    (rowsDigits h w f).length = h * w := by
  induction h with
  | zero => simp [rowsDigits]
  | succ h ih =>
      simp only [rowsDigits, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_append, rowDigits_length] at ih ⊢
      rw [ih, Nat.succ_mul]

private theorem rowsDigits_getElem (h w : Nat) (f : Nat → Nat → Digit)
    {i : Nat} (hi : i < (rowsDigits h w f).length) :
    (rowsDigits h w f)[i] = (f (i / w) (i % w)).val := by
  induction h generalizing i with
  | zero => simp [rowsDigits] at hi
  | succ h ih =>
      have hw : 0 < w := by
        rw [rowsDigits_length] at hi
        cases w with
        | zero => simp at hi
        | succ _ => exact Nat.succ_pos _
      have hlen : (rowsDigits h w f).length = h * w := rowsDigits_length h w f
      have hsplit : rowsDigits (h + 1) w f = rowsDigits h w f ++ rowDigits w (f h) := by
        simp [rowsDigits, List.range_succ, List.flatMap_append]
      simp only [hsplit]
      by_cases hlt : i < (rowsDigits h w f).length
      · rw [List.getElem_append_left hlt]
        exact ih hlt
      · rw [List.getElem_append_right (Nat.not_lt.mp hlt)]
        have hi2 : i < (h + 1) * w := by rwa [rowsDigits_length] at hi
        have hsub : i - h * w < w := by
          rw [Nat.succ_mul] at hi2; omega
        have hi_eq : i = h * w + (i - h * w) := by omega
        have hdiv : i / w = h := by
          calc i / w = (h * w + (i - h * w)) / w := by rw [← hi_eq]
            _ = (w * h + (i - h * w)) / w := by rw [Nat.mul_comm]
            _ = h + (i - h * w) / w := Nat.mul_add_div hw _ _
            _ = h := by rw [Nat.div_eq_of_lt hsub, Nat.add_zero]
        have hmod : i % w = i - h * w := by
          calc i % w = (h * w + (i - h * w)) % w := by rw [← hi_eq]
            _ = (w * h + (i - h * w)) % w := by rw [Nat.mul_comm]
            _ = (i - h * w) % w := Nat.mul_add_mod _ _ _
            _ = i - h * w := Nat.mod_eq_of_lt hsub
        simp [rowDigits, hlen, hdiv, hmod]

theorem rectangle_digits_eq_rowsDigits (h w : Nat) (hp : 0 < h) (wp : 0 < w)
    (f : Nat → Nat → Digit) :
    (rectangle h w hp wp f).digits = rowsDigits h w f := by
  apply List.ext_getElem
  · simp [rectangle, rowsDigits_length]
  · intro i hi hj
    rw [rowsDigits_getElem h w f hj]
    simp [rectangle]

theorem rowsDigits_add (a b w : Nat) (f : Nat → Nat → Digit) :
    rowsDigits (a + b) w f =
      rowsDigits a w f ++ rowsDigits b w (fun y x => f (a + y) x) := by
  induction b with
  | zero => simp [rowsDigits]
  | succ b ih =>
      have h1 : rowsDigits (a + (b + 1)) w f =
          rowsDigits (a + b) w f ++ rowDigits w (f (a + b)) := by
        rw [← Nat.add_assoc]
        simp [rowsDigits, List.range_succ, List.flatMap_append]
      have h2 : rowsDigits (b + 1) w (fun y x => f (a + y) x) =
          rowsDigits b w (fun y x => f (a + y) x) ++ rowDigits w (f (a + b)) := by
        simp [rowsDigits, List.range_succ, List.flatMap_append]
      rw [h1, h2, ih, List.append_assoc]

theorem rowsDigits_congr {h w : Nat} {f g : Nat → Nat → Digit}
    (heq : ∀ y < h, ∀ x < w, f y x = g y x) :
    rowsDigits h w f = rowsDigits h w g := by
  apply List.ext_getElem
  · simp [rowsDigits_length]
  · intro i hi hj
    rw [rowsDigits_getElem h w f hi, rowsDigits_getElem h w g hj]
    have hw : 0 < w := by
      rw [rowsDigits_length] at hi
      cases w with
      | zero => simp at hi
      | succ _ => exact Nat.succ_pos _
    rw [rowsDigits_length] at hi
    have hdiv : i / w < h := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hmod : i % w < w := Nat.mod_lt i hw
    rw [heq (i / w) hdiv (i % w) hmod]

private theorem bodyDigit_spanSum (w : Nat) (gs : List Gate) (x : Nat) :
    bodyDigit w gs (spanSum gs) x = bg 0 x := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      change bodyDigit w (g :: gs) (span g + spanSum gs) x = bg 0 x
      unfold bodyDigit
      have hnot : ¬ (span g + spanSum gs < span g) := by omega
      simp [hnot, Nat.add_sub_cancel_left, ih]

private theorem rowsDigits_bodyDigit (w : Nat) (gs : List Gate) :
    rowsDigits (spanSum gs) w (bodyDigit w gs) = gatesDigits w gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      change rowsDigits (span g + spanSum gs) w (bodyDigit w (g :: gs)) =
        bandDigits w g ++ gatesDigits w gs
      rw [rowsDigits_add]
      congr 1
      · apply rowsDigits_congr
        intro y hy x _
        simp [bodyDigit, hy]
      · rw [← ih]
        apply rowsDigits_congr
        intro y _ x _
        have hnot : ¬ (span g + y < span g) := by omega
        change (if span g + y < span g then bandDigit w g (span g + y) x
          else bodyDigit w gs (span g + y - span g) x) = bodyDigit w gs y x
        simp [hnot, Nat.add_sub_cancel_left]

theorem render_digits_eq (w : Nat) (wp : 0 < w) (gs : List Gate) :
    (Printer.render w wp gs).digits =
      headerDigits w ++ gatesDigits w gs ++ bottomDigits w := by
  unfold Printer.render
  rw [rectangle_digits_eq_rowsDigits]
  have h13 : 13 + spanSum gs = 12 + (spanSum gs + 1) := by omega
  rw [h13, rowsDigits_add, rowsDigits_add, ← List.append_assoc]
  congr 1
  · congr 1
    · rw [← rowsDigits_bodyDigit w gs]
      exact rowsDigits_congr fun y _ x _ => by
        unfold printed
        have h1 : ¬ (12 + y < 10 ∧ x < 6) := by omega
        have h2 : ¬ (12 + y < 12) := by omega
        simp [h1, h2, Nat.add_sub_cancel_left]
  · unfold bottomDigits rowsDigits
    have hr1 : List.range 1 = [0] := rfl
    simp only [hr1, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    apply List.ext_getElem
    · simp [rowDigits]
    · intro x hx hy
      simp only [rowDigits, List.getElem_map, List.getElem_range]
      unfold printed
      have h1 : ¬ (12 + spanSum gs < 10 ∧ x < 6) := by omega
      have h2 : ¬ (12 + spanSum gs < 12) := by omega
      simp [h1, h2, Nat.add_sub_cancel_left, bodyDigit_spanSum]

private theorem flatMap_flatMap_aux {α β γ : Type} (f : α → List β) (g : β → List γ) (xs : List α) :
    (xs.flatMap f).flatMap g = xs.flatMap fun a => (f a).flatMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_append, ih]

theorem render_input_eq (w : Nat) (wp : 0 < w) (gs : List Gate) :
    Encoding.input (Printer.render w wp gs) =
      unary (13 + spanSum gs) ++ unary w ++
        numbers (headerDigits w) ++
        (gs.flatMap fun g => numbers (bandDigits w g)) ++
        numbers (bottomDigits w) := by
  unfold Encoding.input
  change unary (13 + spanSum gs) ++ unary w ++ numbers (Printer.render w wp gs).digits = _
  rw [render_digits_eq w wp gs]
  simp only [numbers_append, gatesDigits, numbers, flatMap_flatMap_aux, List.flatMap_append,
    List.append_assoc]

end DiceReduction.BoardBit
