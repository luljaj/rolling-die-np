import DiceReduction.BoardStackStart

namespace DiceReduction.BoardStack
open Cook Cook.Tape Cook.Tape.Stacks Encoding

def stackClock : Polynomial :=
  let n := Polynomial.input
  let val := Polynomial.constant
  let add := Polynomial.add
  let mul := Polynomial.mul
  let load := add (mul (add n (val 1)) (add (mul (val 40) n) (val 60))) (val 20)
  add (add (add load (mul (val 5) n)) (val 50)) (mul n (add (mul (val 9) n) (val 75)))

theorem stackClock_eval (n : Nat) : stackClock.eval n=solveClock n := rfl

/-- An actual one-tape, two-choice Turing machine for the rolling-die
language, including all malformed bit strings. The face marking and the
choice of fixed/free start are finite parameters of its transition table. -/
noncomputable def markedRecognizer (p : InitialFaces) (std : p.standard) (fixed : Bool) :
    NPRecognizer (Verifier.markedLanguage p fixed) := by
  let prog := (solve p fixed).compile
  apply Cook.Tape.Stacks.Routine.recognizer (Listed.listing (α:=Symbol)) prog 0 Symbol.bit stackClock
  · intro x yes
    obtain ⟨t,ht,final,run⟩ := solve_complete p std fixed x yes
    refine ⟨t,ht,final.contents,?_⟩
    rw [Store.initial_tape]
    exact Cmd.complete run
  · intro x t final run
    rw [Store.initial_tape] at run
    obtain ⟨s,h,_⟩ := Cmd.sound (solve p fixed) (Store.initial x) run
    exact solve_sound p std fixed x h

def standardFaces : InitialFaces := ⟨1,2,3⟩

theorem standard_ok : standardFaces.standard := List.Perm.refl _

private theorem standard_digits {v : Nat} (h : 1≤v ∧ v≤6) : standardFaces.digit v=v := by
  match v with
  | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | 0 | _+7 => omega

theorem standard_board (b : Board) : standardFaces.board standard_ok b=b := by
  cases b with
  | mk w h ds wp hp size valid =>
    simp only [InitialFaces.board,Board.mk.injEq,true_and]
    have eq := List.map_congr_left (l:=ds) (f:=standardFaces.digit) (g:=id)
      (fun d hd => standard_digits (valid d hd))
    simpa using eq

theorem ordinary_iff (x : Bits) : language x ↔ Verifier.markedLanguage standardFaces false x := by
  rw [Verifier.free_language]
  constructor
  · rintro ⟨b,hb,vs,route⟩
    have marked := (marked_route_iff standardFaces standard_ok b vs).mpr route
    exact ⟨b,hb,vs,standard_board b ▸ marked⟩
  · rintro ⟨b,hb,vs,marked⟩
    exact ⟨b,hb,vs,(marked_route_iff standardFaces standard_ok b vs).mp (by simpa [standard_board] using marked)⟩

/-- Membership in the identical one-tape NP model used by Cook's hardness
theorem, for the original ordinary die and the free start. -/
noncomputable def recognizer : NPRecognizer Encoding.language :=
  let machine := markedRecognizer standardFaces standard_ok false
  {machine with correct := fun x => (ordinary_iff x).trans (machine.correct x)}

/-- For the fixed start the first visit is exactly the origin in the specified
full pose. The tape machine takes only the board bits as input. -/
noncomputable def fixedRecognizer (p : InitialFaces) (std : p.standard) : NPRecognizer
    (fun x => ∃ b, readBoard x=some b ∧ ∃ tail, MarkedRoute p b (originVisit::tail)) :=
  let machine := markedRecognizer p std true
  {machine with correct := fun x => (Verifier.fixed_language p x).symm.trans (machine.correct x)}

end DiceReduction.BoardStack
