import DiceReduction.CookBitTableauMachine
import DiceReduction.CookBitPoly
import DiceReduction.CookBitCNF3

namespace DiceReduction.Cook.Bit

open Complexity (Bits Transduction)

/-- The deterministic one-tape compiler emits the numbered CNF of the
    polynomial-clocked nondeterministic recognizer on every input. -/
def recognizerTableauTransduction {L : Bits → Prop} (r : NPRecognizer L) :
    Transduction (fun x => encodeCNF (numTableau r.machine x (r.clock.eval x.length))) := by
  have h := (clockTransduction r.clock).seq (TableauStage.tableauTransduction r.machine)
  simpa only [TableauStage.tableauBits, splitUnaryPrefix_unary_append] using h

/-- Cook's compiler with a deterministic polynomial one-tape running time,
    producing the binary encoding of a three-literal formula. -/
def recognizerFormulaTransduction {L : Bits → Prop} (r : NPRecognizer L) :
    Transduction (fun x => encodeFormula (cookFormula r.machine x (r.clock.eval x.length))) := by
  have h := (recognizerTableauTransduction r).seq cnfTo3CNFTransduction
  simpa only [CNF3Stage.cnf3Bits_encodeCNF, cookFormula] using h

/-- The language of canonical encodings of satisfiable three-literal formulas. -/
def threeSATBits (bs : Bits) : Prop :=
  ∃ F : NumberedFormula, decodeFormula bs = some F ∧ ∃ a, Plesnik.satisfies a F.2

@[simp] theorem threeSATBits_encodeFormula (F : NumberedFormula) :
    threeSATBits (encodeFormula F) ↔ ∃ a, Plesnik.satisfies a F.2 := by
  simp [threeSATBits]

theorem recognizerFormula_correct {L : Bits → Prop} (r : NPRecognizer L) (x : Bits) :
    L x ↔ threeSATBits (encodeFormula (cookFormula r.machine x (r.clock.eval x.length))) :=
  (r.correct x).trans ((cookFormula_iff ..).trans (threeSATBits_encodeFormula _).symm)

end DiceReduction.Cook.Bit
