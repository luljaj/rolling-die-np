import DiceReduction.StripBitCompiler
import DiceReduction.BoardBitPrinter
import DiceReduction.GraphBitProgram
import DiceReduction.PlaneBitCompilerGraph
import DiceReduction.FormulaLayoutRows

namespace DiceReduction.Plesnik.Layout
open Cook Graph Plane Strip Printer Encoding GraphBit

/-- The two final machines write a rectangle from the sweep's event stream. -/
def printEventBits := BoardBit.boardPrintBits ∘ StripBit.output

def printEventMachine : Complexity.Transduction printEventBits :=
  BoardBit.boardPrintTransduction.comp StripBit.transduction

theorem printEventBits_ok {es : List Event} {b : Board} (ok : compileBoard es=some b) :
    printEventBits (BoardBit.encodeEvents es)=input b := by
  cases h : Strip.compile es with
  | none => simp [compileBoard,h] at ok
  | some wg =>
    obtain ⟨w,gs⟩ := wg
    by_cases hw : 0<w
    · simp [compileBoard,h,hw] at ok
      rw [← ok]
      exact (congrArg BoardBit.boardPrintBits (StripBit.output_encodeEvents h)).trans
        (BoardBit.boardPrintBits_encodeProgram hw gs)
    · simp [compileBoard,h,hw] at ok

def printTableBits (x : Bits) := printEventBits (BitCompiler.sweepBits (sceneBits x))

private theorem printCommandBits {cmds : Option (List Macro)} {b : Board}
    (ok : cmds.bind (fun cs => compileBoard (cs.flatMap Macro.events))=some b) :
    printEventBits ((cmds.map (fun cs => BoardBit.encodeEvents (cs.flatMap Macro.events))).getD [])=input b := by
  cases cmds with
  | none => contradiction
  | some cs => exact printEventBits_ok ok

theorem printTableBits_table {t : AdjacencyTables k} {b : Board} (ok : rowBoard t.incidence=some b) :
    printTableBits (encodeTables t)=input b := by
  cases k with
  | zero => contradiction
  | succ k =>
    unfold printTableBits
    rw [sceneBits_encodeTables,BitCompiler.sweep_graphScene]
    exact printCommandBits ok

theorem printTableBits_formula (F : Formula n) : printTableBits (encodeTables (formulaTables F))=formulaBits F := by
  obtain ⟨b,h,e,_,_⟩ := formulaBoard_correct F
  exact (printTableBits_table h).trans e.symm

end DiceReduction.Plesnik.Layout
