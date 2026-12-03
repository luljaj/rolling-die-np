import DiceReduction.FormulaBoardPipeline
import DiceReduction.PlaneBitCompiler
import DiceReduction.FormulaBoardMarking
import DiceReduction.FormulaLayoutBitPrinter
import DiceReduction.FormulaLayoutStationRows
import DiceReduction.FormulaLayoutDiskRows

namespace DiceReduction.Plesnik.Layout
open Cook Cook.Complexity Graph GraphBit Plane FormulaLayoutBit

attribute [local irreducible] FormulaLayoutBit.layoutBits Machine.ribbonBits Symbolic.resolve sceneBits
  printEventBits formulaBits numbering formulaTables routedProgram

theorem numericRows_eq_physical (F : Formula n) :
    numericRows F.length (relayNames F).length n (layoutRecords F)=physicalRows F :=
  numericRows_of_local F (codedClause_at F) (codedPolygon_at F) (coded_hub_row F)

theorem ribbonBits_layoutOf (F : Formula n) : Machine.ribbonBits (layoutOf F)=formulaRibbon F := by
  unfold layoutOf
  rw [Machine.ribbonBits_encodeLayout,numericRows_eq_physical,ribbonOfRows_physical]

/-- The total deterministic compiler from a binary formula to a binary board. -/
def compileFormula : Bits→Bits :=
  printEventBits ∘ BitCompiler.sweepOutput ∘ sceneBits ∘ Symbolic.resolve ∘ Machine.ribbonBits ∘ layoutBits

def compileFormulaMachine : Transduction compileFormula :=
  printEventMachine.comp (BitCompiler.sweepTransduction.comp (sceneTransduction.comp
    (Symbolic.resolveTransduction.comp (Machine.ribbonTransduction.comp layoutTransduction))))

private theorem sweep_agrees_at_table {k} (t : AdjacencyTables k) (positive : 0<k) :
    BitCompiler.sweepOutput (sceneBits (encodeTables t))=BitCompiler.sweepBits (sceneBits (encodeTables t)) := by
  cases k with
  | zero => contradiction
  | succ k => rw [sceneBits_encodeTables,BitCompiler.sweepOutput_graphScene]

theorem compileFormula_encode (F : NumberedFormula) : compileFormula (Bit.encodeFormula F)=formulaBits F.2 := by
  obtain ⟨n,F⟩ := F
  change printEventBits (BitCompiler.sweepOutput (sceneBits (Symbolic.resolve (Machine.ribbonBits (layoutBits (Bit.encodeFormula ⟨n,F⟩))))))=_
  rw [layoutBits_encode,ribbonBits_layoutOf,formulaRibbon_resolves]
  rw [sweep_agrees_at_table _ (by rw [exact_size];omega)]
  exact printTableBits_formula F

/-- The fully labeled rectangular rolling-die spanning-path language is NP-complete. -/
theorem board_npComplete : NPComplete Encoding.language := by
  apply board_npComplete_of_machines (fun r => ⟨Bit.recognizerTableauTransduction r⟩) compileFormula compileFormulaMachine
  intro F
  rw [compileFormula_encode]
  obtain ⟨_,_,_,models,_⟩ := formulaBoard_correct F.2
  exact models

/-- The same classification holds for each standard die marking, both with
a freely chosen start and with the upper-left start and orientation prescribed. -/
theorem marked_npComplete (p : InitialFaces) (std : p.standard) (fixed : Bool) :
    NPComplete (Verifier.markedLanguage p fixed) := by
  refine ⟨⟨BoardStack.markedRecognizer p std fixed⟩,?_⟩
  intro L r
  refine ⟨manyOne_of_tableau r (Bit.recognizerTableauTransduction r) (markingBits p ∘ compileFormula)
    ((markingTransduction p).comp compileFormulaMachine) ?_⟩
  intro F
  obtain ⟨b,_,printed,_,models⟩ := formulaBoard_correct F.2
  simpa only [Function.comp_apply,compileFormula_encode,printed,markingBits_input p std] using models p std fixed

end DiceReduction.Plesnik.Layout
