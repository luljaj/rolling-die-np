import Lean.Elab.Command
import Lean.Util.CollectAxioms
import DiceSwitch
import DiceReduction.CompiledBoard
import DiceReduction.PlesnikSurfaceRead
import DiceReduction.PlesnikPolygonChains
import DiceReduction.PlesnikClauseArrows
import DiceReduction.OneTapeComposition
import DiceReduction.GraphSourceDCEL
import DiceReduction.CookReduction
import DiceReduction.BoardNPRecognizer
import DiceReduction.PlesnikEmptyBoard
import DiceReduction.PlesnikSurface
import DiceReduction.FormulaBoard
import DiceReduction.BoardBitPrinter
import DiceReduction.Corner

open DiceSwitch

-- Same four rows as the paper's numbered example. The lower row is
-- numbered clockwise in the model, so read it in reverse to display it.
def sampleRows : List (List Nat) :=
  let upper := List.ofFn (fun x : Fin 5 => (⟨x.val, by omega⟩ : Cell))
  let lower := List.ofFn (fun x : Fin 5 => (⟨9 - x.val, by omega⟩ : Cell))
  [upper.map (collarDigit reference), upper.map (coreDigit reference),
   lower.map (coreDigit reference), lower.map (collarDigit reference)]

#eval sampleRows

-- Column numbers here start at 0. Can the die roll straight down from
-- one core row to the other while respecting the collar-pinned poses?
def verticalMoves : List Bool :=
  List.ofFn (fun x : Fin 5 =>
    compatible reference ⟨x.val, by omega⟩ ⟨9 - x.val, by omega⟩)

#eval verticalMoves

-- Try changing the middle false to true in a copy. Lean rejects the claim.
example : verticalMoves = [true, false, false, false, true] := by decide

open DiceReduction DiceReduction.Strip DiceReduction.Printer DiceReduction.StrandCounts

-- Make a loop by creating two lanes, then joining them. Doing this twice,
-- closing the first loop before creating the second, makes two components.
def oneLoop : List Event := [.birth 0,.death 0]
def twoLoops : List Event := oneLoop ++ oneLoop

#eval [oneLoop,twoLoops].map fun es =>
  ((compileBoard es).map (fun b => (b.width,b.height)), abstractRun [] es emptyState [])

-- These check the complete printed rectangles, for any board the compiler returns.
example {b : Board} (h : compileBoard oneLoop=some b) : Solvable b :=
  (compiled_board_iff h).mpr ⟨[],rfl⟩

example {b : Board} (h : compileBoard twoLoops=some b) : ¬ Solvable b := by
  intro route
  obtain ⟨bs,impossible⟩ := (compiled_board_iff h).mp route
  change (4:Nat)=2 at impossible
  contradiction

#print axioms DiceReduction.compiled_board_iff
#print axioms DiceReduction.compiled_fixed_iff
#print axioms DiceReduction.Graph.SourceDCEL.board
#print axioms DiceReduction.Cook.np_to_3sat_machine
#print axioms DiceReduction.BoardStack.recognizer
#print axioms DiceReduction.Plesnik.EmptyBoard.binary_board
#print axioms DiceReduction.Plesnik.Layout.formula_surface
#print axioms DiceReduction.Plesnik.Layout.board_of_surface_rows
#print axioms DiceReduction.Plesnik.Layout.actual_clause_bypass
#print axioms DiceReduction.Plesnik.Layout.polygon_slot_chain
#print axioms DiceReduction.Plesnik.Layout.base_row_census
#print axioms DiceReduction.Plesnik.Layout.numbered_clause_arc
#print axioms DiceReduction.Plesnik.PortGraphs.program_slot_dest_last
#print axioms DiceReduction.Cook.Complexity.Transduction.comp
#print axioms DiceReduction.Plesnik.Layout.binaryFormulaBoard_correct
#print axioms DiceReduction.Plesnik.Layout.binaryFormulaBoard_length
#print axioms DiceReduction.Cook.Complexity.threeSAT_npHard
#print axioms DiceReduction.BoardBit.boardPrintTransduction

-- The computed adjacency lists for the empty formula must agree in every
-- position with the independent 12-vertex table in PlesnikEmptyBoard.
#guard GraphBit.encodeTables (Plesnik.Layout.formulaTables Plesnik.EmptyBoard.formula) ==
  GraphBit.encodeTables Plesnik.EmptyBoard.tables

-- One variable, one clause, with both signs and a repeated positive literal.
-- Compare every cyclic row produced by the numeric and geometric definitions.
private def repeated : Plesnik.Formula 1 := [fun j => (0,j.val%2==0)]

#eval let layout := Plesnik.Layout.numericRows repeated.length (Plesnik.Layout.relayNames repeated).length 1
        (Plesnik.Layout.layoutRecords repeated)
      (layout.length, layout == Plesnik.Layout.physicalRows repeated)

-- These types require the full theorem, including a polynomial-time reduction.
example : Cook.Complexity.NPComplete Encoding.language := Plesnik.Layout.board_npComplete
example (p : InitialFaces) (std : p.standard) (fixedStart : Bool) :
    Cook.Complexity.NPComplete (Verifier.markedLanguage p fixedStart) :=
  Plesnik.Layout.marked_npComplete p std fixedStart

#print axioms DiceReduction.Plesnik.Layout.board_npComplete
#print axioms DiceReduction.Plesnik.Layout.marked_npComplete

#print axioms DiceReduction.Plesnik.Layout.corner_npComplete

open Lean in
run_cmd
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``Plesnik.Layout.board_npComplete, ``Plesnik.Layout.marked_npComplete, ``Plesnik.Layout.corner_npComplete] do
    let extra := (← collectAxioms decl).filter fun a => !allowed.contains a
    unless extra.isEmpty && allowed.all (← collectAxioms decl).contains do throwError "Unexpected axioms in {decl}: {extra}"

