import DiceReduction.GraphSourceDCEL
import DiceReduction.GraphSourceMachine
import DiceReduction.MarkedVerifier

namespace DiceReduction.Graph
open Plane Plane.Machine Encoding Verifier Printer Strip

/-- From the original two ordered input adjacency tables, the reduction
machine emits an actual binary encoding. Membership of this exact output
in the board language is equivalent to a directed Hamiltonian cycle. -/
theorem SourceDCEL.reduce_bits {n} (T : AdjacencyTables (n+1)) {B : Type} [DecidableEq B]
    (R : SourceDCEL T.incidence B) :
    ∃ board t, t ≤ sourceTableClock n ∧
      Executes sourceStep (.building (.run (sourceRowsP T) .nil)) t (some (input board)) ∧
      (Encoding.language (input board) ↔ HamiltonianCycle T.incidence.relation 0) ∧
      (∀ p : InitialFaces, ∀ s : p.standard, ∀ fixed : Bool,
        markedLanguage p fixed (input (p.board s board)) ↔ HamiltonianCycle T.incidence.relation 0) := by
  obtain ⟨cmds,b,diagram,printed,free,start,_⟩ := R.board
  obtain ⟨t,clock,run⟩ := source_table_machine T
  refine ⟨b,t,clock,?_,?_,?_⟩
  · unfold diskBits at run
    rw [diagram] at run
    change Executes _ _ _ ((compileBoard (cmds.flatMap Macro.events)).map input) at run
    rwa [printed] at run
  · simpa [Encoding.language] using free
  · intro p s fixed
    cases fixed with
    | false =>
      rw [free_language]
      simp only [readBoard_input,Option.some.injEq,exists_eq_left']
      exact (exists_congr (fun vs=>marked_route_iff p s b vs)).trans free
    | true =>
      rw [fixed_language]
      simpa using start p s

end DiceReduction.Graph

