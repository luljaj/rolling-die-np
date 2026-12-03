import DiceReduction.GraphPinMap
import DiceReduction.PlaneBoard

namespace DiceReduction.Graph
open Plane Strip Printer

/-- The Hamiltonian cycle of the unselected source graph is equivalent to
solving its printed board. The geometric input is an ordinary plane map
certificate for the fixed, choice-independent incidence diagram. -/
theorem source_cycle_iff_board {n B} [DecidableEq B] (D : Main n → Main n → Prop)
    (O : Options (2*n+1)) (listed : ListsArcs O (numberedCut D)) (small : Small O)
    (r : DiskOrder O) (face : Pin O→B) (faces : List B) (unique : faces.Nodup)
    (b : Disk (Pin O)) (bs : List (Disk (Pin O))) (disks : boxes small = b::bs)
    (plane : Cellular (exterior r) face faces b.pins bs) :
    ∃ cmds board, compileDisks (exterior r) (boxes small) = some cmds ∧
      compileBoard (cmds.flatMap Macro.events) = some board ∧
      (Solvable board ↔ HamiltonianCycle D 0) ∧
      (∀ p : InitialFaces, ∀ s : p.standard,
        (∃ tail, MarkedRoute p (p.board s board) (originVisit::tail)) ↔ HamiltonianCycle D 0) ∧
      (let size := 32*(3*(2*n+1)+1)
       board.digits.length ≤ (13+20*(size*(7+2*size))) * (6+2*size)) := by
  have covered (x : Pin O) := all_pins_present small x
  have ids := box_ids_unique small
  rw [disks] at ids covered
  obtain ⟨cmds,board,wire,grid,route,starts,len⟩ := plane_board
    (.odd (.mark (.main 0))) (exterior r) face faces b bs unique plane covered ids
  have graph := source_cycle_iff_boxes D O listed small r
  rw [disks] at graph
  have size := box_count small
  rw [disks,List.length_cons] at size
  exact ⟨cmds,board,disks ▸ wire,grid,route.trans graph.symm,
    fun p s => (starts p s).trans graph.symm,size ▸ len⟩

end DiceReduction.Graph