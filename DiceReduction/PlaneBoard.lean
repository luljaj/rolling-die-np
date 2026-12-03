import DiceReduction.PlaneTape
import DiceReduction.CompiledBoard

namespace DiceReduction.Plane
open Strip Printer


/-- The constructive reduction from a finite plane diagram to an ordinary
    rectangular die board. The order of quantifiers makes the board
    independent of the smoothing that solves it. -/
theorem plane_board {A B} [DecidableEq A] [DecidableEq B] (root : A)
    (m : A → A) (face : A → B) (faces : List B) (b : Disk A) (bs : List (Disk A))
    (unique : faces.Nodup) (plane : Cellular m face faces b.pins bs)
    (all : ∀ x, x ∈ allEnds b.pins bs) (ids : (identifiers (b::bs)).Nodup) :
    ∃ cmds board, compileDisks m (b::bs)=some cmds ∧ compileBoard (cmds.flatMap Macro.events)=some board ∧
      (Solvable board ↔ ∃ mode, Mono root m (b::bs) mode) ∧
      (∀ p : InitialFaces, ∀ s : p.standard,
        (∃ tail, MarkedRoute p (p.board s board) (originVisit::tail)) ↔ ∃ mode, Mono root m (b::bs) mode) ∧
      (let n := 32*(bs.length+1)
       board.digits.length ≤ (13+20*(n*(7+2*n))) * (6+2*n)) := by
  obtain ⟨cmds,first,valid,size,sem⟩ := strip_tape_iff root m face faces b bs unique plane all ids
  obtain ⟨w,gs,compiled⟩ := compile_total valid
  have wp : 0<w := by have := (compile_size compiled).1; omega
  have printed : compileBoard (cmds.flatMap Macro.events)=some (render w wp gs) := by
    simp [compileBoard,compiled,wp]
  have zero : StrandCounts.emptyState=delta [] := by funext x; cases x <;> rfl
  rw [← zero] at sem
  have equiv := sem
  refine ⟨cmds,_,first,printed,(compiled_board_iff printed).trans equiv,
    fun p s => (compiled_fixed_iff printed p s).trans equiv,?_⟩
  have cap := compileBoard_size printed
  apply Nat.le_trans cap
  apply Nat.mul_le_mul _ (by omega)
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  exact Nat.mul_le_mul size (by omega)

end DiceReduction.Plane
