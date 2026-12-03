import DiceReduction.PhysicalEquivalence
import DiceReduction.EventNetwork
import DiceReduction.DieMarking

namespace DiceReduction
open Strip Printer StrandCounts

/-- The abstract single-component test for a strip program is equivalent
    in both directions to a legal die route on its explicitly printed board. -/
theorem compiled_board_iff {es b} (ok : compileBoard es=some b) :
    Solvable b ↔ ∃ bs, abstractRun bs es emptyState []=2 := by
  cases h : compile es with
  | none => simp [compileBoard,h] at ok
  | some pair =>
    rcases pair with ⟨w,gs⟩
    have pos : 0<w := by have := (compile_size h).1; omega
    simp [compileBoard,h,pos] at ok
    subst b
    exact (Network.compiled_solvable_iff_circuit h).trans (Network.event_network_iff h).symm

theorem compiled_fixed_iff {es b} (ok : compileBoard es=some b) (p : InitialFaces) (s : p.standard) :
    (∃ tail, MarkedRoute p (p.board s b) (originVisit::tail)) ↔
      ∃ bs, abstractRun bs es emptyState []=2 := by
  apply Iff.trans _ (compiled_board_iff ok)
  cases h : compile es with
  | none => simp [compileBoard,h] at ok
  | some pair =>
    rcases pair with ⟨w,gs⟩
    have six := (compile_size h).1
    simp [compileBoard,h,show 0<w by omega] at ok
    subst b
    exact compiled_marked_start_iff _ _ six _

end DiceReduction
