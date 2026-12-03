import DiceReduction.TopPieces
import DiceReduction.TilesRigidSection
import DiceReduction.StripCorrect

namespace DiceReduction.Network
open DiceSwitch Strip Printer

private noncomputable def operationSection {w} (six : 6≤w) (pre : List Gate) (g : Gate) (tail : List Gate)
    (fits : Fits w g) (choice : Nat → Bool) :
    Section (render w (by omega) (pre ++ g::tail))
      (gateWires w (12+spanSum pre) g (choice (12+spanSum pre)))
      (rectRows (12+spanSum pre) (span g) w) := by
  cases g with
  | rigid a => exact Tiles.RigidBoundary.rigidSection six fits pre tail
  | switch a => exact switchSection _ pre tail a fits _

/-- Realize every gate in its actual location in the common printed board.
    Prefix and suffix gate lists may be arbitrary, so labels and poses at
    seams refer to the same global coordinates. -/
noncomputable def bodySection {w} (six : 6≤w) (choice : Nat → Bool)
    (pre gs : List Gate) (fits : ∀ g∈gs, Fits w g) :
    Section (render w (by omega) (pre++gs)) (bodyWires w choice (12+spanSum pre) gs)
      (rectRows (12+spanSum pre) (spanSum gs) w) := by
  match gs with
  | [] =>
    refine ⟨[],List.Perm.nil,by simp,?_,by simp⟩
    simp [rectRows]
  | g::tail =>
    have first := operationSection six pre g tail (fits _ List.mem_cons_self) choice
    have rest := bodySection six choice (pre++[g]) tail (fun k hk => fits _ (List.mem_cons_of_mem _ hk))
    have after : 12+spanSum (pre++[g])=12+spanSum pre+span g := by simp [Nat.add_assoc]
    rw [after] at rest
    simp only [List.append_assoc,List.cons_append,List.nil_append] at rest
    have all := first.append rest
    rw [rectRows_append] at all
    exact all

/-- The full physical forward implication. Every choice of switch settings
    with one abstract circuit gives an actual spanning legal die route on
    the output rectangle, at arbitrary width and with arbitrary gate lists. -/
theorem circuit_implies_route {w} (six : 6≤w) (even : w%2=0) (gs : List Gate)
    (fits : ∀ g∈gs, Fits w g) (choice : Nat→Bool) (one : OneCircuit (circuitWires w gs choice)) :
    Solvable (render w (by omega) gs) := by
  let top := topSection six even gs
  have body := bodySection six choice [] gs fits
  simp only [spanSum_nil,Nat.add_zero,List.nil_append] at body
  let bot := bottomSection (w:=w) (by omega) gs even
  have glued := (top.append body).append bot
  apply glued.solvable _ one
  change ((rectRows 0 12 w ++ rectRows 12 (spanSum gs) w) ++ rectRows (endRow gs) 1 w).Perm
    (render w _ gs).squares
  rw [show 12=(0:Nat)+12 by rfl,rectRows_append]
  rw [show endRow gs=0+(12+spanSum gs) by simp [endRow]]
  change (rectRows 0 (12+spanSum gs) w ++ rectRows (0+(12+spanSum gs)) 1 w).Perm _
  rw [rectRows_append,show 12+spanSum gs+1=13+spanSum gs by omega]
  exact List.Perm.of_eq (full_rectangle (render w (by omega) gs))

theorem compiled_width_even {es w gs} (ok : compile es=some (w,gs)) : w%2=0 := by
  cases h : lower (max 6 (peak 0 es)) 0 es with
  | none => simp [compile,h] at ok
  | some tail =>
    simp [compile,h] at ok
    obtain ⟨rfl,rfl⟩ := ok
    have ev := StrandCounts.peak_even 0 es rfl
    rcases Nat.le_total 6 (peak 0 es) with lo|hi
    · simpa [Nat.max_eq_right lo] using ev
    · simp [Nat.max_eq_left hi]

theorem compiled_circuit_implies_route {es w gs} (ok : compile es=some (w,gs)) (choice : Nat→Bool)
    (one : OneCircuit (circuitWires w gs choice)) : Solvable (render w (by have := (compile_size ok).1; omega) gs) :=
  circuit_implies_route (compile_size ok).1 (compiled_width_even ok) gs (compile_fits ok) choice one

end DiceReduction.Network
