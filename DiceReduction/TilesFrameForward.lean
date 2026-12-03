import DiceReduction.TilesFrameRoute
import DiceReduction.Gluing

namespace DiceReduction.Tiles.FrameBoundary
open DiceSwitch

/-- Four actual visit lists covering the ten-by-six frame. Each list has
    physical board coordinates and an orientation at every square. -/
def visits : List (List Visit) := EndFrame.strands.map fun s =>
  s.cells.map fun c => ⟨square c,EndFrame.layout.rotation c⟩

theorem frame_partition : (visits.flatten.map Visit.square).Perm
    ((List.range 10).flatMap fun y => (List.range 6).map fun x => (y,x)) := by decide

private theorem forwardCheck : visits.all (fun strand =>
    !strand.isEmpty && movesOK strand && strand.all (fun v =>
      v.square.1 < 10 && v.square.2 < 6 && (pose v.orientation).top == haloDigit v.square))
      = true := by decide

theorem frame_strands {w : Nat} (six : 6 ≤ w) (gs : List Strip.Gate) :
    ∀ p ∈ visits, ValidStrand (Printer.render w (by omega) gs) p := by
  intro p hp
  have good := List.all_eq_true.mp forwardCheck p hp
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    beq_iff_eq, decide_eq_true_eq] at good
  refine ⟨good.1.1, ?_,(movesOK_spec _).mp good.1.2⟩
  intro v hv
  obtain ⟨⟨hy,hx⟩,digit⟩ := good.2 v hv
  rw [digit]
  obtain ⟨⟨y,x⟩,rot⟩ := v
  rw [Printer.render_label _ _ (by dsimp at hy; omega) (by dsimp at hx; omega)]
  simp [haloDigit,Printer.printed, hy,hx]

end DiceReduction.Tiles.FrameBoundary
