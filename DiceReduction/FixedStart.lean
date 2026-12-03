import DiceReduction.TilesFrameRoute
import DiceReduction.Gluing

namespace DiceReduction
open DiceSwitch Printer
local instance : NeZero (Tiles.EndFrame.tile.width * Tiles.EndFrame.tile.height) := ⟨by decide⟩

theorem Route.reversed {b : Board} {vs : List Visit} (r : Route b vs) : Route b vs.reverse := by
  refine ⟨?_,fun v hv => r.labels v (List.mem_reverse.mp hv),r.moves.reverse_symm legal_move_symm⟩
  exact ((List.reverse_perm vs).map _).trans r.squares

def originVisit : Visit := ⟨(0,0),0⟩

private theorem fromHead {b : Board} {vs : List Visit} (r : Route b vs) {v : Visit}
    (h : vs.head?=some v) : SolvableFrom b v := by
  cases vs with
  | nil => contradiction
  | cons a as => exact ⟨as, Option.some.inj h ▸ r⟩

/-- Reverse an arbitrary spanning route if the forced visit to the
    upper-left cell was last. The entire starting rotation is determined. -/
theorem fixed_start_iff {w : Nat} (six : 6≤w) (gs : List Strip.Gate) :
    SolvableFrom (render w (by omega) gs) originVisit ↔ Solvable (render w (by omega) gs) := by
  constructor
  · rintro ⟨tail,r⟩; exact ⟨_,r⟩
  · rintro ⟨vs,r⟩
    let i := Tiles.FrameBoundary.frameTime six gs r 0
    have square : vs[i.val].square=(0,0) := r.time_square _ _
    have rot : vs[i.val].orientation=0 := pose_injective _ _ (Tiles.FrameBoundary.forced_start_pose six gs r)
    have atOrigin : vs[i.val]=originVisit := by
      generalize vs[i.val]=v at square rot ⊢
      cases v; simp_all [originVisit]
    have ends : i.val=0 ∨ i.val+1=vs.length := r.top_end _ (top_uniform six gs (c:=0) (by decide))
    rcases ends with head|last
    · apply fromHead r
      rw [List.head?_eq_getElem?]
      simpa [← head,List.getElem?_eq_getElem i.isLt] using congrArg some atOrigin
    · apply fromHead r.reversed
      rw [List.head?_reverse,List.getLast?_eq_getElem?]
      have eq : vs.length-1=i.val := by omega
      simp [eq,List.getElem?_eq_getElem i.isLt,atOrigin]

end DiceReduction
