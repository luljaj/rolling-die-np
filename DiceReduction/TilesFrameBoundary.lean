import DiceReduction.TilesCertified
import DiceReduction.TilesRouteEdges
import DiceReduction.Printer

namespace DiceReduction.Tiles.FrameBoundary
open DiceSwitch

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev FrameCell := Cell EndFrame.tile

def square (c : FrameCell) : Square := (c.val / 6, c.val % 6)

def aim : RollDir → Square → Option Square
  | .north, (0,_) => none
  | .north, (y+1,x) => some (y,x)
  | .south, (y,x) => some (y+1,x)
  | .east, (y,x) => some (y,x+1)
  | .west, (_,0) => none
  | .west, (y,x+1) => some (y,x)

theorem aim_iff {d : RollDir} {p q : Square} :
    aim d p = some q ↔ d.adjacent p q := by
  obtain ⟨y,x⟩ := p
  obtain ⟨v,u⟩ := q
  cases d <;> cases y <;> cases x <;> simp [aim, RollDir.adjacent]

/-- Only the actual top digits in the frame and its one-cell halo. -/
def haloDigit (p : Square) : Nat :=
  if h : p.1 < 10 ∧ p.2 < 6 then (Printer.frameDigit ⟨p.1,h.1⟩ ⟨p.2,h.2⟩).val
  else (Printer.bg p.1 p.2).val

def relaxed (c : FrameCell) (q : Rotation) (m : Pair) : Bool :=
  (pose q).top == haloDigit (square c) && (List.finRange 4).all fun d =>
    match aim (dir d) (square c) with
    | none => uses m d == (c.val < 2 && d.val == 0)
    | some v => !uses m d || (roll d (pose q)).top == haloDigit v

def first (c : FrameCell) : List Pair := (List.finRange 6).filter fun m =>
  (List.finRange 24).any fun q => relaxed c q m

private def stage0 : Domain EndFrame.tile := decodeDomain EndFrame.tile #[
  2,2,8,32,8,56,2,1,4,2,2,2,2,12,32,11,38,18,2,2,1,4,2,2,2,2,8,32,11,63,
  2,33,4,11,38,2,2,8,32,2,2,18,2,2,1,4,2,2,11,63,63,56,63,63,2,2,2,2,2,2]
private def stage1 : Domain EndFrame.tile := decodeDomain EndFrame.tile #[
  2,2,8,32,8,32,2,1,4,2,2,2,2,8,32,2,2,2,2,2,1,4,2,2,2,2,8,32,3,2,
  2,1,4,2,34,2,2,8,32,2,2,2,2,2,1,4,2,2,2,2,40,40,2,2,2,2,2,2,2,2]

private theorem first_checked : ∀ c, first c = stage0 c := by decide
private theorem second_checked : ∀ c, refine EndFrame.tile stage0 c = stage1 c := by decide
private theorem final_checked : ∀ c, refine EndFrame.tile stage1 c = [EndFrame.layout.pair c] :=
  by decide
private theorem rotations_checked : ∀ c, (List.finRange 24).filter
    (fun q => relaxed c q (EndFrame.layout.pair c)) = [EndFrame.layout.rotation c] := by decide

structure Observation where
  rotation : FrameCell → Rotation
  pair : FrameCell → Pair
  digits : ∀ c, relaxed c (rotation c) (pair c) = true
  agree : ∀ c d v, neighbor EndFrame.tile c d = some v →
    uses (pair c) d = uses (pair v) (opposite d)

private theorem advance (x : Observation) (a : Domain EndFrame.tile)
    (h : ∀ c, x.pair c ∈ a c) (c : FrameCell) :
    x.pair c ∈ refine EndFrame.tile a c := by
  apply List.mem_filter.mpr
  refine ⟨h c, List.all_eq_true.mpr ?_⟩
  intro d _
  cases hd : neighbor EndFrame.tile c d with
  | none => simp [hd]
  | some v =>
    simp only [hd]
    exact List.any_eq_true.mpr ⟨x.pair v,h v,beq_iff_eq.mpr (x.agree c d v hd).symm⟩

/-- The halo does not assume any ports or forbid side escapes: the real
    digits themselves and reciprocal edge decisions force the entire layout. -/
theorem forcedPairs (x : Observation) (c : FrameCell) : x.pair c = EndFrame.layout.pair c := by
  have m6 : ∀ i : Pair, i ∈ List.finRange 6 := by decide
  have p24 : ∀ q : Rotation, q ∈ List.finRange 24 := by decide
  have h0 (i : FrameCell) : x.pair i ∈ stage0 i := by
    rw [← first_checked]
    exact List.mem_filter.mpr ⟨m6 _, List.any_eq_true.mpr ⟨_, p24 _, x.digits i⟩⟩
  have h1 := fun i => second_checked i ▸ advance x stage0 h0 i
  exact List.mem_singleton.mp (final_checked c ▸ advance x stage1 h1 c)

theorem forcedRotations (x : Observation) (c : FrameCell) :
    x.rotation c = EndFrame.layout.rotation c := by
  have p24 : ∀ q : Rotation, q ∈ List.finRange 24 := by decide
  have hc := x.digits c
  rw [forcedPairs x c] at hc
  have mem : x.rotation c ∈ (List.finRange 24).filter
       (fun q => relaxed c q (EndFrame.layout.pair c)) := List.mem_filter.mpr ⟨p24 _, hc⟩
  simpa [rotations_checked] using mem

end DiceReduction.Tiles.FrameBoundary
