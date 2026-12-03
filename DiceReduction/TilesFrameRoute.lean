import DiceReduction.TilesFrameBoundary
import DiceReduction.Endpoints

namespace DiceReduction.Tiles.FrameBoundary
open DiceSwitch
open Printer (render spanSum)

local instance : NeZero (EndFrame.tile.width * EndFrame.tile.height) := ⟨by decide⟩

private theorem rowSmall : ∀ c : FrameCell, (square c).1 < 10 := by decide
private theorem colSmall : ∀ c : FrameCell, (square c).2 < 6 := by decide

private theorem internalDirections : ∀ (c : FrameCell) (d : Dir) (v : FrameCell),
    neighbor EndFrame.tile c d = some v →
    aim (dir d) (square c) = some (square v) ∧
    aim (dir (opposite d)) (square v) = some (square c) := by decide

private theorem endpointUp : ∀ c : FrameCell, c.val < 2 →
    aim (dir 0) (square c) = none := by decide

private theorem iffEndSquare : ∀ c : FrameCell,
    (square c = (0,0) ∨ square c = (0,1)) ↔ c.val < 2 := by decide

private theorem targetRow {p q : Square} {d : RollDir} (step : d.adjacent p q)
    (small : p.1 < 10) : q.1 < 12 := by
  cases d <;> simp only [RollDir.adjacent] at step <;> omega

private theorem halo_label {w : Nat} (six : 6 ≤ w) (gs : List Strip.Gate) (p : Square)
    (inside : (render w (by omega) gs).inside p) (row : p.1 < 12) :
    (render w (by omega) gs).label p = haloDigit p := by
  obtain ⟨y,x⟩ := p
  change y < 13 + spanSum gs ∧ x < w at inside
  rw [Printer.render_label _ _ inside.1 inside.2]
  by_cases h : y < 10 ∧ x < 6 <;> simp [Printer.printed,haloDigit,row,h]

variable {w : Nat} (six : 6 ≤ w) (gs : List Strip.Gate)
variable {vs : List Visit} (r : Route (render w (by omega) gs) vs)

private theorem inside (c : FrameCell) : (render w (by omega) gs).inside (square c) := by
  change (square c).1 < 13 + spanSum gs ∧ (square c).2 < w
  have := rowSmall c
  have := colSmall c
  omega

noncomputable def frameTime (c : FrameCell) := r.time (square c) (inside six gs c)

private theorem timeSquare (c : FrameCell) :
    vs[(frameTime six gs r c).val].square = square c := r.time_square _ _

private theorem whichEnd (c : FrameCell) : isEnd (frameTime six gs r c) ↔ c.val < 2 := by
  constructor
  · intro endpoint
    by_cases h : c.val < 2
    · exact h
    have notCells := mt (iffEndSquare c).mp h
    have middle := Printer.other_cells_internal six gs r
      (fun h0 => notCells (Or.inl h0)) (fun h1 => notCells (Or.inr h1))
      (frameTime six gs r c) (timeSquare six gs r c)
    unfold isEnd at endpoint
    omega
  · intro small
    have split : c = 0 ∨ c = 1 := by
      by_cases z : c.val = 0
      · exact Or.inl (Fin.ext z)
      · exact Or.inr (Fin.ext (show c.val = 1 by omega))
    rcases split with rfl | rfl
    · exact r.top_end _ (Printer.top_uniform six gs (c:=0) (by decide))
    · exact r.top_end _ (Printer.top_uniform six gs (c:=1) (by decide))

/-- The degree-two edge data supplied by the route itself. A formal north
    half-edge at either of the first two squares represents its missing
    predecessor or successor. -/
def selected (c : FrameCell) (d : Dir) : Prop :=
  (c.val < 2 ∧ d = 0) ∨ actualDirection vs (frameTime six gs r c) d

private theorem physicalPair (c : FrameCell) : ∃ m : Pair, ∀ d,
    uses m d = true ↔ selected six gs r c d := by
  have length := r.length_eq
  rw [Board.size_eq] at length
  change vs.length = (13 + spanSum gs)*w at length
  have bound : 2 ≤ vs.length := by
    have := Nat.mul_le_mul (show 1 ≤ 13+spanSum gs by omega) six
    omega
  obtain ⟨m,hm⟩ := pairAtVisit r (frameTime six gs r c) bound (by
    intro h
    rw [timeSquare]
    rcases (iffEndSquare c).mpr ((whichEnd six gs r c).mp h) with a | a <;> rw [a])
  exact ⟨m,fun d => by rw [hm,selected,whichEnd six gs r c]⟩

private theorem returnEdge (c v : FrameCell) (d e : Dir)
    (out : aim (dir d) (square c) = some (square v))
    (back : aim (dir e) (square v) = some (square c)) :
    selected six gs r c d → selected six gs r v e := by
  rintro (⟨small,rfl⟩ | ⟨j,step,direction⟩)
  · simp [endpointUp c small] at out
  · rw [timeSquare] at direction
    have target := sameTarget direction (aim_iff.mp out)
    have jj := r.unique_index j (frameTime six gs r v)
      (target.trans (timeSquare six gs r v).symm)
    subst j
    refine Or.inr ⟨frameTime six gs r c,step.symm,?_⟩
    simpa [timeSquare] using aim_iff.mp back

private theorem matched (c : FrameCell) (d : Dir) (v : FrameCell)
    (h : neighbor EndFrame.tile c d = some v) :
    selected six gs r c d ↔ selected six gs r v (opposite d) := by
  obtain ⟨a,b⟩ := internalDirections c d v h
  exact ⟨returnEdge six gs r c v d _ a b, returnEdge six gs r v c _ d b a⟩

private theorem matchesHalo (c : FrameCell) (m : Pair)
    (spec : ∀ d, uses m d = true ↔ selected six gs r c d) :
    relaxed c vs[(frameTime six gs r c).val].orientation m = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply beq_iff_eq.mpr
    rw [r.labels _ (List.getElem_mem _),timeSquare]
    exact halo_label six gs (square c) (inside six gs c) (by have := rowSmall c; omega)
  · apply List.all_eq_true.mpr
    intro d _
    cases hd : aim (dir d) (square c) with
    | none =>
      simp only [hd,beq_iff_eq]
      apply Bool.eq_iff_iff.mpr
      rw [spec]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      constructor
      · rintro (⟨small,rfl⟩ | ⟨j,_,side⟩)
        · exact ⟨small,rfl⟩
        · rw [timeSquare] at side
          have impossible := aim_iff.mpr side
          simp [hd] at impossible
      · rintro ⟨small,num⟩
        exact Or.inl ⟨small,Fin.ext num⟩
    | some v =>
      simp only [hd]
      cases used : uses m d with
      | false => rfl
      | true =>
        simp only [Bool.not_true,Bool.false_or,beq_iff_eq]
        rcases (spec d).mp used with ⟨small,rfl⟩ | ⟨j,step,side⟩
        · simp [endpointUp c small] at hd
        · obtain ⟨e,move⟩ := realDir r step
          have dirEq := sameDirection side move.1
          rw [← roll_eq,dirEq,move.2,r.labels _ (List.getElem_mem _)]
          rw [timeSquare] at side
          have coord := sameTarget side (aim_iff.mp hd)
          have meet : (render w (by omega) gs).inside v := coord ▸ r.inside (List.getElem_mem _)
          rw [coord]
          exact halo_label six gs v meet (targetRow (aim_iff.mp hd) (rowSmall c))

noncomputable def observeRoute : Observation where
  rotation c := vs[(frameTime six gs r c).val].orientation
  pair c := Classical.choose (physicalPair six gs r c)
  digits c := matchesHalo six gs r c _ (Classical.choose_spec (physicalPair six gs r c))
  agree c d v h := by
    apply Bool.eq_iff_iff.mpr
    rw [Classical.choose_spec (physicalPair six gs r c),
      Classical.choose_spec (physicalPair six gs r v)]
    exact matched six gs r c d v h

/-- On any width at least six and any list of gates, the actual sequence of
    visits through all sixty frame cells has exactly the certified directions
    and poses. No boundary ports, parity assumptions or initial pose are supplied. -/
theorem frame_from_route :
    (∀ c d, uses (EndFrame.layout.pair c) d = true ↔ selected six gs r c d) ∧
    (∀ c, vs[(frameTime six gs r c).val].orientation = EndFrame.layout.rotation c) := by
  let x := observeRoute six gs r
  constructor
  · intro c d
    rw [← forcedPairs x c]
    exact Classical.choose_spec (physicalPair six gs r c) d
  · exact forcedRotations x

include r in
/-- The exact grid edge for any real neighbor, inside or outside the frame. -/
theorem uses_at_frame (c : FrameCell) (d : Dir) (v : Square)
    (neighboring : (dir d).adjacent (square c) v) :
    Uses vs (square c) v ↔ uses (EndFrame.layout.pair c) d = true := by
  rw [(frame_from_route six gs r).1]
  constructor
  · rintro ⟨i,j,hi,hj,steps⟩
    have eq := r.unique_index i (frameTime six gs r c)
      (hi.trans (timeSquare six gs r c).symm)
    subst i
    exact Or.inr ⟨j,steps,by simpa [timeSquare,hj] using neighboring⟩
  · rintro (⟨small,rfl⟩ | ⟨j,steps,side⟩)
    · have bad := aim_iff.mpr neighboring
      simp [endpointUp c small] at bad
    · rw [timeSquare] at side
      exact ⟨_,j,timeSquare six gs r c,sameTarget side neighboring,steps⟩

theorem forced_start_pose : pose vs[(frameTime six gs r 0).val].orientation = reference := by
  rw [(frame_from_route six gs r).2]
  decide

theorem lower_port_poses (c : FrameCell) (bottom : c.val ≥ 54) :
    pose vs[(frameTime six gs r c).val].orientation = background EndFrame.tile 0 c := by
  rw [(frame_from_route six gs r).2]
  have h : ∀ c : FrameCell, c.val ≥ 54 → realPort EndFrame.tile c = true := by decide
  simpa [EndFrame.forcedRotations EndFrame.physicalCover] using
    EndFrame.portPoses EndFrame.physicalCover c (h c bottom)

end DiceReduction.Tiles.FrameBoundary
