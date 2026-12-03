import DiceReduction.SwitchBoardEdges
import DiceSwitch.Certified

namespace DiceReduction
open DiceSwitch

/-- Coordinate of the collar immediately above the first core, at the left
    edge of the five active columns. -/
structure SwitchSite where
  row : Nat
  column : Nat

def SwitchSite.atRC (s : SwitchSite) (y x : Nat) : Square := (s.row+y,s.column+x)
def coreRow (l : Layer) (i : Cell) : Nat := 5*l.val + if i.val < 5 then 1 else 2
def collarRow (l : Layer) (i : Cell) : Nat := 5*l.val + if i.val < 5 then 0 else 3
def SwitchSite.core (s : SwitchSite) (v : Node) : Square := s.atRC (coreRow v.1 v.2) (col v.2)
def SwitchSite.collar (s : SwitchSite) (l : Layer) (i : Cell) : Square :=
  s.atRC (collarRow l i) (col i)
def SwitchSite.guard (s : SwitchSite) (x : Nat) : Prop := x+1=s.column ∨ x=s.column+5
def SwitchSite.active (s : SwitchSite) (x : Nat) : Prop := s.column≤x ∧ x<s.column+5

/-- Input conditions on the printed digits in a 19-row window. A side guard
    is the first exterior column, if that column lies inside the board.
    Only its even *window* rows need horizontally uniform adjacent digits.
    The switch may touch the left edge, right edge, or both. -/
structure PrintedSwitch (b : Board) (s : SwitchSite) (ref : Fin 24) : Prop where
  room : s.row+18 < b.height ∧ s.column+4 < b.width
  cores : ∀ l i, b.label (s.core (l,i)) = coreDigit (pose (layerStart ref l)) i
  collars : ∀ l i, b.label (s.collar l i) = collarDigit (pose (layerStart ref l)) i
  guardDigits : ∀ k x, k ≤ 18 → k % 2 = 0 → s.guard x → b.inside (s.row+k,x) →
    UniformAt b (s.row+k,x)

/-- A global endpoint condition, independent of all seam and mate choices.
    The end-frame part of the reduction must place both endpoints elsewhere. -/
def EndpointsOutside (vs : List Visit) (s : SwitchSite) : Prop :=
  ∀ k x, k ≤ 18 → (s.active x ∨ s.guard x) → InternalVisit vs (s.row+k,x)

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem switch_bounds : (∀ l i, coreRow l i ≤ 18 ∧ collarRow l i ≤ 18) ∧
    (∀ i, col i ≤ 4) := by decide

theorem PrintedSwitch.inside {b s ref} (h : PrintedSwitch b s ref)
    {k x : Nat} (hk : k ≤ 18) (hx : x ≤ 4) : b.inside (s.atRC k x) := by
  unfold Board.inside SwitchSite.atRC; have := h.room; dsimp; omega

theorem PrintedSwitch.guard_vertical {b s ref vs} (h : PrintedSwitch b s ref) (r : Route b vs)
    (ends : EndpointsOutside vs s) {k x} (bound : k ≤ 18)
    (guard : s.guard x) (inBoard : b.inside (s.row+k,x)) : VerticalAt vs (s.row+k,x) := by
  have evenRow (t : Nat) (ht : t ≤ 18) (ev : t%2=0) : VerticalAt vs (s.row+t,x) := by
    have room := h.room
    have xi : x < b.width := inBoard.2
    have inside : b.inside (s.row+t,x) := ⟨by dsimp; omega,xi⟩
    exact r.vertical_of_uniform inside (ends t x ht (Or.inr guard)) (h.guardDigits t x ht ev guard inside)
  by_cases even : k%2=0
  · exact evenRow _ bound even
  have lo := (evenRow (k-1) (by omega) (by omega)).2.symm
  have hi := (evenRow (k+1) (by omega) (by omega)).1.symm
  change Uses vs (s.row+(k-1)+1,x) (s.row+(k-1),x) at lo
  change Uses vs (s.row+(k+1)-1,x) (s.row+(k+1),x) at hi
  have a : s.row+(k-1)+1=s.row+k := by omega
  have a' : s.row+(k-1)=s.row+k-1 := by omega
  have c : s.row+(k+1)-1=s.row+k := by omega
  rw [a,a'] at lo
  rw [c,← Nat.add_assoc] at hi
  exact ⟨lo, hi⟩

/-- Actual route edges cannot cross a side of the five-column interval.
    Uniformity forces every other guard square vertical, and their vertical
    edges in turn saturate the remaining guard squares. -/
theorem PrintedSwitch.no_side_exit {b s ref vs} (h : PrintedSwitch b s ref) (r : Route b vs)
    (ends : EndpointsOutside vs s) {k x q} (bound : k ≤ 18) (active : s.active x)
    (edge : Uses vs (s.row+k,x) q) : s.active q.2 := by
  have hq := edge.second_inside r
  obtain ⟨d,adj⟩ := edge.grid_step r
  by_cases ok : s.active q.2
  · exact ok
  apply False.elim
  have side : s.guard q.2 ∧ q.1=s.row+k ∧ q.2≠x := by
    unfold SwitchSite.guard SwitchSite.active at *; cases d <;>
      simp only [RollDir.adjacent] at adj <;> omega
  have eq : (s.row+k,q.2) = q := Prod.ext side.2.1.symm rfl
  have vert := h.guard_vertical r ends bound side.1 (eq ▸ hq)
  rw [eq] at vert
  have diff : (q.1-1,q.2) ≠ (q.1+1,q.2) := by
    intro e; have := congrArg Prod.fst e; dsimp at this; omega
  rcases r.only_two vert.1 vert.2 diff edge.symm with e | e <;>
    exact side.2.2 (congrArg Prod.snd e).symm

private theorem collar_digits_by_column : ∀ (l : Layer) (i : Cell) (x : Fin 5),
    ∃ j : Cell, col j=x.val ∧ collarRow l j=collarRow l i ∧
      ((j.val < 5) ↔ (i.val < 5)) := by
  intro l i x
  by_cases a : i.val < 5
  · exact ⟨⟨x.val, by omega⟩, by simp [col,x.isLt], by simp [collarRow,x.isLt,a], by simp_all⟩
  · refine ⟨⟨9-x.val,by omega⟩, ?_, ?_, ?_⟩ <;>
      simp [col, collarRow, a, show ¬ 9-x.val < 5 by omega] <;> omega

theorem PrintedSwitch.collar_vertical {b s ref vs} (h : PrintedSwitch b s ref) (r : Route b vs)
    (ends : EndpointsOutside vs s) (l : Layer) (i : Cell) : VerticalAt vs (s.collar l i) := by
  have bound := (switch_bounds.1 l i).2
  have inX : s.active (s.column+col i) := by have := switch_bounds.2 i; unfold SwitchSite.active; omega
  apply r.vertical_of_no_horizontal (h.inside bound (switch_bounds.2 i)) (ends _ _ bound (Or.inl inX))
  intro q eq same
  have inside := h.no_side_exit r ends bound inX eq
  let x : Fin 5 := ⟨q.2-s.column,by unfold SwitchSite.active at inside; omega⟩
  obtain ⟨j,coord,rowEq,half⟩ := collar_digits_by_column l i x
  have sameSquare : s.collar l j=q := by
    apply Prod.ext
    · change s.row+collarRow l j=_; rw [rowEq]; exact same
    · change s.column+col j=_; rw [coord]; dsimp [x]; unfold SwitchSite.active at inside; omega
  have sameDigit : b.label (s.collar l i) = b.label q := by
    rw [← sameSquare,h.collars,h.collars]
    unfold collarDigit
    by_cases halfi : i.val < 5
    · simp [halfi,half.mpr halfi]
    · have hj : ¬ j.val < 5 := fun hj => halfi (half.mp hj)
      rw [if_neg halfi,if_neg hj]
  obtain ⟨a,z,ha,hz,steps⟩ := eq
  exact (r.same_row_changes steps (by simpa only [ha,hz] using same)) (by simpa only [ha,hz] using sameDigit)

end DiceReduction
