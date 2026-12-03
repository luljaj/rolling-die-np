import DiceReduction.Board
import DiceReduction.SwitchBoardOrder

namespace DiceReduction
open DiceSwitch

theorem Board.squares_nodup (b : Board) : b.squares.Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro y _
    apply List.pairwise_map.mpr
    exact (List.nodup_range (n := b.width)).imp (by intro a c h eq; exact h (congrArg Prod.snd eq))
  · apply (List.nodup_range (n := b.height)).imp
    intro a c h p hp q hq eq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
    exact h (congrArg Prod.fst eq)

theorem Route.unique_index {b : Board} {vs : List Visit} (r : Route b vs)
    (i j : Fin vs.length) (h : vs[i.val].square = vs[j.val].square) : i = j := by
  have nd := r.squares.nodup_iff.mpr b.squares_nodup
  have distinct (f g : Fin vs.length) (lt : f.val < g.val) :
      vs[f.val].square ≠ vs[g.val].square := by
    intro eq
    apply List.pairwise_iff_getElem.mp nd f.val g.val (by simp) (by simp) lt
    exact (List.getElem_map Visit.square).trans (eq.trans (List.getElem_map Visit.square).symm)
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · exact (distinct i j lt h).elim
  · exact eq
  · exact (distinct j i gt h.symm).elim

theorem Route.locate {b : Board} {vs : List Visit} (r : Route b vs)
    {p : Square} (hp : b.inside p) : ∃ i : Fin vs.length, vs[i.val].square = p := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (r.squares.mem_iff.mpr ((b.mem_squares p).mpr hp))
  obtain ⟨i, hi, hv⟩ := List.mem_iff_getElem.mp hv
  exact ⟨⟨i,hi⟩, congrArg Visit.square hv⟩

noncomputable def Route.time {b : Board} {vs : List Visit} (r : Route b vs)
    (p : Square) (hp : b.inside p) : Fin vs.length := Classical.choose (r.locate hp)

theorem Route.time_square {b : Board} {vs : List Visit} (r : Route b vs)
    (p : Square) (hp : b.inside p) : vs[(r.time p hp).val].square = p :=
  Classical.choose_spec (r.locate hp)

theorem Consecutive.at_pair {α : Type} {rel : α → α → Prop} {xs : List α}
    (h : Consecutive rel xs) (i : Nat) (bound : i+1 < xs.length) : rel xs[i] xs[i+1] := by
  match xs, i with
  | _ :: _ :: _, 0 => exact h.1
  | _ :: a :: t, i+1 => exact Consecutive.at_pair h.2 i (by simpa using bound)

def RollDir.opposite : RollDir → RollDir
  | .north => .south | .south => .north | .west => .east | .east => .west

theorem StepIn.reverse {d : RollDir} {a v : Visit} (h : StepIn d a v) :
    StepIn d.opposite v a := by
  rcases h with ⟨side, roll⟩
  refine ⟨?_, ?_⟩
  · cases d <;> simp_all [RollDir.opposite, RollDir.adjacent, eq_comm]
  · rw [← roll]
    have reversePose : ∀ (dir : RollDir) (s : Fin 24),
        dir.opposite.roll (dir.roll (pose s)) = pose s := by
      intro dir; cases dir <;> decide
    exact reversePose d a.orientation

theorem legal_move_symm {v w : Visit} (h : LegalMove v w) : LegalMove w v := by
  rcases h with n | e | s | w'
  · exact Or.inr (Or.inr (Or.inl n.reverse))
  · exact Or.inr (Or.inr (Or.inr e.reverse))
  · exact Or.inl s.reverse
  · exact Or.inr (Or.inl w'.reverse)

def NeighborTime {n : Nat} (i j : Fin n) : Prop := i.val+1=j.val ∨ j.val+1=i.val

theorem Route.step_neighbor {b : Board} {vs : List Visit} (r : Route b vs)
    {i j : Fin vs.length} (h : NeighborTime i j) : LegalMove vs[i.val] vs[j.val] := by
  have forward (a c : Fin vs.length) (step : a.val+1=c.val) : LegalMove vs[a.val] vs[c.val] := by
    have mv := r.moves.at_pair a.val (by omega : a.val+1 < vs.length)
    simpa only [step] using mv
  exact h.elim (forward i j) (fun rev => legal_move_symm (forward j i rev))

theorem horizontal_top_changes : ∀ i : Fin 24,
    (east (pose i)).top ≠ (pose i).top ∧ (west (pose i)).top ≠ (pose i).top := by decide

/-- A route edge between cells in the same row must change the printed digit.
    This applies without any hypothesis about the die's current orientation. -/
theorem Route.same_row_changes {b : Board} {vs : List Visit} (r : Route b vs)
    {i j : Fin vs.length} (h : NeighborTime i j)
    (same : vs[i.val].square.1 = vs[j.val].square.1) :
    b.label vs[i.val].square ≠ b.label vs[j.val].square := by
  have lab (z : Fin vs.length) := r.labels vs[z.val] (List.getElem_mem _)
  rw [← lab i, ← lab j]
  rcases r.step_neighbor h with ⟨coord, _⟩ | ⟨_, roll⟩ | ⟨coord,_⟩ | ⟨_,roll⟩
  · have impossible : vs[i.val].square.1 = vs[j.val].square.1 + 1 := coord.1
    omega
  · rw [← roll]; exact (horizontal_top_changes _).1.symm
  · have impossible : vs[i.val].square.1 + 1 = vs[j.val].square.1 := coord.1
    omega
  · rw [← roll]; exact (horizontal_top_changes _).2.symm

/-- An interior visit flanked by equal-digit horizontal neighbors takes
    both vertical edges (at a side wall only the existing neighbor matters).
    The two conclusions allow either direction of traversal. -/
theorem Route.uniform_vertical {b : Board} {vs : List Visit} (r : Route b vs)
    (u v w : Fin vs.length) (left : u.val+1=v.val) (right : v.val+1=w.val)
    (uniform : ∀ j : Fin vs.length, NeighborTime v j →
      vs[j.val].square.1 = vs[v.val].square.1 →
      b.label vs[j.val].square = b.label vs[v.val].square) :
    (StepIn .north vs[v.val] vs[u.val] ∧ StepIn .south vs[v.val] vs[w.val]) ∨
    (StepIn .south vs[v.val] vs[u.val] ∧ StepIn .north vs[v.val] vs[w.val]) := by
  have vertical (j : Fin vs.length) (hj : NeighborTime v j) :
      StepIn .north vs[v.val] vs[j.val] ∨ StepIn .south vs[v.val] vs[j.val] := by
    have impossible (same : vs[v.val].square.1 = vs[j.val].square.1) : False :=
      r.same_row_changes hj same (uniform j hj same.symm).symm
    rcases r.step_neighbor hj with n | e | s | west
    · exact Or.inl n
    · exact (impossible e.1.1).elim
    · exact Or.inr s
    · exact (impossible west.1.1).elim
  have diff : vs[u.val].square ≠ vs[w.val].square := by
    intro eq
    have := congrArg Fin.val (r.unique_index u w eq)
    omega
  rcases vertical u (Or.inr left) with up | down <;> rcases vertical w (Or.inl right) with up' | down'
  · apply False.elim; apply diff; apply Prod.ext
    · exact Nat.add_right_cancel (up.1.1.symm.trans up'.1.1)
    · exact up.1.2.symm.trans up'.1.2
  · exact Or.inl ⟨up, down'⟩
  · exact Or.inr ⟨down, up'⟩
  · apply False.elim; apply diff; apply Prod.ext
    · exact down.1.1.symm.trans down'.1.1
    · exact down.1.2.symm.trans down'.1.2

end DiceReduction
