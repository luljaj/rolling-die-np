import DiceReduction.Board

namespace DiceReduction

abbrev Digit := {n : Nat // 1 ≤ n ∧ n ≤ 6}

/-- Print a rectangle as an explicit row-major list of digits. -/
def rectangle (h w : Nat) (hp : 0 < h) (wp : 0 < w) (atCell : Nat → Nat → Digit) : Board where
  height := h
  width := w
  width_pos := wp
  height_pos := hp
  digits := List.ofFn fun i : Fin (h*w) => (atCell (i.val / w) (i.val % w)).val
  size_eq := List.length_ofFn
  valid := by
    intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    exact (atCell _ _).property

theorem rectangle_label {h w : Nat} (hp : 0 < h) (wp : 0 < w) (f : Nat → Nat → Digit)
    {y x : Nat} (hy : y < h) (hx : x < w) :
    (rectangle h w hp wp f).label (y,x) = (f y x).val := by
  have hi : y*w+x < h*w := calc
    y*w+x < y*w+w := Nat.add_lt_add_left hx _
    _ = (y+1)*w := (Nat.succ_mul _ _).symm
    _ ≤ h*w := Nat.mul_le_mul_right _ hy
  have hdiv : (y*w+x)/w = y := by
    rw [Nat.mul_comm y w, Nat.mul_add_div wp, Nat.div_eq_of_lt hx, Nat.add_zero]
  have hmod : (y*w+x)%w = x := by
    rw [Nat.mul_comm y w, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  simp [Board.label, rectangle, hy, hx, List.getElem?_eq_getElem (by simpa using hi :
    y*w+x < (List.ofFn (fun i : Fin (h*w) => (f (i.val/w) (i.val%w)).val)).length), hdiv,hmod]

end DiceReduction
