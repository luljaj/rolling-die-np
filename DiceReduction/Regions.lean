import DiceReduction.Sections

namespace DiceReduction.Network

def rectRows (start height width : Nat) : List Square :=
  (List.range' start height).flatMap fun y => (List.range width).map fun x => (y,x)

def rectCols (start height width : Nat) : List Square :=
  (List.range width).flatMap fun x => (List.range' start height).map fun y => (y,x)

theorem rectRows_append (start h k w : Nat) :
    rectRows start h w ++ rectRows (start+h) k w = rectRows start (h+k) w := by
  unfold rectRows; rw [←List.flatMap_append,List.range'_append_1]

private theorem flatCons {α β : Type} (xs : List α) (f : α→β) (g : α→List β) :
    (xs.flatMap (fun x => f x :: g x)).Perm (xs.map f ++ xs.flatMap g) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons h t ih =>
    simp only [List.flatMap_cons,List.map_cons,List.cons_append]
    apply List.Perm.cons
    exact (ih.append_left (g h)).trans (List.perm_append_comm_assoc _ _ _)

theorem transpose {α β γ : Type} (xs : List α) (ys : List β) (f : α→β→γ) :
    (xs.flatMap (fun x => ys.map (f x))).Perm (ys.flatMap fun y => xs.map (fun x => f x y)) := by
  induction xs with
  | nil => simp
  | cons h t ih =>
    simp only [List.flatMap_cons,List.map_cons]
    exact (ih.append_left _).trans (flatCons ys (f h) (fun y => t.map (fun x => f x y))).symm

theorem rectCols_perm_rows (start h w : Nat) : (rectCols start h w).Perm (rectRows start h w) :=
  transpose _ _ _

theorem full_rectangle (b : Board) : rectRows 0 b.height b.width=b.squares := by
  simp [rectRows,Board.squares,List.range_eq_range']

private theorem range_shift (start n : Nat) : (List.range n).map (fun x => start+x) = List.range' start n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ,List.range'_concat,ih]

theorem finiteRows (start n : Nat) : (List.finRange n).map (fun y => start+y.val) = List.range' start n := by
  rw [←range_shift]
  have eq : (List.finRange n).map Fin.val=List.range n := by
    apply List.ext_getElem (by simp)
    intro i h j; simp
  rw [←eq,List.map_map]; rfl

theorem switchRegion_perm_rows (w start : Nat) :
    (Printer.switchRegion w start).Perm (rectRows start 20 w) := by
  unfold Printer.switchRegion
  have eq : (List.range w).flatMap (fun x => (List.finRange 20).map (fun y => (start+y.val,x))) =
      rectCols start 20 w := by
    unfold rectCols
    rw [←finiteRows start 20]; simp only [List.map_map,Function.comp_def]
  exact eq ▸ rectCols_perm_rows start 20 w

end DiceReduction.Network
