import DiceReduction.TilesRigidRoute
import DiceReduction.TilesRigidBand

namespace DiceReduction.Tiles.RigidBoundary
open DiceSwitch
open Printer (render phase spanSum)

def cell (k : Fin 15) (j : Fin 3) : C := ⟨3*k.val+j.val,by change _ < 45; omega⟩
theorem cell_rc : ∀ (k : Fin 15) (j : Fin 3), y (cell k j) = k.val ∧ x (cell k j) = j.val := by decide

theorem site_cell (pre : List Strip.Gate) (w a : Nat) (k : Fin 15) (j : Fin 3) :
    site pre w a (cell k j) = (11+spanSum pre+k.val,leftAt w a+j.val) :=
  by simp [site,(cell_rc k j).1,(cell_rc k j).2]

private theorem atWall : ∀ (m : Bool) (k : Fin 15),
    uses (expectedPair m (cell k 0)) 3 = false ∧ uses (expectedPair m (cell k 2)) 1 = false := by decide

def outside (w a z : Nat) : Prop := z < leftAt w a ∨ leftAt w a+3 ≤ z

private theorem bgOdd (y : Nat) (odd : y%2=1) (z v : Nat) :
    (Printer.bg y z).val = (Printer.bg y v).val := by
  have e : ∀ k h j : Printer.Phase, k.val%2=1 → (Printer.bgPose k h).top =
      (Printer.bgPose k j).top := by decide
  apply e
  dsimp [phase]; omega

variable {w a : Nat} (six : 6 ≤ w) (fits : a+2 ≤ w) (pre tail : List Strip.Gate)
variable {vs : List Visit} (r : Route (render w (by omega) (pre ++ .rigid a :: tail)) vs)

include fits r in
private theorem noSeam {k u v : Nat} (short : k < 14) (out : outside w a u)
    (core : leftAt w a ≤ v ∧ v < leftAt w a+3) :
    ¬ Uses vs (12+spanSum pre+k,u) (12+spanSum pre+k,v) := by
  intro edge
  obtain ⟨d,adj⟩ := Uses.grid_step r edge
  have cols : u+1=v ∨ v+1=u := by
    cases d <;> simp [RollDir.adjacent] at adj <;> omega
  let i : Fin 15 := ⟨k+1,by omega⟩
  have eq (j : Fin 3) : site pre w a (cell i j) = (12+spanSum pre+k,leftAt w a+j.val) := by
    rw [site_cell]; dsimp [i]; congr 1; omega
  rcases out with left | right
  · have vc : v=leftAt w a := by omega
    have e := (uses_at_rigid six fits pre tail r (cell i 0) 3 (12+spanSum pre+k,u)
      (by rw [eq]; change _ = _ ∧ leftAt w a+0=u+1; omega)).mp
    have use := e (by simpa [eq,vc] using edge.symm)
    rw [(atWall _ _).1] at use; contradiction
  · have vc : v=leftAt w a+2 := by omega
    have e := (uses_at_rigid six fits pre tail r (cell i 2) 1 (12+spanSum pre+k,u)
      (by rw [eq]; change _ = _ ∧ leftAt w a+2+1=u; omega)).mp
    have use := e (by simpa [eq,vc] using edge.symm)
    rw [(atWall _ _).2] at use; contradiction

private theorem late_digit (k : Fin 16) (late : 13 ≤ k.val) (z : Nat) (hz : z < w) :
    (render w (by omega) (pre ++ .rigid a :: tail)).label (12+spanSum pre+k.val,z) =
      (Printer.bg k.val z).val := by
  rw [Printer.label_in_gate _ _ _ _ (show k.val < Printer.span (.rigid a) from k.isLt) hz]
  simp [Printer.bandDigit, show ¬ k.val < 13 by omega]

include fits r in
/-- On odd background rows, an exterior neighbor cannot use an edge into
    the three-column piece: that side edge is already excluded on its inside.
    All horizontal edges between background cells violate their top labels. -/
theorem odd_vertical (k : Fin 16) (odd : k.val%2=1) (z : Nat) (hz : z < w)
    (isBackground : outside w a z ∨ 13 ≤ k.val) :
    VerticalAt vs (12+spanSum pre+k.val,z) := by
  let row := 12+spanSum pre+k.val
  have room : (render w (by omega) (pre ++ .rigid a :: tail)).inside (row,z) := by
    change 12+spanSum pre+k.val < 13+spanSum (pre ++ .rigid a :: tail) ∧ z<w
    simp only [Printer.spanSum_append,Printer.spanSum_cons,Printer.span]
    omega
  have mid : InternalVisit vs (row,z) := by
    apply Printer.other_cells_internal six _ r <;> intro eq <;>
      have h := congrArg Prod.fst eq <;> change 12+spanSum pre+k.val=0 at h <;> omega
  apply r.vertical_of_no_horizontal room mid
  rintro ⟨v,u⟩ edge same
  change row = v at same; subst v
  have hu : u < w := (Uses.second_inside r edge).2
  obtain ⟨i,j,hi,hj,n⟩ := edge
  have different := r.same_row_changes n (by rw [hi,hj])
  rw [hi,hj] at different
  by_cases late : 13 ≤ k.val
  · apply different
    rw [late_digit six pre tail k late z hz,late_digit six pre tail k late u hu]
    exact bgOdd k.val odd z u
  · have outsideZ : outside w a z := isBackground.resolve_right late
    by_cases outsideU : outside w a u
    · apply different
      rw [outside_digit six fits pre tail k z hz outsideZ,outside_digit six fits pre tail k u hu outsideU]
      exact bgOdd k.val odd z u
    · apply noSeam six fits pre tail r (by omega : k.val < 14) outsideZ (v:=u)
        (by unfold outside at outsideU; omega)
      exact ⟨i,j,hi,hj,n⟩

include r in
theorem above_vertical (z : Nat) (hz : z < w) :
    VerticalAt vs (11+spanSum pre,z) := by
  let row := 11+spanSum pre
  have hp : (render w (by omega) (pre ++ .rigid a :: tail)).inside (row,z) := by
    change 11+spanSum pre < 13+spanSum (pre ++ .rigid a :: tail) ∧ z<w
    simp; omega
  have mid : InternalVisit vs (row,z) := by
    apply Printer.other_cells_internal six _ r <;> intro eq <;>
      have h := congrArg Prod.fst eq <;> change 11+spanSum pre=0 at h <;> omega
  apply r.vertical_of_uniform hp mid
  rintro ⟨y,x⟩ inside h
  have rowEq : row = y := h.elim (fun e => e.1) (fun e => e.1)
  subst y
  dsimp [row]
  rw [labelAbove (w:=w) _ pre (.rigid a) tail x inside.2,labelAbove (w:=w) _ pre (.rigid a) tail z hz]
  exact bgOdd 3 (by decide) x z

include fits r in
/-- Every square of every inactive column is passed vertically, as are
    all three padding rows across the full width. -/
theorem all_vertical (k : Fin 16) (z : Nat) (hz : z<w)
    (isBackground : outside w a z ∨ 13 ≤ k.val) :
    VerticalAt vs (12+spanSum pre+k.val,z) := by
  by_cases odd : k.val%2=1
  · exact odd_vertical six fits pre tail r k odd z hz isBackground
  · have even : k.val%2=0 := by omega
    let j : Fin 16 := ⟨k.val+1,by omega⟩
    have jodd : j.val%2=1 := by dsimp [j]; omega
    have down := (odd_vertical six fits pre tail r j jodd z hz
      (isBackground.imp_right (by dsimp [j]; omega))).1.symm
    have up : Uses vs (12+spanSum pre+k.val,z) (12+spanSum pre+k.val-1,z) := by
      by_cases zero : k.val=0
      · have h := (above_vertical six pre tail r z hz).2.symm
        simpa only [zero,Nat.add_zero,show 11+spanSum pre+1=12+spanSum pre by omega,
          show 12+spanSum pre-1=11+spanSum pre by omega] using h
      · let i : Fin 16 := ⟨k.val-1,by omega⟩
        have iodd : i.val%2=1 := by dsimp [i]; omega
        have h := (odd_vertical six fits pre tail r i iodd z hz
          (isBackground.imp_right (by dsimp [i]; omega))).2.symm
        change Uses vs (12+spanSum pre+(k.val-1)+1,z) (12+spanSum pre+(k.val-1),z) at h
        rw [show 12+spanSum pre+(k.val-1)+1=12+spanSum pre+k.val by omega,
          show 12+spanSum pre+(k.val-1)=12+spanSum pre+k.val-1 by omega] at h
        exact h
    refine ⟨up,?_⟩
    change Uses vs (12+spanSum pre+(k.val+1)-1,z) (12+spanSum pre+(k.val+1),z) at down
    simpa only [show 12+spanSum pre+(k.val+1)-1=12+spanSum pre+k.val by omega,
      Nat.add_assoc] using down

end DiceReduction.Tiles.RigidBoundary
