import DiceReduction.TilesRigidBoundary
import DiceReduction.SwitchPlacement

namespace DiceReduction.Tiles.RigidBoundary
open Printer (render spanSum phase Phase)

def mirrorAt (w a : Nat) := decide (w ≤ a+2)
def leftAt (w a : Nat) := if a+2 < w then a else a-1

theorem labelAbove {w : Nat} (wp : 0 < w) (pre : List Strip.Gate) (g : Strip.Gate)
    (tail : List Strip.Gate) (x : Nat) (hx : x < w) :
    (render w wp (pre ++ g :: tail)).label (11+spanSum pre,x) = (Printer.bg 3 x).val := by
  rw [Printer.render_label _ _ (by simp; omega) hx]
  cases pre with
  | nil => rfl
  | cons v vs =>
    have pg : 0 < Printer.span v := by cases v <;> simp [Printer.span]
    have hp : 0 < spanSum (v::vs) := by simp; omega
    simp only [Printer.printed,dif_neg (show ¬ (11+spanSum (v::vs)<10 ∧ x<6) by omega),
      if_neg (show ¬ 11+spanSum (v::vs)<12 by omega)]
    rw [show 11+spanSum (v::vs)-12 = spanSum (v::vs)-1 by omega,
      Printer.before_body _ _ _ _ (by simp)]

private theorem phase_eq {a b : Nat} (h : a%4=b%4) : phase a = phase b := Fin.ext h

private theorem bg_eq {y x k u : Nat} (hy : y%4=k%4) (hx : x%4=u%4) :
    (Printer.bg y x).val = (Printer.bg k u).val := by
  change (Printer.bgPose (phase y) (phase x)).top = (Printer.bgPose (phase k) (phase u)).top
  rw [phase_eq hy,phase_eq hx]

/-- All digits physically accessible from the three adjacent columns, even
    when the piece is reflected at the right wall. Index u=0 or 4 denotes
    the adjacent guard, when that guard square is on the board. -/
theorem halo_label {w a : Nat} (six : 6 ≤ w) (fits : a+2 ≤ w)
    (pre tail : List Strip.Gate) (k u z : Nat) (kr : k < 15) (uc : u < 5)
    (hz : z < w) (offset : z+1 = leftAt w a + u) :
    (render w (by omega) (pre ++ .rigid a :: tail)).label ((11+spanSum pre)+k,z) =
      halo (phase (leftAt w a)) (mirrorAt w a) k u := by
  have colEq : z % 4 = ((phase (leftAt w a)).val+u+3) % 4 := by dsimp [phase]; omega
  by_cases zero : k=0
  · subst k
    simp only [Nat.add_zero, labelAbove _ _ _ _ _ hz]
    simp only [halo,show ¬ (1 ≤ 0 ∧ 0 ≤ 13 ∧ 1 ≤ u ∧ u ≤ 3) by omega,dif_neg]
    exact bg_eq rfl colEq
  · have kg : k-1 < Printer.span (.rigid a) := by change k-1<16; omega
    rw [show 11+spanSum pre+k=12+spanSum pre+(k-1) by omega,Printer.label_in_gate _ _ _ _ kg hz]
    have bg' := bg_eq (show (k-1)%4=(k+3)%4 by omega) colEq
    by_cases real : 1 ≤ k ∧ k ≤ 13 ∧ 1 ≤ u ∧ u ≤ 3
    · have yOK : k-1 < 13 := by omega
      simp only [halo,dif_pos real,Printer.bandDigit,dif_pos yOK]
      by_cases normal : a+2<w
      · have base : leftAt w a = a := if_pos normal
        rw [base] at offset ⊢
        have zOK : a ≤ z ∧ z < a+3 := by omega
        have mode : mirrorAt w a = false := by simp [mirrorAt]; omega
        simp [normal,zOK,mode,show z-a=u-1 by omega]
      · have base : leftAt w a = a-1 := if_neg normal
        rw [base] at offset ⊢
        have zOK : z ≤ a+1 ∧ a+1 < z+3 := by omega
        have mode : mirrorAt w a = true := by simp [mirrorAt]; omega
        have ph : phase (a+1) = phase ((phase (a-1)).val+2) := by
          apply phase_eq
          dsimp [phase]
          omega
        simp [normal,zOK,mode,ph,show a+1-z=3-u by omega]
    · simp only [halo,dif_neg real,Printer.bandDigit]
      by_cases yOK : k-1<13
      · simp only [dif_pos yOK]
        by_cases normal : a+2<w
        · have base : leftAt w a = a := if_pos normal
          rw [base] at offset
          simp only [normal,if_true,dif_neg (show ¬ (a≤z ∧ z<a+3) by omega)]
          exact bg'
        · have base : leftAt w a = a-1 := if_neg normal
          rw [base] at offset
          simp only [normal,if_false,dif_neg (show ¬ (z≤a+1 ∧ a+1<z+3) by omega)]
          exact bg'
      · simp only [dif_neg yOK]
        exact bg'

end DiceReduction.Tiles.RigidBoundary
