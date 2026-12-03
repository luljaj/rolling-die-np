import DiceReduction.ReadModes

namespace DiceReduction.Printer
open DiceSwitch Strip

theorem before_vertical {w} (six : 6≤w) (pre tail : List Gate) {vs : List Visit}
    (r : Route (render w (by omega) (pre++tail)) vs) (x : Nat) (hx : x<w) :
    VerticalAt vs (11+spanSum pre,x) := by
  have rows : 11+spanSum pre < 13+spanSum (pre++tail) := by simp;omega
  have label (x : Nat) (hx : x<w) :
      (render w (by omega) (pre++tail)).label (11+spanSum pre,x)=3 :=
    (label_before_body _ _ _ _ hx).trans ((by decide : ∀ q: Phase, (bgPose 3 q).top=3) _)
  apply r.vertical_of_uniform ⟨rows,hx⟩
  · apply other_cells_internal six _ r <;> intro h <;> have := congrArg Prod.fst h <;>
      change 11+_ = 0 at this <;> omega
  · rintro ⟨y,z⟩ hz (h|h)
    all_goals have row : y=11+spanSum pre := h.1.symm
    all_goals subst y; exact (label _ hz.2).trans (label _ hx).symm

private theorem outer_color {w} (wp : 0<w) (pre tail : List Gate) (a : Nat) (k : Fin 20)
    (odd : k.val%2=1) (x : Nat) (hx : x<w) (outer : x≤a ∨ a+4≤x ∨ 17≤k.val) :
    (render w wp (pre ++ .switch a::tail)).label (12+spanSum pre+k.val,x)=(bg k.val 0).val := by
  rw [label_in_gate _ _ _ _ (show k.val<span (.switch a) from k.isLt) hx]
  simp only [bandDigit]; split
  · rename_i fit
    let j : Fin 5 := ⟨x-a,by omega⟩
    have out : j.val=0 ∨ j.val=4 ∨ 17≤k.val := by dsimp [j];omega
    have tab : ∀ (ph : Phase) (k : Fin 20) (j : Fin 5), k.val%2=1 →
        j.val=0 ∨ j.val=4 ∨ 17≤k.val → (switchPose ph k j).top=(bg k.val 0).val := by decide
    exact tab _ _ _ odd out
  · have tab : ∀ (y : Fin 20) (q : Phase), y.val%2=1 → (bgPose (phase y.val) q).top=(bg y.val 0).val := by decide
    exact tab k _ odd

/-- Odd background rows force vertical passage in every exterior column.
    The last two odd rows force vertical passage across the entire board. -/
theorem switch_odd_vertical {w} (six : 6≤w) (pre tail : List Gate) (a : Nat) {vs : List Visit}
    (r : Route (render w (by omega) (pre ++ .switch a::tail)) vs)
    (k : Fin 20) (odd : k.val%2=1) (x : Nat) (hx : x<w) (outside : x<a ∨ a+5≤x ∨ 17≤k.val) :
    VerticalAt vs (12+spanSum pre+k.val,x) := by
  have rows : 12+spanSum pre+k.val < 13+spanSum (pre++ .switch a::tail) := by simp [span];omega
  apply r.vertical_of_uniform ⟨rows,hx⟩
  · apply other_cells_internal six _ r <;> intro eq <;> have := congrArg Prod.fst eq <;>
      change 12+_+_=0 at this <;> omega
  · rintro ⟨y,z⟩ hq (adj|adj)
    all_goals have row : y=12+spanSum pre+k.val := adj.1.symm
    all_goals subst y
    all_goals have near : x+1=z ∨ x=z+1 := by first | exact Or.inl adj.2 | exact Or.inr adj.2
    all_goals
      exact (outer_color (w:=w) (by omega) pre tail a k odd z hq.2 (by omega)).trans
        (outer_color _ pre tail a k odd x hx (by omega)).symm

theorem inactive_step {w} (six : 6≤w) (pre tail : List Gate) (a : Nat) {vs : List Visit}
    (r : Route (render w (by omega) (pre ++ .switch a::tail)) vs) (x : Nat) (hx : x<w)
    (outside : x<a ∨ a+5≤x) (k : Fin 19) :
    Uses vs (12+spanSum pre+k.val,x) (12+spanSum pre+(k.val+1),x) := by
  by_cases odd : k.val%2=1
  · have out := (switch_odd_vertical six pre tail a r ⟨k.val,by omega⟩ odd x hx (by omega)).2
    exact out
  · have out := (switch_odd_vertical six pre tail a r ⟨k.val+1,by omega⟩
      (show (k.val+1)%2=1 by omega) x hx (by omega)).1.symm
    change Uses vs (12+spanSum pre+(k.val+1)-1,x) _ at out
    rwa [show 12+spanSum pre+(k.val+1)-1=12+spanSum pre+k.val by omega] at out

end DiceReduction.Printer
