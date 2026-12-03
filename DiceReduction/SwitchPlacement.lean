import DiceReduction.Endpoints
import DiceReduction.SwitchBoard

namespace DiceReduction.Printer
open DiceSwitch Strip

@[simp] theorem spanSum_nil : spanSum [] = 0 := rfl
@[simp] theorem spanSum_cons (g : Gate) (gs : List Gate) :
    spanSum (g::gs) = span g + spanSum gs := rfl
@[simp] theorem spanSum_append (l r : List Gate) :
    spanSum (l++r) = spanSum l + spanSum r := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih,Nat.add_assoc]

theorem body_skip (w : Nat) (pre tail : List Gate) (k x : Nat) :
    bodyDigit w (pre++tail) (spanSum pre + k) x = bodyDigit w tail k x := by
  induction pre with
  | nil => simp
  | cons g gs ih =>
    simp only [List.cons_append, spanSum_cons, bodyDigit]
    rw [if_neg (by omega), show span g + spanSum gs + k - span g = spanSum gs + k by omega]
    exact ih

private theorem lastRow (w : Nat) (g : Gate) (x : Nat) :
    bandDigit w g (span g - 1) x = bg 3 x := by
  cases g with
  | rigid a =>
    simp only [span,bandDigit,show ¬16-1<13 by decide,dif_neg]; rfl
  | switch a =>
    have outer : ∀ (ph : Phase) (j : Fin 5), (switchDigit ph 19 j).val = 3 := by decide
    have background : ∀ ph : Phase, (bgPose 3 ph).top = 3 := by decide
    apply Subtype.ext
    simp only [span,bandDigit]
    split
    · exact (outer _ _).trans (background (phase x)).symm
    · rfl

theorem before_body (w : Nat) (pre tail : List Gate) (x : Nat) (h : pre ≠ []) :
    bodyDigit w (pre++tail) (spanSum pre - 1) x = bg 3 x := by
  induction pre with
  | nil => contradiction
  | cons g gs ih =>
    have pos (g : Gate) : 0 < span g := by cases g <;> simp [span]
    cases gs with
    | nil =>
      simp only [List.cons_append, List.nil_append, spanSum_cons, spanSum_nil, Nat.add_zero, bodyDigit]
      rw [if_pos (by have := pos g; omega), lastRow]
    | cons v vs =>
      simp only [List.cons_append, spanSum_cons,bodyDigit] at *
      have hspan := pos v
      rw [if_neg (by omega)]
      rw [show span g + (span v + spanSum vs) - 1 - span g = span v + spanSum vs - 1 by omega]
      exact ih (by simp)

def site (pre : List Gate) (a : Nat) : SwitchSite := ⟨11+spanSum pre,a⟩

theorem label_before_body {w : Nat} (wp : 0 < w) (pre tail : List Gate) (x : Nat) (hx : x < w) :
    (render w wp (pre ++ tail)).label (11+spanSum pre,x) = (bg 3 x).val := by
  rw [render_label _ _ (by simp; omega) hx]
  cases pre with
  | nil => rfl
  | cons g gs =>
    have pg : 0 < span g := by cases g <;> simp [span]
    have hpos : 0 < spanSum (g::gs) := by simp; omega
    simp only [printed, dif_neg (show ¬ (11+spanSum (g::gs)<10 ∧ x<6) by omega),
      if_neg (show ¬ 11+spanSum (g::gs)<12 by omega)]
    rw [show 11+spanSum (g::gs)-12 = spanSum (g::gs)-1 by omega, before_body _ _ _ _ (by simp)]

theorem label_in_gate {w : Nat} (wp : 0 < w) (pre : List Gate)
    (g : Gate) (tail : List Gate) {k x : Nat} (hk : k < span g) (hx : x < w) :
    (render w wp (pre ++ g :: tail)).label (12+spanSum pre+k,x) = (bandDigit w g k x).val := by
  rw [render_label _ _ (by simp; omega) hx]
  simp only [printed, dif_neg (show ¬ (12+spanSum pre+k<10 ∧ x<6) by omega),
    if_neg (show ¬ 12+spanSum pre+k<12 by omega)]
  rw [show 12+spanSum pre+k-12 = spanSum pre+k by omega, body_skip]
  simp [bodyDigit,hk]

/-- All nineteen printed rows in the window, including the collar above
    the switch (which belongs to the previous band or the initial frame). -/
def windowDigit (ph : Phase) (k : Fin 19) (j : Fin 5) : Nat :=
  if k.val = 0 then 3 else (switchPose ph ⟨k.val-1,by omega⟩ j).top

private theorem window_lookup {w : Nat} (wp : 0 < w) (pre : List Gate)
    (a : Nat) (tail : List Gate) (fits : a+5 ≤ w) (k : Fin 19) (j : Fin 5) :
    (render w wp (pre ++ .switch a :: tail)).label ((site pre a).atRC k.val j.val) =
    windowDigit (phase a) k j := by
  have hx : a+j.val < w := by omega
  change (render _ _ _).label (11+spanSum pre+k.val,a+j.val) = _
  by_cases kz : k.val=0
  · simp only [kz,Nat.add_zero]
    rw [label_before_body _ _ _ _ hx]
    have b3 : ∀ q : Phase, (bgPose 3 q).top = 3 := by decide
    simpa only [windowDigit,kz,if_pos rfl] using b3 (phase (a+j.val))
  · rw [show 11+spanSum pre+k.val = 12+spanSum pre+(k.val-1) by omega,
      label_in_gate _ _ _ _ (show k.val-1 < span (.switch a) by change k.val-1 < 20; omega) hx]
    have hg : k.val-1<20 ∧ a ≤ a+j.val ∧ a+j.val<a+5 := by omega
    simp [bandDigit,hg,windowDigit,kz,switchDigit]
    congr 2; apply Fin.ext; dsimp; omega

def refIndex (ph : Phase) : Fin 24 :=
  -- The reference, east, twice east and west are the four phase representatives
  -- in the explicit 24-pose enumeration.
  ⟨4*ph.val,by omega⟩

private theorem frame_reference : ∀ ph : Phase, pose (refIndex ph) = bgPose 0 ph := by decide

private theorem digitsCore : ∀ (a : Phase) (l : Layer) (i : Cell),
    windowDigit a ⟨coreRow l i,by have := (switch_bounds.1 l i).1; omega⟩
      ⟨col i,by have := switch_bounds.2 i; omega⟩ =
    coreDigit (turns south l.val (bgPose 0 a)) i := by decide

private theorem digitsCollar : ∀ (a : Phase) (l : Layer) (i : Cell),
    windowDigit a ⟨collarRow l i,by have := (switch_bounds.1 l i).2; omega⟩
      ⟨col i,by have := switch_bounds.2 i; omega⟩ =
    collarDigit (turns south l.val (bgPose 0 a)) i := by decide

private theorem guard_color {w : Nat} (wp : 0<w) (pre tail : List Gate) (a : Nat)
    (fits : a+5≤w) (k : Fin 19) (even : k.val%2=0) (x : Nat) (hx : x<w)
    (outer : x≤a ∨ a+4≤x) :
    (render w wp (pre ++ .switch a :: tail)).label (11+spanSum pre+k.val,x) =
      (bg (k.val+3) 0).val := by
  by_cases hx' : a≤x ∧ x<a+5
  · let j : Fin 5 := ⟨x-a,by omega⟩
    have exterior : j=0 ∨ j=4 := by
      rcases outer with h | h
      · left; apply Fin.ext; dsimp [j]; omega
      · right; apply Fin.ext; dsimp [j]; omega
    have tab : ∀ (ph : Phase) (k : Fin 19) (j : Fin 5), k.val%2=0 →
        j=0 ∨ j=4 → windowDigit ph k j = (bg (k.val+3) 0).val := by decide
    have lookup := window_lookup wp pre a tail fits k j
    change (render w wp _).label (11+spanSum pre+k.val,a+(x-a)) = _ at lookup
    rw [show a+(x-a)=x by omega] at lookup
    exact lookup.trans (tab _ _ _ even exterior)
  · by_cases zero : k.val=0
    · simp only [zero,Nat.add_zero,Nat.zero_add]
      rw [label_before_body wp pre (.switch a :: tail) x hx]
      exact (by decide : ∀ q : Phase, (bgPose 3 q).top = (bgPose 3 0).top) (phase x)
    · rw [show 11+spanSum pre+k.val=12+spanSum pre+(k.val-1) by omega,
        label_in_gate _ _ _ _ (show k.val-1<span (.switch a) by change k.val-1<20; omega) hx]
      have nope : ¬(k.val-1<20 ∧ a≤x ∧ x<a+5) := fun h => hx' h.2
      simp only [bandDigit,dif_neg nope]
      have odd : (phase (k.val-1)).val%2=1 := by unfold phase; dsimp; omega
      have tabs : ∀ (y q : Phase), y.val%2=1 → (bgPose y q).top=(bgPose y 0).top := by decide
      have eq : phase (k.val-1)=phase (k.val+3) := by apply Fin.ext; dsimp [phase]; omega
      exact (tabs _ _ odd).trans (congrArg (fun y => (bgPose y 0).top) eq)

/-- Every fitting switch in the actual printer yields precisely the labels
    of the local switch theorem, for arbitrary earlier and later gates. -/
theorem switch_placement {w : Nat} (wp : 0<w) (pre tail : List Gate) (a : Nat) (fits : a+5≤w) :
    PrintedSwitch (render w wp (pre ++ .switch a :: tail)) (site pre a) (refIndex (phase a)) where
  room := by change 11+spanSum pre+18<13+spanSum (pre ++ .switch a :: tail) ∧ a+4<w
             simp only [spanSum_append,spanSum_cons,span]; omega
  cores := by
    intro l i
    rw [layerStart_pose,frame_reference]
    exact (window_lookup wp pre a tail fits _ _).trans (digitsCore (phase a) l i)
  collars := by
    intro l i
    rw [layerStart_pose,frame_reference]
    exact (window_lookup wp pre a tail fits _ _).trans (digitsCollar (phase a) l i)
  guardDigits := by
    intro k x hk even guard inside
    let row : Fin 19 := ⟨k,by omega⟩
    have g : x+1=a ∨ x=a+5 := guard
    have hx : x<w := inside.2
    intro q hq hor
    obtain ⟨y,z⟩ := q
    have hz : z<w := hq.2
    have both : y=11+spanSum pre+k ∧ (x+1=z ∨ x=z+1) := by
      rcases hor with east|west
      · exact ⟨east.1.symm,Or.inl east.2⟩
      · exact ⟨west.1.symm,Or.inr west.2⟩
    obtain ⟨rfl,adj⟩ := both
    exact (guard_color wp pre tail a fits row even z hz (by omega)).trans
      (guard_color wp pre tail a fits row even x hx (by omega)).symm

theorem switch_endpoints_outside {w : Nat} (six : 6≤w) (pre tail : List Gate) (a : Nat)
    {vs : List Visit} (r : Route (render w (by omega) (pre ++ .switch a :: tail)) vs) :
    EndpointsOutside vs (site pre a) := by
  intro k x hk hx
  apply other_cells_internal six _ r <;>
    intro eq <;> have impossible := congrArg Prod.fst eq <;>
    change 11+spanSum pre+k=0 at impossible <;> omega

/-- The reverse implication for one switch in an actual printed strip. Both
    fit requirements follow directly from successful strip compilation. -/
theorem compiled_switch_exits {es : List Event} {w : Nat} (pre tail : List Gate) (a : Nat)
    (ok : compile es = some (w,pre ++ .switch a :: tail)) {vs : List Visit}
    (r : Route (render w (by have := (compile_size ok).1; omega) (pre ++ .switch a :: tail)) vs) :
    let h := switch_placement (w:=w) (by have := (compile_size ok).1; omega) pre tail a
      (compile_fits ok (.switch a) (by simp))
    let ends := switch_endpoints_outside (compile_size ok).1 pre tail a r
    Covers (h.mate r ends) ∧
      (exitMap (h.mate r ends)=leftExits ∨ exitMap (h.mate r ends)=rightExits) :=
  printed_board_switch _ r _

end DiceReduction.Printer
