import DiceReduction.NetworkDegree
import DiceReduction.SwitchVertical
import DiceReduction.Sections

namespace DiceReduction.Network
open DiceSwitch Printer Strip

private def noSelf (ws : List Wire) : Prop := ∀ v ∈ ws, v.first≠v.last

private theorem noSelf_append {a b : List Wire} (p : noSelf a) (q : noSelf b) : noSelf (a++b) := by
  intro w hw; rcases List.mem_append.mp hw with h|h
  · exact p w h
  · exact q w h

private theorem through_ne (y h : Nat) (pos : 0<h) (xs : List Nat) :
    noSelf (xs.map (through y h)) := by
  rintro v hv
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
  simp [through]; omega

private theorem single_gate_ne (w y : Nat) (g : Gate) (m : Bool) : noSelf (gateWires w y g m) := by
  cases g with
  | rigid a =>
    apply noSelf_append _ (through_ne _ 16 (by decide) _)
    rintro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl <;> simp
  | switch a =>
    apply noSelf_append _ (through_ne _ 20 (by decide) _)
    rintro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    have diff : ∀ (m : Bool) (i : Cell),
        (i.val<5 ↔ (gateExit m i).val<5) → col i≠col (gateExit m i) := by decide
    intro h
    change switchPort y a i=switchPort y a (gateExit m i) at h
    simp only [switchPort,Port.seam.injEq,Nat.add_left_cancel_iff] at h
    apply diff m i _ h.2
    by_cases p : i.val<5 <;> by_cases q : (gateExit m i).val<5 <;> simp [p,q] at h ⊢

theorem circuit_no_self (w : Nat) (gs : List Gate) (choice : Nat → Bool) :
    ∀ wire ∈ circuitWires w gs choice, wire.first≠wire.last := by
  have body (y : Nat) (ops : List Gate) : noSelf (bodyWires w choice y ops) := by
    induction ops generalizing y with
    | nil => simp [bodyWires,noSelf]
    | cons g gs ih => exact noSelf_append (single_gate_ne w y g (choice y)) (ih _)
  apply noSelf_append (noSelf_append _ (body 12 gs)) _
  · intro v hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    unfold topWire
    split <;> simp
  · intro v hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    simp

private theorem seam_location {w : Nat} {gs : List Gate} {choice : Nat → Bool}
    (even : w%2=0) (pos : 2≤w) (fit : ∀ g∈gs, Fits w g) {y x : Nat}
    (mem : Port.seam y x ∈ ends (circuitWires w gs choice)) :
    y ∈ cuts 12 gs ∧ x<w := by
  have h := (all_ends _ _ _ even pos fit).mem_iff.mp mem
  have loc : Port.seam y x ∈ seamList w 12 gs := by simpa [endpoints] using h
  obtain ⟨_,hy,_,hx,eq⟩ := seam_mem.mp loc
  cases eq; exact ⟨hy,hx⟩

theorem seam_degree_two {w : Nat} {gs : List Gate} {choice : Nat → Bool}
    (even : w%2=0) (pos : 2≤w) (fit : ∀ g∈gs, Fits w g) (y x : Nat)
    (mem : Port.seam y x ∈ ends (circuitWires w gs choice)) :
    (ends (circuitWires w gs choice)).count (.seam y x)=2 := by
  obtain ⟨hy,hx⟩ := seam_location even pos fit mem
  have loc : Port.seam y x ∈ seamList w 12 gs := seam_mem.mpr ⟨y,hy,x,hx,rfl⟩
  rw [(all_ends _ _ _ even pos fit).count_eq]
  simp [endpoints,List.count_append,count_nodup (seams_nodup ..),loc]

private theorem split_cut {y r : Nat} (gs : List Gate) (mem : r∈cuts y gs) :
    ∃ pre tail, gs=pre++tail ∧ r=y+spanSum pre := by
  induction gs generalizing y with
  | nil =>
    exact ⟨[],[],rfl,by simpa [cuts] using mem⟩
  | cons g gs ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨[],_,rfl,by simp⟩
    · obtain ⟨p,t,rfl,h⟩ := ih later
      exact ⟨g::p,t,rfl,by simp [h,Nat.add_assoc]⟩

theorem used_seam {w : Nat} (six : 6≤w) {gs : List Gate} {choice : Nat → Bool}
    (even : w%2=0) (fit : ∀ g∈gs, Fits w g) {vs : List Visit}
    (r : Route (render w (by omega) gs) vs) (y x : Nat)
    (mem : Port.seam y x ∈ ends (circuitWires w gs choice)) (u v : Visit)
    (hu : Touches (.seam y x) u) (hv : Touches (.seam y x) v) (ne : u.square≠v.square) :
    Uses vs u.square v.square := by
  obtain ⟨hy,hx⟩ := seam_location even (by omega) fit mem
  obtain ⟨pre,tail,rfl,rfl⟩ := split_cut gs hy
  have edge := (before_vertical six pre tail r x hx).2
  let n := 11+spanSum pre
  change Uses vs (n,x) (n+1,x) at edge
  have side (z : Visit) (hz : Touches (.seam (12+spanSum pre) x) z) :
      z.square=(n,x) ∨ z.square=(n+1,x) := by
    obtain ⟨col,he,_⟩ := hz
    rcases he with row|row
    · exact Or.inr (Prod.ext (by dsimp [n]; omega) col)
    · exact Or.inl (Prod.ext (by dsimp [n]; omega) col)
  rcases side u hu with a|a <;> rcases side v hv with b|b <;> simp_all [Uses.symm edge]

end DiceReduction.Network
