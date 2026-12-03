import DiceReduction.RowTrace

namespace DiceReduction.Network
open Printer Strip StrandCounts

theorem trace_widths {k : Nat} {ops : List Chosen} {x : Row} {xs : History}
    (ok : traceTail k ops x xs) : ∀ r ∈ x::xs, r.length=2*k := by
  induction ops generalizing x xs with
  | nil =>
    cases xs with
    | nil => simpa using paired_length ok
    | cons => contradiction
  | cons step ops ih =>
    rcases step with ⟨g,m⟩
    cases xs with
    | nil => contradiction
    | cons y ys =>
      have rest := ih ok.2
      have width := (previous_length ok.1).trans (rest y (by simp))
      simpa [width] using And.intro width rest

theorem cuts_length (y : Nat) (gs : List Gate) : (cuts y gs).length=gs.length+1 := by
  induction gs generalizing y with
  | nil => rfl
  | cons g gs ih => simp [cuts,ih]

private theorem interpolate (ks : List Nat) (rs : History) (nd : ks.Nodup) (len : ks.length=rs.length) :
    ∃ f : Nat → Row, ks.map f=rs := by
  induction ks generalizing rs with
  | nil =>
    have eq : rs=[] := List.length_eq_zero_iff.mp len.symm
    exact ⟨fun _ => [],eq.symm⟩
  | cons k ks ih =>
    cases rs with
    | nil => simp at len
    | cons r rs =>
      obtain ⟨f,h⟩ := ih _ (List.nodup_cons.mp nd).2 (by simpa using len)
      let f' := fun j => if j=k then r else f j
      have same : ks.map f'=ks.map f := by
        apply List.map_congr_left
        intro j hj
        have diff : j≠k := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hj)
        simp [f',diff]
      exact ⟨f',by simp [same,h,show f' k=r by simp [f']]⟩

private theorem slice_values (r : Row) : slice (fun x => r[x]?.getD false) 0 r.length=r := by
  apply List.ext_getElem
  · simp
  · intro i h h'
    simp [slice,List.getElem?_eq_getElem h']

def linked (c : Port → Bool) : Prop :=
  c (.endpoint false)=c (.seam 12 0) ∧ c (.endpoint true)=c (.seam 12 1)

theorem from_history {k : Nat} {gs : List Gate} {choice : Nat → Bool} {h : History}
    (pos : 0<k) (fit : ∀ g ∈ gs, Fits (2*k) g) (ok : h ∈ complete k (chosenAt choice 12 gs)) :
    ∃ c, linked c ∧ seamHistory c (2*k) gs=h ∧ Agrees c (circuitWires (2*k) gs choice) := by
  have len := complete_length ok
  have kron : ∀ r ∈ h.reverse, r.length=2*k := by
    generalize rev : h.reverse = rs
    have back : rs.reverse=h := by simp [← rev]
    have ln : rs.length=gs.length+1 := by simpa [← rev] using len
    cases rs with
    | nil => simp at ln
    | cons x xs =>
      have l : xs.length=(chosenAt choice 12 gs).length := by simpa using ln
      exact trace_widths (((trace_iff _ _ _ _ l).mp (back ▸ ok)).2)
  obtain ⟨rows,rowsEq⟩ := interpolate (cuts 12 gs) h.reverse (cuts_nodup ..)
    (by simpa [cuts_length] using len.symm)
  let col := fun (y x : Nat) => (rows y)[x]?.getD false
  let c : Port → Bool
    | .seam y x => col y x
    | .endpoint b => col 12 (if b then 1 else 0)
  have links : linked c := ⟨rfl,rfl⟩
  have rep : seamHistory c (2*k) gs=h := by
    unfold seamHistory
    have rowMap : (cuts 12 gs).map (boundaryRow c (2*k))=(cuts 12 gs).map rows := by
      apply List.map_congr_left
      intro y hy
      have width := kron (rows y) (rowsEq ▸ (List.mem_map_of_mem hy))
      change slice (fun x => (rows y)[x]?.getD false) 0 (2*k)=rows y
      rw [← width,slice_values]
    simp [rowMap,rowsEq]
  exact ⟨c,links,rep,(history_agrees _ pos gs choice c fit links).mp (rep ▸ ok)⟩

theorem agrees_links {k : Nat} (pos : 0<k) {gs : List Gate} {choice : Nat → Bool} {c : Port → Bool}
    (ok : Agrees c (circuitWires (2*k) gs choice)) : linked c := by
  obtain ⟨front,_⟩ := (agrees_append ..).mp ok
  obtain ⟨top,_⟩ := (agrees_append ..).mp front
  obtain ⟨a,b,_⟩ := (top_agrees_iff c _ pos).mp top
  exact ⟨a,b⟩

theorem equal_history {c d : Port → Bool} {w : Nat} {gs : List Gate} :
    seamHistory c w gs = seamHistory d w gs ↔
      ∀ y ∈ cuts 12 gs, ∀ x < w, c (.seam y x)=d (.seam y x) := by
  simp only [seamHistory,List.reverse_inj,List.map_eq_map_iff,boundaryRow,equal_slices,
    Nat.zero_add,Nat.zero_le,true_implies]

theorem const_mem (k : Nat) (pos : 0<k) (gs : List Gate) (choice : Nat → Bool)
    (fit : ∀ g ∈ gs, Fits (2*k) g) (b : Bool) :
    seamHistory (fun _ => b) (2*k) gs ∈ complete k (chosenAt choice 12 gs) :=
  (history_agrees k pos gs choice _ fit ⟨rfl,rfl⟩).mpr (fun _ _ => rfl)

theorem const_ne (w : Nat) (pos : 0<w) (gs : List Gate) :
    seamHistory (fun _ => false) w gs ≠ seamHistory (fun _ => true) w gs := by
  intro eq
  have start : 12 ∈ cuts 12 gs := by cases gs <;> simp [cuts]
  exact Bool.noConfusion (equal_history.mp eq 12 start 0 pos)

end DiceReduction.Network
