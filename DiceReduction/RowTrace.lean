import DiceReduction.RowConstraints

namespace DiceReduction.Network
open Printer Strip StrandCounts

def chosenAt (choice : Nat → Bool) : Nat → List Gate → List Chosen
  | _, [] => []
  | y, g::gs => (g,choice y)::chosenAt choice (y+span g) gs

def traceTail (k : Nat) : List Chosen → Row → History → Prop
  | [], x, [] => x ∈ pairedRows k
  | (g,m)::gs, x, y::ys => x ∈ previous g m y ∧ traceTail k gs y ys
  | _,_,_ => False

private def reverseOK (k : Nat) (ops : List Chosen) : History → Prop
  | [] => False
  | x::xs => x ∈ pairedRows k ∧ consistent k ops (x::xs)

private theorem reverse_complete (k : Nat) (ops : List Chosen) (h : History) :
    h ∈ complete k ops ↔ reverseOK k ops.reverse h := by
  cases h with
  | nil =>
    constructor
    · intro h
      obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp h
      have := history_head _ hm
      contradiction
    · intro h; contradiction
  | cons x xs => exact complete_spec _ _ _ _

theorem consistent_length {k : Nat} {ops : List Chosen} {h : History}
    (ok : consistent k ops h) : h.length=ops.length+1 := by
  induction ops generalizing h with
  | nil => cases h with
    | nil => contradiction
    | cons x xs => cases xs <;> first | rfl | contradiction
  | cons op ops ih =>
    rcases op with ⟨g,m⟩
    match h with
    | [] | [_] => contradiction
    | y::x::xs =>
      have := ih ok.2
      simp_all

theorem complete_length {k : Nat} {ops : List Chosen} {h : History}
    (ok : h ∈ complete k ops) : h.length=ops.length+1 := by
  have h' := (reverse_complete _ _ _).mp ok
  cases h with
  | nil => contradiction
  | cons y ys => simpa using consistent_length h'.2

private theorem reverse_trace (k : Nat) (ops prior : List Chosen) (x : Row) (xs past : History)
    (len : xs.length=ops.length) :
    reverseOK k (ops.reverse++prior) ((x::xs).reverse++past) ↔
    consistent k prior (x::past) ∧ traceTail k ops x xs := by
  induction ops generalizing prior x xs past with
  | nil =>
    have eq : xs=[] := List.length_eq_zero_iff.mp len
    subst xs
    simp [reverseOK,traceTail,and_comm]
  | cons step ops ih =>
    rcases step with ⟨g,m⟩
    cases xs with
    | nil => simp at len
    | cons y ys =>
      have rec := ih ((g,m)::prior) y ys (x::past) (by simpa using len)
      simpa [List.reverse_cons,List.append_assoc,consistent,traceTail,and_assoc,and_left_comm,and_comm]
        using rec

theorem trace_iff (k : Nat) (ops : List Chosen) (x : Row) (xs : History)
    (len : xs.length=ops.length) :
    (x::xs).reverse ∈ complete k ops ↔ x ∈ pairedRows k ∧ traceTail k ops x xs := by
  rw [reverse_complete]
  simpa [consistent] using reverse_trace k ops [] x xs [] len

def rowsAfter (c : Port → Bool) (w : Nat) : Nat → List Gate → History
  | _, [] => []
  | y, g::gs => boundaryRow c w (y+span g) :: rowsAfter c w (y+span g) gs

theorem rows_cuts (c : Port → Bool) (w y : Nat) (gs : List Gate) :
    (cuts y gs).map (boundaryRow c w) = boundaryRow c w y :: rowsAfter c w y gs := by
  induction gs generalizing y with
  | nil => rfl
  | cons g gs ih => simp [cuts,ih,rowsAfter]

@[simp] theorem after_length (c : Port → Bool) (w y : Nat) (gs : List Gate) :
    (rowsAfter c w y gs).length=gs.length := by
  induction gs generalizing y with
  | nil => rfl
  | cons g gs ih => simp [rowsAfter,ih]

@[simp] theorem chosen_length (choice : Nat → Bool) (y : Nat) (gs : List Gate) :
    (chosenAt choice y gs).length=gs.length := by
  induction gs generalizing y with
  | nil => rfl
  | cons g gs ih => simp [chosenAt,ih]

theorem tail_wires (k y : Nat) (gs : List Gate) (choice : Nat → Bool) (c : Port → Bool)
    (fit : ∀ g ∈ gs, Fits (2*k) g) :
    traceTail k (chosenAt choice y gs) (boundaryRow c (2*k) y) (rowsAfter c (2*k) y gs) ↔
    Agrees c (bodyWires (2*k) choice y gs ++ bottomWires (2*k) (y+spanSum gs)) := by
  induction gs generalizing y with
  | nil => simp [bodyWires,chosenAt,traceTail,rowsAfter,spanSum,bottom_rows_iff]
  | cons g gs ih =>
    simp only [bodyWires,chosenAt,traceTail,rowsAfter,spanSum_cons,List.append_assoc,agrees_append]
    rw [gate_rows_iff _ _ _ _ (fit g (by simp)),ih _ (fun a ha => fit a (by simp [ha])),
      agrees_append,Nat.add_assoc]

def seamHistory (c : Port → Bool) (w : Nat) (gs : List Gate) : History :=
  ((cuts 12 gs).map (boundaryRow c w)).reverse

theorem history_agrees (k : Nat) (pos : 0<k) (gs : List Gate) (choice : Nat → Bool) (c : Port → Bool)
    (fit : ∀ g ∈ gs, Fits (2*k) g) (links : c (.endpoint false)=c (.seam 12 0) ∧
      c (.endpoint true)=c (.seam 12 1)) :
    seamHistory c (2*k) gs ∈ complete k (chosenAt choice 12 gs) ↔
      Agrees c (circuitWires (2*k) gs choice) := by
  rw [seamHistory,rows_cuts,trace_iff _ _ _ _ (by simp),tail_wires _ _ _ _ _ fit]
  constructor
  · rintro ⟨h,body⟩
    have pair := (slice_pairs _ _ _).mp h 0 pos
    have eq := links.1.trans (pair.trans links.2.symm)
    have top := (top_rows_iff c k pos eq).mpr ⟨links.1,links.2,h⟩
    exact (agrees_append ..).mpr ⟨(agrees_append ..).mpr ⟨top,(agrees_append ..).mp body |>.1⟩,
      (agrees_append ..).mp body |>.2⟩
  · intro all
    have eq := endpoint_colors (by omega) (by omega) fit c all
    obtain ⟨first,bot⟩ := (agrees_append ..).mp all
    obtain ⟨top,body⟩ := (agrees_append ..).mp first
    exact ⟨((top_rows_iff c k pos eq).mp top).2.2,(agrees_append ..).mpr ⟨body,bot⟩⟩

end DiceReduction.Network
