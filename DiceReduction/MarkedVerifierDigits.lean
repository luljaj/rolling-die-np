import DiceReduction.VerifierWords
import DiceReduction.DieMarking

namespace DiceReduction.Verifier
open Encoding

/-- The inverse uses at most six comparisons. Invalid printed face numbers
map to zero, which the ordinary board parser rejects. -/
def faceKeys : List Nat := [1,2,3,4,5,6]
def unmark (p : InitialFaces) (d : Nat) : Nat :=
  (faceKeys.find? (fun k => p.digit k == d)).getD 0

private theorem key_valid {d : Nat} : d ∈ faceKeys ↔ 1 ≤ d ∧ d ≤ 6 := by
  simp [faceKeys]; omega

private theorem key_image (p : InitialFaces) : faceKeys.map p.digit = p.labels := rfl

private theorem unmark_found {p : InitialFaces} (s : p.standard) {d : Nat} (hd : 1≤d ∧ d≤6) :
    ∃ k, faceKeys.find? (fun i => p.digit i == d) = some k := by
  have mem := s.mem_iff.mpr (key_valid.mpr hd)
  rw [←key_image] at mem
  obtain ⟨i,hi,heq⟩ := List.mem_map.mp mem
  cases h : faceKeys.find? (fun j => p.digit j == d) with
  | none => have impossible := List.find?_eq_none.mp h i hi; simp [heq] at impossible
  | some k => exact ⟨k,rfl⟩

theorem unmark_inverse {p : InitialFaces} (s : p.standard) {d : Nat} (hd : 1≤d ∧ d≤6) :
    (1≤unmark p d ∧ unmark p d≤6) ∧ p.digit (unmark p d) = d := by
  obtain ⟨k,h⟩ := unmark_found s hd
  have mem := List.mem_of_find?_eq_some h
  have eq := List.find?_some h
  simpa [unmark,h] using And.intro (key_valid.mp mem) (beq_iff_eq.mp eq)

theorem unmark_input_valid {p : InitialFaces} (s : p.standard) {d : Nat}
    (h : 1≤unmark p d ∧ unmark p d≤6) : 1≤d ∧ d≤6 := by
  cases e : faceKeys.find? (fun j => p.digit j == d) with
  | none => simp [unmark,e] at h
  | some k =>
    have yes := List.find?_some (p:=fun j => p.digit j == d) e
    have eq := beq_iff_eq.mp yes
    have mem := List.mem_of_find?_eq_some e
    exact eq ▸ p.valid s (key_valid.mp mem)

def canonicalBoard (p : InitialFaces) (s : p.standard) (b : Board) : Board where
  width := b.width
  height := b.height
  digits := b.digits.map (unmark p)
  width_pos := b.width_pos
  height_pos := b.height_pos
  size_eq := by simp [b.size_eq]
  valid := by
    intro d h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact (unmark_inverse s (b.valid a ha)).1

theorem print_canonical (p : InitialFaces) (s : p.standard) (b : Board) :
    p.board s (canonicalBoard p s b) = b := by
  cases b with
  | mk width height digits wp hp size valid =>
    simp only [InitialFaces.board,canonicalBoard,List.map_map,Board.mk.injEq,true_and]
    exact List.map_congr_left (fun d hd => (unmark_inverse s (valid d hd)).2) |>
      (by simpa using ·)

def rawUnmark (p : InitialFaces) : List Nat → List Nat
  | h::w::ds => h::w::ds.map (unmark p)
  | ns => ns

inductive RelabelState where
  | init (ns : List Nat)
  | scan (h w : Nat) (ds backwards : List Nat)
  | reverse (h w : Nat) (backwards done : List Nat)

def relabelStep (p : InitialFaces) : Transition RelabelState (List Nat)
  | .init (h::w::ds) => .inr (.scan h w ds [])
  | .init ns => .inl ns
  | .scan h w [] rev => .inr (.reverse h w rev [])
  | .scan h w (d::ds) rev => .inr (.scan h w ds (unmark p d::rev))
  | .reverse h w [] result => .inl (h::w::result)
  | .reverse h w (d::ds) result => .inr (.reverse h w ds (d::result))

private theorem relabel_reverse (p : InitialFaces) (h w : Nat) (xs dst : List Nat) :
    Executes (relabelStep p) (.reverse h w xs dst) (xs.length+1) (h::w::(xs.reverse++dst)) := by
  induction xs generalizing dst with
  | nil => exact .done rfl
  | cons a xs ih => exact .more rfl (by simpa using ih (a::dst))

private theorem relabel_scan (p : InitialFaces) (h w : Nat) (xs stack : List Nat) :
    Executes (relabelStep p) (.scan h w xs stack) (2*xs.length+stack.length+2)
      (h::w::(stack.reverse++xs.map (unmark p))) := by
  induction xs generalizing stack with
  | nil =>
    simpa using (Executes.more (step:=relabelStep p) (s:=.scan h w [] stack) rfl
      (relabel_reverse p h w stack []))
  | cons d xs ih =>
    have ev := Executes.more (step:=relabelStep p) (s:=.scan h w (d::xs) stack) rfl (ih (unmark p d::stack))
    rw [show 2*xs.length+(unmark p d::stack).length+2+1 =
      2*(d::xs).length+stack.length+2 by simp; omega] at ev
    simpa using ev

theorem relabel_complete (p : InitialFaces) (ns : List Nat) (bound : ns.length ≤ n) :
    run (relabelStep p) (parseFuel n) (.init ns) = some (rawUnmark p ns) := by
  cases ns with
  | nil => exact (Executes.done (step:=relabelStep p) (s:=.init []) rfl).within (by unfold parseFuel; omega)
  | cons h t => cases t with
    | nil => exact (Executes.done (step:=relabelStep p) (s:=.init [h]) rfl).within (by unfold parseFuel; omega)
    | cons w ds =>
      have ev := Executes.more (step:=relabelStep p) (s:=.init (h::w::ds)) rfl (relabel_scan p h w ds [])
      simp only [List.reverse_nil,List.nil_append] at ev
      apply ev.within
      simp [parseFuel] at *
      omega

end DiceReduction.Verifier
