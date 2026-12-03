import DiceReduction.TilesCertified
import DiceReduction.TilesSymmetry
import DiceReduction.Printer

namespace DiceReduction.Tiles.RigidBoundary
open DiceSwitch
open Printer (Phase phase)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The three rigid columns, one uniform row above and one below.
    All incoming and outgoing edge choices are initially unrestricted. -/
def window : Tile := ⟨3,15,#[],false⟩
abbrev C := Cell window
def y (c : C) := c.val / 3
def x (c : C) := c.val % 3

/-- Relative row and column in the surrounding 15 by 5 window. The three
    real columns have halo indices 1, 2 and 3. Width boundaries merely
    prohibit the corresponding step; no north or south port is prescribed. -/
def halo (ph : Phase) (mirror : Bool) (k u : Nat) : Nat :=
  if h : 1 ≤ k ∧ k ≤ 13 ∧ 1 ≤ u ∧ u ≤ 3 then
    (Printer.rigidDigit (if mirror then phase (ph.val+2) else ph) mirror
      ⟨k-1,by omega⟩ ⟨if mirror then 3-u else u-1,by split <;> omega⟩).val
  else (Printer.bg (k+3) (ph.val+u+3)).val

def near (c : C) (d : Dir) : Option (Nat × Nat) :=
  let k := y c
  let u := x c + 1
  match d.val with
  | 0 => if k = 0 then none else some (k-1,u)
  | 1 => some (k,u+1)
  | 2 => if k = 14 then none else some (k+1,u)
  | _ => some (k,u-1)

def relaxed (ph : Phase) (mirror : Bool) (c : C) (q : Rotation) (m : Pair) : Bool :=
  (pose q).top == halo ph mirror (y c) (x c+1) && (List.finRange 4).all fun d =>
    match near c d with
    | none => true
    | some v => !uses m d || (roll d (pose q)).top == halo ph mirror v.1 v.2

def first (ph : Phase) (mirror : Bool) (c : C) : List Pair := (List.finRange 6).filter fun m =>
  (List.finRange 24).any fun q => relaxed ph mirror c q m

def reflectedPair (mirror : Bool) (m : Pair) : Pair :=
  if mirror then match m.val with
    | 0 => 2 | 2 => 0 | 3 => 5 | 5 => 3 | _ => m
  else m

def localX (mirror : Bool) (c : C) := if mirror then 2 - x c else x c

def domainTable (bits : Array Nat) (mirror : Bool) (c : C) : List Pair :=
  (List.finRange 6).filter fun m =>
    (bits[3 * y c + localX mirror c]?.getD 0).testBit (reflectedPair mirror m).val

private def tab0 := #[2,2,2,21,63,63,8,32,2,2,1,4,38,8,33,1,4,2,8,32,2,38,1,12,
  2,8,32,1,4,2,56,63,21,2,8,32,1,4,2,56,63,63,2,2,2]
private def tab1 := #[2,2,2,5,5,2,8,32,2,2,1,4,2,8,32,1,4,2,8,32,2,2,1,4,
  2,8,32,1,4,2,40,16,5,2,8,32,1,4,2,40,40,2,2,2,2]
private def tab2 := #[2,2,2,5,4,2,8,32,2,2,1,4,2,8,32,1,4,2,8,32,2,2,1,4,
  2,8,32,1,4,2,8,16,4,2,8,32,1,4,2,40,32,2,2,2,2]

def bareIndex (mirror : Bool) (c : C) : Cell RigidBare.tile :=
  ⟨(3*(y c - 1) + localX mirror c) % 39,Nat.mod_lt _ (by decide)⟩

def expectedPair (mirror : Bool) (c : C) : Pair :=
  if y c = 0 ∨ y c = 14 then 1 else
    reflectedPair mirror (RigidBare.layout.pair (bareIndex mirror c))

def expectedPose (ph : Phase) (mirror : Bool) (c : C) : Pose :=
  if y c = 0 ∨ y c = 14 then Printer.bgPose (phase (y c+3)) (phase (ph.val+x c))
  else placedPose (if mirror then phase (ph.val+2) else ph) mirror
    (pose (RigidBare.layout.rotation (bareIndex mirror c)))

private theorem first_checked : ∀ (ph : Phase) (m : Bool) (c : C),
    first ph m c = domainTable tab0 m c := by decide
private theorem second_checked : ∀ (m : Bool) (c : C),
    refine window (domainTable tab0 m) c = domainTable tab1 m c := by decide
private theorem third_checked : ∀ (m : Bool) (c : C),
    refine window (domainTable tab1 m) c = domainTable tab2 m c := by decide
private theorem final_checked : ∀ (m : Bool) (c : C),
    refine window (domainTable tab2 m) c = [expectedPair m c] := by decide
private theorem pose_checked : ∀ (ph : Phase) (m : Bool) (c : C),
    ((List.finRange 24).filter (fun q => relaxed ph m c q (expectedPair m c))).all
    (fun q => pose q == expectedPose ph m c) = true := by decide

structure Observation (ph : Phase) (mirror : Bool) where
  rotation : C → Rotation
  pair : C → Pair
  digits : ∀ c, relaxed ph mirror c (rotation c) (pair c) = true
  agree : ∀ c d v, neighbor window c d = some v →
    uses (pair c) d = uses (pair v) (opposite d)

private theorem advance (obs : Observation ph m) (a : Domain window)
    (h : ∀ c, obs.pair c ∈ a c) (c : C) : obs.pair c ∈ refine window a c := by
  refine List.mem_filter.mpr ⟨h c, List.all_eq_true.mpr ?_⟩
  intro d _
  cases hd : neighbor window c d with
  | none => simp [hd]
  | some v =>
    simp only [hd]
    exact List.any_eq_true.mpr ⟨obs.pair v,h v,beq_iff_eq.mpr (obs.agree c d v hd).symm⟩

theorem forcedPairs (obs : Observation ph m) (c : C) : obs.pair c = expectedPair m c := by
  have m6 : ∀ i : Pair, i ∈ List.finRange 6 := by decide
  have p24 : ∀ q : Rotation, q ∈ List.finRange 24 := by decide
  have h0 (i : C) : obs.pair i ∈ domainTable tab0 m i := by
    rw [← first_checked ph]
    exact List.mem_filter.mpr ⟨m6 _, List.any_eq_true.mpr ⟨_, p24 _, obs.digits i⟩⟩
  have h1 := fun i => second_checked m i ▸ advance obs _ h0 i
  have h2 := fun i => third_checked m i ▸ advance obs _ h1 i
  exact List.mem_singleton.mp (final_checked m c ▸ advance obs _ h2 c)

theorem forcedPose (obs : Observation ph m) (c : C) : pose (obs.rotation c) = expectedPose ph m c := by
  have p24 : ∀ q : Rotation, q ∈ List.finRange 24 := by decide
  have ok := obs.digits c
  rw [forcedPairs obs c] at ok
  exact beq_iff_eq.mp (List.all_eq_true.mp (pose_checked ph m c) _
      (List.mem_filter.mpr ⟨p24 _,ok⟩))

end DiceReduction.Tiles.RigidBoundary
