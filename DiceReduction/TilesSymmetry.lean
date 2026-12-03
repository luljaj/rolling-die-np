import DiceReduction.Tiles

namespace DiceReduction.Tiles
open DiceSwitch

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Column of the rigid template's origin, taken modulo four.  Reflection
    reverses the grid's east-west axis. The accompanying permutation of face
    labels restores the handedness of the physical die. -/
def renameFace (origin : Fin 4) (reflect : Bool) (n : Nat) : Nat :=
  let p := turns east origin.val reference
  let e := if reflect then 7-p.eastFace else p.eastFace
  match n with
  | 1 => p.top
  | 2 => e
  | 3 => p.southFace
  | 4 => 7-p.southFace
  | 5 => 7-e
  | 6 => 7-p.top
  | _ => 0

def placedPose (origin : Fin 4) (reflect : Bool) (p : Pose) : Pose :=
  let f := renameFace origin reflect
  ⟨f p.top, f (if reflect then 7-p.eastFace else p.eastFace), f p.southFace⟩

def placedDir (reflect : Bool) (d : Dir) : Dir :=
  if reflect && (d.val == 1 || d.val == 3) then opposite d else d

theorem placedDirection_involution : ∀ (m : Bool) (d : Dir),
    placedDir m (placedDir m d) = d := by decide

theorem placement_preserves_roll : ∀ (o : Fin 4) (m : Bool) (d : Dir) (q : Rotation),
    placedPose o m (roll d (pose q)) = roll (placedDir m d) (placedPose o m (pose q)) :=
  by decide

theorem placement_injective : ∀ (o : Fin 4) (m : Bool) (q r : Rotation),
    placedPose o m (pose q) = placedPose o m (pose r) → q = r := by decide

theorem placement_surjective : ∀ (o : Fin 4) (m : Bool) (q : Rotation),
    ∃ r : Rotation, placedPose o m (pose r) = pose q := by
  have h : ∀ (o : Fin 4) (m : Bool) (q : Rotation), (List.finRange 24).any
      (fun r => placedPose o m (pose r) == pose q) = true := by decide
  intro o m q
  obtain ⟨r, _, hr⟩ := List.any_eq_true.mp (h o m q)
  exact ⟨r, beq_iff_eq.mp hr⟩

theorem placement_has_legal_pose : ∀ (o : Fin 4) (m : Bool) (q : Rotation),
    ∃ r : Rotation, placedPose o m (pose q) = pose r := by
  have h : ∀ (o : Fin 4) (m : Bool) (q : Rotation), (List.finRange 24).any
      (fun r => placedPose o m (pose q) == pose r) = true := by decide
  intro o m q
  obtain ⟨r, _, hr⟩ := List.any_eq_true.mp (h o m q)
  exact ⟨r, beq_iff_eq.mp hr⟩

/-- Both the ordinary placement and the reflected right-border placement
    have exactly the full background pose at every real port. The two finite
    offsets are the row and relative column reduced modulo four. -/
theorem background_placement : ∀ (o : Fin 4) (m : Bool) (y x : Fin 4),
    placedPose o m (turns south y.val (turns east x.val reference)) =
      turns south y.val (turns east
        ((o.val + (if m then 4-x.val else x.val)) % 4) reference) := by decide

end DiceReduction.Tiles
