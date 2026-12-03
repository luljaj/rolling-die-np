import Std

namespace DiceSwitch

/-- Three visible faces determine a standard die. Opposite faces sum to seven.
    Coordinates are top, east, south. -/
structure Pose where
  top : Nat
  eastFace : Nat
  southFace : Nat
  deriving DecidableEq, Repr

def east (p : Pose) : Pose := ⟨7 - p.eastFace, p.top, p.southFace⟩
def west (p : Pose) : Pose := ⟨p.eastFace, 7 - p.top, p.southFace⟩
def south (p : Pose) : Pose := ⟨7 - p.southFace, p.eastFace, p.top⟩
def north (p : Pose) : Pose := ⟨p.southFace, p.eastFace, 7 - p.top⟩
private def yaw (p : Pose) : Pose := ⟨p.top, p.southFace, 7 - p.eastFace⟩

def turns (f : Pose → Pose) : Nat → Pose → Pose
  | 0, p => p
  | n + 1, p => f (turns f n p)

def reference : Pose := ⟨1, 2, 3⟩

/-- Six possible top faces, four yaw positions for each. -/
def pose (i : Fin 24) : Pose :=
  let base := match i.val / 4 with
    | 0 => reference
    | 1 => east reference
    | 2 => east (east reference)
    | 3 => west reference
    | 4 => south reference
    | _ => north reference
  turns yaw (i.val % 4) base

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem pose_injective : ∀ i j : Fin 24, pose i = pose j → i = j := by decide

theorem closed_under_rolls : ∀ i : Fin 24,
    east (pose i) ∈ List.ofFn pose ∧ west (pose i) ∈ List.ofFn pose ∧
    south (pose i) ∈ List.ofFn pose ∧ north (pose i) ∈ List.ofFn pose := by decide

abbrev Cell := Fin 10

/-- Clockwise perimeter indexing: top row 0,1,2,3,4; lower row 9,8,7,6,5. -/
def col (i : Cell) : Nat := if i.val < 5 then i.val else 9 - i.val
def next (i : Cell) : Cell := ⟨(i.val + 1) % 10, Nat.mod_lt _ (by decide)⟩
def prev (i : Cell) : Cell := ⟨(i.val + 9) % 10, Nat.mod_lt _ (by decide)⟩

def corePose (start : Pose) (i : Cell) : Pose :=
  turns east (col i) (if i.val < 5 then start else south start)

def coreDigit (start : Pose) (i : Cell) : Nat := (corePose start i).top

def towardCollar (i : Cell) (p : Pose) : Pose :=
  if i.val < 5 then north p else south p

/-- One uniform collar above the core and one below. -/
def collarDigit (start : Pose) (i : Cell) : Nat :=
  if i.val < 5 then (north start).top else (south (south start)).top

/-- The cell's own digit and the digit of its forced collar neighbor uniquely
    determine the die pose. The face toward the collar is fixed even if the
    path traverses that edge in reverse. -/
theorem collar_pins_pose : ∀ (s : Fin 24) (i : Cell) (q : Fin 24),
    ((pose q).top = coreDigit (pose s) i ∧
     (towardCollar i (pose q)).top = collarDigit (pose s) i) ↔
    pose q = corePose (pose s) i := by decide

/-- Used edges agree with one roll of the die between the observed poses. -/
def compatibleWith (atCell : Cell → Pose) (i j : Cell) : Bool :=
  let a := atCell i
  let b := atCell j
  let x := col i
  let y := col j
  if (i.val < 5) = (j.val < 5) then
    (x + 1 == y && east a == b) || (y + 1 == x && west a == b)
  else
    x == y && (if i.val < 5 then south a == b else north a == b)

def compatible (start : Pose) (i j : Cell) : Bool :=
  compatibleWith (corePose start) i j

/-- In the physical two-row grid, the compatible core edges are exactly
    the ten perimeter edges. This checks all possible initial poses. -/
theorem compatible_iff_perimeter : ∀ (s : Fin 24) (i j : Cell),
    compatible (pose s) i j = true ↔ j = next i ∨ j = prev i := by decide

/-- At the seam between successive cores there are four south rolls from
    lower core cell to upper core cell. The three intervening cells lie in
    that same column. The next core starts one south rotation later. -/
theorem spacer_pose_agrees : ∀ (s : Fin 24) (x : Fin 5),
    turns south 4 (corePose (pose s) ⟨9 - x.val, by omega⟩) =
      corePose (south (pose s)) ⟨x.val, by omega⟩ := by decide

end DiceSwitch
