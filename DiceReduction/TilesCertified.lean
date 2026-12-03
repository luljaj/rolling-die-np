import DiceReduction.Tiles
import DiceReduction.TemplateDigits

/-! Kernel-checked certificates for the four rigid tile guard configurations and
the six-column frame. The layout code for a cell is six times its rotation ID
plus its direction-pair ID. The numbers need not be trusted: the local checks
prove existence and uniqueness, then trace explicit paths covering every cell.
Port pairs are given as zero-based row-major cell indices. -/

namespace DiceReduction.Tiles

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Reference-phase row-major printing of the rigid piece and the optional
guard columns. The shared three-column data are also used by the printer. -/
def printedRigid (t : Tile) (leftGuard : Nat) (c : Cell t) : Nat :=
  let row := c.val / t.width
  let col := c.val % t.width
  if leftGuard ≤ col ∧ col < leftGuard + 3 then
    DiceReduction.rigidDigits[row*3 + (col-leftGuard)]?.getD 0
  else (background t leftGuard c).top

namespace RigidBare
def tile : Tile := ⟨3, 13, DiceReduction.rigidDigits, false⟩
local instance : NeZero (tile.width * tile.height) := ⟨by decide⟩
def layout : Layout tile := decodeLayout tile #[0,26,49,57,119,109,31,36,14,7,3,29,78,98,103,111,95,85,13,18,140,133,129,11,48,74,79,21,142,56,43,39,17,66,128,133,3,29,49]
private def domain0 : Domain tile := decodeDomain tile #[1,7,6,8,32,2,2,1,4,2,8,32,1,4,2,8,32,2,2,1,4,2,8,32,1,4,2,8,63,4,2,8,32,1,4,2,8,42,34]
private def last : Domain tile := fun c => [layout.pair c]
private theorem initial_eq : ∀ c, initial tile c = domain0 c := by decide
private theorem refined1 : ∀ c, refine tile domain0 c = last c := by decide
theorem forcedPairs (x : Cover tile) (c : Cell tile) : x.pair c = layout.pair c := by
  have h0 := fun i => initial_eq i ▸ in_initial tile x i
  have h1 := fun i => refined1 i ▸ in_refine tile x domain0 h0 i
  exact List.mem_singleton.mp (h1 c)
private theorem rotationCheck : ∀ c, (List.finRange 24).filter (fun q => localOK tile c q (layout.pair c)) = [layout.rotation c] := by decide
theorem forcedRotations (x : Cover tile) : ∀ c, x.rotation c = layout.rotation c := forcedRotation tile x layout (forcedPairs x) rotationCheck
private theorem existenceCheck : ∀ c, legalAt tile layout c = true := by decide
def physicalCover : Cover tile := toCover layout existenceCheck
def strands : List (Strand tile) := [
  ⟨0, [0, 1], 0⟩,
  ⟨0, [2, 5, 8, 7, 4, 3, 6, 9, 12, 13, 10, 11, 14, 17, 20, 19, 16, 15, 18, 21, 24, 25, 22, 23, 26, 29, 28, 27, 30, 33, 34, 31, 32, 35, 38], 2⟩,
  ⟨2, [36, 37], 2⟩]
theorem paths_verified : Decomposition tile layout strands := by decide
def portPairs : List (Nat × Nat) := [(0,1),(2,38),(36,37)]
theorem connectivity : strands.map Strand.ends = portPairs := by decide

private theorem portCheck : ∀ c, realPort tile c = true →
    DiceSwitch.pose (layout.rotation c) = background tile 0 c := by decide

theorem portPoses (x : Cover tile) (c : Cell tile) (h : realPort tile c = true) :
    DiceSwitch.pose (x.rotation c) = background tile 0 c := by
  rw [forcedRotations x c]
  exact portCheck c h
theorem printedDigits : ∀ c, digit tile c = printedRigid tile 0 c := by decide
end RigidBare

namespace RigidRight
def tile : Tile := ⟨4, 13, #[
  1, 5, 6, 2,
  6, 4, 4, 4,
  5, 5, 1, 5,
  1, 1, 5, 3,
  2, 4, 4, 2,
  4, 2, 2, 4,
  1, 1, 3, 5,
  3, 3, 1, 3,
  6, 2, 2, 2,
  1, 3, 6, 4,
  5, 5, 1, 5,
  6, 3, 3, 3,
  1, 5, 6, 2], false⟩
local instance : NeZero (tile.width * tile.height) := ⟨by decide⟩
def layout : Layout tile := decodeLayout tile #[0,26,49,73,57,119,109,115,31,36,14,37,7,3,29,127,78,98,103,73,111,95,85,115,13,18,140,37,133,129,11,127,48,74,79,73,21,142,56,115,43,39,17,37,66,128,133,127,3,29,49,73]
private def domain0 : Domain tile := decodeDomain tile #[1,7,7,6,8,32,2,2,2,1,4,2,2,8,33,2,1,4,2,2,8,32,2,2,2,1,12,2,2,8,32,2,1,4,2,2,8,63,21,38,2,8,32,2,1,4,2,2,8,42,42,34]
private def domain1 : Domain tile := decodeDomain tile #[1,4,2,2,8,32,2,2,2,1,4,2,2,8,32,2,1,4,2,2,8,32,2,2,2,1,4,2,2,8,32,2,1,4,2,2,8,16,5,2,2,8,32,2,1,4,2,2,8,32,2,2]
private def last : Domain tile := fun c => [layout.pair c]
private theorem initial_eq : ∀ c, initial tile c = domain0 c := by decide
private theorem refined1 : ∀ c, refine tile domain0 c = domain1 c := by decide
private theorem refined2 : ∀ c, refine tile domain1 c = last c := by decide
theorem forcedPairs (x : Cover tile) (c : Cell tile) : x.pair c = layout.pair c := by
  have h0 := fun i => initial_eq i ▸ in_initial tile x i
  have h1 := fun i => refined1 i ▸ in_refine tile x domain0 h0 i
  have h2 := fun i => refined2 i ▸ in_refine tile x domain1 h1 i
  exact List.mem_singleton.mp (h2 c)
private theorem rotationCheck : ∀ c, (List.finRange 24).filter (fun q => localOK tile c q (layout.pair c)) = [layout.rotation c] := by decide
theorem forcedRotations (x : Cover tile) : ∀ c, x.rotation c = layout.rotation c := forcedRotation tile x layout (forcedPairs x) rotationCheck
private theorem existenceCheck : ∀ c, legalAt tile layout c = true := by decide
def physicalCover : Cover tile := toCover layout existenceCheck
def strands : List (Strand tile) := [
  ⟨0, [0, 1], 0⟩,
  ⟨0, [2, 6, 10, 9, 5, 4, 8, 12, 16, 17, 13, 14, 18, 22, 26, 25, 21, 20, 24, 28, 32, 33, 29, 30, 34, 38, 37, 36, 40, 44, 45, 41, 42, 46, 50], 2⟩,
  ⟨0, [3, 7, 11, 15, 19, 23, 27, 31, 35, 39, 43, 47, 51], 2⟩,
  ⟨2, [48, 49], 2⟩]
theorem paths_verified : Decomposition tile layout strands := by decide
def portPairs : List (Nat × Nat) := [(0,1),(2,50),(3,51),(48,49)]
theorem connectivity : strands.map Strand.ends = portPairs := by decide

private theorem portCheck : ∀ c, realPort tile c = true →
    DiceSwitch.pose (layout.rotation c) = background tile 0 c := by decide

theorem portPoses (x : Cover tile) (c : Cell tile) (h : realPort tile c = true) :
    DiceSwitch.pose (x.rotation c) = background tile 0 c := by
  rw [forcedRotations x c]
  exact portCheck c h
theorem printedDigits : ∀ c, digit tile c = printedRigid tile 0 c := by decide
end RigidRight

namespace RigidLeft
def tile : Tile := ⟨4, 13, #[
  2, 1, 5, 6,
  4, 6, 4, 4,
  5, 5, 5, 1,
  3, 1, 1, 5,
  2, 2, 4, 4,
  4, 4, 2, 2,
  5, 1, 1, 3,
  3, 3, 3, 1,
  2, 6, 2, 2,
  4, 1, 3, 6,
  5, 5, 5, 1,
  3, 6, 3, 3,
  2, 1, 5, 6], false⟩
local instance : NeZero (tile.width * tile.height) := ⟨by decide⟩
def layout : Layout tile := decodeLayout tile #[73,0,26,49,115,57,119,109,37,31,36,14,127,7,3,29,73,78,98,103,115,111,95,85,37,13,18,140,127,133,129,11,73,48,74,79,115,21,142,56,37,43,39,17,127,66,128,133,73,3,29,49]
private def domain0 : Domain tile := decodeDomain tile #[3,5,7,6,2,8,32,2,2,2,1,4,11,38,8,32,2,1,4,2,2,8,32,2,11,38,1,4,2,2,8,32,2,1,4,2,11,56,63,4,2,2,8,32,2,1,4,2,10,40,42,34]
private def domain1 : Domain tile := decodeDomain tile #[2,5,5,2,2,8,32,2,2,2,1,4,2,2,8,32,2,1,4,2,2,8,32,2,2,2,1,4,2,2,8,32,2,1,4,2,2,40,16,4,2,2,8,32,2,1,4,2,2,40,40,2]
private def last : Domain tile := fun c => [layout.pair c]
private theorem initial_eq : ∀ c, initial tile c = domain0 c := by decide
private theorem refined1 : ∀ c, refine tile domain0 c = domain1 c := by decide
private theorem refined2 : ∀ c, refine tile domain1 c = last c := by decide
theorem forcedPairs (x : Cover tile) (c : Cell tile) : x.pair c = layout.pair c := by
  have h0 := fun i => initial_eq i ▸ in_initial tile x i
  have h1 := fun i => refined1 i ▸ in_refine tile x domain0 h0 i
  have h2 := fun i => refined2 i ▸ in_refine tile x domain1 h1 i
  exact List.mem_singleton.mp (h2 c)
private theorem rotationCheck : ∀ c, (List.finRange 24).filter (fun q => localOK tile c q (layout.pair c)) = [layout.rotation c] := by decide
theorem forcedRotations (x : Cover tile) : ∀ c, x.rotation c = layout.rotation c := forcedRotation tile x layout (forcedPairs x) rotationCheck
private theorem existenceCheck : ∀ c, legalAt tile layout c = true := by decide
def physicalCover : Cover tile := toCover layout existenceCheck
def strands : List (Strand tile) := [
  ⟨0, [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48], 2⟩,
  ⟨0, [1, 2], 0⟩,
  ⟨0, [3, 7, 11, 10, 6, 5, 9, 13, 17, 18, 14, 15, 19, 23, 27, 26, 22, 21, 25, 29, 33, 34, 30, 31, 35, 39, 38, 37, 41, 45, 46, 42, 43, 47, 51], 2⟩,
  ⟨2, [49, 50], 2⟩]
theorem paths_verified : Decomposition tile layout strands := by decide
def portPairs : List (Nat × Nat) := [(0,48),(1,2),(3,51),(49,50)]
theorem connectivity : strands.map Strand.ends = portPairs := by decide

private theorem portCheck : ∀ c, realPort tile c = true →
    DiceSwitch.pose (layout.rotation c) = background tile 1 c := by decide

theorem portPoses (x : Cover tile) (c : Cell tile) (h : realPort tile c = true) :
    DiceSwitch.pose (x.rotation c) = background tile 1 c := by
  rw [forcedRotations x c]
  exact portCheck c h
theorem printedDigits : ∀ c, digit tile c = printedRigid tile 1 c := by decide
end RigidLeft

namespace RigidBoth
def tile : Tile := ⟨5, 13, #[
  2, 1, 5, 6, 2,
  4, 6, 4, 4, 4,
  5, 5, 5, 1, 5,
  3, 1, 1, 5, 3,
  2, 2, 4, 4, 2,
  4, 4, 2, 2, 4,
  5, 1, 1, 3, 5,
  3, 3, 3, 1, 3,
  2, 6, 2, 2, 2,
  4, 1, 3, 6, 4,
  5, 5, 5, 1, 5,
  3, 6, 3, 3, 3,
  2, 1, 5, 6, 2], false⟩
local instance : NeZero (tile.width * tile.height) := ⟨by decide⟩
def layout : Layout tile := decodeLayout tile #[73,0,26,49,73,115,57,119,109,115,37,31,36,14,37,127,7,3,29,127,73,78,98,103,73,115,111,95,85,115,37,13,18,140,37,127,133,129,11,127,73,48,74,79,73,115,21,142,56,115,37,43,39,17,37,127,66,128,133,127,73,3,29,49,73]
private def domain0 : Domain tile := decodeDomain tile #[3,5,7,7,6,2,8,32,2,2,2,2,1,4,2,11,38,8,33,2,2,1,4,2,2,2,8,32,2,2,11,38,1,12,2,2,2,8,32,2,2,1,4,2,2,11,56,63,21,38,2,2,8,32,2,2,1,4,2,2,10,40,42,42,34]
private def domain1 : Domain tile := decodeDomain tile #[2,5,5,2,2,2,8,32,2,2,2,2,1,4,2,2,2,8,32,2,2,1,4,2,2,2,8,32,2,2,2,2,1,4,2,2,2,8,32,2,2,1,4,2,2,2,40,16,5,2,2,2,8,32,2,2,1,4,2,2,2,40,40,2,2]
private def last : Domain tile := fun c => [layout.pair c]
private theorem initial_eq : ∀ c, initial tile c = domain0 c := by decide
private theorem refined1 : ∀ c, refine tile domain0 c = domain1 c := by decide
private theorem refined2 : ∀ c, refine tile domain1 c = last c := by decide
theorem forcedPairs (x : Cover tile) (c : Cell tile) : x.pair c = layout.pair c := by
  have h0 := fun i => initial_eq i ▸ in_initial tile x i
  have h1 := fun i => refined1 i ▸ in_refine tile x domain0 h0 i
  have h2 := fun i => refined2 i ▸ in_refine tile x domain1 h1 i
  exact List.mem_singleton.mp (h2 c)
private theorem rotationCheck : ∀ c, (List.finRange 24).filter (fun q => localOK tile c q (layout.pair c)) = [layout.rotation c] := by decide
theorem forcedRotations (x : Cover tile) : ∀ c, x.rotation c = layout.rotation c := forcedRotation tile x layout (forcedPairs x) rotationCheck
private theorem existenceCheck : ∀ c, legalAt tile layout c = true := by decide
def physicalCover : Cover tile := toCover layout existenceCheck
def strands : List (Strand tile) := [
  ⟨0, [0, 5, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55, 60], 2⟩,
  ⟨0, [1, 2], 0⟩,
  ⟨0, [3, 8, 13, 12, 7, 6, 11, 16, 21, 22, 17, 18, 23, 28, 33, 32, 27, 26, 31, 36, 41, 42, 37, 38, 43, 48, 47, 46, 51, 56, 57, 52, 53, 58, 63], 2⟩,
  ⟨0, [4, 9, 14, 19, 24, 29, 34, 39, 44, 49, 54, 59, 64], 2⟩,
  ⟨2, [61, 62], 2⟩]
theorem paths_verified : Decomposition tile layout strands := by decide
def portPairs : List (Nat × Nat) := [(0,60),(1,2),(3,63),(4,64),(61,62)]
theorem connectivity : strands.map Strand.ends = portPairs := by decide

private theorem portCheck : ∀ c, realPort tile c = true →
    DiceSwitch.pose (layout.rotation c) = background tile 1 c := by decide

theorem portPoses (x : Cover tile) (c : Cell tile) (h : realPort tile c = true) :
    DiceSwitch.pose (x.rotation c) = background tile 1 c := by
  rw [forcedRotations x c]
  exact portCheck c h
theorem printedDigits : ∀ c, digit tile c = printedRigid tile 1 c := by decide
end RigidBoth

namespace EndFrame
def tile : Tile := ⟨6, 10, DiceReduction.frameDigits, true⟩
local instance : NeZero (tile.width * tile.height) := ⟨by decide⟩
def layout : Layout tile := decodeLayout tile #[1,7,3,29,3,29,97,78,98,103,97,103,61,111,95,85,61,85,121,13,18,140,121,139,1,133,129,11,1,25,97,48,74,79,97,103,61,87,65,55,61,85,121,139,120,32,121,139,1,25,51,77,1,25,97,103,109,115,97,103]
private def domain0 : Domain tile := decodeDomain tile #[2,2,8,32,8,32,2,1,4,2,2,2,2,12,32,11,38,2,2,2,1,4,2,2,2,2,8,32,11,38,2,33,4,11,38,2,2,8,32,2,2,2,2,2,1,4,2,2,11,63,63,56,63,38,2,2,2,2,2,2]
private def domain1 : Domain tile := decodeDomain tile #[2,2,8,32,8,32,2,1,4,2,2,2,2,8,32,2,2,2,2,2,1,4,2,2,2,2,8,32,3,2,2,1,4,2,34,2,2,8,32,2,2,2,2,2,1,4,2,2,2,2,40,40,2,2,2,2,2,2,2,2]
private def last : Domain tile := fun c => [layout.pair c]
private theorem initial_eq : ∀ c, initial tile c = domain0 c := by decide
private theorem refined1 : ∀ c, refine tile domain0 c = domain1 c := by decide
private theorem refined2 : ∀ c, refine tile domain1 c = last c := by decide
theorem forcedPairs (x : Cover tile) (c : Cell tile) : x.pair c = layout.pair c := by
  have h0 := fun i => initial_eq i ▸ in_initial tile x i
  have h1 := fun i => refined1 i ▸ in_refine tile x domain0 h0 i
  have h2 := fun i => refined2 i ▸ in_refine tile x domain1 h1 i
  exact List.mem_singleton.mp (h2 c)
private theorem rotationCheck : ∀ c, (List.finRange 24).filter (fun q => localOK tile c q (layout.pair c)) = [layout.rotation c] := by decide
theorem forcedRotations (x : Cover tile) : ∀ c, x.rotation c = layout.rotation c := forcedRotation tile x layout (forcedPairs x) rotationCheck
private theorem existenceCheck : ∀ c, legalAt tile layout c = true := by decide
def physicalCover : Cover tile := toCover layout existenceCheck
def strands : List (Strand tile) := [
  ⟨0, [0, 6, 12, 18, 24, 30, 36, 42, 48, 54], 2⟩,
  ⟨0, [1, 7, 8, 2, 3, 9, 15, 21, 20, 14, 13, 19, 25, 31, 32, 26, 27, 33, 39, 45, 44, 38, 37, 43, 49, 55], 2⟩,
  ⟨2, [56, 50, 51, 57], 2⟩,
  ⟨2, [58, 52, 46, 40, 34, 28, 22, 16, 10, 4, 5, 11, 17, 23, 29, 35, 41, 47, 53, 59], 2⟩]
theorem paths_verified : Decomposition tile layout strands := by decide
def portPairs : List (Nat × Nat) := [(0,54),(1,55),(56,57),(58,59)]
theorem connectivity : strands.map Strand.ends = portPairs := by decide

private theorem portCheck : ∀ c, realPort tile c = true →
    DiceSwitch.pose (layout.rotation c) = background tile 0 c := by decide

theorem portPoses (x : Cover tile) (c : Cell tile) (h : realPort tile c = true) :
    DiceSwitch.pose (x.rotation c) = background tile 0 c := by
  rw [forcedRotations x c]
  exact portCheck c h

theorem upperLeftPose (x : Cover tile) : DiceSwitch.pose (x.rotation 0) = DiceSwitch.reference := by
  rw [forcedRotations]
  decide

/-- Direct check from the original digits, prior to imposing any ports. -/
theorem onlyDown : ∀ (j : Fin 2) (d : Dir) (v : Cell tile) (q : Rotation),
    neighbor tile ⟨j.val, by have := j.isLt; change _ < 60; omega⟩ d = some v →
    (DiceSwitch.pose q).top = 1 →
    (roll d (DiceSwitch.pose q)).top = digit tile v → d = 2 := by decide
end EndFrame

end DiceReduction.Tiles
