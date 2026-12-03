import DiceReduction.SwitchPlacement

namespace DiceReduction.Printer
open DiceSwitch Strip

set_option maxRecDepth 22000
set_option maxHeartbeats 0

/-- Active cells of one printed operation band, including its bottom padding. -/
abbrev BandCell := Fin 20 × Fin 5

def gateModes (right : Bool) : Modes := if right then rightFirst else leftFirst

def gateExit (right : Bool) (i : Cell) : Cell :=
  if right then #[1,0,3,2,9,6,5,8,7,4][i.val]!
  else #[5,2,1,4,3,0,7,6,9,8][i.val]!

def physicalCore (v : Node) : BandCell :=
  (⟨coreRow v.1 v.2 - 1,by have := (switch_bounds.1 v.1 v.2).1; omega⟩,
   ⟨col v.2,by have := switch_bounds.2 v.2; omega⟩)

def bandPort (i : Cell) : BandCell :=
  (if i.val < 5 then 0 else 19,⟨col i,by have := switch_bounds.2 i; omega⟩)

/-- Insert all intervening spacer visits in their actual traversal order. -/
def intermediate (a b : BandCell) : List BandCell :=
  if a.1.val < b.1.val then
    ((List.finRange 20).filter (fun y => a.1.val < y.val && y.val < b.1.val)).map (fun y => (y,a.2))
  else
    ((List.finRange 20).reverse.filter (fun y => b.1.val < y.val && y.val < a.1.val)).map (fun y => (y,a.2))

def expandSpacers : List BandCell → List BandCell
  | a :: b :: tail => a :: (intermediate a b ++ expandSpacers (b :: tail))
  | tail => tail

def portPadding (i : Cell) : List BandCell :=
  if i.val < 5 then [] else
    let x := (bandPort i).2
    [(17,x),(18,x),(19,x)]

/-- Physical strand beginning at one of the ten ports. The last three rows
    of the twenty-row band are included as straight lower-port extensions. -/
def strandCells (right : Bool) (i : Cell) : List BandCell :=
  let traceCells := (trace (matesFor (gateModes right)) 20 (port i)).1.map physicalCore
  (portPadding i).reverse ++ expandSpacers traceCells ++ portPadding (gateExit right i)

def entryPorts (right : Bool) : List Cell :=
  (List.finRange 10).filter (fun i => i.val < (gateExit right i).val)

def activeCells : List BandCell :=
  (List.finRange 20).flatMap fun y => (List.finRange 5).map fun x => (y,x)

/-- Five disjoint strands actually partition all one hundred local squares in
    both modes. The check uses list permutation, counting multiplicity. -/
theorem strand_partition : ∀ right : Bool,
    ((entryPorts right).flatMap (strandCells right)).Perm activeCells := by decide

theorem strand_terminals : ∀ (right : Bool) (i : Cell),
    (strandCells right i).head? = some (bandPort i) ∧
    (strandCells right i).getLast? = some (bandPort (gateExit right i)) := by decide

theorem gateExit_agrees : ∀ right : Bool, (List.ofFn fun i => some (gateExit right i)) =
    exitMap (matesFor (gateModes right)) := by decide

def localSquare (c : BandCell) : Square := (c.1.val,c.2.val)
def localPose (ph : Phase) (c : BandCell) : Pose := switchPose ph c.1 c.2

def bandEdgeOK (ph : Phase) (c z : BandCell) : Bool :=
  [RollDir.north,.east,.south,.west].any fun d =>
    decide (d.adjacent (localSquare c) (localSquare z)) &&
      d.roll (localPose ph c) == localPose ph z

private def checkStrand (ph : Phase) : List BandCell → Bool
  | a :: b :: tl => bandEdgeOK ph a b && checkStrand ph (b::tl)
  | _ => true

private theorem strandChecks : ∀ (ph : Phase) (right : Bool) (i : Cell),
    checkStrand ph (strandCells right i) = true := by decide

/-- Where short bands touch, the full die configurations match the standard
    vertical background. These are equalities of poses, beyond top digits. -/
theorem band_port_pose : ∀ (ph : Phase) (i : Cell), localPose ph (bandPort i) =
    bgPose (phase (bandPort i).1.val) (phase (ph.val+(bandPort i).2.val)) := by decide

private theorem local_orientation : ∀ (ph : Phase) (y : Fin 20) (x : Fin 5),
    switchPose ph y x ∈ List.ofFn pose := by decide

noncomputable def bandOrientation (ph : Phase) (c : BandCell) : Fin 24 :=
  Classical.choose (List.mem_ofFn.mp (local_orientation ph c.1 c.2))

theorem band_orientation_eq (ph : Phase) (c : BandCell) : pose (bandOrientation ph c) = localPose ph c :=
  Classical.choose_spec (List.mem_ofFn.mp (local_orientation ph c.1 c.2))

def realSquare (start a : Nat) (c : BandCell) : Square := (start+c.1.val, a+c.2.val)

noncomputable def switchVisit (start a : Nat) (c : BandCell) : Visit :=
  ⟨realSquare start a c,bandOrientation (phase a) c⟩

noncomputable def switchPath (start a : Nat) (right : Bool) (i : Cell) : List Visit :=
  (strandCells right i).map (switchVisit start a)

theorem switchPath_ends (start a : Nat) (right : Bool) (i : Cell) :
    (switchPath start a right i).head? = some (switchVisit start a (bandPort i)) ∧
    (switchPath start a right i).getLast? = some (switchVisit start a (bandPort (gateExit right i))) := by
  simp [switchPath,List.head?_map,List.getLast?_map,(strand_terminals right i).1,(strand_terminals right i).2]

theorem switchPath_rolls (start a : Nat) (right : Bool) (i : Cell) :
    Consecutive LegalMove (switchPath start a right i) := by
  have convertStep (c z : BandCell) (h : bandEdgeOK (phase a) c z = true) :
      LegalMove (switchVisit start a c) (switchVisit start a z) := by
    obtain ⟨d,_,ok⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    have place : d.adjacent (realSquare start a c) (realSquare start a z) := by
      have raw := ok.1
      cases d <;> simp only [RollDir.adjacent,realSquare,localSquare] at raw ⊢ <;> omega
    have roll : d.roll (pose (bandOrientation (phase a) c)) = pose (bandOrientation (phase a) z) := by
      simpa only [band_orientation_eq] using ok.2
    cases d with
    | north => exact Or.inl ⟨place,roll⟩
    | east => exact Or.inr (Or.inl ⟨place,roll⟩)
    | south => exact Or.inr (Or.inr (Or.inl ⟨place,roll⟩))
    | west => exact Or.inr (Or.inr (Or.inr ⟨place,roll⟩))
  let rec lift (cs : List BandCell) (h : checkStrand (phase a) cs=true) :
      Consecutive LegalMove (cs.map (switchVisit start a)) := by
    match cs with
    | [] | [_] => trivial
    | c::z::more =>
      simp only [checkStrand,Bool.and_eq_true] at h
      obtain ⟨edge,tail⟩ := h
      exact ⟨convertStep _ _ edge,lift (z::more) tail⟩
  exact lift _ (strandChecks _ _ _)

theorem switchPath_labels {w : Nat} (wp : 0<w) (pre tail : List Gate) (a : Nat) (fits : a+5≤w)
    (right : Bool) (i : Cell) : ∀ v ∈ switchPath (12+spanSum pre) a right i,
      (pose v.orientation).top = (render w wp (pre ++ .switch a :: tail)).label v.square := by
  intro v hv
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hv
  change (pose (bandOrientation (phase a) c)).top = (render w wp _).label (12+spanSum pre+c.1.val,a+c.2.val)
  rw [band_orientation_eq,label_in_gate _ _ _ _ (show c.1.val < span (.switch a) from c.1.isLt) (by omega)]
  have yes : c.1.val<20 ∧ a≤a+c.2.val ∧ a+c.2.val<a+5 := by omega
  simp only [bandDigit,dif_pos yes,switchDigit]
  have shift : a+c.2.val-a=c.2.val := by omega
  let j : Fin 5 := ⟨a+c.2.val-a,by omega⟩
  change (switchPose _ c.1 c.2).top = (switchPose _ c.1 j).top
  rw [show j=c.2 from Fin.ext shift]

theorem switchPaths_partition (start a : Nat) (right : Bool) :
    (((entryPorts right).flatMap (switchPath start a right)).map Visit.square).Perm
      (activeCells.map (realSquare start a)) := by
  have mapped := (strand_partition right).map (realSquare start a)
  simpa [List.map_flatMap,List.map_map,switchPath,switchVisit,Function.comp_def] using mapped

end DiceReduction.Printer
