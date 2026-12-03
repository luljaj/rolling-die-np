import DiceReduction.SwitchForward
import DiceReduction.Gluing

namespace DiceReduction.Printer
open DiceSwitch Strip

set_option maxRecDepth 22000
set_option maxHeartbeats 0

private theorem bg_reachable : ∀ (y x : Phase), bgPose y x ∈ List.ofFn pose := by decide

noncomputable def bgRotation (y x : Nat) : Fin 24 :=
  Classical.choose (List.mem_ofFn.mp (bg_reachable (phase y) (phase x)))

theorem bgRotation_eq (y x : Nat) : pose (bgRotation y x) = bgPose (phase y) (phase x) :=
  Classical.choose_spec (List.mem_ofFn.mp (bg_reachable (phase y) (phase x)))

noncomputable def straightVisit (start x : Nat) (y : Fin 20) : Visit :=
  ⟨(start+y.val,x),bgRotation y.val x⟩

noncomputable def straightPath (start x : Nat) : List Visit :=
  (List.finRange 20).map (straightVisit start x)

theorem straightPath_rolls (start x : Nat) : Consecutive LegalMove (straightPath start x) := by
  have step (i j : Fin 20) (eq : i.val+1=j.val) : StepIn .south (straightVisit start x i)
      (straightVisit start x j) := by
    constructor
    · change start+i.val+1=start+j.val ∧ x=x; exact ⟨by omega,rfl⟩
    · change south (pose (bgRotation i.val x)) = pose (bgRotation j.val x)
      rw [bgRotation_eq,bgRotation_eq,←eq]
      have tab : ∀ (x : Phase) (y : Fin 20),
          south (bgPose (phase y.val) x) = bgPose (phase (y.val+1)) x := by decide
      exact tab _ _
  let rec lift (ys : List (Fin 20)) (adj : Consecutive (fun a z : Fin 20 => a.val+1=z.val) ys) :
      Consecutive LegalMove (ys.map (straightVisit start x)) := by
    match ys with
    | [] | [_] => trivial
    | a::z::tail => exact ⟨Or.inr (Or.inr (Or.inl (step a z adj.1))),lift (z::tail) adj.2⟩
  exact lift _ (by repeat constructor)

theorem straightPath_valid {w : Nat} (wp : 0<w) (pre tail : List Gate) (a x : Nat)
    (bound : x<w) (outside : x<a ∨ a+5≤x) :
    ValidStrand (render w wp (pre ++ .switch a :: tail)) (straightPath (12+spanSum pre) x) where
  nonempty := by simp [straightPath,show List.finRange 20 ≠ [] by decide]
  moves := straightPath_rolls _ _
  labels := by
    intro v hv
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
    change (pose (bgRotation y.val x)).top = (render w wp _).label (12+spanSum pre+y.val,x)
    rw [bgRotation_eq,label_in_gate _ _ _ _ (show y.val<span (.switch a) from y.isLt) bound]
    simp only [bandDigit, dif_neg (show ¬(y.val<20 ∧ a≤x ∧ x<a+5) by omega)]; rfl

theorem switchPath_valid {w : Nat} (wp : 0<w) (pre tail : List Gate) (a : Nat) (fits : a+5≤w)
    (right : Bool) (i : Cell) :
    ValidStrand (render w wp (pre ++ .switch a :: tail)) (switchPath (12+spanSum pre) a right i) where
  nonempty := by
    intro nil
    have head := (switchPath_ends (12+spanSum pre) a right i).1
    rw [nil] at head; contradiction
  moves := switchPath_rolls _ _ _ _
  labels := switchPath_labels wp pre tail a fits right i

def inactiveCols (w a : Nat) : List Nat := List.range a ++ List.range' (a+5) (w-(a+5))

noncomputable def switchPieces (w start a : Nat) (right : Bool) : List (List Visit) :=
  (entryPorts right).map (switchPath start a right) ++ (inactiveCols w a).map (straightPath start)

/-- Column-major list of all squares in a twenty-row rectangular band. -/
def switchRegion (w start : Nat) : List Square :=
  (List.range w).flatMap fun x => (List.finRange 20).map fun y => (start+y.val,x)

theorem switchPieces_valid {w : Nat} (wp : 0<w) (pre tail : List Gate) (a : Nat) (fits : a+5≤w)
    (right : Bool) (p : List Visit) (mem : p ∈ switchPieces w (12+spanSum pre) a right) :
    ValidStrand (render w wp (pre ++ .switch a :: tail)) p := by
  rcases List.mem_append.mp mem with core | inactive
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp core
    exact switchPath_valid _ _ _ _ fits _ _
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp inactive
    have range : x<a ∨ (a+5≤x ∧ x<w) := by
      rcases List.mem_append.mp hx with l|r
      · exact Or.inl (List.mem_range.mp l)
      · have bounds := List.mem_range'_1.mp r
        exact Or.inr ⟨bounds.1,by omega⟩
    apply straightPath_valid wp pre tail a x <;> omega

theorem columns_partition (w a : Nat) (fits : a+5≤w) :
    (((List.finRange 5).map (fun x => a+x.val)) ++ inactiveCols w a).Perm (List.range w) := by
  have cols : (List.finRange 5).map (fun x => a+x.val) = List.range' a 5 := by
    simp [List.finRange_succ,List.range'_succ,Nat.add_assoc]; decide
  rw [cols]; unfold inactiveCols
  apply (List.perm_append_comm_assoc _ _ _).trans
  rw [List.range_eq_range',List.range'_append_1]
  have cat := List.range'_append_1 (s:=0) (m:=a) (n:=5+(w-(a+5)))
  simp only [Nat.zero_add] at cat
  rw [cat,show a+(5+(w-(a+5)))=w by omega,List.range_eq_range']

/-- Full forward partition for any width and any fitting horizontal switch
    position. Inactive lanes are included as twenty actual vertical visits. -/
theorem switchPieces_partition (w start a : Nat) (fits : a+5≤w) (right : Bool) :
    ((switchPieces w start a right).flatten.map Visit.square).Perm (switchRegion w start) := by
  let column := fun x : Nat => (List.finRange 20).map fun y => (start+y.val,x)
  let ordered := (List.finRange 5).flatMap fun x => (List.finRange 20).map fun y => (y,x)
  have transpose : activeCells.Perm ordered := by decide
  have core := (switchPaths_partition start a right).trans (transpose.map (realSquare start a))
  have clean : (ordered.map (realSquare start a)) =
      ((List.finRange 5).map (fun x => a+x.val)).flatMap column := by
    simp [ordered,column,List.map_flatMap,List.map_map,List.flatMap_map,realSquare,Function.comp_def]
  rw [clean] at core
  have inactive : (((inactiveCols w a).map (straightPath start)).flatten.map Visit.square) =
      (inactiveCols w a).flatMap column := by
    simp [← List.flatMap_def,List.map_flatMap,List.map_map,straightPath,straightVisit,column,Function.comp_def]
  unfold switchPieces
  rw [List.flatten_append,List.map_append,inactive]
  apply (List.Perm.append_right _ core).trans
  rw [←List.flatMap_append]
  exact (columns_partition w a fits).flatMap_right column

end DiceReduction.Printer
