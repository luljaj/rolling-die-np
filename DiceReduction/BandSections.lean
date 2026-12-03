import DiceReduction.Regions

namespace DiceReduction.Network
open Printer DiceSwitch Strip

theorem span_four (gs : List Gate) : spanSum gs%4=0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases g <;> simp only [spanSum_cons,span] <;> omega

def switchWire (start a : Nat) (m : Bool) (i : Cell) : Wire :=
  ⟨switchPort start a i,switchPort start a (gateExit m i)⟩

noncomputable def switchPhysical (w start a : Nat) (m : Bool) : List PhysicalPiece :=
  ((entryPorts m).map fun i => ⟨switchWire start a m i,switchPath start a m i⟩) ++
    (inactiveCols w a).map (fun x => ⟨through start 20 x,straightPath start x⟩)

private theorem switchTouches {start a : Nat} (four : start%4=0) (i : Cell) :
    Touches (switchPort start a i) (switchVisit start a (bandPort i)) := by
  let c := bandPort i
  have pos : pose (switchVisit start a c).orientation = bgPose (phase c.1.val) (phase ((phase a).val+c.2.val)) :=
    (band_orientation_eq (phase a) c).trans (band_port_pose (phase a) i)
  unfold Touches switchPort
  refine ⟨rfl,?_,?_⟩
  · by_cases top : i.val<5
    · exact Or.inl (by simp [switchVisit,bandPort,realSquare,top])
    · right; simp [switchVisit,bandPort,realSquare,top,Nat.add_assoc]; decide
  · change pose (switchVisit start a c).orientation=bgPose (phase (start+c.1.val)) (phase (a+c.2.val))
    rw [pos]; congr 1 <;> apply Fin.ext <;> dsimp [phase] <;> omega

private theorem straightTouches {start : Nat} (four : start%4=0) (x : Nat) :
    Aligned ⟨through start 20 x,straightPath start x⟩ := by
  have align (y : Fin 20) :
      pose (straightVisit start x y).orientation=bgPose (phase (start+y.val)) (phase x) := by
    change pose (bgRotation y.val x)=_
    rw [bgRotation_eq,show phase (start+y.val)=phase y.val by apply Fin.ext; dsimp [phase]; omega]
  constructor
  · intro v hv
    change ((List.finRange 20).map _).head?=some v at hv
    simp only [List.head?_map,show (List.finRange 20).head?=some 0 by decide,Option.map_some,Option.some.injEq] at hv
    have eq : straightVisit start x 0=v := Option.some.inj hv
    subst v; exact ⟨rfl,Or.inl (by simp [straightVisit]),align 0⟩
  · intro v hv
    change ((List.finRange 20).map _).getLast?=some v at hv
    simp only [List.getLast?_map,show (List.finRange 20).getLast?=some 19 by decide,Option.map_some,Option.some.injEq] at hv
    have eq : straightVisit start x 19=v := Option.some.inj hv
    subst v; exact ⟨rfl,Or.inr (by simp [straightVisit,Nat.add_assoc]; decide),align 19⟩

noncomputable def switchSection {w : Nat} (wp : 0<w) (pre tail : List Gate) (a : Nat) (fits : a+5≤w)
    (m : Bool) : Section (render w wp (pre ++ .switch a :: tail))
      (gateWires w (12+spanSum pre) (.switch a) m) (rectRows (12+spanSum pre) 20 w) where
  pieces := switchPhysical w (12+spanSum pre) a m
  shapes := by simp [switchPhysical,switchWires,gateWires,switchWire,List.map_map,Function.comp_def]
  valid := by
    intro p hp; apply switchPieces_valid wp pre tail a fits m p.visits
    have mem : p.visits∈(switchPhysical w (12+spanSum pre) a m).map PhysicalPiece.visits :=
      List.mem_map.mpr ⟨p,hp,rfl⟩
    simpa [switchPhysical,switchPieces,List.map_append,List.map_map,Function.comp_def] using mem
  partition := by
    have cast := (switchPieces_partition w (12+spanSum pre) a fits m).trans (switchRegion_perm_rows w _)
    simpa [switchPhysical,switchPieces,List.map_append,List.map_map,Function.comp_def] using cast
  aligned := by
    intro p hp
    have four : (12+spanSum pre)%4=0 := by have := span_four pre; omega
    rcases List.mem_append.mp hp with active|outside
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp active
      obtain ⟨first,last⟩ := switchPath_ends (12+spanSum pre) a m i
      constructor
      · intro v hv; have eq := Option.some.inj (first.symm.trans hv); subst v; exact switchTouches four i
      · intro v hv; have eq := Option.some.inj (last.symm.trans hv); subst v; exact switchTouches four _
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp outside
      exact straightTouches four x

noncomputable def bottomSection {w : Nat} (wp : 0<w) (gs : List Gate) (even : w%2=0) :
    Section (render w wp gs) (bottomWires w (endRow gs)) (rectRows (endRow gs) 1 w) where
  pieces := (List.range (w/2)).map (bottomPiece gs)
  shapes := by simp [bottomWires,bottomPiece,List.map_map,Function.comp_def]
  valid := by
    intro p hp; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have := List.mem_range.mp hi
    exact bottom_valid wp gs i (by omega)
  partition := by
    have eq := bottom_partition even gs
    apply List.Perm.of_eq
    simpa only [List.flatMap_def,rectRows,List.range'_succ,List.map_cons,List.map_nil,List.flatten_cons,
      List.flatten_nil,List.range'_zero,List.append_nil] using eq
  aligned := by
    intro p hp; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    have put (x : Nat) : Touches (.seam (endRow gs) x) (capVisit gs x) := by
      refine ⟨rfl,Or.inl rfl,?_⟩
      have ph : phase (endRow gs)=0 := by have := span_four gs; apply Fin.ext; dsimp [phase,endRow]; omega
      change pose (bgRotation 0 x) = bgPose (phase (endRow gs)) (phase x)
      rw [ph]; exact bgRotation_eq 0 x
    constructor
    · intro v hv; exact Option.some.inj hv ▸ put _
    · intro v hv; exact Option.some.inj hv ▸ put _

end DiceReduction.Network
