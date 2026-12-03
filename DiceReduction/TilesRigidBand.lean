import DiceReduction.TilesRigidForward

namespace DiceReduction.Tiles.RigidBoundary
open DiceSwitch
open Printer (render spanSum phase)

def inactiveCols (w a : Nat) :=
  let l := leftAt w a
  List.range l ++ List.range' (l+3) (w-(l+3))

noncomputable def straightPiece (start z : Nat) : List Visit :=
  (Printer.straightPath start z).take 16

noncomputable def pieces (w start a : Nat) : List (List Visit) :=
  corePieces w start a ++ (inactiveCols w a).map (straightPiece start)

def region (w start : Nat) : List Square :=
  (List.range w).flatMap fun z => (List.finRange 16).map fun k => (start+k.val,z)

private def into20 (k : Fin 16) : Fin 20 := ⟨k.val,by omega⟩

private theorem straight_eq (start z : Nat) :
    straightPiece start z = (List.finRange 16).map
      (fun k => Printer.straightVisit start z (into20 k)) := by
  have eq : (List.finRange 20).take 16 = (List.finRange 16).map into20 := by decide
  unfold straightPiece Printer.straightPath
  rw [←List.map_take,eq,List.map_map]
  rfl

private theorem take_consecutive {α : Type} {f : α → α → Prop} (l : List α) (n : Nat)
    (h : Consecutive f l) : Consecutive f (l.take n) := by
  match l,n with
  | [],_ | [_],0 | [_],_+1 | _:: _ :: _,0 | _ :: _ :: _,1 => simp [Consecutive]
  | a :: b :: t,n+2 =>
    exact ⟨h.1, take_consecutive (b::t) (n+1) h.2⟩

theorem outside_digit {w a : Nat} (six : 6 ≤ w) (fits : a+2 ≤ w)
    (pre tail : List Strip.Gate) (y : Fin 16) (z : Nat) (bound : z < w)
    (outside : z < leftAt w a ∨ leftAt w a+3 ≤ z) :
    (render w (by omega) (pre ++ .rigid a :: tail)).label (12+spanSum pre+y.val,z) =
    (Printer.bg y.val z).val := by
  rw [Printer.label_in_gate _ _ _ _ (show y.val < Printer.span (.rigid a) from y.isLt) bound]
  simp only [Printer.bandDigit]
  split
  · rename_i small
    by_cases normal : a+2<w
    · rw [if_pos normal]
      simp only [leftAt,normal,if_true] at outside
      rw [dif_neg (show ¬(a ≤ z ∧ z < a+3) by omega)]
    · rw [if_neg normal]
      simp only [leftAt,normal,if_false] at outside
      rw [dif_neg (show ¬(z ≤ a+1 ∧ a+1 < z+3) by omega)]
  · rfl

theorem straight_valid {w a : Nat} (six : 6≤w) (fits : a+2≤w)
    (pre tail : List Strip.Gate) (z : Nat) (bound : z<w)
    (outside : z < leftAt w a ∨ leftAt w a+3 ≤ z) :
    ValidStrand (render w (by omega) (pre ++ .rigid a :: tail))
      (straightPiece (12+spanSum pre) z) where
  nonempty := by rw [straight_eq]; simp [show List.finRange 16 ≠ [] by decide]
  moves := take_consecutive _ _ (Printer.straightPath_rolls _ _)
  labels := by
    intro v hv
    rw [straight_eq] at hv
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
    change (pose (Printer.bgRotation y.val z)).top =
      (render w _ _).label (12+spanSum pre+y.val,z)
    rw [Printer.bgRotation_eq,outside_digit six fits pre tail y z bound outside]
    rfl

theorem pieces_valid {w a : Nat} (six : 6≤w) (fits : a+2≤w)
    (pre tail : List Strip.Gate) (p : List Visit) (hp : p ∈ pieces w (12+spanSum pre) a) :
    ValidStrand (render w (by omega) (pre ++ .rigid a :: tail)) p := by
  rcases List.mem_append.mp hp with core | rest
  · exact core_valid six fits pre tail _ core
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp rest
    have f : leftAt w a+3 ≤ w := by unfold leftAt; split <;> omega
    have : z<leftAt w a ∨ leftAt w a+3≤z ∧ z<w := by
      rcases List.mem_append.mp hz with left | right
      · exact Or.inl (List.mem_range.mp left)
      · have range := List.mem_range'_1.mp right
        exact Or.inr ⟨range.1, by omega⟩
    apply straight_valid six fits pre tail z <;> omega

private theorem column_partition {w a : Nat} (six : 6≤w) (fits : a+2≤w) :
    (((List.finRange 3).map (fun x => leftAt w a+x.val)) ++ inactiveCols w a).Perm (List.range w) := by
  let l := leftAt w a
  have f : l+3 ≤ w := by dsimp [l,leftAt]; split <;> omega
  have cols : (List.finRange 3).map (fun x => l+x.val) = List.range' l 3 := by
    simp [List.finRange_succ, List.range'_succ,Nat.add_assoc]
  change (((List.finRange 3).map fun x => l+x.val) ++
    (List.range l ++ List.range' (l+3) (w-(l+3)))).Perm _
  rw [cols]
  apply (List.perm_append_comm_assoc _ _ _).trans
  rw [List.range_eq_range',List.range'_append_1]
  have cat := List.range'_append_1 (s:=0) (m:=l) (n:=3+(w-(l+3)))
  simp only [Nat.zero_add] at cat
  rw [cat,show l+(3+(w-(l+3)))=w by omega,List.range_eq_range']

/-- The three core strands together with all inactive columns partition
    exactly the sixteen complete rows of a fitting rigid band. -/
theorem pieces_partition {w a : Nat} (six : 6≤w) (fits : a+2≤w) (start : Nat) :
    ((pieces w start a).flatten.map Visit.square).Perm (region w start) := by
  let col := fun z : Nat => (List.finRange 16).map fun y => (start+y.val,z)
  have core := core_partition w start a
  have clean : (coreRegion.map fun z => (start+z.1,leftAt w a+z.2)) =
      ((List.finRange 3).map fun x => leftAt w a+x.val).flatMap col := by
    simp [coreRegion,col,List.map_flatMap,List.map_map,List.flatMap_map,Function.comp_def]
  rw [clean] at core
  have rest : (((inactiveCols w a).map (straightPiece start)).flatten.map Visit.square) =
      (inactiveCols w a).flatMap col := by
    simp [←List.flatMap_def,List.map_flatMap,List.map_map,straight_eq,Printer.straightVisit,
      into20,col,Function.comp_def]
  unfold pieces
  rw [List.flatten_append,List.map_append,rest]
  apply (List.Perm.append_right _ core).trans
  rw [←List.flatMap_append]
  exact (column_partition six fits).flatMap_right col

end DiceReduction.Tiles.RigidBoundary
