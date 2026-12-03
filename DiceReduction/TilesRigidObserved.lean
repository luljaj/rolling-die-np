import DiceReduction.TilesRigidSection

namespace DiceReduction.Tiles.RigidBoundary
open DiceSwitch Network
open Printer (render spanSum phase Phase)

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def witnessedStep (m : Bool) (u v : Visit) : Bool :=
  if h : u.square.1 < 16 ∧ u.square.2 < 3 then
    (List.finRange 4).any fun d =>
      decide ((dir d).adjacent u.square v.square) &&
      if core : u.square.1 < 14 then
        uses (expectedPair m (cell ⟨u.square.1+1,by omega⟩ ⟨u.square.2,h.2⟩)) d
      else d.val == 0 || d.val == 2
  else false

private def witnessedPath (m : Bool) : List Visit → Bool
  | u :: v :: rest => witnessedStep m u v && witnessedPath m (v::rest)
  | _ => true

private theorem observedStrands : ∀ (ph : Phase) (m : Bool) (i : Fin 3),
    witnessedPath m (canonicalLocal ph m i) = true := by decide

private theorem translated {d : RollDir} {p q : Square} (h : d.adjacent p q)
    (Y X : Nat) : d.adjacent (Y+p.1,X+p.2) (Y+q.1,X+q.2) := by
  obtain ⟨y,x⟩ := p; obtain ⟨v,u⟩ := q
  cases d <;> simp [RollDir.adjacent] at * <;> omega

variable {w a : Nat} (six : 6≤w) (fits : a+2≤w) (pre tail : List Strip.Gate)
variable {vs : List Visit} (r : Route (render w (by omega) (pre ++ .rigid a :: tail)) vs)

include fits r
private theorem observation (u v : Visit) (check : witnessedStep (mirrorAt w a) u v = true) :
    Uses vs (shift (12+spanSum pre) (leftAt w a) u).square
      (shift (12+spanSum pre) (leftAt w a) v).square := by
  unfold witnessedStep at check
  split at check
  · rename_i h
    obtain ⟨d,_,edge⟩ := List.any_eq_true.mp check
    obtain ⟨adj,sel⟩ := Bool.and_eq_true_iff.mp edge
    have step := translated (of_decide_eq_true adj) (12+spanSum pre) (leftAt w a)
    change Uses vs (12+spanSum pre+u.square.1,leftAt w a+u.square.2)
      (12+spanSum pre+v.square.1,leftAt w a+v.square.2)
    by_cases core : u.square.1 < 14
    · let k : Fin 15 := ⟨u.square.1+1,by omega⟩
      let j : Fin 3 := ⟨u.square.2,h.2⟩
      have sq : site pre w a (cell k j) =
          (12+spanSum pre+u.square.1,leftAt w a+u.square.2) := by
        rw [site_cell]; dsimp [k,j]; congr 1; omega
      rw [←sq]
      apply (uses_at_rigid six fits pre tail r (cell k j) d _ (sq ▸ step)).mpr
      simpa only [dif_pos core] using sel
    · let k : Fin 16 := ⟨u.square.1,h.1⟩
      have fit : leftAt w a+3 ≤ w := by unfold leftAt; split <;> omega
      have vertical := all_vertical six fits pre tail r k (leftAt w a+u.square.2) (by omega)
        (Or.inr (by dsimp [k]; omega))
      simp only [dif_neg core,Bool.or_eq_true,beq_iff_eq] at sel
      rcases sel with up | down
      · have eq : d=0 := Fin.ext up
        subst d
        have mv : 12+spanSum pre+u.square.1 = 12+spanSum pre+v.square.1+1 ∧
            leftAt w a+u.square.2=leftAt w a+v.square.2 := step
        rw [show 12+spanSum pre+v.square.1=12+spanSum pre+u.square.1-1 by omega,←mv.2]
        exact vertical.1
      · have eq : d=2 := Fin.ext down
        subst d
        have mv : 12+spanSum pre+u.square.1+1 = 12+spanSum pre+v.square.1 ∧
            leftAt w a+u.square.2=leftAt w a+v.square.2 := step
        rw [←mv.1,←mv.2]
        exact vertical.2
  · contradiction

private theorem liftPath (p : List Visit) (h : witnessedPath (mirrorAt w a) p = true) :
    Consecutive (Uses vs) ((p.map (shift (12+spanSum pre) (leftAt w a))).map Visit.square) := by
  match p with
  | [] | [_] => trivial
  | u::v::more =>
    exact ⟨observation six fits pre tail r u v (Bool.and_eq_true_iff.mp h).1,
      liftPath (v::more) (Bool.and_eq_true_iff.mp h).2⟩

private theorem inactivePath (z : Nat) (hz : z<w) (out : outside w a z) :
    Consecutive (Uses vs) ((straightPiece (12+spanSum pre) z).map Visit.square) := by
  let step := fun k : Fin 16 => (12+spanSum pre+k.val,z)
  have sq : (straightPiece (12+spanSum pre) z).map Visit.square = (List.finRange 16).map step := by
    unfold straightPiece Printer.straightPath
    rw [←List.map_take]
    rfl
  rw [sq]
  let rec lift (ks : List (Fin 16)) (ok : Consecutive (fun i j : Fin 16 => i.val+1=j.val) ks) :
      Consecutive (Uses vs) (ks.map step) := by
    match ks with
    | [] | [_] => trivial
    | i::j::ks =>
      refine ⟨?_,lift (j::ks) ok.2⟩
      have e := (all_vertical six fits pre tail r i z hz (Or.inl out)).2
      change Uses vs (12+spanSum pre+i.val,z) (12+spanSum pre+j.val,z)
      rw [←ok.1,←Nat.add_assoc (12+spanSum pre) i.val 1]
      exact e
  exact lift _ (by repeat constructor)

/-- Every consecutive pair on each canonical network strand is a real edge
    of the given route. The orientation chosen for the strand is immaterial. -/
theorem rigid_edges (p : PhysicalPiece) (hp : p ∈ wired w (12+spanSum pre) a) :
    Consecutive (Uses vs) (p.visits.map Visit.square) := by
  rcases List.mem_append.mp hp with core | rest
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp core
    exact liftPath six fits pre tail r _ (observedStrands _ _ i)
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp rest
    have fw : leftAt w a+3 ≤ w := by unfold leftAt; split <;> omega
    have inside : z<w ∧ outside w a z := by
      rcases List.mem_append.mp hz with first | last
      · have h := List.mem_range.mp first
        exact ⟨by omega, Or.inl h⟩
      · have h := List.mem_range'_1.mp last
        exact ⟨by omega,Or.inr h.1⟩
    exact inactivePath six fits pre tail r z inside.1 inside.2

theorem both_seams_used (z : Nat) (hz : z<w) :
    Uses vs (11+spanSum pre,z) (12+spanSum pre,z) ∧
    Uses vs (12+spanSum pre+15,z) (12+spanSum pre+16,z) := by
  have top := (above_vertical six pre tail r z hz).2
  have bottom := (all_vertical six fits pre tail r (15 : Fin 16) z hz (Or.inr (by decide))).2
  exact ⟨by simpa only [show 11+spanSum pre+1=12+spanSum pre by omega] using top,bottom⟩

omit six fits r in
private theorem unmap {p : List Visit} (h : Consecutive (Uses vs) (p.map Visit.square)) :
    Consecutive (fun u v : Visit => Uses vs u.square v.square) p := by
  match p with
  | [] | [_] => trivial
  | _::_::tail => exact ⟨h.1,unmap h.2⟩

/-- All visits in every fragment of the very same section follow actual
    route edges, and each fragment has two distinct terminal positions. -/
theorem rigid_section_observed (p : PhysicalPiece)
    (hp : p ∈ (rigidSection six fits pre tail).pieces) :
    Consecutive (fun u v : Visit => Uses vs u.square v.square) p.visits ∧ 2 ≤ p.visits.length := by
  refine ⟨unmap (rigid_edges six fits pre tail r p hp),?_⟩
  change p ∈ wired w (12+spanSum pre) a at hp
  rcases List.mem_append.mp hp with core | rest
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp core
    have tab : ∀ (ph : Phase) (m : Bool) (i : Fin 3), 2 ≤ (canonicalLocal ph m i).length := by decide
    simpa only [corePiece,List.length_map] using tab (phase (leftAt w a)) (mirrorAt w a) i
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp rest
    simp [inactivePiece,straightPiece,Printer.straightPath]
    decide

end DiceReduction.Tiles.RigidBoundary
