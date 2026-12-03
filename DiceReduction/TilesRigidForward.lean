import DiceReduction.TilesRigidPlacement
import DiceReduction.SwitchBand

namespace DiceReduction.Tiles.RigidBoundary
open DiceSwitch
open Printer (render spanSum phase Phase)

set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Extend the certified lower ports through the three background rows at
    the bottom of the rigid gate's sixteen-row band. -/
def padding (d : Dir) (cell : Option (Cell RigidBare.tile)) : List Nat :=
  if d = 2 then
    let c := (cell.map Fin.val).getD 0 % 3
    [39+c,42+c,45+c]
  else []

def padded (s : Strand RigidBare.tile) : List Nat :=
  (padding s.entry s.cells.head?).reverse ++ s.cells.map Fin.val ++ padding s.exit s.cells.getLast?

def projected (mirror : Bool) (n : Nat) : Square :=
  (n/3, if mirror then 2-(n%3) else n%3)

def canonicalPose (ph : Phase) (mirror : Bool) (n : Nat) : Pose :=
  let p := projected mirror n
  if h : n < 39 then placedPose (if mirror then phase (ph.val+2) else ph) mirror
    (pose (RigidBare.layout.rotation ⟨n,h⟩))
  else Printer.bgPose (phase p.1) (phase (ph.val+p.2))

private def encodePose (p : Pose) : Rotation :=
  ((List.finRange 24).find? fun q => pose q == p).getD 0

def relativeVisit (ph : Phase) (mirror : Bool) (n : Nat) : Visit :=
  ⟨projected mirror n,encodePose (canonicalPose ph mirror n)⟩

def localPieces (ph : Phase) (mirror : Bool) : List (List Visit) :=
  RigidBare.strands.map fun s => (padded s).map (relativeVisit ph mirror)

def shift (Y X : Nat) (v : Visit) : Visit :=
  ⟨(Y+v.square.1,X+v.square.2),v.orientation⟩

def corePieces (w start a : Nat) : List (List Visit) :=
  (localPieces (phase (leftAt w a)) (mirrorAt w a)).map (List.map (shift start (leftAt w a)))

private theorem verified : ∀ (ph : Phase) (mirror : Bool), (localPieces ph mirror).all
    (fun vs => !vs.isEmpty && movesOK vs && vs.all fun v =>
      v.square.1 < 16 && v.square.2 < 3 &&
        (pose v.orientation).top == halo ph mirror (v.square.1+1) (v.square.2+1)) = true := by decide

def coreRegion : List Square := (List.finRange 3).flatMap fun x =>
  (List.finRange 16).map fun y => (y.val,x.val)

theorem local_partition : ∀ (ph : Phase) (mirror : Bool),
    ((localPieces ph mirror).flatten.map Visit.square).Perm coreRegion := by decide

/-- Poses and horizontal indices at the top and bottom ends of all three
    strands. The cap, through strand and cup occur in that order. -/
theorem local_ports : ∀ (ph : Phase) (mirror : Bool), (localPieces ph mirror).all
    (fun p => [p.head?,p.getLast?].all fun o => o.any fun v =>
      (v.square.1 == 0 || v.square.1 == 15) &&
      pose v.orientation == Printer.bgPose (phase v.square.1) (phase (ph.val+v.square.2))) = true := by decide

theorem cap_through_cup : ∀ (ph : Phase) (mirror : Bool),
    (localPieces ph mirror).map (fun p => (p.head?.map Visit.square,p.getLast?.map Visit.square)) =
    [(some (projected mirror 0),some (projected mirror 1)),
     (some (projected mirror 2),some (projected mirror 47)),
     (some (projected mirror 45),some (projected mirror 46))] := by decide

private theorem shift_step (Y X : Nat) {u v : Visit} (h : LegalMove u v) :
    LegalMove (shift Y X u) (shift Y X v) := by
  have transfer (d : RollDir) (s : StepIn d u v) : StepIn d (shift Y X u) (shift Y X v) := by
    refine ⟨?_,s.2⟩
    have h := s.1
    obtain ⟨⟨uy,ux⟩,uRot⟩ := u
    obtain ⟨⟨vy,vx⟩,vRot⟩ := v
    cases d <;> simp [shift,RollDir.adjacent] at * <;> omega
  rcases h with n | e | s | w
  · exact Or.inl (transfer _ n)
  · exact Or.inr (Or.inl (transfer _ e))
  · exact Or.inr (Or.inr (Or.inl (transfer _ s)))
  · exact Or.inr (Or.inr (Or.inr (transfer _ w)))

private theorem shift_moves (Y X : Nat) (vs : List Visit) (h : Consecutive LegalMove vs) :
    Consecutive LegalMove (vs.map (shift Y X)) := by
  match vs with
  | [] | [_] => trivial
  | a :: b :: t => exact ⟨shift_step Y X h.1,shift_moves Y X (b::t) h.2⟩

private theorem fit_left {w a : Nat} (six : 6 ≤ w) (fits : a+2 ≤ w) :
    leftAt w a + 3 ≤ w := by unfold leftAt; split <;> omega

private theorem active_digit {w a : Nat} (six : 6 ≤ w) (fits : a+2 ≤ w) (pre tail : List Strip.Gate)
    {y x : Nat} (hy : y<16) (hx : x<3) :
    (render w (by omega) (pre ++ .rigid a :: tail)).label (12+spanSum pre+y,leftAt w a+x) =
      halo (phase (leftAt w a)) (mirrorAt w a) (y+1) (x+1) := by
  have fw := fit_left six fits
  have col : leftAt w a+x<w := by omega
  by_cases early : y < 14
  · rw [show 12+spanSum pre+y = 11+spanSum pre+(y+1) by omega]
    exact halo_label six fits pre tail _ _ _ (by omega) (by omega) col (by omega)
  · rw [Printer.label_in_gate _ _ _ _ (show y < Printer.span (.rigid a) from hy) col]
    simp only [Printer.bandDigit,dif_neg (show ¬ y<13 by omega),halo,
      dif_neg (show ¬(1≤y+1 ∧ y+1≤13 ∧ 1≤x+1 ∧ x+1≤3) by omega)]
    change (Printer.bgPose (phase y) (phase (leftAt w a+x))).top =
      (Printer.bgPose (phase (y+1+3)) (phase ((phase (leftAt w a)).val+(x+1)+3))).top
    have eqY : phase y = phase (y+1+3) := Fin.ext (by dsimp [phase]; omega)
    have eqX : phase (leftAt w a+x) = phase ((phase (leftAt w a)).val+(x+1)+3) :=
      Fin.ext (by dsimp [phase]; omega)
    rw [eqY,eqX]

theorem core_valid {w a : Nat} (six : 6 ≤ w) (fits : a+2 ≤ w)
    (pre tail : List Strip.Gate) (p : List Visit) (hp : p ∈ corePieces w (12+spanSum pre) a) :
    ValidStrand (render w (by omega) (pre ++ .rigid a :: tail)) p := by
  obtain ⟨vs,hvs,rfl⟩ := List.mem_map.mp hp
  have ok := List.all_eq_true.mp (verified _ _) vs hvs
  simp only [Bool.and_eq_true, Bool.not_eq_true',List.isEmpty_eq_false_iff,List.all_eq_true,
    beq_iff_eq, decide_eq_true_eq] at ok
  refine ⟨by simpa using ok.1.1,?_,shift_moves _ _ _ ((movesOK_spec _).mp ok.1.2)⟩
  intro v mem
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
  obtain ⟨⟨hy,hx⟩,eq⟩ := ok.2 z hz
  exact eq.trans (active_digit six fits pre tail hy hx).symm

theorem core_partition (w start a : Nat) :
    ((corePieces w start a).flatten.map Visit.square).Perm
      (coreRegion.map fun z => (start+z.1,leftAt w a+z.2)) := by
  let f := fun z : Square => (start+z.1,leftAt w a+z.2)
  have core := (local_partition (phase (leftAt w a)) (mirrorAt w a)).map f
  simpa [corePieces,←List.flatMap_def,List.map_flatMap,List.flatMap_map,List.map_map,
    Function.comp_def,f,shift] using core

end DiceReduction.Tiles.RigidBoundary
