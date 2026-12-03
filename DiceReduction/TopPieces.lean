import DiceReduction.BandSections
import DiceReduction.TilesFrameForward

namespace DiceReduction.Network
open DiceSwitch Printer Strip

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def backgroundIndex (y x : Phase) : Fin 24 :=
  ((List.finRange 24).find? (fun i => pose i == bgPose y x)).getD 0

theorem backgroundIndex_eq : ∀ y x : Phase, pose (backgroundIndex y x)=bgPose y x := by decide

def backgroundVisit (y x : Nat) : Visit := ⟨(y,x),backgroundIndex (phase y) (phase x)⟩
def padding (x : Nat) : List Visit := [backgroundVisit 10 x, backgroundVisit 11 x]

def innerTop (j : Fin 4) : List Visit :=
  let core := Tiles.FrameBoundary.visits[j.val]?.getD []
  let first := if j.val<2 then [] else (padding (2*(j.val-1))).reverse
  let last := if j.val<2 then j.val else 2*(j.val-1)+1
  first ++ core ++ padding last

def leftLane (j : Nat) := 2*(j-1)

def outerTop (x : Nat) : List Visit :=
  ((List.range 12).reverse.map fun y => backgroundVisit y x) ++
    (List.range 12).map (fun y => backgroundVisit y (x+1))

def initialPiece (j : Nat) : PhysicalPiece :=
  ⟨topWire j, if h : j<4 then innerTop ⟨j,h⟩ else outerTop (leftLane j)⟩

private theorem innerChecks : ∀ j : Fin 4,
    let p := innerTop j
    !p.isEmpty && movesOK p && p.all (fun v => v.square.1<12 && v.square.2<6 &&
      (pose v.orientation).top == Tiles.FrameBoundary.haloDigit v.square) = true := by decide

private def expectedTopEnd (j : Fin 4) (finish : Bool) : Visit :=
  if finish then backgroundVisit 11 (if j.val<2 then j.val else 2*(j.val-1)+1)
  else if j.val<2 then (innerTop j).head?.getD (backgroundVisit 11 0)
  else backgroundVisit 11 (2*(j.val-1))

private theorem innerEnds : ∀ (j : Fin 4), (innerTop j).head?=some (expectedTopEnd j false) ∧
    (innerTop j).getLast?=some (expectedTopEnd j true) := by decide

private theorem inner_port_cases : ∀ j : Fin 4, j.val<2 →
    (expectedTopEnd j false).square=(0,if j.val==1 then 1 else 0) := by decide

private theorem top_touch (x : Nat) : Touches (.seam 12 x) (backgroundVisit 11 x) :=
  ⟨rfl,Or.inr rfl,backgroundIndex_eq _ _⟩

theorem initial_aligned (j : Nat) : Aligned (initialPiece j) := by
  by_cases inner : j<4
  · let i : Fin 4 := ⟨j,inner⟩
    obtain ⟨f,l⟩ := innerEnds i
    have first : Touches (topWire j).first (expectedTopEnd i false) := by
      by_cases special : j<2
      · simpa [topWire,special,Touches,i] using inner_port_cases i special
      · simpa [topWire,expectedTopEnd,i,special] using top_touch (2*(j-1))
    have last : Touches (topWire j).last (expectedTopEnd i true) := by
      by_cases special : j<2
      · simpa [topWire,expectedTopEnd,i,special] using top_touch j
      · simpa [topWire,expectedTopEnd,i,special] using top_touch (2*(j-1)+1)
    constructor
    · intro v hv; change (initialPiece j).visits.head?=some v at hv
      simp only [initialPiece,dif_pos inner] at hv
      exact Option.some.inj (f.symm.trans hv) ▸ first
    · intro v hv; change (initialPiece j).visits.getLast?=some v at hv
      simp only [initialPiece,dif_pos inner] at hv
      exact Option.some.inj (l.symm.trans hv) ▸ last
  · have notSmall : ¬j<2 := by omega
    constructor
    · intro v hv
      simp only [initialPiece,dif_neg inner] at hv
      have eq : backgroundVisit 11 (leftLane j) = v := Option.some.inj hv
      simpa [initialPiece,topWire,notSmall,←eq] using top_touch (leftLane j)
    · intro v hv
      have e : (outerTop (leftLane j)).getLast?=some (backgroundVisit 11 (leftLane j+1)) := by
        simp [outerTop,List.getLast?_append,List.getLast?_map,List.range_succ]
      simp only [initialPiece,dif_neg inner] at hv
      have eq := Option.some.inj (e.symm.trans hv)
      simpa [initialPiece,topWire,notSmall,←eq] using top_touch (leftLane j+1)

private theorem topDigit {w : Nat} (six : 6≤w) (gs : List Gate) {y x : Nat} (hy : y<12) (hx : x<w) :
    (render w (by omega) gs).label (y,x) = Tiles.FrameBoundary.haloDigit (y,x) := by
  rw [render_label _ _ (by omega) hx]
  simp [printed,Tiles.FrameBoundary.haloDigit,hy]
  split <;> rfl

private def outerLocal (ph : Phase) : List Visit :=
  ((List.range 12).reverse.map fun y => (⟨(y,0),backgroundIndex (phase y) ph⟩ : Visit)) ++
    (List.range 12).map (fun y => ⟨(y,1),backgroundIndex (phase y) (phase (ph.val+1))⟩)

private theorem outerChecks : ∀ ph : Phase, movesOK (outerLocal ph)=true := by decide

private def shiftVisit (x : Nat) (v : Visit) : Visit := ⟨(v.square.1,x+v.square.2),v.orientation⟩

private theorem shift_legal (x : Nat) (p q : Visit) (h : LegalMove p q) : LegalMove (shiftVisit x p) (shiftVisit x q) := by
  have one (d : RollDir) (e : StepIn d p q) : StepIn d (shiftVisit x p) (shiftVisit x q) := by
    refine ⟨?_,e.2⟩
    have adj := e.1
    obtain ⟨⟨pr,pc⟩,po⟩ := p; obtain ⟨⟨qr,qc⟩,qo⟩ := q
    cases d <;> simp only [RollDir.adjacent,shiftVisit] at adj ⊢ <;> omega
  rcases h with n|e|s|w
  · exact Or.inl (one _ n)
  · exact Or.inr (Or.inl (one _ e))
  · exact Or.inr (Or.inr (Or.inl (one _ s)))
  · exact Or.inr (Or.inr (Or.inr (one _ w)))

private theorem outer_moves (x : Nat) : Consecutive LegalMove (outerTop x) := by
  let rec lift (ps : List Visit) (h : Consecutive LegalMove ps) : Consecutive LegalMove (ps.map (shiftVisit x)) := by
    match ps with
    | [] | [_] => trivial
    | p::q::tl => exact ⟨shift_legal x _ _ h.1,lift (q::tl) h.2⟩
  have eh : phase ((phase x).val+1)=phase (x+1) := by apply Fin.ext; dsimp [phase]; omega
  have eq : (outerLocal (phase x)).map (shiftVisit x)=outerTop x := by
    simp [outerLocal,outerTop,List.map_map,List.map_append,Function.comp_def,shiftVisit,backgroundVisit,eh]
  exact eq ▸ lift _ ((movesOK_spec _).mp (outerChecks (phase x)))

theorem initial_valid {w} (six : 6≤w) (gs : List Gate) {j : Nat} (hj : j<w/2+1) :
    ValidStrand (render w (by omega) gs) (initialPiece j).visits := by
  by_cases h : j<4
  · simp only [initialPiece,dif_pos h]
    have check := innerChecks ⟨j,h⟩
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,List.all_eq_true,
      beq_iff_eq, decide_eq_true_eq] at check
    refine ⟨check.1.1,?_,(movesOK_spec _).mp check.1.2⟩
    intro v mem; obtain ⟨⟨rows,cols⟩,dig⟩ := check.2 v mem
    exact dig.trans (topDigit six gs (y:=v.square.1) (x:=v.square.2) rows (Nat.lt_of_lt_of_le cols six)).symm
  · simp only [initialPiece,dif_neg h]
    refine ⟨by simp [outerTop,List.range_succ],?_,outer_moves _⟩
    intro v hv
    have label (y x : Nat) (hy : y<12) (lo : 6≤x) (hi : x<w) :
        (pose (backgroundVisit y x).orientation).top=(render w (by omega) gs).label (y,x) := by
      rw [topDigit six gs hy hi]
      simp [Tiles.FrameBoundary.haloDigit,show ¬x<6 by omega,backgroundVisit,backgroundIndex_eq,bg]
    rcases List.mem_append.mp hv with l|r
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp l
      exact label _ _ (List.mem_range.mp (List.mem_reverse.mp hy)) (by unfold leftLane;omega) (by unfold leftLane;omega)
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp r
      exact label _ _ (List.mem_range.mp hy) (by unfold leftLane;omega) (by unfold leftLane;omega)

private theorem inner_partition : (((List.range 4).map initialPiece).flatMap PhysicalPiece.visits |>.map Visit.square).Perm
    (rectCols 0 12 6) := by decide

private theorem outer_partition (x : Nat) : ((outerTop x).map Visit.square).Perm
    ((List.range' 0 12).map (fun y => (y,x)) ++ (List.range' 0 12).map (fun y => (y,x+1))) := by
  simp only [outerTop,List.map_append,List.map_map,backgroundVisit,Function.comp_def]
  rw [←List.range_eq_range']
  exact ((List.reverse_perm _).map (fun y => (y,x))).append_right _

private theorem piece_partition (n : Nat) :
    (((List.range (4+n)).map initialPiece).flatMap PhysicalPiece.visits |>.map Visit.square).Perm
      (rectCols 0 12 (6+2*n)) := by
  induction n with
  | zero => exact inner_partition
  | succ n ih =>
    let x := 6+2*n
    have lane : leftLane (4+n)=x := by dsimp [leftLane,x]; omega
    have split : rectCols 0 12 (6+2*(n+1)) = rectCols 0 12 x ++
        ((List.range' 0 12).map (fun y => (y,x)) ++ (List.range' 0 12).map (fun y => (y,x+1))) := by
      rw [show 6+2*(n+1)=x+2 by dsimp [x]; omega]
      simp only [rectCols,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
    rw [split,show 4+(n+1)=(4+n)+1 by omega,List.range_succ]
    simp only [List.map_append,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.map_nil,List.map_cons,List.append_nil]
    apply List.Perm.append ih
    simp only [initialPiece,dif_neg (show ¬4+n<4 by omega),lane]
    exact outer_partition x

def topSection {w : Nat} (six : 6≤w) (even : w%2=0) (gs : List Gate) :
    Section (render w (by omega) gs) (topWires w) (rectRows 0 12 w) where
  pieces := (List.range (w/2+1)).map initialPiece
  shapes := by simp [topWires,initialPiece,List.map_map,Function.comp_def]
  valid := by rintro p hp; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp; exact initial_valid six gs (List.mem_range.mp hj)
  partition := by
    have eq := piece_partition ((w-6)/2)
    rw [show 4+(w-6)/2=w/2+1 by omega,show 6+2*((w-6)/2)=w by omega] at eq
    exact eq.trans (rectCols_perm_rows _ _ _)
  aligned := by rintro p hp; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp; exact initial_aligned j

end DiceReduction.Network
