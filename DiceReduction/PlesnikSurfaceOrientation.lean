import DiceReduction.PlesnikPolygonChains
import DiceReduction.PlesnikHubBijection

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation PortGraphs

def polyOut {F : Formula n} (i : RailIndex F) (x : PolygonPoint F i × Bool) :=
  if x.1.val<(exitPoint F i).val then !x.2 else x.2

/-- The lower rail is traversed opposite to its polygon numbering.
The clause follows the even/odd internal dart convention of the disk table. -/
def segmentOut (F : Formula n) (i : RailIndex F) (z : (railInternal F i).J) : Bool :=
  match h : railAt F i with
  | .clause _ => !((clausePlacement F i h).unseg z).2
  | .relay _ _ | .variable _ _ | .spare _ =>
    polyOut i ((polygonPlacement F i (fun c e=>by rw [h] at e;contradiction)).unseg z)

theorem polygon_out {F : Formula n} (i : RailIndex F) (ord : ∀ c,railAt F i≠.clause c)
    (z : PolygonPoint F i × Bool) :
    segmentOut F i ((polygonPlacement F i ord).seg z)=polyOut i z := by
  unfold segmentOut
  split
  next c h => exact (ord c h).elim
  all_goals rw [StationPlacement.left]

theorem clause_out {F : Formula n} (i : RailIndex F) {c} (h : railAt F i=.clause c) (z : Fin 38 × Bool) :
    segmentOut F i ((clausePlacement F i h).seg z)=!z.2 := by
  unfold segmentOut
  split
  next c' hc =>
    have same : c'=c := Rail.clause.inj (hc.symm.trans h)
    subst c'
    rw [StationPlacement.left]
  all_goals rename_i eqv;rw [h] at eqv;contradiction

def realOut (F : Formula n) : RealDart F → Bool
  | .inl (_,b) => b
  | .inr ⟨i,z⟩ => segmentOut F i z

theorem segment_mate_polarity (F : Formula n) (i : RailIndex F) (z : (railInternal F i).J) :
    segmentOut F i ((railInternal F i).patch.mate z) = !segmentOut F i z := by
  cases h : railAt F i with
  | clause c =>
    let w := clausePlacement F i h
    obtain ⟨p,hp⟩ : ∃ p,w.seg p=z := ⟨w.unseg z,w.right z⟩
    rw [←hp,w.mates,clause_out i h,clause_out i h]
    rfl
  | relay _ _ | «variable» _ _ | spare _ =>
    have ord : ∀ c,railAt F i≠.clause c := fun c e=>by rw [h] at e;contradiction
    let w := polygonPlacement F i ord
    obtain ⟨p,hp⟩ : ∃ p,w.seg p=z := ⟨w.unseg z,w.right z⟩
    rw [←hp,w.mates,polygon_out i ord,polygon_out i ord]
    rcases p with ⟨j,b⟩
    change polyOut i (j,!b)=!(polyOut i (j,b))
    unfold polyOut
    split <;> rfl

theorem real_mate_polarity (F : Formula n) (d : RealDart F) :
    realOut F (realMate d)=!realOut F d := by
  rcases d with ⟨i,b⟩|⟨i,z⟩
  · cases b <;> rfl
  · exact segment_mate_polarity F i z

/-- The source dart on every directed rail segment points out of its vertex. -/
theorem source_polarity {F : Formula n} (s : SpokeData F) (i : RailIndex F)
    (ord : ∀ c,railAt F i≠.clause c) (top : Bool) (k : Fin (((formulaPage F top).block i).length+1)) :
    realOut F (segmentSource s i (polygonPlacement F i ord) top k)=true := by
  let w := polygonPlacement F i ord
  have read (j : PolygonPoint F i) (b : Bool) : realOut F (polyEnd w j b)=polyOut i (j,b) := polygon_out i ord _
  cases top with
  | true =>
    unfold segmentSource
    split
    next h => exact (read 0 false).trans (by simp [polyOut,exitPoint])
    next h =>
      let a : SideIndex F i true := ⟨k.val-1,by have := k.isLt;omega⟩
      change realOut F (s.spokes.first (armName F i true a))=true
      rw [(arm_stubs s i ord true a w).1,read]
      have lt : (armPoint F i true a).val<(exitPoint F i).val := by
        change a.val+1<_+1;exact Nat.add_lt_add_right a.isLt _
      simp [polyOut,lt]
  | false =>
    unfold segmentSource
    split
    next h =>
      apply (read (spinePrev 0) true).trans
      have ge : ¬(spinePrev (0 : PolygonPoint F i)).val<(exitPoint F i).val := by
        simp [spinePrev,exitPoint,polygonSize]
      simp [polyOut,ge]
    next h =>
      let a : SideIndex F i false := ⟨k.val-1,by have := k.isLt;omega⟩
      change realOut F (s.spokes.last (armName F i false a))=true
      rw [(arm_stubs s i ord false a w).2,read]
      have gt : (armPoint F i false a).val≠0 := by
        have := a.isLt
        change polygonSize F i-a.val≠0;unfold polygonSize;omega
      have ge : ¬(spinePrev (armPoint F i false a)).val<(exitPoint F i).val := by
        simp only [spinePrev,gt,dif_neg,Fin.val_mk]
        change ¬polygonSize F i-a.val-1<_+1
        have := a.isLt;unfold polygonSize;omega
      simp [polyOut,ge]

end DiceReduction.Plesnik.Layout
