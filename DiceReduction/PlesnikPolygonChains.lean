import DiceReduction.PlesnikPlacedStations
import DiceReduction.PlesnikFanOrder

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation

abbrev PolygonPoint (F : Formula n) (i : RailIndex F) := Fin (polygonSize F i+1)
abbrev SideIndex (F : Formula n) (i : RailIndex F) (top : Bool) := Fin ((formulaPage F top).block i).length

def armName (F : Formula n) (i : RailIndex F) : (top : Bool) → SideIndex F i top → ArmId F
  | true,a => .inl (((formulaPage F true).block i).get a)
  | false,a => .inr (((formulaPage F false).block i).get a)

def armPoint (F : Formula n) (i : RailIndex F) (top : Bool) (a : SideIndex F i top) : PolygonPoint F i := by
  cases top with
  | true => exact ⟨a.val+1,by have := a.isLt; unfold polygonSize;omega⟩
  | false => exact ⟨polygonSize F i-a.val,by omega⟩

def exitPoint (F : Formula n) (i : RailIndex F) : PolygonPoint F i :=
  ⟨((formulaPage F true).block i).length+1,by unfold polygonSize;omega⟩

private theorem arm_label (F : Formula n) (i : RailIndex F) (top : Bool) (a : SideIndex F i top)
    (w : StationPlacement (StationDisk.disk (polygonSize F i)) (railInternal F i)) :
    labelOld ((portRow F i).get ((armPoint F i top a).cast w.width.symm))=.inr (armName F i top a,true) := by
  cases top with
  | true =>
    have h := top_socket F i a
    have lt : a.val+1<(portRow F i).length := by rw [w.width];exact (armPoint F i true a).isLt
    rw [List.getElem?_eq_getElem lt] at h
    change labelOld ((portRow F i)[a.val+1])=_
    rw [Option.some.inj h];rfl
  | false =>
    have h := bottom_socket F i a
    have bound := a.isLt
    have eqv : ((formulaPage F true).block i).length+2+(((formulaPage F false).block i).length-1-a.val) =
        polygonSize F i-a.val := by unfold polygonSize;omega
    rw [eqv] at h
    have lt : polygonSize F i-a.val<(portRow F i).length := by rw [w.width]; exact (armPoint F i false a).isLt
    rw [List.getElem?_eq_getElem lt] at h
    change labelOld ((portRow F i)[polygonSize F i-a.val])=_
    rw [Option.some.inj h];rfl

def polyEnd {F : Formula n} {i : RailIndex F}
    (w : StationPlacement (StationDisk.disk (polygonSize F i)) (railInternal F i))
    (j : PolygonPoint F i) (b : Bool) : RealDart F := .inr ⟨i,w.seg (j,b)⟩

theorem arm_stubs {F : Formula n} (s : SpokeData F) (i : RailIndex F)
    (ordinary : ∀ c,railAt F i≠.clause c) (top : Bool) (a : SideIndex F i top)
    (w := polygonPlacement F i ordinary) :
    s.spokes.first (armName F i top a) = polyEnd w (armPoint F i top a) false ∧
    s.spokes.last (armName F i top a) = polyEnd w (spinePrev (armPoint F i top a)) true :=
  polygon_stubs s i ordinary _ _ w (arm_label F i top a w)

private theorem mate_poly {F : Formula n} (s : SpokeData F) {i : RailIndex F}
    (w : StationPlacement (StationDisk.disk (polygonSize F i)) (railInternal F i))
    (j : PolygonPoint F i) (b : Bool) :
    (surface s).mate (.inl (polyEnd w j b))=.inl (polyEnd w j (!b)) := by
  unfold polyEnd
  rw [surface_segment_mate,w.mates]
  rfl

theorem exit_socket {F : Formula n} (i : RailIndex F)
    (w : StationPlacement (StationDisk.disk (polygonSize F i)) (railInternal F i)) :
    (portRow F i).get ((exitPoint F i).cast w.width.symm)=.departure i := by
  let u := (formulaPage F true).block i
  let l := (formulaPage F false).block i
  let pre : List (FormulaDart F) := [.arrival i] ++ u.map .topSite
  have eqv : (portRow F i)[u.length+1]?=some (.departure i) := by
    change ((pre++[.departure i])++l.reverse.map SpineDart.bottomSite)[u.length+1]?=_
    have plen : pre.length=u.length+1 := by simp [pre,Nat.add_comm]
    rw [List.getElem?_append_left (by simp [plen]),List.getElem?_append_right (by omega),plen,Nat.sub_self]
    rfl
  have lt : u.length+1<(portRow F i).length := by rw [w.width]; exact (exitPoint F i).isLt
  rw [List.getElem?_eq_getElem lt] at eqv
  exact Option.some.inj eqv

/-- The station entry and exit are the two actual retained body rows. -/
theorem polygon_terminals {F : Formula n} (s : SpokeData F) (i : RailIndex F)
    (ordinary : ∀ c,railAt F i≠.clause c) (w := polygonPlacement F i ordinary) :
    [Sum.inl (i,false),polyEnd w 0 false,polyEnd w (spinePrev 0) true].map Sum.inl ∈ (surface s).rings ∧
    [Sum.inl (i,true),polyEnd w (exitPoint F i) false,polyEnd w (spinePrev (exitPoint F i)) true].map Sum.inl ∈ (surface s).rings := by
  refine ⟨polygon_body s i ordinary 0 _ w rfl,polygon_body s i ordinary _ _ w ?_⟩
  rw [exit_socket i w]
  rfl

/-- On the upper slot, source ends occur at the entry and then at each
first hub stub. On the lower slot they occur at the entry and each last stub. -/
def segmentSource {F : Formula n} (s : SpokeData F) (i : RailIndex F)
    (w : StationPlacement (StationDisk.disk (polygonSize F i)) (railInternal F i)) (top : Bool)
    (k : Fin (((formulaPage F top).block i).length+1)) : RealDart F :=
  if z : k.val=0 then
    if top then polyEnd w 0 false else polyEnd w (spinePrev 0) true
  else
    let a := armName F i top ⟨k.val-1,by have := k.isLt;omega⟩
    if top then s.spokes.first a else s.spokes.last a

def segmentTarget {F : Formula n} (s : SpokeData F) (i : RailIndex F)
    (w : StationPlacement (StationDisk.disk (polygonSize F i)) (railInternal F i)) (top : Bool)
    (k : Fin (((formulaPage F top).block i).length+1)) : RealDart F :=
  if live : k.val<((formulaPage F top).block i).length then
    let a := armName F i top ⟨k.val,live⟩
    if top then s.spokes.last a else s.spokes.first a
  else
    if top then polyEnd w (spinePrev (exitPoint F i)) true else polyEnd w (exitPoint F i) false

private theorem prev_pos {m} (p : Fin (m+1)) (nz : p.val≠0) : (spinePrev p).val=p.val-1 := by
  simp [spinePrev,nz]

private theorem prev_zero (m : Nat) : (spinePrev (0 : Fin (m+1))).val=m := by simp [spinePrev]

/-- Every segment on either directed rail has the intended endpoints in
the final assembled surface. The same formula includes zero and arbitrarily
many attachments on a repeated literal. -/
theorem polygon_slot_chain {F : Formula n} (s : SpokeData F) (i : RailIndex F)
    (ordinary : ∀ c,railAt F i≠.clause c) (top : Bool)
    (k : Fin (((formulaPage F top).block i).length+1)) (w := polygonPlacement F i ordinary) :
    (surface s).mate (.inl (segmentSource s i w top k))=.inl (segmentTarget s i w top k) := by
  cases top with
  | true =>
    let q : PolygonPoint F i := ⟨k.val,by have h := k.isLt; unfold polygonSize;omega⟩
    have src : segmentSource s i w true k=polyEnd w q false := by
      unfold segmentSource
      split
      next z => exact congrArg (fun p=>polyEnd w p false) (Fin.ext z.symm)
      next z =>
        let a : SideIndex F i true := ⟨k.val-1,by have := k.isLt;omega⟩
        have eqv : armPoint F i true a=q := Fin.ext (by change k.val-1+1=k.val;omega)
        exact (arm_stubs s i ordinary true a w).1.trans (congrArg (fun p=>polyEnd w p false) eqv)
    have dst : segmentTarget s i w true k=polyEnd w q true := by
      unfold segmentTarget
      split
      next h =>
        let a : SideIndex F i true := ⟨k.val,h⟩
        have eqv : spinePrev (armPoint F i true a)=q := Fin.ext (by
          rw [prev_pos _ (by change k.val+1≠0;omega)];change k.val+1-1=k.val;omega)
        exact (arm_stubs s i ordinary true a w).2.trans (congrArg (fun p=>polyEnd w p true) eqv)
      next h =>
        apply congrArg (fun p=>polyEnd w p true)
        apply Fin.ext
        rw [prev_pos _ (by simp [exitPoint])]
        change ((formulaPage F true).block i).length+1-1=k.val
        have := k.isLt;omega
    rw [src,dst];exact mate_poly s w q false
  | false =>
    let q : PolygonPoint F i := ⟨polygonSize F i-k.val,by omega⟩
    have src : segmentSource s i w false k=polyEnd w q true := by
      unfold segmentSource
      split
      next z =>
        apply congrArg (fun p=>polyEnd w p true)
        apply Fin.ext
        rw [prev_zero]
        simp [q,z]
      next z =>
        let a : SideIndex F i false := ⟨k.val-1,by have := k.isLt;omega⟩
        have ka := k.isLt
        have gt : (armPoint F i false a).val≠0 := by
          change polygonSize F i-(k.val-1)≠0;unfold polygonSize;omega
        have eqv : spinePrev (armPoint F i false a)=q := Fin.ext (by
          rw [prev_pos _ gt];change polygonSize F i-(k.val-1)-1=polygonSize F i-k.val
          unfold polygonSize;omega)
        exact (arm_stubs s i ordinary false a w).2.trans (congrArg (fun p=>polyEnd w p true) eqv)
    have dst : segmentTarget s i w false k=polyEnd w q false := by
      unfold segmentTarget
      split
      next h => exact (arm_stubs s i ordinary false ⟨k.val,h⟩ w).1
      next h =>
        apply congrArg (fun p=>polyEnd w p false)
        apply Fin.ext
        change ((formulaPage F true).block i).length+1=polygonSize F i-k.val
        have := k.isLt;unfold polygonSize;omega
    rw [src,dst];exact mate_poly s w q true

end DiceReduction.Plesnik.Layout
