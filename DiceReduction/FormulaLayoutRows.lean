import DiceReduction.FormulaLayoutNumeric

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation PortGraphs SlotGraph FormulaLayoutBit
attribute [local irreducible] routedProgram hubPiece hubPlacement formulaSpokes railInternal railLast surface

def encodeEnd {F : Formula n} (s : SpokeData F) (d : SurfaceDart s) : EndCode :=
  ⟨surfaceDartKey s d,surfaceDartKey s ((surface s).mate d),surfaceOut s d⟩


private def realKey {F : Formula n} : RealDart F → Nat
  | .inl (i,b) => spineDartKey i.val b
  | .inr ⟨i,p⟩ => stationDartKey i.val (railPoint i p)

private theorem key_real {F : Formula n} (s : SpokeData F) (d : RealDart F) :
    surfaceDartKey s (Sum.inl d) = realKey d := by
  rcases d with ⟨i,b⟩|⟨i,z⟩ <;> rfl

private theorem encode_real {F : Formula n} (s : SpokeData F) (d : RealDart F) :
    encodeEnd s (Sum.inl d) = ⟨realKey d, realKey (realMate (F:=F) d), realOut F d⟩ := by
  unfold encodeEnd
  rw [surface_real_mate s d, key_real, key_real]
  rfl

private theorem spinePrev_val (i : Fin (n+1)) :
    (spinePrev i).val = if i.val=0 then n else i.val-1 := by
  by_cases h : i.val=0 <;> simp [spinePrev,h]

private theorem spineNext_val (i : Fin (n+1)) :
    (spineNext i).val = if i.val<n then i.val+1 else 0 := by
  by_cases h : i.val<n <;> simp [spineNext,h]

theorem encode_spine_end {F : Formula n} (s : SpokeData F) (i : RailIndex F) (b : Bool) :
    encodeEnd s (Sum.inl (Sum.inl (i,b) : RealDart F))=spineEndCode (railLast F+1) i.val b := by
  rw [encode_real s]
  cases b <;> simp only [realKey, realMate, realOut, spineEndCode, Bool.false_eq_true, ↓reduceIte,
    Bool.not_false, Bool.not_true, Nat.add_sub_cancel, spineNext_val, spinePrev_val]
private theorem point_polygon {F : Formula n} (i : RailIndex F) (ord : ∀ c,railAt F i ≠ .clause c)
    (e : PolygonPoint F i) (b : Bool) :
    railPoint i ((polygonPlacement F i ord).seg (e,b)) = 2*e.val+b.toNat := by
  unfold railPoint
  split
  next c h => exact (ord c h).elim
  all_goals rw [StationPlacement.left]; rfl

private theorem point_clause {F : Formula n} (i : RailIndex F) {c} (hc : railAt F i=.clause c)
    (e : Fin 38) (b : Bool) :
    railPoint i ((clausePlacement F i hc).seg (e,b))=2*e.val+b.toNat := by
  unfold railPoint
  split
  next c' h =>
    have eq : c'=c := Rail.clause.inj (h.symm.trans hc)
    subst c'; rw [StationPlacement.left]; rfl
  all_goals rename_i eqv; rw [hc] at eqv; contradiction

theorem encode_polygon_end {F : Formula n} (s : SpokeData F) (i : RailIndex F)
    (ord : ∀ c,railAt F i ≠ .clause c) (e : PolygonPoint F i) (b : Bool) :
    encodeEnd (F:=F) s (.inl (polyEnd (polygonPlacement F i ord) e b)) =
      polygonEndCode i.val (exitPoint F i).val e.val b := by
  rw [encode_real s]
  let w := polygonPlacement F i ord
  change EndCode.mk (stationDartKey i.val (railPoint i (w.seg (e,b))))
    (stationDartKey i.val (railPoint i ((railInternal F i).patch.mate (w.seg (e,b)))))
    (segmentOut F i (w.seg (e,b)))=_
  rw [w.mates,point_polygon i ord,point_polygon i ord,polygon_out i ord]
  rfl

theorem encode_clause_end {F : Formula n} (s : SpokeData F) (i : RailIndex F)
    {c} (hc : railAt F i=.clause c) (e : Fin 38) (b : Bool) :
    encodeEnd (F:=F) s (.inl (.inr (⟨i,(clausePlacement F i hc).seg (e,b)⟩ : SlotSegment F) : RealDart F)) =
      clauseEndCode i.val e.val b := by
  rw [encode_real s]
  let w := clausePlacement F i hc
  change EndCode.mk (stationDartKey i.val (railPoint i (w.seg (e,b))))
    (stationDartKey i.val (railPoint i ((railInternal F i).patch.mate (w.seg (e,b)))))
    (segmentOut F i (w.seg (e,b)))=_
  rw [w.mates,point_clause i hc,point_clause i hc,clause_out i hc]
  rfl

theorem encode_hub_end {F : Formula n} (s : SpokeData F) (h : HubIndex F)
    (e : Fin (hubEdgeCount F h)) (b : Bool) :
    encodeEnd s (hubInternalDart s h e b)=hubEndCode (hubToOp F h).val e.val b := by
  rw [encodeEnd,surface_mate_hubInternalDart,hub_internal_polarity]
  change EndCode.mk (hubDartKey _ (localPoint ((hubPlacement s h).unseg ((hubPlacement s h).seg (e,b)))))
    (hubDartKey _ (localPoint ((hubPlacement s h).unseg ((hubPlacement s h).seg (e,!b))))) _ = _
  rw [(hubPlacement s h).left,(hubPlacement s h).left]
  rfl


/-- The cyclic rows read from the proved surface, in the compiler's vertex numbering. -/
def physicalRows (F : Formula n) : List (List EndCode) :=
  let s := formulaSpokes F
  (List.finRange (numbering F).size).map fun v => (surfaceRowFin s v).map (encodeEnd s)

private theorem zipIdx_fin (f : Fin n → α) :
    ((List.finRange n).map f).zipIdx=(List.finRange n).map (fun i => (f i,i.val)) := by
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp

private theorem fans_map (f : α→β) (out : β→Bool) (ref : β→Nat) (row : List α) :
    GraphBit.Ribbon.fans out ref (row.map f)=GraphBit.Ribbon.fans (out ∘ f) (ref ∘ f) row := by
  match row with
  | [a,b,c] =>
    cases ha : out (f a) <;> cases hb : out (f b) <;> cases hc : out (f c) <;>
      simp [GraphBit.Ribbon.fans,GraphBit.Ribbon.fan,Function.comp_def,ha,hb,hc]
  | [] | [_] | [_,_] | _::_::_::_::_ => rfl

theorem ribbonOfRows_physical (F : Formula n) : ribbonOfRows (physicalRows F)=formulaRibbon F := by
  unfold ribbonOfRows physicalRows formulaRibbon GraphBit.Ribbon.dictionary GraphBit.Ribbon.pieces
  simp only [zipIdx_fin,List.flatMap_map,List.length_map,List.length_finRange,List.map_map,Function.comp_def]
  congr 1
  congr 1
  apply congrArg List.flatten
  apply List.map_congr_left
  intro v _
  exact fans_map (encodeEnd _) _ _ _

end DiceReduction.Plesnik.Layout
