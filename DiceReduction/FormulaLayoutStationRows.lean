import DiceReduction.FormulaLayoutGeometry
import DiceReduction.FormulaLayoutStationIndex

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation PortGraphs SlotGraph FormulaLayoutBit

attribute [local irreducible] routedProgram hubProgram railInternal formulaSpokes relayNames polygonPlacement clausePlacement
set_option maxHeartbeats 1000000

private theorem layoutStationSize (F : Formula n) :
    railLast F+1=layoutStationCount F.length (relayNames F).length n := by
  simp [railLast,layoutStationCount,Nat.add_assoc]

private theorem clause_dart (F : Formula n) (i : RailIndex F) (c : Fin F.length)
    (hi : railAt F i=.clause c) (d : Fin (5+2*38)) :
    encodeEnd (formulaSpokes F) (Sum.inl (clauseReal i (clausePlacement F i hi) (DiskData.decodeDart d)))=
      if d.val<5 then spineEndCode (railLast F+1) i.val (d.val != 0) else
        clauseEndCode i.val ((d.val-5)/2) ((d.val-5)%2==1) := by
  by_cases hd : d.val<5
  · simp only [DiskData.decodeDart,hd,dif_pos,if_true,clauseReal,encode_spine_end]
    congr 1
    simp [bne,Fin.ext_iff,BEq.beq]
  · rw [DiskData.decodeDart,dif_neg hd,if_neg hd]
    exact encode_clause_end (formulaSpokes F) i hi _ _

theorem codedClause_at (F : Formula n)
    (c : Fin F.length) (a : Fin 24) :
    codedSurfaceRow F (.rail (.clause c a))=
      layoutClauseRow (layoutStationCount F.length (relayNames F).length n) c.val a.val := by
  let i := railIndex F (.clause c)
  have hidx : i.val=c.val := railIndex_val F (.clause c)
  have hr : a.val<splitClause.rings.length := Nat.lt_of_lt_of_le a.isLt (by decide)
  change (((clauseCell a).map (clauseReal i (clausePlacement F i (railAt_index F _)))).map Sum.inl).map _=_
  simp only [clauseCell,layoutClauseRow,DiskData.patch,List.getElem?_map,List.getElem?_eq_getElem hr,
    Option.map,Option.getD_some,List.map_map,Function.comp_def,clause_dart,layoutStationSize,hidx]

private def stationBit {F : Formula n} : RailVertex F → Bool
  | .clause _ _ => false
  | .relay _ _ a | .variable _ _ a | .spare _ a => a.val != 0

private theorem station_ord {F : Formula n} (v : RailVertex F) (hg : ordinaryRail v) :
    ∀ c,railAt F (railIndex F v.station)≠.clause c := by
  rw [railAt_index]
  cases v <;> simp [RailVertex.station,ordinaryRail] at *

private theorem station_body {F : Formula n} (v : RailVertex F) (hg : ordinaryRail v) :
    let w := polygonPlacement F (railIndex F v.station) (station_ord v hg)
    railRow v = if stationBit v then exitRow w else entranceRow w := by
  cases v with
  | clause => contradiction
  | relay j o a | «variable» j o a | spare o a =>
    change (if a.val=0 then _ else _)=(if a.val != 0 then _ else _)
    by_cases ha : a.val=0 <;> simp [ha,RailVertex.station]

private theorem encoded_polygon (F : Formula n) (i : RailIndex F) (ord : ∀ c,railAt F i≠.clause c)
    (d : Bool) :
    ((if d then exitRow (polygonPlacement F i ord) else entranceRow (polygonPlacement F i ord)).map
      (fun z => encodeEnd (formulaSpokes F) (Sum.inl z)))=
      layoutPolygonRow (railLast F+1) i.val (((formulaPage F true).block i).length)
        (((formulaPage F false).block i).length) d := by
  cases d <;> simp [entranceRow,exitRow,layoutPolygonRow,encode_spine_end,encode_polygon_end,
    exitPoint,spinePrev,polygonSize]

private theorem station_coordinates (F : Formula n) (v : RailVertex F) (hg : ordinaryRail v) :
    let x := denseRailVertex F v
    let j := (x-24*F.length)/2
    railOrdinal F v.station=F.length+j ∧ stationBit v=(x%2==1) := by
  cases v with
  | clause => contradiction
  | relay j o a =>
    simp only [denseRailVertex_relay,RailVertex.station,railOrdinal,stationBit]
    have := a.isLt
    rcases (by decide : ∀ a : Fin 2, a=0 ∨ a=1) a with rfl|rfl <;> simp <;> constructor <;> omega
  | «variable» x b a =>
    simp only [denseRailVertex_variable,RailVertex.station,railOrdinal,stationBit]
    rcases (by decide : ∀ a : Fin 2, a=0 ∨ a=1) a with rfl|rfl <;> simp <;> constructor <;> omega
  | spare b a =>
    simp only [denseRailVertex_spare,RailVertex.station,railOrdinal,stationBit]
    rcases (by decide : ∀ a : Fin 2, a=0 ∨ a=1) a with rfl|rfl <;> simp <;> constructor <;> omega

theorem codedPolygon_at (F : Formula n)
    (v : RailVertex F) (hg : ordinaryRail v) : codedSurfaceRow F (.rail v)=layoutPolygonAt F v := by
  let i := railIndex F v.station
  let ord := station_ord v hg
  let j := (denseRailVertex F v-24*F.length)/2
  have hi : i.val=F.length+j := (railIndex_val F _).trans (station_coordinates F v hg).1
  have cnt (b : Bool) : sideCount (layoutRecords F) b (24*F.length+2*j)=((formulaPage F b).block i).length := by
    have he := sideCount_page F i ord b
    rwa [ordinary_source,hi,Nat.add_sub_cancel_left] at he
  change ((railRow v).map Sum.inl).map _=_
  rw [List.map_map,station_body v hg]
  change ((if stationBit v then exitRow (polygonPlacement F i ord) else entranceRow (polygonPlacement F i ord)).map
    (fun z => encodeEnd (formulaSpokes F) (Sum.inl z)))=_
  rw [encoded_polygon,←cnt false,←cnt true,hi,layoutStationSize,(station_coordinates F v hg).2]
  rfl

end DiceReduction.Plesnik.Layout