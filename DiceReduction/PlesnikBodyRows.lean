import DiceReduction.PlesnikPolygonChains
import DiceReduction.PlesnikRailVertices

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation PortGraphs

private theorem filter_nothing (xs : List A) : xs.filterMap (fun _=> (none : Option B))=[] := by
  induction xs <;> simp [*]

def railBodies (F : Formula n) (i : RailIndex F) :=
  (railInternal F i).patch.rows.filterMap (fun r=>(decodeStation (signedRow i r)).body?)

theorem all_rail_bodies {F : Formula n} (s : SpokeData F) :
    s.spokes.other=(List.finRange (railLast F+1)).flatMap (railBodies F) := by
  rw [s.bodies]
  simp [allRecords,stationRecords,List.filterMap_append,List.filterMap_flatMap,List.filterMap_map,
    Function.comp_def,SpokeRow.body?,railBodies,filter_nothing]
  rfl

def entranceRow {F : Formula n} {i : RailIndex F}
    (w : StationPlacement (StationDisk.disk (polygonSize F i)) (railInternal F i)) : List (RealDart F) :=
  [.inl (i,false),polyEnd w 0 false,polyEnd w (spinePrev 0) true]

def exitRow {F : Formula n} {i : RailIndex F}
    (w : StationPlacement (StationDisk.disk (polygonSize F i)) (railInternal F i)) : List (RealDart F) :=
  [.inl (i,true),polyEnd w (exitPoint F i) false,polyEnd w (spinePrev (exitPoint F i)) true]

private def selectBody {F : Formula n} {i : RailIndex F}
    (w : StationPlacement (StationDisk.disk (polygonSize F i)) (railInternal F i)) :
    FormulaDart F → Option (List (RealDart F))
  | .arrival _ => some (entranceRow w)
  | .departure _ => some (exitRow w)
  | _ => none

private theorem names_inj {xs : List D} {m} (nd : xs.Nodup) (width : xs.length=m)
    {i j : Fin m} (eqv : xs.get (i.cast width.symm)=xs.get (j.cast width.symm)) : i=j := by
  apply Fin.ext
  have hi : i.val<xs.length := width ▸ i.isLt
  have hj : j.val<xs.length := width ▸ j.isLt
  by_cases same : i.val=j.val
  · exact same
  · have ord : i.val<j.val ∨ j.val<i.val := by omega
    rcases ord with lt|lt
    · exact False.elim (List.pairwise_iff_getElem.mp nd _ _ hi hj lt eqv)
    · exact False.elim (List.pairwise_iff_getElem.mp nd _ _ hj hi lt eqv.symm)

private theorem polygon_body_at {F : Formula n} (i : RailIndex F)
    (w : StationPlacement (StationDisk.disk (polygonSize F i)) (railInternal F i)) (j : PolygonPoint F i) :
    (decodeStation (signedRow i ((StationDisk.row j).map (placedDart w)))).body? =
      selectBody w ((portRow F i).get (j.cast w.width.symm)) := by
  let name := fun z : PolygonPoint F i=>(portRow F i).get (z.cast w.width.symm)
  change (decodeStation [labelOld (name j),.inl (polyEnd w j false),.inl (polyEnd w (spinePrev j) true)]).body?=_
  have mem : name j∈portRow F i := List.get_mem ..
  change _ = selectBody w (name j)
  cases h : name j with
  | arrival t =>
    have same : t=i := by rw [h] at mem;simpa [portRow,Spine.station] using mem
    subst t
    have eqv : j=0 := names_inj (port_unique F i) w.width (show name j=name 0 from h)
    subst j
    rfl
  | departure t =>
    have same : t=i := by rw [h] at mem;simpa [portRow,Spine.station] using mem
    subst t
    have eqv : j=exitPoint F i := names_inj (port_unique F i) w.width (h.trans (exit_socket i w).symm)
    subst j
    rfl
  | topSite a => rfl
  | bottomSite a => rfl
  | topCenter a => rw [h] at mem;simp [portRow,Spine.station] at mem
  | bottomCenter a => rw [h] at mem;simp [portRow,Spine.station] at mem

private theorem indexed_ports (xs : List D) (width : xs.length=k) :
    (List.finRange k).map (fun j=>xs.get (j.cast width.symm))=xs := by
  apply List.ext_getElem
  · simp [width]
  · intro i hi hj;simp

theorem polygon_body_rows {F : Formula n} (i : RailIndex F)
    (ordinary : ∀ c,railAt F i≠.clause c) (w := polygonPlacement F i ordinary) :
    railBodies F i=[entranceRow w,exitRow w] := by
  unfold railBodies
  rw [w.rows]
  change (((List.finRange _).map StationDisk.row).map (List.map (placedDart w))).filterMap _=_
  simp only [List.filterMap_map,Function.comp_def]
  simp only [polygon_body_at]
  have eqv := congrArg (List.filterMap (selectBody w)) (indexed_ports (portRow F i) w.width)
  rw [List.filterMap_map] at eqv
  rw [show ((List.finRange _).filterMap (fun j=>selectBody w ((portRow F i).get (j.cast w.width.symm)))) =
      (portRow F i).filterMap (selectBody w) from eqv]
  simp [portRow,Spine.station,List.filterMap_append,List.filterMap_map,Function.comp_def,selectBody,filter_nothing]

private def tipCell (j : Fin 3) : List (Fin 5 ⊕ (Fin 38 × Bool)) :=
  [.inl (clauseSocket j),.inr (clauseFirst j),.inr (clauseLast j)]

private theorem clause_split : splitClause.patch.rows =
    (List.finRange 24).map clauseCell ++ (List.finRange 3).map tipCell := by decide

private theorem clause_tip_hidden {F : Formula n} (i : RailIndex F) {c} (clause : railAt F i=.clause c)
    (w : StationPlacement splitClause.patch (railInternal F i)) (j : Fin 3) :
    (decodeStation (signedRow i ((tipCell j).map (placedDart w)))).body?=none := by
  have n := congrArg List.length (page_block_values F true i)
  simp [clause,stationArms] at n
  have h : j.val<((formulaPage F true).block i).length := by rw [n];exact j.isLt
  have socket := top_socket F i ⟨j.val,h⟩
  have lt : j.val+1<(portRow F i).length := by rw [w.width];omega
  change (portRow F i)[j.val+1]?=some (.topSite _) at socket
  rw [List.getElem?_eq_getElem lt] at socket
  change (decodeStation [labelOld ((portRow F i)[j.val+1]),.inl (.inr ⟨i,_⟩),.inl (.inr ⟨i,_⟩)]).body?=none
  rw [Option.some.inj socket]
  rfl

theorem clause_body_rows {F : Formula n} (i : RailIndex F) {c}
    (clause : railAt F i=.clause c) (w := clausePlacement F i clause) :
    railBodies F i=(List.finRange 24).map (fun v=>(clauseCell v).map (clauseReal i w)) := by
  unfold railBodies
  rw [w.rows]
  change ((splitClause.patch.rows.map (List.map (placedDart w))).filterMap _)=_
  rw [clause_split]
  have cell (v : Fin 24) : (decodeStation (signedRow i ((clauseCell v).map (placedDart w)))).body? =
      some ((clauseCell v).map (clauseReal i w)) :=
    congrArg SpokeRow.body? (clause_cell_record i clause v w)
  simp only [List.map_append,List.filterMap_append,List.filterMap_map,Function.comp_def]
  simp only [cell,clause_tip_hidden i clause w,filter_nothing,List.append_nil,List.filterMap_eq_map']

theorem railIndex_at (F : Formula n) (i : RailIndex F) : railIndex F (railAt F i)=i :=
  names_inj (rail_stations_unique F) (rail_count F) (railAt_index F (railAt F i))

private def doubleRow {F : Formula n} (r : Rail F) (ordinary : ∀ c,r≠.clause c) (v : Fin 2) :=
  let i := railIndex F r
  let w := polygonPlacement F i (fun c eqv=>ordinary c ((railAt_index F r).symm.trans eqv))
  if v.val=0 then entranceRow w else exitRow w

/-- The row on the actual contracted map for each original station vertex. -/
def railRow {F : Formula n} : RailVertex F → List (RealDart F)
  | .clause c v =>
    let i := railIndex F (.clause c)
    (clauseCell v).map (clauseReal i (clausePlacement F i (railAt_index F (.clause c))))
  | .relay j o v => doubleRow (.relay j o) (fun _ h=>by cases h) v
  | .variable x b v => doubleRow (.variable x b) (fun _ h=>by cases h) v
  | .spare b v => doubleRow (.spare b) (fun _ h=>by cases h) v

def cellNames {F : Formula n} : Rail F → List (RailVertex F)
  | .clause c => (List.finRange 24).map (.clause c)
  | .relay j o => [.relay j o 0,.relay j o 1]
  | .variable x b => [.variable x b 0,.variable x b 1]
  | .spare b => [.spare b 0,.spare b 1]

theorem named_station_rows (F : Formula n) (r : Rail F) :
    railBodies F (railIndex F r)=(cellNames r).map railRow := by
  have eqv := railAt_index F r
  cases r with
  | clause c => simpa only [cellNames,List.map_map,Function.comp_def,railRow] using
      clause_body_rows (railIndex F (.clause c)) eqv
  | relay j o =>
    apply polygon_body_rows (railIndex F (.relay j o)) (fun c e=>by rw [eqv] at e;contradiction)
  | «variable» x b =>
    apply polygon_body_rows (railIndex F (.variable x b)) (fun c e=>by rw [eqv] at e;contradiction)
  | spare b =>
    apply polygon_body_rows (railIndex F (.spare b)) (fun c e=>by rw [eqv] at e;contradiction)

def baseNames (F : Formula n) := (railStations F).flatMap cellNames

theorem base_row_census {F : Formula n} (s : SpokeData F) :
    s.spokes.other=(baseNames F).map railRow := by
  rw [all_rail_bodies,baseNames,List.map_flatMap,←rail_enumerated,List.flatMap_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i _
  simpa only [railIndex_at] using named_station_rows F (railAt F i)

def RailVertex.station {F : Formula n} : RailVertex F→Rail F
  | .clause c _ => .clause c
  | .relay j o _ => .relay j o
  | .variable x b _ => .variable x b
  | .spare b _ => .spare b

private theorem named_at {F : Formula n} (r : Rail F) (v : RailVertex F) (found : v∈cellNames r) :
    v.station=r := by
  cases r <;> simp only [cellNames,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at found
  · obtain ⟨_,_,rfl⟩ := found;rfl
  all_goals rcases found with rfl|rfl <;> rfl

theorem base_names_unique (F : Formula n) : (baseNames F).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro r _
    cases r with
    | clause c => exact (fin_unique 24).map _ (fun a b ne eqv=>ne (RailVertex.clause.inj eqv).2)
    | relay j o => simp [cellNames]
    | «variable» x b => simp [cellNames]
    | spare b => simp [cellNames]
  · apply (rail_stations_unique F).imp
    intro r t ne v hv u hu eqv
    subst u
    exact ne ((named_at r v hv).symm.trans (named_at t v hu))

theorem base_names_complete {F : Formula n} (v : RailVertex F) : v∈baseNames F := by
  apply List.mem_flatMap.mpr
  refine ⟨v.station,rail_station_present F _,?_⟩
  cases v with
  | clause c v => exact List.mem_map.mpr ⟨v,fin_present v,rfl⟩
  | relay j o v | «variable» _ _ v | spare _ v =>
    rcases (by decide : ∀ z : Fin 2,z=0 ∨ z=1) v with rfl|rfl <;> simp [cellNames,RailVertex.station]

end DiceReduction.Plesnik.Layout
