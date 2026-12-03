import DiceReduction.PlesnikSpokeNames

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation

def decodeStation : List (D ⊕ (P×Bool)) → SpokeRow D P
  | [.inr (i,true),.inl d,.inl e] => .tip i d e
  | xs => .body (xs.filterMap Sum.getLeft?)

private theorem decode_body (ds : List D) :
    decodeStation (P:=P) (ds.map Sum.inl)=.body ds := by
  cases ds <;> simp [decodeStation,List.filterMap_map,Function.comp_def]

private theorem decode_never_center (xs : List (D ⊕ (P×Bool))) :
    (decodeStation xs).center?=none := by unfold decodeStation;split <;> rfl

private theorem all_left {xs : List (D ⊕ P)} (h : ∀ d∈xs,∃ r,d=.inl r) :
    ∃ ds : List D,xs=ds.map Sum.inl := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,rfl⟩ := h x (by simp)
    obtain ⟨ys,rfl⟩ := ih (fun a ha=>h _ (List.mem_cons_of_mem _ ha))
    exact ⟨y::ys,rfl⟩

private theorem body_port {F : Formula n} (i : RailIndex F) {d : FormulaDart F}
    (belongs : d∈portRow F i) (flag : siteDart d=false) : ∃ real,labelOld d=.inl real := by
  cases d <;> first | exact ⟨_,rfl⟩ | contradiction | simp [portRow,Spine.station] at belongs

def signedRow {F : Formula n} (i : RailIndex F) (r : List (FormulaDart F ⊕ (railInternal F i).J)) :=
  r.map (fun x=>labelOverlay (attach i x))

theorem decode_station_row {F : Formula n} (i : RailIndex F) {r}
    (hr : r∈(railInternal F i).patch.rows) :
    (decodeStation (signedRow i r)).render=signedRow i r := by
  rcases station_tip_shape F i r hr with clean|⟨d,a,b,rfl,site⟩
  · obtain ⟨ds,eq⟩ := all_left (xs:=signedRow i r) (by
      intro x hx
      obtain ⟨d,mem,rfl⟩ := List.mem_map.mp hx
      rcases d with d|j
      · have slot := (railInternal F i).valid.layout.mem_iff.mp (List.mem_flatten.mpr ⟨r,hr,mem⟩)
        have inside : d∈portRow F i := by simpa using slot
        exact body_port i inside (clean _ mem)
      · exact ⟨_,rfl⟩)
    rw [eq,decode_body];rfl
  · cases d <;> first | rfl | contradiction

def stationRecords (F : Formula n) : List (SpokeRow (RealDart F) (ArmId F)) :=
  (List.finRange (railLast F+1)).flatMap fun i =>
    (railInternal F i).patch.rows.map fun r=>decodeStation (signedRow i r)

def allRecords (F : Formula n) := stationRecords F ++ (hubRows F).map SpokeRow.center

theorem record_rotation (F : Formula n) : (overlayMap F).rings=(allRecords F).map SpokeRow.render := by
  have recorded : (stationRecords F).map SpokeRow.render=
      (List.finRange (railLast F+1)).flatMap (fun i=>(railInternal F i).patch.rows.map (signedRow i)) := by
    simp only [stationRecords,List.map_flatMap,List.map_map]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i _
    exact List.map_congr_left (fun r hr=>decode_station_row i hr)
  have centersEq := mapped_centers F
  simp only [overlayMap,renameDarts,splitMap,substituteFront,substitute,List.map_append,
    List.map_flatMap,List.map_map,Function.comp_def,allRecords,recorded]
  congr 1

theorem record_centers (F : Formula n) : (allRecords F).filterMap SpokeRow.center?=hubRows F := by
  simp [allRecords,stationRecords,List.filterMap_append,List.filterMap_flatMap,List.filterMap_map,
    Function.comp_def,decode_never_center,SpokeRow.center?]
  exact fun i _ r _=>decode_never_center (signedRow i r)

/-- The embedded map after simultaneously contracting all temporary spokes
into their star centers. Its exterior edges are the actual station segments. -/
theorem contracted_sphere (F : Formula n) :
    ∃ p : Spokes (RealDart F) (ArmId F), p.other=(allRecords F).filterMap SpokeRow.body? ∧
      p.centers=hubRows F ∧ p.mate=realMate ∧
      (∀ i x y, .tip i x y∈allRecords F → p.first i=x ∧ p.last i=y) ∧
      p.Fits (overlayMap F) ∧ Sphere (p.core (overlayMap F)) := by
  simpa only [record_centers] using SpokeRow.recover (overlayMap F) (allRecords F)
    (List.Perm.of_eq (record_rotation F)) (overlay_sphere F) realMate (overlay_ordinary F) (overlay_spoke F)

end DiceReduction.Plesnik.Layout

