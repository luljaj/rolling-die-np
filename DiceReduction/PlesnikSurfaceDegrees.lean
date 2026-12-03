import DiceReduction.PlesnikSurface

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation PortGraphs

def CubicRows (rs : List (List D)) := ∀ r∈rs,r.length=3

private def Cubic (P : NamedDisk D xs) := CubicRows P.patch.rows

private theorem mapped_cubic (rs : List (List D)) (f : D→E) (h : CubicRows rs) :
    CubicRows (rs.map (List.map f)) := by
  intro r hr
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp hr
  exact (List.length_map ..).trans (h q m)

private theorem placed_cubic [DecidableEq D] [DecidableEq J] [DecidableEq K] (xs : List D)
    (nd : xs.Nodup) (sz : xs.length=k) (P : Patch (Fin k) J K) (h : Fills P (List.finRange k))
    (c : CubicRows P.rows) : Cubic (bindPorts xs nd sz P h) := mapped_cubic _ _ c

private theorem mirror_cubic [DecidableEq D] [DecidableEq J] [DecidableEq K] (xs : List D)
    (nd : xs.Nodup) (sz : xs.length=k+1) (P : Patch (Fin (k+1)) J K) (h : Fills P (List.finRange (k+1)))
    (back : ∀ i,P.back (.inl i)=.inl (spineNext i)) (c : CubicRows P.rows) :
    Cubic (bindMirror xs nd sz P h back) := by
  apply mapped_cubic (P.rows.map List.reverse)
  intro r mem
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
  simpa using c q hq

private theorem checked_cubic {rs : List (List D)} (h : rs.all (fun r=>r.length==3)=true) :
    CubicRows rs := fun r hr=>beq_iff_eq.mp (List.all_eq_true.mp h r hr)

private theorem polygon_cubic (k : Nat) : CubicRows (StationDisk.disk k).rows := by
  intro r hr
  change r∈(List.finRange (k+1)).map StationDisk.row at hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  rfl

private theorem rail_disk_cubic (F : Formula n) (i : RailIndex F) : Cubic (railInternal F i) := by
  unfold railInternal
  dsimp only
  split
  · exact placed_cubic _ _ _ splitClause.patch _ (checked_cubic (by decide))
  all_goals exact placed_cubic _ _ _ (StationDisk.disk _) _ (polygon_cubic _)

theorem rail_cubic (F : Formula n) (i : RailIndex F) : CubicRows (railInternal F i).patch.rows :=
  rail_disk_cubic F i

private theorem lower_cubic [DecidableEq D] (xs : List D) (nd : xs.Nodup) (sz : xs.length=8) :
    Cubic (bindBottomCross xs nd sz) :=
  by
    have perm : (xs.drop 2 ++ xs.take 2).Perm xs := List.perm_append_comm.trans (List.Perm.of_eq (List.take_append_drop 2 xs))
    exact placed_cubic _ (perm.symm.nodup nd) (perm.length_eq.trans sz) crossDisk.patch cross_disk_fills (checked_cubic (by decide))

private theorem installed_cubic (F : Formula n) (p : Spokes (RealDart F) (ArmId F)) (i : HubIndex F)
    (nd : (p.doubled ((hubRows F).get i)).Nodup) : Cubic (installHub F p i nd) := by
  unfold installHub
  dsimp only
  split <;> split
  · exact mirror_cubic _ _ _ crossDisk.patch _ _ (checked_cubic (by decide))
  · exact lower_cubic _ _ _
  · exact mirror_cubic _ _ _ singleDisk.patch _ _ (checked_cubic (by decide))
  · exact placed_cubic _ _ _ singleDisk.patch _ (checked_cubic (by decide))

set_option maxHeartbeats 700000 in
theorem hub_cubic {F : Formula n} (s : SpokeData F) (i : HubIndex F) :
    CubicRows (hubPiece s i).patch.rows := by
  change Cubic (installHub F s.spokes i (hub_no_duplicate s i))
  exact installed_cubic F s.spokes i (hub_no_duplicate s i)

private theorem record_body_length {record : SpokeRow D P} {row : List D}
    (found : record.body?=some row) : row.length = record.render.length := by
  cases record with
  | body ds =>
    cases found
    exact (List.length_map ..).symm
  | center ids => contradiction
  | tip i a b => contradiction

private theorem ordinary_cubic {F : Formula n} (s : SpokeData F) : CubicRows s.spokes.other := by
  rw [s.bodies]
  intro row hr
  obtain ⟨rec',mem,found⟩ := List.mem_filterMap.mp hr
  rcases List.mem_append.mp mem with base|center
  · obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp base
    obtain ⟨r,present,rfl⟩ := List.mem_map.mp inside
    exact (record_body_length found).trans ((congrArg List.length (decode_station_row i present)).trans
      ((List.length_map ..).trans (rail_cubic F i r present)))
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp center
    contradiction

private theorem substitute_cubic {V D K : Type} {J L : V→Type} (R : Rotation.Map D K)
    (vs : List V) (pieces : ∀ v, Patch D (J v) (L v)) (rest : List (List D))
    (inside : ∀ v, CubicRows (pieces v).rows) (outside : CubicRows rest) :
    CubicRows (substituteFront R vs pieces rest).rings := by
  intro row hr
  rcases List.mem_append.mp hr with vertex|body
  · obtain ⟨v,_,h⟩ := List.mem_flatMap.mp vertex
    exact mapped_cubic _ (attach v) (inside v) row h
  · exact mapped_cubic _ Sum.inl outside row body

/-- Every vertex of the assembled spherical map has three incident darts. -/
theorem surface_cubic {F : Formula n} (s : SpokeData F) : CubicRows (surface s).rings :=
  substitute_cubic (orderedCore F s.spokes) (List.finRange _) (fun i=>(hubPiece s i).patch)
    s.spokes.other (hub_cubic s) (ordinary_cubic s)

end DiceReduction.Plesnik.Layout
