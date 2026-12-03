import DiceReduction.PlesnikHubDisk

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation

theorem reorder_sphere (R : Rotation.Map D K) (s : Sphere R) (rs : List (List D)) (perm : rs.Perm R.rings) :
    Sphere {R with rings:=rs} :=
  ⟨perm.flatten.symm.nodup s.distinct,fun d=>perm.flatten.mem_iff.mpr (s.complete d),
   s.inverse,s.proper,fun r h=>s.cycles r (perm.mem_iff.mp h),s.unique,s.listed,s.attained,
   by change 2*R.faces.length+2*rs.length=rs.flatten.length+4
      rw [perm.length_eq,perm.flatten.length_eq];exact s.euler⟩

abbrev HubIndex (F : Formula n) := Fin (hubRows F).length

def hubRing (F : Formula n) (p : Spokes (RealDart F) (ArmId F)) (i : HubIndex F) :=
  p.doubled ((hubRows F).get i)

def orderedCore (F : Formula n) (p : Spokes (RealDart F) (ArmId F)) :=
  {p.core (overlayMap F) with rings := (List.finRange (hubRows F).length).map (hubRing F p) ++ p.other}

structure RecordedContraction {D P K : Type} (rs : List (SpokeRow D P)) (hubs : List (List P))
    (mate : D→D) (R : Rotation.Map (D⊕(P×Bool)) K) where
  spokes : Spokes D P
  bodies : spokes.other=rs.filterMap SpokeRow.body?
  centers : spokes.centers=hubs
  mates : spokes.mate=mate
  stubs : ∀ i x y, .tip i x y∈rs → spokes.first i=x ∧ spokes.last i=y
  fits : spokes.Fits R
  plane : Sphere (spokes.core R)

abbrev SpokeData (F : Formula n) := RecordedContraction (allRecords F) (hubRows F) (realMate (F:=F)) (overlayMap F)

/-- Construct the actual contracted map by looking up the two stored
segments at each occurrence in the rail records. -/
def formulaSpokes (F : Formula n) : SpokeData F := by
  let data := SpokeRow.recoverData (overlayMap F) (allRecords F)
    (List.Perm.of_eq (record_rotation F)) (overlay_sphere F) realMate (overlay_ordinary F) (overlay_spoke F)
  obtain ⟨body,centers,mate,stubs,fits,plane⟩ := data.property
  exact ⟨data.val,body,centers.trans (record_centers F),mate,stubs,fits,plane⟩

theorem has_spokes (F : Formula n) : Nonempty (SpokeData F) := ⟨formulaSpokes F⟩

theorem ordered_plane {F : Formula n} (s : SpokeData F) : Sphere (orderedCore F s.spokes) := by
  apply reorder_sphere _ s.plane
  have eq : (List.finRange (hubRows F).length).map (hubRing F s.spokes) =
      (hubRows F).map s.spokes.doubled := by
    apply List.ext_getElem
    · simp
    · intro i ha hb; simp [hubRing]
  rw [eq,←congrArg (List.map s.spokes.doubled) s.centers]
  exact List.perm_append_comm

theorem hub_no_duplicate {F : Formula n} (s : SpokeData F) (i : HubIndex F) :
    (hubRing F s.spokes i).Nodup := by
  have row : hubRing F s.spokes i∈(orderedCore F s.spokes).rings :=
    List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩)
  obtain ⟨before,after,eq⟩ := List.append_of_mem row
  have nd := (ordered_plane s).distinct
  rw [eq,List.flatten_append,List.flatten_cons] at nd
  exact (List.pairwise_append.mp (List.pairwise_append.mp nd).2.1).1

def hubPiece {F : Formula n} (s : SpokeData F) (i : HubIndex F) :=
  installHub F s.spokes i (hub_no_duplicate s i)

/-- Fully assembled rotation system with all station and crossing disks. -/
def surface {F : Formula n} (s : SpokeData F) :=
  substituteFront (orderedCore F s.spokes) (List.finRange (hubRows F).length)
    (fun i=>(hubPiece s i).patch) s.spokes.other

theorem surface_sphere {F : Formula n} (s : SpokeData F) : Sphere (surface s) := by
  apply substitute_front_sphere (ports:=hubRing F s.spokes)
  · exact ordered_plane s
  · exact fin_unique _
  · intro i; exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · rfl
  · exact fun i=>(hubPiece s i).valid

theorem formula_surface (F : Formula n) : ∃ s : SpokeData F, Sphere (surface s) := by
  obtain ⟨s⟩ := has_spokes F
  exact ⟨s,surface_sphere s⟩

end DiceReduction.Plesnik.Layout
