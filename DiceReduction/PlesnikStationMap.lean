import DiceReduction.PlesnikPlaneSpine
import DiceReduction.PlesnikStationDisk
import DiceReduction.PlesnikClauseDisk
import DiceReduction.GraphPatchPorts

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation

/-- A patch already indexed by its actual external graph darts. -/
structure NamedDisk (D : Type) (ports : List D) where
  J : Type
  K : Type
  patch : Patch D J K
  valid : Fills patch ports
  decJ : DecidableEq J
  decK : DecidableEq K

private theorem get_unique (xs : List D) (nd : xs.Nodup) (i j : Fin xs.length)
    (eq : xs[i.val]=xs[j.val]) : i=j := by
  apply Fin.ext
  by_cases same : i.val=j.val
  · exact same
  · have ltgt : i.val<j.val ∨ j.val<i.val := by omega
    rcases ltgt with lt|gt
    · exact False.elim (List.pairwise_iff_getElem.mp nd _ _ i.isLt j.isLt lt eq)
    · exact False.elim (List.pairwise_iff_getElem.mp nd _ _ j.isLt i.isLt gt eq.symm)

def bindPorts [DecidableEq D] [DecidableEq J] [DecidableEq K] (xs : List D) (nd : xs.Nodup) (size : xs.length=k)
    (P : Patch (Fin k) J K) (valid : Fills P (List.finRange k)) : NamedDisk D xs := by
  let name := fun i : Fin k => xs[i.val]'(by rw [size];exact i.isLt)
  have all : (List.finRange k).map name=xs := by
    apply List.ext_getElem
    · simp [size]
    · intro j a b; simp [name]
  have inj (i j) (e : name i=name j) : i=j := by
    apply Fin.ext
    exact congrArg (Fin.val (n:=xs.length)) (get_unique xs nd (i.cast size.symm) (j.cast size.symm) e)
  exact ⟨_,_,_,all ▸ number_ports P valid name inj,inferInstance,inferInstance⟩

abbrev RailIndex (F : Formula n) := Fin (railLast F+1)
def portRow (F : Formula n) (i : RailIndex F) : List (FormulaDart F) :=
  Spine.station (formulaPage F true) (formulaPage F false) i

theorem port_present (F : Formula n) (i : RailIndex F) : portRow F i ∈ (formulaSpine F).rings := by
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩

private theorem uniq_row {rows : List (List D)} (unique : rows.flatten.Nodup) {r} (member : r∈rows) :
    r.Nodup := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem member
  simp only [List.flatten_append,List.flatten_cons] at unique
  exact (List.pairwise_append.mp (List.pairwise_append.mp unique).2.1).1

theorem port_unique (F : Formula n) (i : RailIndex F) : (portRow F i).Nodup :=
  uniq_row (formula_spine_sphere F).distinct (port_present F i)

def railInternal (F : Formula n) (i : RailIndex F) : NamedDisk (FormulaDart F) (portRow F i) := by
  let row := portRow F i
  let u := (formulaPage F true).block i
  let l := (formulaPage F false).block i
  have len : row.length=u.length+l.length+2 := by simp [row,portRow,Spine.station,u,l];omega
  match h : railAt F i with
  | .clause c =>
    have size (t : Bool) := congrArg List.length (page_block_values F t i)
    have a : u.length=3 := by simpa [h,stationArms,u] using size true
    have b : l.length=0 := by simpa [h,stationArms,l] using size false
    exact bindPorts row (port_unique F i) (by omega : row.length=5)
      PortGraphs.splitClause.patch PortGraphs.splitClause_fills
  | .relay _ _ | .variable _ _ | .spare _ =>
    exact bindPorts row (port_unique F i) len
      (StationDisk.disk (u.length+l.length+1)) (StationDisk.fills _)

def centers (F : Formula n) : List (List (FormulaDart F)) :=
  (formulaPage F true).page.stars.map Spine.topRow ++ (formulaPage F false).page.stars.map Spine.bottomRow

/-- Insert the actual clause disks and double stations with all split
sites in their prescribed side order. Spokes still run to star centers. -/
def splitMap (F : Formula n) :=
  substituteFront (formulaSpine F) (List.finRange (railLast F+1)) (fun i=>(railInternal F i).patch) (centers F)

theorem split_sphere (F : Formula n) : Sphere (splitMap F) := by
  apply substitute_front_sphere (ports:=portRow F)
  · exact formula_spine_sphere F
  · exact fin_unique _
  · intro i; exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · simp [formulaSpine,Spine.map,portRow,centers,List.append_assoc]
  · exact fun i=>(railInternal F i).valid

end DiceReduction.Plesnik.Layout

