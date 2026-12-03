import DiceReduction.PlesnikClauseDisk
import DiceReduction.PlesnikPatchFaces

namespace DiceReduction.Plesnik.PortGraphs.DiskData

/-- Each edge of an open disk is either a terminal edge or a paired internal edge. -/
abbrev EdgeId (k e : Nat) := Fin k ⊕ Fin e

def edgeIds (k e : Nat) : List (EdgeId k e) :=
  (List.finRange k).map Sum.inl ++ (List.finRange e).map Sum.inr

def endpoints (t : DiskData k e f) (inPort : Nat → Bool) : EdgeId k e → Nat × Nat
  | .inl p => if inPort p.val then (p.val,t.atRow p.val) else (t.atRow p.val,p.val)
  | .inr j => (t.atRow (k+2*j.val),t.atRow (k+2*j.val+1))

private theorem enumerate_fin (g : Nat → A) (n : Nat) :
    (List.finRange n).map (fun i => g i.val) = (List.range n).map g := by
  apply List.ext_getElem <;> simp

theorem all_endpoints (t : DiskData k e f) (inPort : Nat → Bool) :
    (edgeIds k e).map (t.endpoints inPort) = t.directedWith inPort := by
  simp only [edgeIds,List.map_append,List.map_map,directedWith]
  change ((List.finRange k).map (fun i => (fun n => if inPort n then (n,t.atRow n) else (t.atRow n,n)) i.val) ++
    (List.finRange e).map (fun j => (fun n => (t.atRow (k+2*n),t.atRow (k+2*n+1))) j.val)) = _
  exact congr (congrArg List.append (enumerate_fin (fun n => if inPort n then (n,t.atRow n) else (t.atRow n,n)) k))
    (enumerate_fin (fun n => (t.atRow (k+2*n),t.atRow (k+2*n+1))) e)

theorem edgeIds_complete (j : EdgeId k e) : j∈edgeIds k e := by
  cases j with
  | inl p => exact List.mem_append_left _ (List.mem_map.mpr ⟨p,List.mem_ofFn.mpr ⟨p,rfl⟩,rfl⟩)
  | inr p => exact List.mem_append_right _ (List.mem_map.mpr ⟨p,List.mem_ofFn.mpr ⟨p,rfl⟩,rfl⟩)

/-- The index of the local dart row used by an endpoint is its vertex number
minus the number of terminals. Membership here refers to the actual patch rows. -/
def OwnsDarts (t : DiskData k e f) :=
  ∀ d : Fin (k+2*e), decodeDart d ∈ (t.patch.rows[t.atRow d.val-k]?).getD []

def rowOfCode (t : DiskData k e f) (d : Fin (k+2*e)) := (t.patch.rows[t.atRow d.val-k]?).getD []

theorem owner_present (t : DiskData k e f) (owns : t.OwnsDarts) (d : Fin (k+2*e)) :
    t.rowOfCode d ∈ t.patch.rows ∧ decodeDart d ∈ t.rowOfCode d := by
  refine ⟨?_,owns d⟩
  have mem := owns d
  cases h : t.patch.rows[t.atRow d.val-k]? with
  | none => simp [h] at mem
  | some row =>
    simp only [rowOfCode,h,Option.getD_some]
    exact List.mem_of_getElem? h

private theorem equal_of_unique_labels (g : A → B) (xs : List A) (nd : (xs.map g).Nodup)
    {a b : A} (ha : a∈xs) (hb : b∈xs) (eqv : g a=g b) : a=b := by
  induction xs with
  | nil => contradiction
  | cons v vs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with ea|ina <;> rcases List.mem_cons.mp hb with eb|inb
    · exact ea.trans eb.symm
    · exact False.elim (fresh (List.mem_map.mpr ⟨_,inb,eqv.symm.trans (congrArg g ea)⟩))
    · exact False.elim (fresh (List.mem_map.mpr ⟨_,ina,eqv.trans (congrArg g eb)⟩))
    · exact ih tail ina inb

/-- In a disk whose directed arrows are distinct, every listed graph arrow
selects exactly one disk edge, even if several arrows meet the same vertex. -/
theorem identify_edge (t : DiskData k e f) (inPort : Nat → Bool) (arcs : List (List Nat))
    (agree : (t.directedWith inPort).Perm (edges arcs)) (simple : (t.directedWith inPort).Nodup)
    {arrow : Nat × Nat} (present : arrow ∈ edges arcs) :
    ∃ id : EdgeId k e, t.endpoints inPort id=arrow ∧
      ∀ j, t.endpoints inPort j=arrow → j=id := by
  have h := agree.mem_iff.mpr present
  rw [←all_endpoints] at h simple
  obtain ⟨id,mem,hit⟩ := List.mem_map.mp h
  refine ⟨id,hit,?_⟩
  intro j hj
  exact equal_of_unique_labels _ _ simple (edgeIds_complete j) mem (hj.trans hit.symm)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem check_owners (t : DiskData k e f)
    (ok : (List.finRange (k+2*e)).all (fun d => (t.rowOfCode d).any (fun x=>decide (x=decodeDart d)))=true) :
    t.OwnsDarts := by
  intro d
  obtain ⟨x,h,eqv⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok d (List.mem_ofFn.mpr ⟨d,rfl⟩))
  exact of_decide_eq_true eqv ▸ h

theorem single_owners : singleDisk.OwnsDarts := check_owners _ (by decide)
theorem cross_owners : crossDisk.OwnsDarts := check_owners _ (by decide)
theorem clause_owners : splitClause.OwnsDarts := check_owners _ (by decide)

theorem single_arrow {uv} (h : uv∈edges singleArcs) :
    ∃ id, singleDisk.endpoints (fun i => i%2==0) id=uv ∧
      ∀ j, singleDisk.endpoints (fun i => i%2==0) j=uv → j=id :=
  identify_edge singleDisk _ _ single_disk_digraph (by decide) h

theorem cross_arrow {uv} (h : uv∈edges crossArcs) :
    ∃ id, crossDisk.endpoints (fun i => i%2==0) id=uv ∧
      ∀ j, crossDisk.endpoints (fun i => i%2==0) j=uv → j=id :=
  identify_edge crossDisk _ _ cross_disk_digraph (by decide) h

theorem clause_arrow {uv} (h : uv∈edges splitClauseArcs) :
    ∃ id, splitClause.endpoints (·==0) id=uv ∧
      ∀ j, splitClause.endpoints (·==0) j=uv → j=id :=
  identify_edge splitClause _ _ splitClause_digraph (by decide) h

end DiceReduction.Plesnik.PortGraphs.DiskData
