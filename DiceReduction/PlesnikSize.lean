import DiceReduction.PlesnikNumbering

namespace DiceReduction.Plesnik
open SlotGraph

private theorem line_entry_zero [DecidableEq V] (a : Station V) (b : Station W) (x : Numbering V) (y : Numbering W)
    (ha : (x.encode a.entry).val=0) (hb : (y.encode b.entry).val=0) (k : Nat) :
    ((Numbering.line x y k).encode (Station.line a b k).entry).val=0 := by
  cases k with | zero => exact hb | succ _ => exact ha

theorem base_starts_at_zero (m r n : Nat) :
    ((Numbering.baseNumbering m r n).encode (Base.base m r n).root).val=0 := by
  apply line_entry_zero _ _ _ _ (by rfl)
  apply line_entry_zero _ _ _ _ (by rfl)
  apply line_entry_zero _ _ _ _ (by rfl) (by rfl)

private theorem expanded_old_number (num : Numbering V) (n : Nat) (v : V) :
    ((num.expandedNumbering n).encode (oldVertex n v)).val=(num.encode v).val := by
  match n with
  | 0 => rfl
  | k+1 => exact expanded_old_number (num.sum (Numbering.fin 8)) k (.inl v)

private theorem installation_root [DecidableEq V] (g : SlotGraph V) (a : Numbering V) (op : Patch V) :
    ((Numbering.installNumbering g a op).encode (install g op).graph.root).val=(a.encode g.root).val := by
  cases op with
  | single _ => rfl
  | crossing v _ =>
    exact expanded_old_number _ 5 (.inl (.inl g.root) : Core V)

private theorem program_root [DecidableEq W] (g : SlotGraph W) (loc : V→W) (a : Numbering W) (ops : List (Patch V)) :
    ((Numbering.program g loc a ops).encode (patchProgram g loc ops).graph.root).val=(a.encode g.root).val := by
  match ops with
  | [] => rfl
  | op::ops =>
    let step := install g (op.map loc)
    letI := step.decEq
    exact (program_root step.graph (step.original ∘ loc) (Numbering.installNumbering g a (op.map loc)) ops).trans
      (installation_root g a (op.map loc))

namespace Layout

set_option maxHeartbeats 2000000 in
theorem numbered_root (F : Formula n) : (numberedGraph F).root.val=0 :=
  (program_root (Base.base F.length (relayNames F).length n) Base.vertex
    (Numbering.baseNumbering F.length (relayNames F).length n) (routedProgram F)).trans
      (base_starts_at_zero F.length (relayNames F).length n)

private theorem slab_length (mirror : Bool) (join : A→Coupling V) (k : Option Nat) (xs : List A) :
    (slabOps mirror join k xs).length≤xs.length := by
  match k,xs with
  | none,_ | some 0,[] | some 0,[_] | some (_+1),[] | some 0,_::_::_ => simp [slabOps]
  | some (n+1),a::tail => exact Nat.succ_le_succ (slab_length mirror join (some n) tail)

def width (F : Formula n) := 3*F.length

private theorem occurrence_count (F : Formula n) : (occurrences F).length=width F := by
  simp [occurrences,width,List.length_flatMap,List.map_const',Nat.mul_comm]

theorem program_length (F : Formula n) :
    (routedProgram F).length≤columns F*width F+width F+n+1 := by
  let ops := fun j : Fin (columns F) =>
    slabOps (j.val%2==0) (spanLink F j) ((schedule F)[j.val]?) (orderAt F j.val)
  have bound (j) : (ops j).length≤width F := by
    have eq : (orderAt F j.val).length=width F := (route_perm _ _).length_eq.trans (occurrence_count F)
    rw [←eq];exact slab_length _ _ _ _
  have size (xs : List (Fin (columns F))) : (xs.flatMap ops).length≤xs.length*width F := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
                      have := bound a;omega
  have union := size (List.finRange (columns F))
  have targets := (grouped_perm F).length_eq.trans (occurrence_count F)
  simp only [List.length_finRange] at union
  dsimp only [ops] at union
  simp only [routedProgram,List.length_append,List.length_map,List.length_reverse,List.length_finRange,targets,List.length_singleton]
  omega

/-- A polynomial in the two explicit input parameters, the number of variable
    names and the number of three-literal clauses. -/
def vertexBound (n m : Nat) :=
  let lanes := 3*m
  let relays := (lanes*lanes+1)*lanes
  24*m+2*relays+4*n+4+56*(relays+lanes+n+1)

theorem numbered_vertex_bound (F : Formula n) : (numbering F).size≤vertexBound n F.length := by
  have sum (ops : List (Patch (Name F))) : (ops.map Numbering.added).sum≤56*ops.length := by
    induction ops with
    | nil => simp
    | cons op rest ih => cases op <;> simp [Numbering.added,Nat.mul_succ] <;> omega
  let l := width F
  have cb : columns F≤l*l+1 := by
    have size := (occurrence_schedule F).2.2
    have extra := (columns_info F).2.2.1
    dsimp [l,width];omega
  have cap := Nat.mul_le_mul_right l cb
  have rel : (relayNames F).length≤(l*l+1)*l := by
    rw [relay_count];exact cap
  have hlen := program_length F
  have lim : (routedProgram F).length≤(l*l+1)*l+l+n+1 := by
    change (routedProgram F).length≤columns F*l+l+n+1 at hlen
    omega
  have hh := Nat.le_trans (sum (routedProgram F)) (Nat.mul_le_mul_left 56 lim)
  rw [exact_size]
  change _≤24*F.length+2*((l*l+1)*l)+4*n+4+56*((l*l+1)*l+l+n+1)
  omega

/-- The emitted directed arc list retains the slot, and hence parallel arcs,
    as well as both numeric endpoints. No undecidable graph search is used. -/
def arcs (g : SlotGraph (Fin k)) : List ((Fin k × Bool) × Fin k) :=
  (List.finRange k).flatMap fun u =>
    ([false,true].filter (fun b => g.enabled u b)).map (fun b=>((u,b),g.dest u b))

theorem mem_arcs (g : SlotGraph (Fin k)) (u v : Fin k) (b : Bool) :
    ((u,b),v)∈arcs g ↔ g.enabled u b=true ∧ g.dest u b=v := by
  constructor
  · intro mem
    obtain ⟨x,_,more⟩ := List.mem_flatMap.mp mem
    obtain ⟨s,stored,e⟩ := List.mem_map.mp more
    cases e; exact ⟨(List.mem_filter.mp stored).2,rfl⟩
  · rintro ⟨en,rfl⟩
    exact List.mem_flatMap.mpr ⟨u,List.mem_ofFn.mpr ⟨_,rfl⟩,
      List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨by cases b <;> simp,en⟩,rfl⟩⟩

theorem arc_bound (g : SlotGraph (Fin k)) : (arcs g).length≤2*k := by
  let outgoing := fun u : Fin k => ([false,true].filter (fun b => g.enabled u b)).map (fun b=>((u,b),g.dest u b))
  have bound (xs : List (Fin k)) : (xs.flatMap outgoing).length≤2*xs.length := by
    induction xs with
    | nil => simp
    | cons u rest ih =>
      have size := List.length_filter_le (fun b=>g.enabled u b) [false,true]
      change _≤2 at size
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,outgoing,List.length_map] at *
      omega
  simpa [arcs,outgoing] using bound (List.finRange k)

theorem output_arc_bound (F : Formula n) : (arcs (numberedGraph F)).length≤2*vertexBound n F.length :=
  Nat.le_trans (arc_bound _) (Nat.mul_le_mul_left 2 (numbered_vertex_bound F))

end Layout
end DiceReduction.Plesnik
