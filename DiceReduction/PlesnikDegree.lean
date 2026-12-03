import DiceReduction.PlesnikCubicBase

namespace DiceReduction.Plesnik.Degree
open SlotGraph

private theorem freq_inj [DecidableEq V] [DecidableEq W] (f : V→W) (inj : ∀{u v},f u=f v→u=v)
    (xs : List V) (v : V) : frequency (xs.map f) (f v)=frequency xs v := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    by_cases eq : u=v
    · subst u;simp [count_one,ih,unitCount]
    · have diff : f u≠f v := fun e=>eq (inj e)
      simp [count_one,ih,unitCount,eq,diff]

private theorem targets_perm {xs ys : List V} (p : xs.Perm ys) (g : SlotGraph V) :
    (targets g xs).Perm (targets g ys) :=
  (p.flatMap_right (fun u=>(slots g u).map (u,·))).map (head g)

private theorem count_uniq [BEq V] [LawfulBEq V] [DecidableEq V] {xs : List V} (nd : xs.Nodup) (u : V) :
    xs.count u=if u∈xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases eq : v=u
    · subst v; simp [List.count_cons,List.count_eq_zero.mpr fresh]
    · simp [List.count_cons,eq,Ne.symm eq,ih tail]

private theorem numbering_cubic [DecidableEq V] (g : SlotGraph V) (num : Numbering V) (h : Proper g) :
    Cubic (num.renumber g) (List.finRange num.size) := by
  obtain ⟨vs,old⟩ := h
  have inj {u v} (e : num.encode u=num.encode v) : u=v := by simpa [num.left] using congrArg num.decode e
  have nd : (vs.map num.encode).Nodup := old.unique.map num.encode (fun _ _ ne e=>ne (inj e))
  have covers (v : Fin num.size) : v∈vs.map num.encode := List.mem_map.mpr ⟨num.decode v,old.cover _,num.right v⟩
  have all (v : Fin num.size) : v∈List.finRange num.size := List.mem_ofFn.mpr ⟨_,rfl⟩
  have unique : (List.finRange num.size).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt;simp [List.finRange];omega
  have perm : (vs.map num.encode).Perm (List.finRange num.size) := by
    apply List.perm_iff_count.mpr
    intro v
    rw [count_uniq nd,count_uniq unique,if_pos (covers _),if_pos (all _)]
  have dest : targets (num.renumber g) (vs.map num.encode)=(targets g vs).map num.encode := by
    rw [map_targets (g:=g) vs num.encode (fun u b=>by simp [Numbering.renumber,num.left])
      (fun t=>num.encode (head g t)) (fun u b _=>by simp [Numbering.renumber,num.left,head])]
    simp [targets,List.map_map,Function.comp_def]
  refine ⟨unique,all,fun v=>old.basic _,?_⟩
  intro v
  rw [←perm_freq (targets_perm perm _) v,dest,←num.right v,freq_inj num.encode (@inj)]
  simpa [quota,Numbering.renumber,num.left,num.right] using old.balance (num.decode v)

theorem numbered_cubic (F : Formula n) : Cubic (Layout.numberedGraph F) (List.finRange (Layout.numbering F).size) := by
  letI := (Layout.routedGraph F).decEq
  exact numbering_cubic (Layout.routedGraph F).graph (Layout.numbering F)
    (mixed_proper (Layout.routedProgram F) (Layout.routed_valid F))

private theorem map_edges (g : SlotGraph (Fin k)) :
    (Layout.arcs g).map Prod.snd = targets g (List.finRange k) := by
  simp [Layout.arcs,targets,tags,slots,head,List.map_flatMap,List.map_map,Function.comp_def]

private theorem freq_filtered [DecidableEq V] (xs : List V) (v : V) :
    frequency xs v=(xs.filter (fun u=>decide (u=v))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases eq : x=v <;> simp [count_one,unitCount,List.filter_cons,eq,ih]

/-- Exact directed degree on every printed ordinal vertex. Incoming arcs are
    counted in the explicit edge list, so every parallel slot is counted. -/
theorem degree_pair (F : Formula n) (v : Fin (Layout.numbering F).size) :
    let g := Layout.numberedGraph F
    let ins := ((Layout.arcs g).filter fun e=>decide (e.2=v)).length
    let outs := (slots g v).length
    (ins=1 ∧ outs=2) ∨ (ins=2 ∧ outs=1) := by
  dsimp only
  let g := Layout.numberedGraph F
  have h := numbered_cubic F
  have eq := h.balance v
  rw [←map_edges,freq_filtered,List.filter_map,List.length_map] at eq
  have inteq : ((Layout.arcs g).filter (fun e=>decide (e.2=v))).length=quota g v := eq
  have base := h.basic v
  change g.enabled v false=true at base
  change (_=1 ∧ (slots g v).length=2) ∨ (_=2 ∧ (slots g v).length=1)
  cases eb : g.enabled v true
  · exact Or.inr ⟨by simpa [quota,eb] using inteq,by simp [slots,List.filter_cons,base,eb]⟩
  · exact Or.inl ⟨by simpa [quota,eb] using inteq,by simp [slots,List.filter_cons,base,eb]⟩

end DiceReduction.Plesnik.Degree
