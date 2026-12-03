import DiceReduction.PlesnikParallel

namespace DiceReduction.Plesnik.Degree
open SlotGraph Station Base Layout

private abbrev StationPar [DecidableEq V] (g : Station V) (v : V) :=
  g.enabled v true=true ∧ g.dest v false=g.dest v true

private theorem line_end [DecidableEq V] (a : Station V) (b : Station W) (k : Nat) :
    (line a b k).enabled (line a b k).exit true=b.enabled b.exit true := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

private theorem line_par [DecidableEq V] [DecidableEq W] (a : Station V) (b : Station W)
    (off : a.enabled a.exit true=false) (k : Nat) (x : Line V W k) (bad : StationPar (line a b k) x) :
    (∃ j v,x=atCell k j v ∧ StationPar a v) ∨ (∃ w,x=atTail k w ∧ StationPar b w) := by
  induction k with
  | zero => exact Or.inr ⟨x,rfl,bad⟩
  | succ k ih =>
    cases x with
    | inl v =>
      have live : a.enabled v true=true := bad.1
      have ne : v≠a.exit := fun e=>Bool.false_ne_true (off.symm.trans (e ▸ live))
      have eq := bad.2
      simp only [line,append,if_neg ne,Sum.inl.injEq] at eq
      exact Or.inl ⟨0,v,rfl,live,Sum.inl.inj eq⟩
    | inr w =>
      have small : StationPar (line a b k) w := ⟨bad.1,Sum.inr.inj bad.2⟩
      rcases ih w small with ⟨j,v,rfl,p⟩|⟨v,rfl,p⟩
      · exact Or.inl ⟨j.succ,v,rfl,p⟩
      · exact Or.inr ⟨v,rfl,p⟩

private theorem old_site {x : Base.Vertex m r n} (bad : ParallelAt (base m r n) x) :
    (∃ i,x=vertex (.relay i)) ∨ (∃ v s,x=vertex (.variable v s)) ∨ (∃ s,x=vertex (.spare s)) := by
  let g := line ThreeOr.clauseStation (line doubleStation (line varPair varPair n) r) m
  have live : g.enabled x true=true := bad.1
  have exitOff : g.enabled g.exit true=false := by dsimp only [g];rw [line_end,line_end,line_end];rfl
  have ne : x≠g.exit := fun e=>Bool.false_ne_true (exitOff.symm.trans (e ▸ live))
  have dest : g.dest x false=g.dest x true := by
    have eq : g.close.dest x false=g.close.dest x true := bad.2
    simpa [close,ne] using eq
  rcases line_par _ _ (by decide) _ x ⟨live,dest⟩ with ⟨j,v,_,p⟩|⟨w,rfl,p⟩
  · exact ((by decide : ∀v,¬StationPar ThreeOr.clauseStation v) v p).elim
  rcases line_par _ _ (by decide) _ w p with ⟨i,v,rfl,h⟩|⟨u,rfl,h⟩
  · obtain rfl := (by decide : ∀v,StationPar doubleStation v → v=0) v h
    exact Or.inl ⟨i,rfl⟩
  have sites (v : Pair) (p : StationPar varPair v) : ∃s,v=pairSite s := by
    cases v with
    | inl i =>
      obtain rfl := (by decide : ∀i,StationPar varPair (.inl i)→i=0) i p
      exact ⟨true,rfl⟩
    | inr i =>
      obtain rfl := (by decide : ∀i,StationPar varPair (.inr i)→i=0) i p
      exact ⟨false,rfl⟩
  rcases line_par _ _ (by decide) _ u h with ⟨i,v,rfl,hv⟩|⟨v,rfl,hv⟩
  · obtain ⟨s,rfl⟩ := sites v hv
    exact Or.inr (Or.inl ⟨i,s,rfl⟩)
  · obtain ⟨s,rfl⟩ := sites v hv
    exact Or.inr (Or.inr ⟨s,rfl⟩)

private theorem unique_fin (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ij;simp [List.finRange];omega

private theorem grid_unique (n : Nat) (f : Fin n→List A) (nd : ∀ i,(f i).Nodup) :
    ((List.finRange n).flatMap (fun i=>(f i).map (i,·))).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => (nd i).map (i,·) (fun _ _ diff eq=>diff (congrArg Prod.snd eq)),?_⟩
  apply (unique_fin n).imp
  rintro i j diff x hx y hy eq
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
  exact diff (congrArg Prod.fst eq)

private theorem names_unique (F : Formula n) : (relayNames F).Nodup := by
  apply grid_unique
  intro j
  have nd : (occurrences F).Nodup := grid_unique _ _ (fun _=>unique_fin 3)
  have nd' : (orderAt F (j.val+1)).Nodup := (route_perm _ _).nodup_iff.mpr nd
  unfold serpent;split
  · exact (List.reverse_perm _).nodup_iff.mpr nd'
  · exact nd'

private theorem name_of_id (F : Formula n) (i : Fin (relayNames F).length) :
    ∃ j o,relayId F j o=i := by
  generalize eq : (relayNames F)[i.val]=p
  obtain ⟨j,o⟩ := p
  refine ⟨j,o,Fin.ext ?_⟩
  have same := (relay_lookup F j o).trans eq.symm
  have nd := List.pairwise_iff_getElem.mp (names_unique F)
  by_cases lt : (relayId F j o).val<i.val
  · exact (nd _ _ _ _ lt same).elim
  by_cases gt : i.val<(relayId F j o).val
  · exact (nd _ _ _ _ gt same.symm).elim
  omega

private theorem slab_avoids (flip : Bool) (join : A→Coupling V) (u : V) (k : Option Nat) (xs : List A) :
    (∀ op∈slabOps flip join k xs,¬touched op u) ↔ ∀ a∈xs,¬hit (join a) u := by
  match k,xs with
  | none,_ | some 0,[] | some 0,[_] | some (_+1),[] =>
    simp [slabOps,touched]
  | some 0,a::b::tail =>
    have swap (c : Coupling V) : hit c.swap u ↔ hit c u := or_comm
    cases flip <;> simp [slabOps,touched,swap,not_or,and_assoc]
  | some (k+1),a::tail =>
    simp only [slabOps,List.forall_mem_cons,touched]
    exact and_congr Iff.rfl (slab_avoids flip join u (some k) tail)

private theorem map_touch (f : V→W) (op : Patch V) (u : V) (h : touched op u) : touched (op.map f) (f u) := by
  cases op <;> simp only [touched,Patch.map,hit] at h ⊢
  · exact h.imp (congrArg f) (congrArg f)
  · exact h.imp (fun c=>c.imp (congrArg f) (congrArg f)) (fun c=>c.imp (congrArg f) (congrArg f))

theorem routed_separate (F : Formula n) (x : (routedGraph F).Vertex) :
    ¬ParallelAt (routedGraph F).graph x := by
  intro bad
  obtain ⟨u,_,baseBad,away⟩ := program_parallel _ _ _ x bad
  have avoid (t : Name F) (eq : u=vertex t) : ∀ op∈routedProgram F,¬touched op t := by
    intro z hz hit
    exact away z hz (eq ▸ map_touch _ _ _ hit)
  rcases old_site baseBad with ⟨i,eq⟩|⟨v,s,eq⟩|⟨s,eq⟩
  · obtain ⟨j,o,rfl⟩ := name_of_id F i
    have a := avoid _ eq
    simp only [routedProgram,List.forall_mem_append,List.forall_mem_flatMap] at a
    have atRow := a.1.1.1 j (List.mem_ofFn.mpr ⟨_,rfl⟩)
    have mem : o∈orderAt F j.val := (route_perm _ _).mem_iff.mpr (occurrences_all F o)
    exact (slab_avoids _ _ _ _ _).mp atRow o mem (Or.inr rfl)
  · have a := avoid _ eq
    simp only [routedProgram,List.forall_mem_append,List.forall_mem_map] at a
    have off := a.1.2 v (List.mem_ofFn.mpr ⟨_,rfl⟩)
    cases s
    · exact off (Or.inr rfl)
    · exact off (Or.inl rfl)
  · have a := avoid _ eq
    simp only [routedProgram,List.forall_mem_append,List.forall_mem_singleton] at a
    cases s
    · exact a.2 (Or.inr rfl)
    · exact a.2 (Or.inl rfl)

private theorem separate_renumber (num : Numbering V) (g : SlotGraph V) (sep : ∀ v,¬ParallelAt g v)
    (v : Fin num.size) : ¬ParallelAt (num.renumber g) v := by
  rintro ⟨live,equal⟩
  apply sep (num.decode v)
  refine ⟨live,?_⟩
  have eq := congrArg num.decode equal
  simpa only [Numbering.renumber,num.left] using eq

theorem numbered_separate (F : Formula n) (v : Fin (numbering F).size) : ¬ParallelAt (numberedGraph F) v :=
  separate_renumber (numbering F) (routedGraph F).graph (routed_separate F) v

end DiceReduction.Plesnik.Degree
