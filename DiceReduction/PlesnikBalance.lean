import DiceReduction.PlesnikSize

namespace DiceReduction.Plesnik.Degree
open SlotGraph

def slots (g : SlotGraph V) (u : V) : List Bool :=
  [false,true].filter (g.enabled u)

def tags (g : SlotGraph V) (vs : List V) : List (Tag V) :=
  vs.flatMap fun u=>(slots g u).map (u,·)

def head (g : SlotGraph V) (t : Tag V) := g.dest t.1 t.2
def targets (g : SlotGraph V) (vs : List V) := (tags g vs).map (head g)

def quota (g : SlotGraph V) (u : V) := if g.enabled u true then 1 else 2

def unitCount [DecidableEq V] (a v : V) : Nat := if a=v then 1 else 0
def frequency [DecidableEq V] (xs : List V) (v : V) : Nat := (xs.map (unitCount · v)).sum
theorem perm_freq [DecidableEq V] {xs ys : List V} (p : xs.Perm ys) (v : V) :
    frequency xs v=frequency ys v := by
  induction p <;> simp_all [frequency,List.sum_cons,Nat.add_left_comm]

/-- Count actual named arcs, including both incidences of parallel slots.
    Every vertex must have degree pair (1,2) or (2,1). -/
structure Cubic [DecidableEq V] (g : SlotGraph V) (vs : List V) : Prop where
  unique : vs.Nodup
  cover : ∀ v,v∈vs
  basic : ∀ v,g.enabled v false=true
  balance : ∀ v,frequency (targets g vs) v=quota g v

theorem tags_mem (g : SlotGraph V) (vs : List V) (t : Tag V) :
    t∈tags g vs ↔ t.1∈vs ∧ g.enabled t.1 t.2=true := by
  obtain ⟨v,s⟩ := t
  cases s <;> simp [tags,slots]

theorem tags_nodup (g : SlotGraph V) (vs : List V) (nd : vs.Nodup) : (tags g vs).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro u hu
    apply List.pairwise_map.mpr
    have clean : (slots g u).Nodup := (by decide : [false,true].Nodup).filter _
    exact clean.imp (fun ne eq => ne (Prod.mk.inj eq).2)
  · apply nd.imp
    intro a b ne s hs t ht eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hs
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
    exact ne (Prod.mk.inj eq).1

theorem count_one [DecidableEq V] (a v : V) (xs : List V) :
    frequency (a::xs) v=frequency xs v+unitCount a v := by simp [frequency,Nat.add_comm]

theorem freq_append [DecidableEq V] (xs ys : List V) (v : V) :
    frequency (xs++ys) v=frequency xs v+frequency ys v := by induction xs <;> simp_all [frequency,Nat.add_assoc]

theorem redirect_count [DecidableEq T] [DecidableEq V] (ts : List T) (nd : ts.Nodup)
    (a : T) (ha : a∈ts) (f : T→V) (dest v : V) :
    frequency (ts.map (fun t=>if t=a then dest else f t)) v+unitCount (f a) v =
      frequency (ts.map f) v+unitCount dest v := by
  obtain ⟨pre,post,eq⟩ := List.append_of_mem ha
  let rem := pre++post
  have perm : ts.Perm (a::rem) := eq ▸ List.perm_middle
  have fresh := (List.nodup_cons.mp (perm.nodup_iff.mp nd)).1
  rw [perm_freq (perm.map _) v,perm_freq (perm.map f) v]
  simp only [List.map_cons,if_pos rfl,count_one]
  have same : rem.map (fun t=>if t=a then dest else f t)=rem.map f := by
    apply List.map_congr_left
    intro t ht
    have ne : t≠a := fun h => fresh (h ▸ ht)
    simp [ne]
  rw [same];simp;omega

theorem redirect_two [DecidableEq T] [DecidableEq V] (ts : List T) (nd : ts.Nodup)
    (a b : T) (ha : a∈ts) (hb : b∈ts) (diff : a≠b) (f : T→V) (da db v : V) :
    frequency (ts.map (fun t=>if t=a then da else if t=b then db else f t)) v+unitCount (f a) v+unitCount (f b) v =
      frequency (ts.map f) v+unitCount da v+unitCount db v := by
  have first := redirect_count ts nd b hb f db v
  have last := redirect_count ts nd a ha (fun t=>if t=b then db else f t) da v
  simp only [if_neg diff] at last
  omega

theorem count_inl [DecidableEq V] [DecidableEq W] (xs : List V) (v : V) :
    frequency (xs.map (Sum.inl (β:=W))) (.inl v)=frequency xs v := by
  induction xs with
  | nil => rfl
  | cons u xs ih => simp only [List.map_cons,count_one,ih,unitCount,Sum.inl.injEq]

theorem count_inr [DecidableEq V] [DecidableEq W] (xs : List W) (v : W) :
    frequency (xs.map (Sum.inr (α:=V))) (.inr v)=frequency xs v := by
  induction xs with
  | nil => rfl
  | cons u xs ih => simp only [List.map_cons,count_one,ih,unitCount,Sum.inr.injEq]

theorem count_other_left [DecidableEq V] [DecidableEq W] (xs : List V) (v : W) :
    frequency (xs.map (Sum.inl (β:=W))) (.inr v)=0 := by induction xs <;> simp_all [count_one,unitCount,frequency]

theorem count_other_right [DecidableEq V] [DecidableEq W] (xs : List W) (v : V) :
    frequency (xs.map (Sum.inr (α:=V))) (.inl v)=0 := by induction xs <;> simp_all [count_one,unitCount,frequency]

def joinList (xs : List V) (ys : List W) : List (Sum V W) := xs.map Sum.inl ++ ys.map Sum.inr

theorem join_clean (xs : List V) (ys : List W) (x : xs.Nodup) (y : ys.Nodup) : (joinList xs ys).Nodup := by
  unfold joinList List.Nodup
  rw [List.pairwise_append,List.pairwise_map,List.pairwise_map]
  simpa using And.intro x y

theorem join_all (xs : List V) (ys : List W) (x : ∀ v,v∈xs) (y : ∀ w,w∈ys) :
    ∀ z,z∈joinList xs ys := by rintro (v|w) <;> simp [joinList,x,y]

theorem map_targets {g : SlotGraph V} {h : SlotGraph W} (xs : List V) (f : V→W)
    (en : ∀ u s,h.enabled (f u) s=g.enabled u s) (to : Tag V→W) (dest : ∀ u s,g.enabled u s=true → h.dest (f u) s=to (u,s)) :
    targets h (xs.map f)=(tags g xs).map to := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    have next : slots h (f u)=slots g u := by rw [slots,slots,funext (en u)]
    have read : (slots g u).map (fun s=>h.dest (f u) s)=(slots g u).map (fun s=>to (u,s)) := by
      apply List.map_congr_left
      intro s hs;exact dest _ _ (List.mem_filter.mp hs).2
    have rem := ih
    unfold targets tags at rem ⊢
    simp only [List.map_cons,List.flatMap_cons,List.map_append,rem,List.map_map,Function.comp_def,head,next,read]

theorem append_targets (g : SlotGraph V) (xs ys : List V) :
    targets g (xs++ys)=targets g xs++targets g ys := by simp [targets,tags,List.flatMap_append]

end DiceReduction.Plesnik.Degree
