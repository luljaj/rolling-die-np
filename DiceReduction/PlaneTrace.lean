import DiceReduction.PlaneLabeled

namespace DiceReduction.Plane
open StrandCounts

@[simp] theorem diskList_append {A} (xs ys : List (Marked A)) :
    diskList (xs++ys) = diskList xs ++ diskList ys := by
  induction xs with
  | nil => rfl
  | cons a rest ih => cases a <;> simp [diskList,ih]

@[simp] theorem wireList_append {A} (xs ys : List (Marked A)) :
    wireList (xs++ys) = wireList xs ++ wireList ys := by
  induction xs with
  | nil => rfl
  | cons a rest ih => cases a <;> simp [wireList,ih]

@[simp] theorem wirePins_append {A} (xs ys : List (A×A)) :
    wirePins (xs++ys) = wirePins xs ++ wirePins ys := by simp [wirePins]

theorem cap_aligned {A} [DecidableEq A] {m off xs caps} (h : @CapPlan A m off xs caps)
    (pre post : List A) (eqOff : off = pre.length) (nd : (pre++xs++post).Nodup) :
    ∃ marks, marks.map Marked.erase = caps.map Macro.join ∧
      Aligned (pre++xs++post) marks (pre++post) ∧ diskList marks = [] ∧
      xs.Perm (wirePins (wireList marks)) ∧ (∀ e ∈ wireList marks, m e.1 = e.2) := by
  induction h generalizing pre post with
  | empty => exact ⟨[],rfl,by simpa using Aligned.done (pre++post),rfl,.refl _,by simp [wireList]⟩
  | @nested a inner rest o p q _ _ il ir =>
    subst o
    have nd₁ : ((pre++[a])++inner++(m a::rest++post)).Nodup := by simpa [List.append_assoc] using nd
    obtain ⟨u,eu,au,du,pu,mu⟩ := il (pre++[a]) (m a::rest++post) (by simp) nd₁
    have sub : (pre++rest++post).Sublist (pre++(a::(inner++m a::rest))++post) :=
      ((((List.sublist_cons_self (m a) rest).trans (List.sublist_append_right ..)).cons a).append_left pre).append_right post
    obtain ⟨v,ev,av,dv,pv,mv⟩ := ir pre post rfl (nd.sublist sub)
    let t := Marked.tie a (m a) pre.length
    refine ⟨u++t::v,by simp [eu,ev,t,Marked.erase],?_,by simp [du,dv,t,diskList],?_,?_⟩
    · have restNd : (pre++a::m a::(rest++post)).Nodup := by
        have keep := (((List.sublist_append_right inner (m a::rest)).cons₂ a).append_left pre).append_right post
        simpa [List.append_assoc] using nd.sublist keep
      have after := @Aligned.tie A pre a (m a) (rest++post) v (pre++post) restNd
        (by simpa [List.append_assoc] using av)
      have before : Aligned (pre++(a::(inner++m a::rest))++post) u
          (pre++a::m a::(rest++post)) := by simpa [List.append_assoc] using au
      exact before.append after
    · apply List.perm_iff_count.mpr; intro x
      have hu := pu.count_eq (a := x); have hv := pv.count_eq (a := x)
      simp [t,wireList,wirePins,List.count_cons] at hu hv ⊢; omega
    · intro e he
      simp only [wireList_append,t,wireList,List.mem_append,List.mem_cons] at he
      rcases he with hu|hit|hv
      · exact mu e hu
      · subst e; rfl
      · exact mv e hv

private theorem fresh_append_empty_disks {A} (us vs : List (Marked A))
    (fu : Fresh us) (dv : diskList vs = []) : Fresh (us++vs) := by
  induction us with
  | nil =>
    induction vs with
    | nil => trivial
    | cons v vs ih =>
      cases v with
      | put => simp [diskList] at dv
      | tie x y i =>
        refine ⟨?_,ih dv⟩
        intro d hd; rw [show diskList vs = [] from dv] at hd; simp at hd
  | cons u us ih =>
    cases u with
    | put => exact ih fu
    | tie x y i =>
      exact ⟨fun d h => fu.1 d (by simpa [dv] using h),ih fu.2⟩

/-- Complete compilation and its coloring interpretation. The order of box
introduction and the chosen representatives of the exterior wire pairs
are materialized in the witness. Each original disk is tested once, and
each physical exterior pair is summed once. -/
theorem whole_trace {A} [DecidableEq A] {m : A → A} (b : Disk A) (bs : List (Disk A))
    {cmds final caps} (grow : Splices m b.pins bs cmds final) (close : CapPlan m 0 final caps)
    (distinct : (allEnds b.pins bs).Nodup) :
    ∃ marked,
      marked.map Marked.erase = .box b.id b.kind 0 0 :: cmds ++ caps.map Macro.join ∧
      Aligned [] marked [] ∧
      (diskList marked).Perm (b::bs) ∧
      (allEnds b.pins bs).Perm (wirePins (wireList marked)) ∧
      (∀ e ∈ wireList marked, m e.1 = e.2) ∧ Fresh marked := by
  obtain ⟨u,eu,au,record⟩ := splices_aligned grow distinct
  have nd := record.partition.nodup distinct
  have finalND := (List.pairwise_append.mp nd).1
  obtain ⟨v,ev,av,dv,pv,mv⟩ := cap_aligned close [] [] rfl (by simpa using finalND)
  let start := Marked.put b 0 0
  refine ⟨start :: (u++v),by simp [start,Marked.erase,eu,ev],?_,?_,?_,?_,?_⟩
  · have introBox : Aligned [] [start] b.pins := by
      apply @Aligned.put A [] b.pins [] b 0 b.size (fun _ => rfl)
      simp; exact .done _
    exact introBox.append (au.append (by simpa using av))
  · simpa [start,diskList,dv] using record.disks.cons b
  · apply record.partition.trans
    simp only [start,wireList,wireList_append,wirePins_append]
    exact (pv.append_right _).trans List.perm_append_comm
  · intro e present
    simp only [start,wireList,wireList_append,List.mem_append] at present
    exact present.elim (record.mates e) (mv e)
  · exact fresh_append_empty_disks u v record.fresh dv

end DiceReduction.Plane