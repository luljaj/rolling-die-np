import DiceReduction.PlesnikCubicXor

namespace DiceReduction.Plesnik.Degree
open SlotGraph

theorem frequency_unique [DecidableEq V] {vs : List V} (nd : vs.Nodup) (v : V) :
    frequency vs v=if v∈vs then 1 else 0 := by
  induction vs with
  | nil => simp [frequency]
  | cons u xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases eq : u=v
    · subst u; simp [count_one,unitCount,ih tail,fresh]
    · simp [count_one,unitCount,ih tail,eq,Ne.symm eq]

private def bundle (s : RelaySites V I) (u : V) : List (RelayVertex V I) :=
  match s.site u with | none => [.inl u] | some i => [.inl u,.inr (i,false),.inr (i,true)]

theorem relay_cubic [DecidableEq V] [DecidableEq I] (g : SlotGraph V) (vs : List V) (old : Cubic g vs)
    (s : RelaySites V I) (straight : ∀ i,g.enabled (s.home i) true=false) :
    ∃ next,Cubic (addRelays g s) next := by
  let out := addRelays g s
  let owner := fun x : RelayVertex V I => x.elim id (fun i=>s.home i.1)
  have own (u) (v) (mem : v∈bundle s u) : owner v=u := by
    cases h : s.site u with
    | none =>
      have eq : v=.inl u := by simpa [bundle,h] using mem
      exact eq ▸ rfl
    | some i =>
      have eq := (s.identifies u i).mp h
      simp only [bundle,h,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl <;> first | rfl | exact eq
  have bundlesND : (vs.flatMap (bundle s)).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun u _=>?_,old.unique.imp (fun {u v} ne a ha b hb e=>ne ((own u a ha).symm.trans ((congrArg owner e).trans (own v b hb))))⟩
    unfold bundle;split <;> simp
  have bundlesAll (z : RelayVertex V I) : z∈vs.flatMap (bundle s) := by
    apply List.mem_flatMap.mpr
    rcases z with v|⟨i,b⟩
    · exact ⟨v,old.cover _,by unfold bundle;split <;> simp⟩
    · exact ⟨s.home i,old.cover _,by cases b <;> simp [bundle,(s.identifies _ _).mpr rfl]⟩
  have chunk (u : V) : targets out (bundle s u) =
      (targets g [u]).map Sum.inl ++ (match s.site u with
      | none => [] | some i => [.inr (i,false),.inr (i,true),.inr (i,true)]) ∨
      ∃ i, s.site u=some i ∧ targets out (bundle s u)=
        [.inr (i,false),.inr (i,true),.inr (i,true),.inl (g.dest u false)] := by
    cases h : s.site u with
    | none =>
      left
      generalize eq : g.enabled u true=x
      cases x <;> simp [out,targets,head,tags,slots,bundle,h,addRelays,old.basic,eq]
    | some i =>
      have home := (s.identifies _ _).mp h
      have off := home ▸ straight i
      right;exact ⟨i,rfl,by simp [out,targets,head,tags,slots,bundle,h,addRelays,old.basic,off,home]⟩
  have first (v : V) (xs : List V) :
      frequency (targets out (xs.flatMap (bundle s))) (.inl v)=frequency (targets g xs) v := by
    induction xs with
    | nil => simp [frequency,targets,tags]
    | cons u xs ih =>
      have cut : u::xs=[u]++xs := rfl
      rw [cut,List.flatMap_append,append_targets,append_targets,freq_append,freq_append,ih]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
      apply congrArg (·+frequency (targets g xs) v)
      rcases chunk u with plain|⟨i,site,eq⟩
      · rw [plain,freq_append,count_inl]
        cases s.site u <;> simp [frequency,unitCount]
      · have off := (s.identifies _ _).mp site ▸ straight i
        rw [eq]
        simp [targets,tags,slots,head,old.basic,off,frequency,unitCount]
  have second (i : I) (b : Bool) (xs : List V) :
      frequency (targets out (xs.flatMap (bundle s))) (.inr (i,b))=
        frequency xs (s.home i)*(if b then 2 else 1) := by
    induction xs with
    | nil => simp [frequency,targets,tags]
    | cons u xs ih =>
      simp only [List.flatMap_cons,append_targets,freq_append,ih,count_one,Nat.add_mul]
      have chunkCount : frequency (targets out (bundle s u)) (.inr (i,b)) =
          unitCount u (s.home i)*(if b then 2 else 1) := by
        cases h : s.site u with
        | none =>
          have ne : u≠s.home i := fun e=>by have := (s.identifies _ i).mpr e.symm;rw [h] at this;contradiction
          rcases chunk u with eq|⟨j,hj,_⟩
          · simp [eq,h,count_other_left,unitCount,ne]
          · rw [h] at hj;contradiction
        | some j =>
          have home := (s.identifies _ _).mp h
          have ne (d : j≠i) : u≠s.home i := fun e=>d (Option.some.inj (h.symm.trans ((s.identifies _ i).mpr e.symm)))
          rcases chunk u with eq|⟨j',site,eq⟩
          · rw [eq,h,freq_append,count_other_left]
            by_cases e : j=i
            · subst j;cases b <;> simp [frequency,unitCount,home]
            · cases b <;> simp [frequency,unitCount,e,ne e]
          · have e := Option.some.inj (h.symm.trans site);subst j'
            rw [eq]
            by_cases e : j=i
            · subst j;cases b <;> simp [frequency,unitCount,home]
            · cases b <;> simp [frequency,unitCount,e,ne e]
      rw [chunkCount,Nat.add_comm]
  refine ⟨_,bundlesND,bundlesAll,?_,?_⟩
  · rintro (u|⟨i,b⟩)
    · exact old.basic _
    · cases b <;> rfl
  · rintro (u|⟨i,b⟩)
    · exact (first u vs).trans (old.balance u)
    · rw [second,frequency_unique old.unique,if_pos (old.cover _)]
      cases b <;> rfl

end DiceReduction.Plesnik.Degree
