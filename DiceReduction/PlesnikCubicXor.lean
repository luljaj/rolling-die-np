import DiceReduction.PlesnikBalance

namespace DiceReduction.Plesnik.Degree
open SlotGraph

private def insideEnds : List (Fin 8) := [4,0,2,6,2,5,1,5,7,3]

private theorem xor_internal [DecidableEq V] (g : SlotGraph V) (a b : Tag V) (z : Sum V (Fin 8)) :
    frequency (targets (g.xor a b) ((List.finRange 8).map Sum.inr)) z =
      unitCount (.inl (head g a)) z+unitCount (.inl (head g b)) z+frequency (insideEnds.map Sum.inr) z := by
  change frequency [.inr 4,.inr 0,.inr 2,.inr 6,.inr 2,.inl (head g a),.inr 5,.inl (head g b),
    .inr 1,.inr 5,.inr 7,.inr 3] z=_
  simp only [insideEnds,List.map_cons,List.map_nil,count_one]
  omega

theorem xor_cubic [DecidableEq V] (g : SlotGraph V) (vs : List V) (old : Cubic g vs)
    (a b : Tag V) (different : a≠b) (liveA : g.enabled a.1 a.2=true) (liveB : g.enabled b.1 b.2=true) :
    Cubic (g.xor a b) (joinList vs (List.finRange 8)) := by
  let ts := tags g vs
  let orig := fun t : Tag V => Sum.inl (β:=Fin 8) (head g t)
  let changed := fun t : Tag V => if t=a then .inr (0 : Fin 8) else if t=b then .inr 7 else orig t
  have external : targets (g.xor a b) (vs.map Sum.inl)=ts.map changed := by
    apply map_targets vs Sum.inl (fun _ _=>rfl)
    intro u s _
    change (match g.encode a b u s with | .inl w => Sum.inl (β:=Fin 8) w | .inr side => Sum.inr (if side then 0 else 7))=_
    simp only [encode,changed,orig,head]
    by_cases first : (u,s)=a <;> by_cases second : (u,s)=b <;> simp [first,second,Ne.symm different]
  have ha := (tags_mem g vs a).mpr ⟨old.cover _,liveA⟩
  have hb := (tags_mem g vs b).mpr ⟨old.cover _,liveB⟩
  have total (z : Sum V (Fin 8)) :
      frequency (targets (g.xor a b) (joinList vs (List.finRange 8))) z =
        frequency ((targets g vs).map Sum.inl) z+unitCount (.inr 0) z+unitCount (.inr 7) z+
          frequency (insideEnds.map Sum.inr) z := by
    have replace := redirect_two ts (tags_nodup _ _ old.unique) a b ha hb different orig (.inr 0) (.inr 7) z
    change frequency (ts.map changed) z+unitCount (.inl (head g a)) z+unitCount (.inl (head g b)) z=
      frequency (ts.map orig) z+_+_ at replace
    have ids : ts.map orig=(targets g vs).map Sum.inl := by simp [targets,orig,ts,List.map_map,Function.comp_def]
    rw [ids] at replace
    rw [joinList,append_targets,freq_append,external,xor_internal]
    omega
  refine ⟨join_clean _ _ old.unique (by decide),join_all _ _ old.cover (by decide),?_,?_⟩
  · rintro (u|i)
    · exact old.basic u
    · rfl
  · rintro (u|i)
    · rw [total,count_inl,count_other_right,old.balance]
      simp [unitCount,quota,SlotGraph.xor]
    · rw [total,count_other_left,count_inr]
      simp only [unitCount,Sum.inr.injEq]
      change 0+unitCount (0:Fin 8) i+unitCount (7:Fin 8) i+frequency insideEnds i =
        (if (!true || (i==1 || i==3 || i==4 || i==6)) then 1 else 2)
      exact (by decide : ∀ j : Fin 8,0+unitCount 0 j+unitCount 7 j+frequency insideEnds j =
        (if (!true || (j==1 || j==3 || j==4 || j==6)) then 1 else 2)) i

end DiceReduction.Plesnik.Degree
