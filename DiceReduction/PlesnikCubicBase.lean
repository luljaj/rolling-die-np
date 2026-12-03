import DiceReduction.PlesnikCubicPatches

namespace DiceReduction.Plesnik.Degree
open Station SlotGraph

def StationOK [DecidableEq V] (g : Station V) : Prop := Proper g.close ∧ g.enabled g.exit true=false

theorem append_ok [DecidableEq V] [DecidableEq W] (g : Station V) (h : Station W)
    (left : StationOK g) (right : StationOK h) : StationOK (g.append h) := by
  obtain ⟨⟨xs,a⟩,ea⟩ := left
  obtain ⟨⟨ys,b⟩,eb⟩ := right
  let out := (g.append h).close
  let oldA := fun t : Tag V => Sum.inl (β:=W) (head g.close t)
  let oldB := fun t : Tag W => Sum.inr (α:=V) (head h.close t)
  let fA := fun t : Tag V => if t=(g.exit,false) then Sum.inr h.entry else oldA t
  let fB := fun t : Tag W => if t=(h.exit,false) then Sum.inl g.entry else oldB t
  have srcA : targets out (xs.map Sum.inl)=(tags g.close xs).map fA := by
    apply map_targets xs Sum.inl (fun _ _ => rfl)
    intro u s en
    change g.enabled u s=true at en
    by_cases eq : u=g.exit
    · subst u;cases s <;> simp_all [out,close,append,fA]
    · simp [out,close,append,fA,oldA,head,eq]
  have srcB : targets out (ys.map Sum.inr)=(tags h.close ys).map fB := by
    apply map_targets ys Sum.inr (fun _ _ => rfl)
    intro u s en
    change h.enabled u s=true at en
    by_cases eq : u=h.exit
    · subst u;cases s <;> simp_all [out,close,append,fB]
    · simp [out,close,append,fB,oldB,head,eq]
  have eqA : oldA (g.exit,false)=.inl g.entry := by simp [oldA,head,close]
  have eqB : oldB (h.exit,false)=.inr h.entry := by simp [oldB,head,close]
  have total (z : Sum V W) : frequency (targets out (joinList xs ys)) z =
      frequency ((targets g.close xs).map Sum.inl) z+frequency ((targets h.close ys).map Sum.inr) z := by
    have hi := redirect_count _ (tags_nodup _ _ a.unique) (g.exit,false)
      ((tags_mem _ _ _).mpr ⟨a.cover _,a.basic _⟩) oldA (.inr h.entry) z
    have lo := redirect_count _ (tags_nodup _ _ b.unique) (h.exit,false)
      ((tags_mem _ _ _).mpr ⟨b.cover _,b.basic _⟩) oldB (.inl g.entry) z
    change frequency ((tags g.close xs).map fA) z + unitCount (oldA _) z=_ at hi
    change frequency ((tags h.close ys).map fB) z + unitCount (oldB _) z=_ at lo
    rw [eqA] at hi;rw [eqB] at lo
    rw [joinList,append_targets,freq_append,srcA,srcB]
    simp only [targets,List.map_map,Function.comp_def,oldA,oldB] at hi lo ⊢
    omega
  refine ⟨⟨_,join_clean _ _ a.unique b.unique,join_all _ _ a.cover b.cover,?_,?_⟩,eb⟩
  · rintro (u|v);exact a.basic u;exact b.basic v
  · rintro (u|v)
    · rw [total,count_inl,count_other_right,Nat.add_zero];exact a.balance _
    · rw [total,count_inr,count_other_left,Nat.zero_add];exact b.balance _

private theorem double_ok : StationOK doubleStation := by
  exact ⟨⟨List.finRange 2,by decide,by decide,by decide,by decide⟩,rfl⟩

private theorem clause_ok : StationOK ThreeOr.clauseStation := by
  exact ⟨⟨List.finRange 24,by decide,by decide,by decide,by decide⟩,rfl⟩

private theorem line_ok [DecidableEq V] [DecidableEq W] (g : Station V) (h : Station W)
    (a : StationOK g) (b : StationOK h) (n : Nat) : StationOK (line g h n) := by
  induction n with
  | zero => exact b
  | succ n ih => exact append_ok g (line g h n) a ih

theorem base_proper (m r n : Nat) : Proper (Base.base m r n) := by
  have pair := append_ok doubleStation doubleStation double_ok double_ok
  exact (line_ok _ _ clause_ok (line_ok _ _ double_ok (line_ok _ _ pair pair n) r) m).1

private theorem enabled_cell [DecidableEq V] (a : Station V) (b : Station W) (k : Nat) (i : Fin k) (v : V) (s : Bool) :
    (line a b k).enabled (atCell k i v) s=a.enabled v s := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih => exact Fin.cases rfl (fun j=>ih j) i

private theorem enabled_tail [DecidableEq V] (a : Station V) (b : Station W) (k : Nat) (v : W) (s : Bool) :
    (line a b k).enabled (atTail k v) s=b.enabled v s := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem branch_enabled (v : Base.Branch m r n) (s : Bool) :
    (Base.base m r n).enabled (Base.vertex v) s=true := by
  cases v with
  | literal j i =>
    simp only [Base.base,close,Base.vertex,enabled_cell]
    exact (by decide : ∀ i : Fin 3,∀ s:Bool,ThreeOr.clauseStation.enabled (ThreeOr.site i) s=true) i s
  | relay i => simp only [Base.base,close,Base.vertex,enabled_tail,enabled_cell];rfl
  | «variable» x b => simp only [Base.base,close,Base.vertex,enabled_tail,enabled_cell];cases b <;> rfl
  | spare b => simp only [Base.base,close,Base.vertex,enabled_tail];cases b <;> rfl

theorem mixed_proper (ops : List (Patch (Base.Branch m r n))) (valid : ∀ o∈ops,o.Valid) :
    let output := patchProgram (Base.base m r n) Base.vertex ops
    @Proper _ output.decEq output.graph := by
  apply program_proper _ _ _ (base_proper _ _ _)
  · intro o mem
    have good := valid _ mem
    cases o <;> intro e <;> apply good
    all_goals
      exact Prod.ext (Base.vertex_inj (congrArg Prod.fst e)) (congrArg (Prod.snd : Tag (Base.Vertex m r n)→Bool) e)
  · intro o _
    cases o with
    | single a => exact ⟨branch_enabled _ _,branch_enabled _ _⟩
    | crossing a b => exact ⟨⟨branch_enabled _ _,branch_enabled _ _⟩,branch_enabled _ _,branch_enabled _ _⟩

end DiceReduction.Plesnik.Degree
