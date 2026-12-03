import DiceReduction.PlesnikDegree

namespace DiceReduction.Plesnik.Degree
open SlotGraph

/-- Two distinct outgoing slots of one vertex describe a parallel pair. -/
def ParallelAt (g : SlotGraph V) (u : V) := g.enabled u true=true ∧ g.dest u false=g.dest u true

def hit (c : Coupling V) (u : V) : Prop := u=c.1.1 ∨ u=c.2.1
def touched : Patch V→V→Prop
  | .single c,u => hit c u
  | .crossing c d,u => hit c u ∨ hit d u

private theorem xor_parallel [DecidableEq V] (g : SlotGraph V) (a b : Tag V) (x : Sum V (Fin 8))
    (parallel : ParallelAt (g.xor a b) x) : ∃ u,x=.inl u ∧ ParallelAt g u ∧ ¬hit (a,b) u := by
  obtain ⟨enabled,equal⟩ := parallel
  cases x with
  | inl u =>
    refine ⟨u,rfl,?_,?_⟩
    all_goals
      obtain ⟨i,c⟩ := a
      obtain ⟨j,d⟩ := b
      cases c <;> cases d <;> by_cases first : u=i <;> by_cases second : u=j <;>
        simp_all [ParallelAt,hit,SlotGraph.xor,encode]
  | inr i =>
    rcases (by decide : ∀ i:Fin 8,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7) i with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | contradiction | cases equal

private theorem wire_parallel [DecidableEq V] (g : SlotGraph V) (k : Nat) (c : Fin k→Coupling V)
    (x : expanded k V) (bad : ParallelAt (wireAll g k c) x) :
    ∃ u,x=oldVertex k u ∧ ParallelAt g u ∧ ∀ j,¬hit (c j) u := by
  match k with
  | 0 => exact ⟨x,rfl,bad,fun i=>Fin.elim0 i⟩
  | k+1 =>
    obtain ⟨w,eq,old,away⟩ := wire_parallel (g.xor (c 0).1 (c 0).2) k (fun j=>liftPair (c j.succ)) x bad
    obtain ⟨u,rfl,h,zero⟩ := xor_parallel _ _ _ _ old
    refine ⟨u,eq,h,Fin.cases zero (fun j touches=>away j ?_)⟩
    exact touches.elim (fun e=>Or.inl (congrArg Sum.inl e)) (fun e=>Or.inr (congrArg Sum.inl e))

private theorem cross_parallel [DecidableEq V] (g : SlotGraph V) (a b : Coupling V)
    (x : expanded 5 (Core V)) (bad : ParallelAt (crossed g a b) x) :
    ∃ u,x=crossedOld u ∧ ParallelAt g u ∧ ¬(hit a u ∨ hit b u) := by
  obtain ⟨w,eq,core,away⟩ := wire_parallel (crossCore g a) 5 (mini b) x bad
  rcases w with (u|i)|⟨i,d⟩
  · have old : ParallelAt (g.xor a.1 a.2) (.inl u) := by
      refine ⟨core.1,?_⟩
      exact Sum.inl.inj core.2
    obtain ⟨v,uv,h,na⟩ := xor_parallel _ _ _ _ old
    obtain rfl := Sum.inl.inj uv
    refine ⟨u,eq,h,?_⟩
    rintro (yes|left|right)
    · exact na yes
    · exact away 0 (Or.inl (congrArg (fun z => Sum.inl (α:=V⊕Fin 8) (β:=Fin 4×Bool) (.inl z)) left))
    · exact away 4 (Or.inr (congrArg (fun z => Sum.inl (α:=V⊕Fin 8) (β:=Fin 4×Bool) (.inl z)) right))
  · have e := core.2
    rcases (by decide : ∀ i:Fin 8,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7) i with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact (Bool.false_ne_true core.1).elim | cases e
  · cases d with
    | false =>
      rcases (by decide : ∀ i:Fin 4,i=0 ∨ i=1 ∨ i=2 ∨ i=3) i with rfl|rfl|rfl|rfl
      · exact (away 0 (Or.inr rfl)).elim
      · exact (away 1 (Or.inr rfl)).elim
      · exact (away 2 (Or.inr rfl)).elim
      · exact (away 3 (Or.inr rfl)).elim
    | true => exact (Bool.false_ne_true core.1).elim

theorem program_parallel [DecidableEq W] (g : SlotGraph W) (loc : V→W) (ops : List (Patch V))
    (x : (patchProgram g loc ops).Vertex) (p : ParallelAt (patchProgram g loc ops).graph x) :
    ∃ u,x=(patchProgram g loc ops).original u ∧ ParallelAt g u ∧ ∀ op∈ops,¬touched (op.map loc) u := by
  match ops with
  | [] => exact ⟨x,rfl,p,by simp⟩
  | op::rest =>
    let a := install g (op.map loc)
    letI := a.decEq
    obtain ⟨w,eq,bad,more⟩ := program_parallel a.graph (a.original∘loc) rest x p
    have first : ∃ u,w=a.original u ∧ ParallelAt g u ∧ ¬touched (op.map loc) u := by
      cases op with
      | single c => exact xor_parallel _ _ _ _ bad
      | crossing c d => exact cross_parallel _ _ _ _ bad
    obtain ⟨u,rfl,h,untouched⟩ := first
    refine ⟨u,eq,h,List.forall_mem_cons.mpr ⟨untouched,?_⟩⟩
    intro z hz touch
    apply more z hz
    cases z <;> simp only [touched,Patch.map,hit,Function.comp_apply] at touch ⊢
    · exact touch.imp (congrArg a.original) (congrArg a.original)
    · exact touch.imp (fun c=>c.imp (congrArg a.original) (congrArg a.original))
        (fun c=>c.imp (congrArg a.original) (congrArg a.original))

end DiceReduction.Plesnik.Degree
