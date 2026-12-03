import DiceReduction.PlesnikCubicRelays

namespace DiceReduction.Plesnik.Degree
open SlotGraph

def Proper [DecidableEq V] (g : SlotGraph V) := ∃ vs,Cubic g vs
def Live (g : SlotGraph V) (t : Tag V) := g.enabled t.1 t.2=true
def LivePair (g : SlotGraph V) (c : Coupling V) := Live g c.1 ∧ Live g c.2

def LivePatch (g : SlotGraph V) : Patch V→Prop
  | .single c => LivePair g c
  | .crossing c d => LivePair g c ∧ LivePair g d

theorem wire_enabled [DecidableEq V] (g : SlotGraph V) (n : Nat) (c : Fin n→Coupling V) (v : V) (b : Bool) :
    (wireAll g n c).enabled (oldVertex n v) b=g.enabled v b := by
  match n with
  | 0 => rfl
  | k+1 => exact wire_enabled (g.xor (c 0).1 (c 0).2) k (fun i=>liftPair (c i.succ)) (.inl v) b

theorem wire_proper [DecidableEq V] (g : SlotGraph V) (h : Proper g) (n : Nat) (c : Fin n→Coupling V)
    (diff : ∀ i,(c i).1≠(c i).2) (live : ∀ i,LivePair g (c i)) : Proper (wireAll g n c) := by
  match n with
  | 0 => exact h
  | k+1 =>
    obtain ⟨vs,old⟩ := h
    have cons := xor_cubic g vs old _ _ (diff 0) (live 0).1 (live 0).2
    let g' := g.xor (c 0).1 (c 0).2
    let rest := fun i : Fin k => liftPair (c i.succ)
    have di (i : Fin k) : (rest i).1≠(rest i).2 := by
      intro e
      have tail := congrArg (Prod.snd : Tag (Sum V (Fin 8))→Bool) e
      exact diff i.succ (Prod.ext (Sum.inl.inj (congrArg Prod.fst e)) tail)
    exact wire_proper g' ⟨_,cons⟩ k rest di (fun i=>live i.succ)

theorem cross_proper [DecidableEq V] (g : SlotGraph V) (h : Proper g) (c d : Coupling V)
    (diff : c.1≠c.2) (live : LivePair g c) (across : LivePair g d) : Proper (crossed g c d) := by
  obtain ⟨vs,h⟩ := h
  let single := g.xor c.1 c.2
  have old := xor_cubic g vs h _ _ diff live.1 live.2
  have line (i) : single.enabled ((rungSites V).home i) true=false := by
    rcases (by decide : ∀ i:Fin 4,i=0 ∨ i=1 ∨ i=2 ∨ i=3) i with rfl|rfl|rfl|rfl <;> rfl
  have core := relay_cubic single _ old (rungSites V) line
  apply wire_proper (crossCore g c) core 5 (mini d)
  · intro i
    rcases (by decide : ∀ i:Fin 5,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) i with rfl|rfl|rfl|rfl|rfl
    all_goals intro e;cases e
  · intro i
    rcases (by decide : ∀ i:Fin 5,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) i with rfl|rfl|rfl|rfl|rfl
    · exact ⟨across.1,rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,across.2⟩

theorem install_enabled [DecidableEq V] (g : SlotGraph V) (op : Patch V) (v : V) (b : Bool) :
    (install g op).graph.enabled ((install g op).original v) b=g.enabled v b := by
  cases op with
  | single _ => rfl
  | crossing c d => exact wire_enabled (crossCore g c) 5 (mini d) _ b

theorem install_proper [DecidableEq V] (g : SlotGraph V) (op : Patch V) (cubic : Proper g)
    (valid : op.Valid) (live : LivePatch g op) : @Proper _ (install g op).decEq (install g op).graph := by
  cases op with
  | single c =>
    obtain ⟨vs,h⟩ := cubic
    exact ⟨_,xor_cubic g vs h _ _ valid live.1 live.2⟩
  | crossing c d => exact cross_proper g cubic c d valid live.1 live.2

theorem program_proper [DecidableEq W] (g : SlotGraph W) (loc : V→W) (ops : List (Patch V)) (cubic : Proper g)
    (ok : ∀ op∈ops,(op.map loc).Valid) (live : ∀ op∈ops, LivePatch g (op.map loc)) :
    @Proper _ (patchProgram g loc ops).decEq (patchProgram g loc ops).graph := by
  match ops with
  | [] => exact cubic
  | op::ops =>
    let a := install g (op.map loc)
    letI := a.decEq
    have full := install_proper g (op.map loc) cubic (ok _ (by simp)) (live _ (by simp))
    apply program_proper a.graph (a.original∘loc) ops full
    · intro t ht
      have outside := ok t (List.mem_cons_of_mem _ ht)
      cases t <;> intro e <;> apply outside
      all_goals
        have left := a.injective (congrArg Prod.fst e)
        have right := congrArg (Prod.snd : Tag a.Vertex→Bool) e
        exact Prod.ext left right
    · intro t ht
      have outside := live t (List.mem_cons_of_mem _ ht)
      cases t <;> simpa [a,LivePatch,LivePair,Live,Patch.map,install_enabled] using outside

end DiceReduction.Plesnik.Degree
