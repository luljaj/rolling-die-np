import DiceReduction.StackRoutine

namespace DiceReduction.Cook.Tape.Stacks.Routine
open DiceReduction.Cook.Tape.Stacks

private def dispatch (body : A → Routine Γ I (A⊕B)) (a : A) :
    (body a).S ⊕ (A⊕B) → (Σ a, (body a).S) ⊕ B
  | .inl s => .inl ⟨a,s⟩
  | .inr (.inl a') => .inl ⟨a',(body a').init⟩
  | .inr (.inr b) => .inr b

def loop [Listed A] (body : A → Routine Γ I (A⊕B)) (start : A) : Routine Γ I B where
  S := Σ a, (body a).S
  states := listSigma Listed.listing (fun a => (body a).states)
  init := ⟨start,(body start).init⟩
  op | ⟨a,s⟩ => ((body a).op s).map (dispatch body a)

/-- Success of finitely many iterations. Return clocks add exactly. -/
inductive Loops [DecidableEq I] (body : A → Routine Γ I (A⊕B)) :
    A → Memory Γ I → Nat → B → Memory Γ I → Prop
  | done {a m n b last} : (body a).Run m n (.inr b) last → Loops body a m n b last
  | more {a m n a' mid k b last} : (body a).Run m n (.inl a') mid →
      Loops body a' mid k b last → Loops body a m (k+n) b last

private theorem loop_finish [DecidableEq I] [Listed A] (body : A → Routine Γ I (A⊕B)) (start a : A)
    {s : (body a).S} (h : (body a).Runs s m n o mid) :
    match o with
    | .inr b => (loop body start).Runs ⟨a,s⟩ m n b mid
    | .inl a' => ∀ k b last, (loop body start).Runs ⟨a',(body a').init⟩ mid k b last →
        (loop body start).Runs ⟨a,s⟩ m (k+n) b last := by
  induction h with
  | @done s m c out last yes =>
    cases out with
    | inr b => exact .done (b:=c) (by simp [loop,Action.map_exec,yes,dispatch])
    | inl a' => exact fun k b last tail => .more (b:=c) (by simp [loop,Action.map_exec,yes,dispatch]) tail
  | @more s m c p k t out m' yes _ ih =>
    cases out with
    | inr b => exact .more (b:=c) (by simp [loop,Action.map_exec,yes,dispatch]) ih
    | inl a' => exact fun n b last r => .more (b:=c) (by simp [loop,Action.map_exec,yes,dispatch]) (ih n b last r)

private theorem loop_complete [DecidableEq I] [Listed A] (body : A → Routine Γ I (A⊕B)) (start : A)
    (h : Loops body a m t b last) : (loop body start).Runs ⟨a,(body a).init⟩ m t b last := by
  induction h with
  | done h => exact loop_finish body start _ h
  | more h _ ih => exact loop_finish body start _ h _ _ _ ih

private theorem loop_sound [DecidableEq I] [Listed A] (body : A → Routine Γ I (A⊕B)) (start : A)
    {s : (loop body start).S} (h : (loop body start).Runs s m t b last) :
    (body s.1).Runs s.2 m t (.inr b) last ∨
      ∃ a' mid u v, t=v+u ∧ (body s.1).Runs s.2 m u (.inl a') mid ∧ Loops body a' mid v b last := by
  induction h with
  | @done s m c b last yes =>
    rcases s with ⟨a,s⟩
    simp only [loop,Action.map_exec] at yes
    cases he : ((body a).op s).exec m c with
    | none => simp [he] at yes
    | some res =>
      rcases res with ⟨p | (a'|y),mid⟩ <;> simp [he,dispatch] at yes
      obtain ⟨rfl,rfl⟩ := yes
      exact .inl (.done he)
  | @more s m c k m' t b last yes _ ih =>
    rcases s with ⟨a,s⟩
    simp only [loop,Action.map_exec] at yes
    cases he : ((body a).op s).exec m c with
    | none => simp [he] at yes
    | some res =>
      rcases res with ⟨p | (a'|y),mid⟩ <;> simp [he,dispatch] at yes
      · obtain ⟨rfl,rfl⟩ := yes
        rcases ih with endNow | ⟨a',m2,u,v,eq,head,rest⟩
        · exact .inl (.more he endNow)
        · exact .inr ⟨a',m2,u+1,v,by omega,.more he head,rest⟩
      · obtain ⟨rfl,rfl⟩ := yes
        refine .inr ⟨a',mid,1,t,rfl,.done he,?_⟩
        rcases ih with endNow | ⟨a2,m2,u,v,eq,head,rest⟩
        · exact .done endNow
        · rw [eq]; exact .more head rest

theorem loop_iff [DecidableEq I] [Listed A] (body : A → Routine Γ I (A⊕B)) (a : A) :
    (loop body a).Run m t b last ↔ Loops body a m t b last := by
  constructor
  · intro h
    rcases loop_sound body a h with done | ⟨a',mid,u,v,rfl,head,tail⟩
    · exact .done done
    · exact .more head tail
  · exact loop_complete body a

end DiceReduction.Cook.Tape.Stacks.Routine
