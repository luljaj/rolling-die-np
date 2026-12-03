import DiceReduction.TableauClauses

namespace DiceReduction.Cook

inductive Atom (q a : Nat)
  | state (time : Nat) (s : Fin q)
  | head (time position : Nat)
  | tape (time position : Nat) (symbol : Fin a)
  | choice (time : Nat) (bit : Fin 2)
  deriving DecidableEq

def decodeBit (b : Fin 2) := b.val==1
def encodeBit (b : Bool) : Fin 2 := if b then 1 else 0
@[simp] theorem bit_roundtrip (b : Bool) : decodeBit (encodeBit b)=b := by cases b <;> rfl
@[simp] theorem index_roundtrip (b : Fin 2) : encodeBit (decodeBit b)=b := by revert b; decide

def rowC (q a w t : Nat) : CNF (Atom q a) :=
  choiceRow q (.state t) ++ choiceRow w (fun x => .head t x.val) ++
    every w (fun x => choiceRow a (.tape t x.val))

def initialC (M : Turing q a) (x : List Bool) (w : Nat) : CNF (Atom q a) :=
  assertVar (.state 0 M.initial) ++ assertVar (.head 0 0) ++
    every w fun j => assertVar (.tape 0 j.val ((M.start x).tape j.val))

def effectC (M : Turing q a) (t h : Nat) (s : Fin q) (d : Fin a) (b : Fin 2) : CNF (Atom q a) :=
  let (newState,written,move) := M.transition s d (decodeBit b)
  let pre := [Atom.head t h, .state t s, .tape t h d, .choice t b]
  impliesVar pre (.state (t+1) newState) ++ impliesVar pre (.head (t+1) (move.move h)) ++
    impliesVar pre (.tape (t+1) h written)

def copyC (q a t h j : Nat) (d : Fin a) : CNF (Atom q a) :=
  if j=h then [] else impliesVar [.head t h,.tape t j d] (.tape (t+1) j d)

def stepC (M : Turing q a) (w t : Nat) : CNF (Atom q a) :=
  choiceRow 2 (.choice t) ++
    every w (fun h => every q fun s => every a fun d => every 2 fun b => effectC M t h.val s d b) ++
    every w (fun h => every w fun j => every a fun d => copyC q a t h.val j.val d)

def acceptC (M : Turing q a) (T : Nat) : CNF (Atom q a) :=
  [((List.finRange (T+1)).flatMap fun t =>
    ((List.finRange q).filter M.accept).map fun s => trueLit (.state t.val s))]

def tableau (M : Turing q a) (input : List Bool) (T : Nat) : CNF (Atom q a) :=
  initialC M input (T+1) ++ every (T+1) (rowC q a (T+1) ·.val) ++
    every T (stepC M (T+1) ·.val) ++ acceptC M T

theorem initial_spec (M : Turing q a) (input : List Bool) (w : Nat) (v : Atom q a → Bool) :
    models v (initialC M input w) ↔
    (v (.state 0 M.initial)=true ∧ v (.head 0 0)=true) ∧
      ∀ j : Fin w, v (.tape 0 j.val ((M.start input).tape j.val))=true := by
  simp [initialC,models_append,models_assert,models_every,and_assoc]

theorem effect_spec (M : Turing q a) (v : Atom q a → Bool) (t h : Nat) (s d b) :
    models v (effectC M t h s d b) ↔
    v (.head t h)=true → v (.state t s)=true → v (.tape t h d)=true → v (.choice t b)=true →
      let op := M.transition s d (decodeBit b)
      (v (.state (t+1) op.1)=true ∧ v (.head (t+1) (op.2.2.move h))=true) ∧
        v (.tape (t+1) h op.2.1)=true := by
  simp [effectC,models_append,models_implies]
  grind

theorem copy_spec (v : Atom q a → Bool) (t h j : Nat) (d : Fin a) :
    models v (copyC q a t h j d) ↔
    j≠h → v (.head t h)=true → v (.tape t j d)=true → v (.tape (t+1) j d)=true := by
  by_cases eq : j=h
  · simp [copyC,eq,models]
  · simp [copyC,eq,models_implies]

theorem accept_spec (M : Turing q a) (v : Atom q a → Bool) (T : Nat) :
    models v (acceptC M T) ↔ ∃ t : Fin (T+1), ∃ s : Fin q, M.accept s=true ∧ v (.state t.val s)=true := by
  simp only [acceptC,models,List.mem_singleton,forall_eq,satClause]
  constructor
  · rintro ⟨_,mem,sat⟩
    obtain ⟨t,_,rest⟩ := List.mem_flatMap.mp mem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp rest
    exact ⟨t,s,(List.mem_filter.mp hs).2,sat⟩
  · rintro ⟨t,s,yes,value⟩
    exact ⟨_,List.mem_flatMap.mpr ⟨t,fin_listed _,List.mem_map.mpr
      ⟨s,List.mem_filter.mpr ⟨fin_listed _,yes⟩,rfl⟩⟩,value⟩

def truth (M : Turing q a) (input : List Bool) (bs : Nat → Bool) : Atom q a → Bool
  | .state t s => decide (s=(M.execute input bs t).state)
  | .head t h => decide (h=(M.execute input bs t).head)
  | .tape t j d => decide (d=(M.execute input bs t).tape j)
  | .choice t b => decide (b=encodeBit (bs t))

theorem tableau_complete {M : Turing q a} {input : List Bool} {T : Nat}
    (ok : M.acceptsBy input T) : ∃ v, models v (tableau M input T) := by
  obtain ⟨bs,j,hj,yes⟩ := ok
  let v := truth M input bs
  refine ⟨v,?_⟩
  simp only [tableau,models_append,models_every,initial_spec,accept_spec]
  refine ⟨⟨⟨⟨⟨by simp [v,truth,Turing.execute,Turing.start],rfl⟩,fun _ => by simp [v,truth,Turing.execute]⟩,?_⟩,?_⟩,
    ⟨⟨j,by omega⟩,_,yes,by simp [v,truth]⟩⟩
  · intro t
    simp only [rowC,models_append,models_choice,models_every]
    have pos := M.head_bound input bs t.val
    exact ⟨⟨⟨_,fun _ => rfl⟩,⟨⟨_,Nat.lt_of_le_of_lt pos t.isLt⟩,fun _ => by simp [v,truth,Fin.ext_iff]⟩⟩,
      fun _ => ⟨_,fun _ => rfl⟩⟩
  · intro t
    simp only [stepC,models_append,models_choice,models_every,effect_spec,copy_spec]
    refine ⟨⟨⟨_,fun _ => rfl⟩,?_⟩,?_⟩
    · intro h s d b head state tape choice
      simp only [v,truth,decide_eq_true_eq] at head state tape choice
      simp [v,truth,Turing.execute,Turing.step,state,tape,head,choice]
    · intro h k d ne head tape
      simp only [v,truth,decide_eq_true_eq] at head tape
      simp [v,truth,Turing.execute,Turing.step,← head,ne,tape]

theorem tableau_sound {M : Turing q a} {input : List Bool} {T : Nat} {v : Atom q a → Bool}
    (ok : models v (tableau M input T)) : M.acceptsBy input T := by
  simp only [tableau,models_append,models_every,initial_spec,accept_spec] at ok
  obtain ⟨⟨⟨initial,rows⟩,step⟩,t,s,accept,selected⟩ := ok
  simp only [stepC,models_append,models_choice,models_every,effect_spec,copy_spec] at step
  classical
  let choices := fun (j : Fin T) => Classical.choose (step j).1.1
  let bs := fun j => if h : j<T then decodeBit (choices ⟨j,h⟩) else false
  have actual (j : Nat) (hj : j≤T) :
      let c := M.execute input bs j
      (v (.state j c.state)=true ∧ v (.head j c.head)=true) ∧
        ∀ k : Fin (T+1), v (.tape j k.val (c.tape k.val))=true := by
    induction j with
    | zero => exact initial
    | succ j ih =>
      let prev := M.execute input bs j
      have inside := M.head_bound input bs j
      let head : Fin (T+1) := ⟨prev.head,by dsimp [prev]; omega⟩
      let time : Fin T := ⟨j,by omega⟩
      obtain ⟨⟨state,ph⟩,tape⟩ := ih (by omega)
      have pick := Classical.choose_spec (step time).1.1 (choices time)
      have chosen : v (.choice j (choices time))=true := by simpa [choices,time] using pick
      have op := (step time).1.2 head prev.state (prev.tape head) (choices time) ph state (tape head) chosen
      have bval : bs j=decodeBit (choices time) := by simp [bs,time,time.isLt]
      simp only [Turing.execute,Turing.step,bval]
      refine ⟨op.1,fun k => ?_⟩
      by_cases h : k.val=head.val
      · simpa [h,head,prev] using op.2
      · have keep := (step time).2 head k (prev.tape k) h ph (tape k)
        simpa [head,prev] using (show v (.tape (j+1) k (if k.val=head then
          (M.transition prev.state (prev.tape head) (decodeBit (choices time))).2.1 else prev.tape k))=true by
            simpa [h] using keep)
  have seen := (actual t.val (by omega)).1.1
  have row := rows t
  simp only [rowC,models_append,models_choice,models_every] at row
  obtain ⟨decoded,unique⟩ := row.1.1
  rw [unique,decide_eq_true_eq] at seen selected
  exact ⟨bs,t.val,by omega,by simpa [seen,selected] using accept⟩

theorem bounded_machine_iff_3sat (M : Turing q a) (input : List Bool) (T : Nat) :
    M.acceptsBy input T ↔ ∃ v, Plesnik.satisfies v (sat3 (tableau M input T)) :=
  (Iff.intro tableau_complete (fun ⟨_,h⟩ => tableau_sound h)).trans (sat3_iff _)

end DiceReduction.Cook
