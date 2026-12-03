import DiceReduction.BoardStackLang

namespace DiceReduction.BoardStack

theorem Store.ext_contents {s t : Store} (h : s.contents=t.contents) : s=t := by
  let atReg (i : Reg) := congrFun h i
  cases s with
  | mk ai ar ah aw ac al ag an =>
    cases t with
    | mk bi br bh bw bc bl bg bn =>
      have mapped {A B} {f : A → B} (inj : ∀ a b, f a=f b → a=b)
          {as bs : List A} (eq : as.map f=bs.map f) : as=bs := by
        induction as generalizing bs with
        | nil => cases bs <;> simp_all
        | cons a as ih =>
          cases bs with
          | nil => simp at eq
          | cons b bs => simp only [List.map_cons,List.cons.injEq] at eq; rw [inj _ _ eq.1,ih eq.2]
      have e0 := mapped (f:=Symbol.bit) (by simp) (atReg 0)
      have e1 := mapped (f:=Symbol.bit) (by simp) (atReg 1)
      have e5 := mapped (f:=Symbol.cell) (by simp) (atReg 5)
      have e6 := mapped (f:=Symbol.cell) (by simp) (atReg 6)
      have e2 := congrArg List.length (atReg 2)
      have e3 := congrArg List.length (atReg 3)
      have e4 := congrArg List.length (atReg 4)
      have e7 := congrArg List.length (atReg 7)
      simp [Store.contents] at e2 e3 e4 e7
      simp_all

namespace Field
open Cook.Tape Cook.Tape.Stacks

theorem vals_write (f : Field A) (s : Store) (xs : List A) : f.vals (f.write s xs)=xs := by
  let dec := List.filterMap f.decode
  have recover (ys : List A) : dec (ys.map f.encode)=ys := by
    induction ys with
    | nil => rfl
    | cons a t ih => simpa [dec,f.inverse] using congrArg (a::·) ih
  have e := congrArg dec ((f.contents (f.write s xs)).symm.trans (congrFun (f.written s xs) f.reg))
  simpa [Stacks.set,recover] using e

theorem vals_other (f : Field A) (g : Field B) (h : f.reg ≠ g.reg) (s : Store) (xs : List B) :
    f.vals (g.write s xs)=f.vals s := by
  have eq := congrFun (g.written s xs) f.reg
  simp only [Stacks.set,if_neg h] at eq
  rw [f.contents,f.contents] at eq
  have eq' := congrArg (List.filterMap f.decode) eq
  have recover (ys : List A) : (ys.map f.encode).filterMap f.decode=ys := by
    induction ys with
    | nil => rfl
    | cons a t ih => simp [f.inverse,ih]
  simpa only [recover] using eq'

theorem write_vals (f : Field A) (s : Store) : f.write s (f.vals s)=s := by
  apply Store.ext_contents
  rw [f.written,←f.contents]
  funext j; by_cases eq : j=f.reg <;> simp [Stacks.set,eq]

theorem write_write (f : Field A) (s : Store) (xs ys : List A) :
    f.write (f.write s xs) ys = f.write s ys := by
  apply Store.ext_contents
  simp only [f.written]
  funext j; by_cases eq : j=f.reg <;> simp [Stacks.set,eq]

theorem write_swap (f : Field A) (g : Field B) (h : f.reg ≠ g.reg) (s : Store) (xs : List A) (ys : List B) :
    f.write (g.write s ys) xs = g.write (f.write s xs) ys := by
  apply Store.ext_contents
  simp only [f.written,g.written]
  funext j; by_cases eq : j=f.reg <;> by_cases eq' : j=g.reg <;> simp_all [Stacks.set]

end Field

namespace Cmd

structure Delivers (p : Cmd A) (s : Store) (t : Nat) (a : A) (last : Store) : Prop where
  eval : Eval p s t a last
  unique : ∀ {n b final}, Eval p s n b final → n=t ∧ b=a ∧ final=last

def Rejects (p : Cmd A) (s : Store) := ∀ {n b final}, ¬ Eval p s n b final

theorem retD (s : Store) (a : A) : Delivers (.give a) s 1 a s :=
  ⟨.give ..,fun h => by cases h; exact ⟨rfl,rfl,rfl⟩⟩

private theorem oneAtom {p : Cmd A} {action : Cook.Tape.Stacks.Action Symbol Reg A}
    (code : p.compile=Cook.Tape.Stacks.Routine.atom action)
    (constant : ∀ m b, action.exec m b=action.exec m false)
    (existsRun : p.Eval s 1 a last) : Delivers p s 1 a last := by
  refine ⟨existsRun,?_⟩
  intro n b final h
  have r := complete existsRun
  have t := complete h
  rw [code] at r t
  obtain ⟨_,bit,e⟩ := (Cook.Tape.Stacks.Routine.atom_iff ..).mp r
  obtain ⟨rfl,bit',e'⟩ := (Cook.Tape.Stacks.Routine.atom_iff ..).mp t
  rw [constant _ bit] at e
  rw [constant _ bit'] at e'
  have eq := Option.some.inj (e'.symm.trans e)
  exact ⟨rfl,(Prod.mk.inj eq).1,Store.ext_contents (Prod.mk.inj eq).2⟩

theorem popD (f : Field A) (s : Store) : Delivers (.read f) s 1 (f.vals s).head? (f.write s (f.vals s).tail) :=
  oneAtom rfl (fun _ _ => rfl) (.read ..)

theorem pushD (f : Field A) (s : Store) (a : A) : Delivers (.write f a) s 1 () (f.write s (a::f.vals s)) :=
  oneAtom rfl (fun _ _ => rfl) (.write ..)

theorem failR (s : Store) : Rejects (.fail : Cmd A) s := fun h => by cases h

theorem Delivers.bind [Cook.Tape.Stacks.Listed A] {p : Cmd A} {f : A → Cmd B}
    (first : Delivers p s u a mid) (rest : Delivers (f a) mid v b last) :
    Delivers (.bind p f) s (v+u) b last := by
  refine ⟨.bind first.eval rest.eval,?_⟩
  intro n o z h
  cases h with
  | bind x y =>
    obtain ⟨rfl,rfl,rfl⟩ := first.unique x
    obtain ⟨rfl,rfl,rfl⟩ := rest.unique y
    exact ⟨rfl,rfl,rfl⟩

theorem Delivers.bindR [Cook.Tape.Stacks.Listed A] {p : Cmd A} {f : A → Cmd B}
    (first : Delivers p s u a mid) (rest : Rejects (f a) mid) : Rejects (.bind p f) s := by
  intro n o z h
  cases h with
  | bind x y => obtain ⟨rfl,rfl,rfl⟩ := first.unique x; exact rest y

theorem Rejects.bind [Cook.Tape.Stacks.Listed A] {p : Cmd A} {f : A → Cmd B}
    (first : Rejects p s) : Rejects (.bind p f) s := by
  intro n o z h
  cases h with
  | bind x _ => exact first x

theorem Delivers.stop [Cook.Tape.Stacks.Listed A] {body : A → Cmd (A⊕B)} (first : Delivers (body a) s u (.inr b) last) :
    Delivers (.loop body a) s u b last := by
  refine ⟨.done first.eval,?_⟩
  intro n b' z h
  cases h with
  | done x => obtain ⟨rfl,eq,rfl⟩ := first.unique x; cases eq; exact ⟨rfl,rfl,rfl⟩
  | more x _ => have eq := (first.unique x).2.1; contradiction

theorem Delivers.again [Cook.Tape.Stacks.Listed A] {body : A → Cmd (A⊕B)}
    (first : Delivers (body a) s u (.inl a') mid) (rest : Delivers (.loop body a') mid v b last) :
    Delivers (.loop body a) s (v+u) b last := by
  refine ⟨.more first.eval rest.eval,?_⟩
  intro n o z h
  cases h with
  | done x => have eq := (first.unique x).2.1; contradiction
  | more x y =>
    obtain ⟨rfl,eq,rfl⟩ := first.unique x
    cases eq
    obtain ⟨rfl,rfl,rfl⟩ := rest.unique y
    exact ⟨rfl,rfl,rfl⟩

theorem reject_loop [Cook.Tape.Stacks.Listed A] {body : A → Cmd (A⊕B)}
    (first : Rejects (body a) s) : Rejects (.loop body a) s := by
  intro n o z h
  cases h with
  | done x | more x _ => exact first x

theorem Delivers.againR [Cook.Tape.Stacks.Listed A] {body : A → Cmd (A⊕B)}
    (first : Delivers (body a) s u (.inl a') mid) (rest : Rejects (.loop body a') mid) :
    Rejects (.loop body a) s := by
  intro n o z h
  cases h with
  | done x => have eq := (first.unique x).2.1; contradiction
  | more x y =>
    obtain ⟨rfl,eq,rfl⟩ := first.unique x; cases eq; exact rest y

theorem unbind [Cook.Tape.Stacks.Listed A] {p : Cmd A} {f : A → Cmd B} (h : Eval (.bind p f) s t b last) :
    ∃ u v a mid, t=v+u ∧ Eval p s u a mid ∧ Eval (f a) mid v b last := by
  cases h with
  | bind x y => exact ⟨_,_,_,_,rfl,x,y⟩

theorem Delivers.after [Cook.Tape.Stacks.Listed A] {p : Cmd A} {f : A → Cmd B}
    (first : Delivers p s u a mid) (h : Eval (.bind p f) s t b last) :
    ∃ k, t=k+u ∧ Eval (f a) mid k b last := by
  cases h with
  | bind x y =>
    obtain ⟨rfl,rfl,rfl⟩ := first.unique x
    exact ⟨_,rfl,y⟩

theorem Delivers.nextEval [Cook.Tape.Stacks.Listed A] {body : A → Cmd (A⊕B)}
    (first : Delivers (body a) s u (.inl a') mid) (h : Eval (.loop body a) s t b last) :
    ∃ k, t=k+u ∧ Eval (.loop body a') mid k b last := by
  cases h with
  | done x => have eq := (first.unique x).2.1; contradiction
  | more x y =>
    obtain ⟨rfl,eq,rfl⟩ := first.unique x
    cases eq; exact ⟨_,rfl,y⟩

theorem unloop [Cook.Tape.Stacks.Listed A] {body : A → Cmd (A⊕B)}
    (h : Eval (.loop body a) s t b last) : Eval (body a) s t (.inr b) last ∨
    ∃ n k a' mid, t=k+n ∧ Eval (body a) s n (.inl a') mid ∧ Eval (.loop body a') mid k b last := by
  cases h with
  | done x => exact Or.inl x
  | more x y => exact Or.inr ⟨_,_,_,_,rfl,x,y⟩

end Cmd
end DiceReduction.BoardStack
