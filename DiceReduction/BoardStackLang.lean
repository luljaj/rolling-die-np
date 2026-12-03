import DiceReduction.BoardStackStore

namespace DiceReduction.BoardStack
open Cook.Tape Cook.Tape.Stacks

/-- Structured syntax for the board program. All stack operations name one
of eight registers. Loop control and procedure return values range over
explicitly listed finite types. -/
inductive Cmd : Type → Type 1 where
  | give (x : A) : Cmd A
  | fail : Cmd A
  | read (f : Field A) : Cmd (Option A)
  | write (f : Field A) (x : A) : Cmd Unit
  | toss : Cmd Bool
  | bind [Listed A] (p : Cmd A) (f : A → Cmd B) : Cmd B
  | loop [Listed A] (body : A → Cmd (A⊕B)) (a : A) : Cmd B

namespace Cmd

def compile : Cmd A → Routine A
  | .give a => Stacks.Routine.pure a
  | .fail => Stacks.Routine.fail
  | .read f => Stacks.Routine.atom (.pop f.reg (fun d => d.bind f.decode))
  | .write f x => Stacks.Routine.push f.reg (f.encode x)
  | .toss => Stacks.Routine.toss
  | @Cmd.bind A B inst p f => @Stacks.Routine.bind A Symbol Reg B inst p.compile (fun a => (f a).compile)
  | @Cmd.loop A B inst body a => @Stacks.Routine.loop A Symbol Reg B inst (fun x => (body x).compile) a

inductive Eval : Cmd A → Store → Nat → A → Store → Prop where
  | give (s a) : Eval (.give a) s 1 a s
  | read (f : Field A) (s) : Eval (.read f) s 1 (f.vals s).head? (f.write s (f.vals s).tail)
  | write (f : Field A) (s x) : Eval (.write f x) s 1 () (f.write s (x::f.vals s))
  | toss (b s) : Eval .toss s 1 b s
  | bind [Listed A] {p : Cmd A} {f : A → Cmd B} :
    Eval p s u a mid → Eval (f a) mid v b last → Eval (.bind p f) s (v+u) b last
  | done [Listed A] {body : A → Cmd (A⊕B)} :
    Eval (body a) s n (.inr b) last → Eval (.loop body a) s n b last
  | more [Listed A] {body : A → Cmd (A⊕B)} :
    Eval (body a) s n (.inl a') mid → Eval (.loop body a') mid k b last →
    Eval (.loop body a) s (k+n) b last

private theorem read_atom (f : Field A) (s : Store) :
    (f.vals s).head? = ((s.contents f.reg).head?).bind f.decode := by
  rw [f.contents]
  cases h : f.vals s <;> simp [f.inverse]
private theorem read_store (f : Field A) (s : Store) :
    (f.write s (f.vals s).tail).contents = Stacks.set s.contents f.reg (s.contents f.reg).tail := by
  rw [f.written,f.contents]
  cases f.vals s <;> rfl
private theorem write_store (f : Field A) (s : Store) (x : A) :
    (f.write s (x::f.vals s)).contents = Stacks.set s.contents f.reg (f.encode x::s.contents f.reg) := by
  rw [f.written,f.contents,List.map_cons]

theorem complete (h : Eval p s t a last) : p.compile.Run s.contents t a last.contents := by
  induction h with
  | give s a => apply Stacks.Routine.atom_iff _ |>.mpr; exact ⟨rfl,false,rfl⟩
  | read f s => apply Stacks.Routine.atom_iff _ |>.mpr
                exact ⟨rfl,false,by simp [Action.exec,read_atom,read_store]⟩
  | write f s x => apply Stacks.Routine.atom_iff _ |>.mpr
                   exact ⟨rfl,false,by simp [Action.exec,write_store]⟩
  | toss b s => apply Stacks.Routine.atom_iff _ |>.mpr
                exact ⟨rfl,b,by cases b <;> rfl⟩
  | bind h j ih ij => apply (Stacks.Routine.bind_iff ..).mpr
                      exact ⟨_,_,_,_,rfl,ih,ij⟩
  | done h ih => apply (Stacks.Routine.loop_iff ..).mpr; exact .done ih
  | more h j ih ij => apply (Stacks.Routine.loop_iff ..).mpr
                      exact .more ih ((Stacks.Routine.loop_iff ..).mp ij)

theorem sound (p : Cmd A) (s : Store) (h : p.compile.Run s.contents n a final) :
    ∃ last, Eval p s n a last ∧ last.contents=final := by
  induction p generalizing n s final with
  | give x =>
    obtain ⟨rfl,b,eq⟩ := (Stacks.Routine.atom_iff _).mp h
    simp [Action.exec] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨_,.give ..,rfl⟩
  | fail =>
    obtain ⟨_,b,eq⟩ := (Stacks.Routine.atom_iff _).mp h
    contradiction
  | read f =>
    obtain ⟨rfl,b,eq⟩ := (Stacks.Routine.atom_iff _).mp h
    simp only [Action.exec,Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨_,read_atom f s ▸ Eval.read f s,read_store f s⟩
  | write f x =>
    obtain ⟨rfl,b,eq⟩ := (Stacks.Routine.atom_iff _).mp h
    simp only [Action.exec,Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨_,rfl⟩ := eq
    cases a
    exact ⟨_,.write ..,write_store ..⟩
  | toss =>
    obtain ⟨rfl,b,eq⟩ := (Stacks.Routine.atom_iff _).mp h
    cases b <;> simp [Action.exec] at eq <;> obtain ⟨rfl,rfl⟩ := eq <;> exact ⟨_,.toss ..,rfl⟩
  | bind p f ip jf =>
    obtain ⟨u,v,x,mid,rfl,h,j⟩ := (Stacks.Routine.bind_iff ..).mp h
    obtain ⟨sm,first,rfl⟩ := ip _ h
    obtain ⟨sf,ending,eq⟩ := jf x _ j
    exact ⟨_,.bind first ending,eq⟩
  | loop body a ih =>
    have ls := (Stacks.Routine.loop_iff ..).mp h
    clear h
    generalize src : s.contents = mem at ls
    induction ls generalizing s with
    | done r =>
      rw [←src] at r
      obtain ⟨s',run,eq⟩ := ih _ s r
      exact ⟨_,.done run,eq⟩
    | more r rest tail =>
      rw [←src] at r
      obtain ⟨s',run,eq⟩ := ih _ s r
      obtain ⟨s2,j,eq2⟩ := tail s' eq
      exact ⟨_,.more run j,eq2⟩

end Cmd
end DiceReduction.BoardStack
