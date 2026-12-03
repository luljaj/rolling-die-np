import DiceReduction.VerifierMachine
import DiceReduction.PlaneEmit

namespace DiceReduction.Plane.Machine
open Verifier

/-- Procedures with explicit delayed clock ticks and a real continuation stack.
The procedure bodies below only use word operations and bounded pointer reads
between delays. A call pushes a return address, a return pops it. -/
inductive Proc : Type → Type 1 where
  | ret {α} (value : α) : Proc α
  | tick {α} (next : Unit → Proc α) : Proc α
  | call {α β} (body : Unit → Proc β) (cont : β → Proc α) : Proc α

inductive Stack : Type → Type → Type 1 where
  | nil : Stack α α
  | cons (cont : β → Proc γ) (outer : Stack γ α) : Stack β α

inductive Config (α : Type) : Type 1 where
  | run {β} (code : Proc β) (stack : Stack β α)

def step {α} : Config α → Sum α (Config α)
  | .run (.ret a) .nil => .inl a
  | .run (.ret a) (.cons k st) => .inr (.run (k a) st)
  | .run (.tick next) st => .inr (.run (next ()) st)
  | .run (.call body cont) st => .inr (.run (body ()) (.cons cont st))

/-- Clocks before the final top-level return; one call and one pop cost two. -/
inductive Eval : Proc α → Nat → α → Prop where
  | ret (a : α) : Eval (.ret a) 0 a
  | tick {p : Unit → Proc α} : Eval (p ()) n a → Eval (.tick p) (n+1) a
  | call {p : Unit → Proc β} {f : β → Proc α} :
      Eval (p ()) n b → Eval (f b) m a → Eval (.call p f) (n+m+2) a

private theorem Eval.resume {α β : Type} {p : Proc α} {a : α} {b : β}
    (e : Eval p n a) (st : Stack α β)
    (later : Executes step (.run (.ret a) st) m b) :
    Executes step (.run p st) (n+m) b := by
  induction e generalizing β m with
  | ret => simpa using later
  | tick _ ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (Executes.more (step:=step) (s:=.run (.tick _) st) rfl (ih st later))
  | @call _ _ k v j a body cont _ _ ih₁ ih₂ =>
    have tail := ih₂ st later
    have pop := Executes.more (step:=step) (s:=.run (.ret v) (.cons cont st)) rfl tail
    have sub := ih₁ (.cons cont st) pop
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (Executes.more (step:=step) (s:=.run (.call body cont) st) rfl sub)

theorem Eval.exec (e : Eval p n a) : Executes step (.run p .nil) (n+1) a :=
  e.resume .nil (.done rfl)

def revOnto {A} : List A → List A → Proc (List A)
  | [], dst => .ret dst
  | a::xs, dst => .tick fun _ => revOnto xs (a::dst)

theorem eval_rev {A} (xs dst : List A) : Eval (revOnto xs dst) xs.length (xs.reverse++dst) := by
  induction xs generalizing dst with
  | nil => exact .ret _
  | cons a xs ih => exact .tick (by simpa using ih (a::dst))

def appendP {A} : List A → List A → Proc (List A)
  | [], dst => .ret dst
  | a::xs, dst => .call (fun _ => appendP xs dst) (fun ys => .ret (a::ys))

theorem eval_append {A} (xs ys : List A) : Eval (appendP xs ys) (2*xs.length) (xs++ys) := by
  induction xs with
  | nil => exact .ret _
  | cons a xs ih => simpa [Nat.mul_add] using (Eval.call (p:=fun _ => appendP xs ys)
      (f:=fun zs => .ret (a::zs)) ih (.ret _))

def lenP {A} : List A → Nat → Proc Nat
  | [], n => .ret n
  | _::xs,n => .tick fun _ => lenP xs (n+1)

theorem eval_len {A} (xs : List A) (n : Nat) : Eval (lenP xs n) xs.length (n+xs.length) := by
  induction xs generalizing n with
  | nil => exact .ret _
  | cons a xs ih => exact .tick (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (n+1))

end DiceReduction.Plane.Machine
