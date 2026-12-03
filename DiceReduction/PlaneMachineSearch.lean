import DiceReduction.PlaneMachineCode

namespace DiceReduction.Plane.Machine
open Verifier Strip

/-- First successful item, with its prefix reconstructed on the return stack. -/
def searchP {A B} (test : A → Proc (Option B)) : List A → Proc (Option (Hit A B))
  | [] => .ret none
  | a::xs => .call (fun _ => test a) fun
    | some b => .ret (some ⟨[],a,xs,b⟩)
    | none => .call (fun _ => searchP test xs) fun r =>
      .ret (r.map fun h => {h with pre := a::h.pre})

theorem eval_search {A B} {test : A → Proc (Option B)} {f : A → Option B}
    (bounded : ∀ a, ∃ t ≤ c, Eval (test a) t (f a)) (xs : List A) :
    ∃ t ≤ xs.length*(c+4), Eval (searchP test xs) t (search f xs) := by
  induction xs with
  | nil => exact ⟨0,by simp,.ret _⟩
  | cons a xs ih =>
    obtain ⟨t,ht,run⟩ := bounded a
    cases h : f a with
    | some b =>
      rw [h] at run
      refine ⟨t+0+2,by simp [Nat.succ_mul]; omega,?_⟩
      simpa [searchP,search,h] using Eval.call (p:=fun _ => test a)
        (f:=fun r => match r with
          | some b => .ret (some (Hit.mk [] a xs b))
          | none => .call (fun _ => searchP test xs) (fun r =>
              .ret (r.map fun h => {h with pre := a::h.pre}))) run (.ret _)
    | none =>
      obtain ⟨s,hs,tail⟩ := ih
      rw [h] at run
      let add := fun r : Option (Hit A B) => r.map fun h => {h with pre := a::h.pre}
      have back := Eval.call (p:=fun _ => searchP test xs) (f:=fun r => .ret (add r)) tail (.ret _)
      refine ⟨t+(s+0+2)+2,by simp [Nat.succ_mul]; omega,?_⟩
      simp only [searchP,search,h]
      exact Eval.call run back

def lookupP {A} [DecidableEq A] (a : A) (xs : List A) :=
  searchP (fun x => .ret (if x=a then some () else none)) xs

theorem eval_lookup {A} [DecidableEq A] (a : A) (xs : List A) :
    ∃ t ≤ 4*xs.length, Eval (lookupP a xs) t (lookupPin a xs) := by
  have h := eval_search (test:=fun x : A => Proc.ret (if x=a then some () else none))
    (f:=fun x => if x=a then some () else none)
    (c:=0) (fun x => ⟨0,Nat.le_refl _,.ret _⟩) xs
  simpa [lookupP,lookupPin,Nat.mul_comm] using h

def attachP {A} [DecidableEq A] (mateP : A → Proc A) (xs : List A) (ds : List (Disk A)) :=
  searchP (fun a => .call (fun _ => mateP a) (fun target => searchP
    (fun d : Disk A => lookupP target d.pins) ds)) xs

theorem arity_bound (kind : BoxKind) : arity kind ≤ 10 := by cases kind <;> decide

theorem eval_attach {A} [DecidableEq A] {m : A → A} {mateP : A → Proc A}
    (bounded : ∀ a, ∃ t ≤ M, Eval (mateP a) t (m a)) (xs : List A) (ds : List (Disk A)) :
    ∃ t ≤ xs.length*(M+44*ds.length+6), Eval (attachP mateP xs ds) t (attachment m xs ds) := by
  have sub (target : A) (d : Disk A) :
      ∃ t ≤ 40, Eval (lookupP target d.pins) t (lookupPin target d.pins) := by
    obtain ⟨t,ht,ev⟩ := eval_lookup target d.pins
    have ar := arity_bound d.kind
    rw [d.size] at ht
    exact ⟨t,by omega,ev⟩
  have ends (a : A) : ∃ t ≤ M+44*ds.length+2,
      Eval (.call (fun _ => mateP a) (fun target => searchP
        (fun d : Disk A => lookupP target d.pins) ds)) t
        (search (fun d => lookupPin (m a) d.pins) ds) := by
    obtain ⟨c,hc,ea⟩ := bounded a
    obtain ⟨d,hd,eb⟩ := eval_search (sub (m a)) ds
    refine ⟨c+d+2,?_,Eval.call ea eb⟩
    simp [Nat.mul_comm] at hd
    omega
  simpa [attachP,attachment,Nat.add_assoc] using eval_search ends xs

/-- Concrete polynomial-cost mate lookup from a pin-number table. Entries are
word-sized pin identifiers. Missing entries default to the input identifier. -/
def mateTableAux : Nat → List Nat → Nat → Proc Nat
  | _,[], fallback => .ret fallback
  | 0,a::_,_ => .ret a
  | k+1,_::xs, fallback => .tick fun _ => mateTableAux k xs fallback

theorem eval_mateAux (i : Nat) (xs : List Nat) (d : Nat) : ∃ t ≤ xs.length,
    Eval (mateTableAux i xs d) t (xs[i]?.getD d) := by
  induction xs generalizing i with
  | nil => cases i <;> exact ⟨0,Nat.le_refl _,.ret _⟩
  | cons a xs ih => cases i with
    | zero => exact ⟨0,Nat.zero_le _,.ret _⟩
    | succ i =>
      obtain ⟨t,ht,h⟩ := ih i
      exact ⟨t+1,by simp; omega,.tick h⟩

end DiceReduction.Plane.Machine
