import DiceReduction.TapeFinite

namespace DiceReduction.Cook.Complexity
open Tape

abbrev Bits := List Bool
abbrev Language := Bits → Prop

/-- Input and output symbols shared by all transducers. Each individual
machine also has its own finite scratch alphabet. -/
inductive Letter (Γ : Type)
  | blank | bit (b : Bool) | work (w : Γ)
deriving DecidableEq

def letterListing (gs : Listing Γ) : Listing (Letter Γ) :=
  ⟨[.blank,.bit false,.bit true]++gs.values.map Letter.work, fun d => by
    cases d with
    | blank => simp
    | bit b => cases b <;> simp
    | work g => simp [gs.complete]⟩

/-- One deterministic read/write/move per transition, on the same clamped
semi-infinite tape as Cook.Turing. Finite control and tape alphabets are
supplied by the Transduction record below. -/
structure Device (Q Γ : Type) where
  initial : Q
  halt : Q → Bool
  transition : Q → Letter Γ → Q × Letter Γ × Motion

def Device.tape (D : Device Q Γ) : Machine Q (Letter Γ) where
  initial := D.initial
  accept := D.halt
  blank := .blank
  inputSymbol := .bit
  transition q d _ := D.transition q d

def contents (Γ : Type) (x : Bits) (j : Nat) : Letter Γ := (x[j]?.map Letter.bit).getD .blank

def Clean (s : Snapshot Q (Letter Γ)) (x : Bits) : Prop :=
  s.head=0 ∧ s.tape=contents Γ x

/-- Exact first-halting execution. Its premises are actual tape transitions,
and intermediate states have not yet halted. -/
inductive Stops (D : Device Q Γ) : Snapshot Q (Letter Γ) → Nat → Snapshot Q (Letter Γ) → Prop
  | done {s} : D.halt s.state=true → Stops D s 0 s
  | more {s n final} : D.halt s.state=false → Stops D (D.tape.step s false) n final →
      Stops D s (n+1) final

theorem Stops.unique {D : Device Q Γ} (r : Stops D s n f) (u : Stops D s k g) :
    n=k ∧ f=g := by
  induction r generalizing k with
  | done yes => cases u with
    | done => exact ⟨rfl,rfl⟩
    | more no => simp [yes] at no
  | more no _ ih => cases u with
    | done yes => simp [yes] at no
    | more _ tail => obtain ⟨rfl,rfl⟩ := ih tail; exact ⟨rfl,rfl⟩

theorem Stops.halted {D : Device Q Γ} (r : Stops D s n f) : D.halt f.state=true := by
  induction r with
  | done e => exact e
  | more _ _ ih => exact ih

/-- Actual Cook machine reached by this trace, with either choice bit at
every tick giving the same read/write/move instruction. -/
private def travel (M : Machine Q Γ) : Snapshot Q Γ → Nat → Snapshot Q Γ
  | s,0 => s
  | s,n+1 => travel M (M.step s false) n

private theorem travel_step (D : Device Q Γ) (s : Snapshot Q (Letter Γ)) (n : Nat) :
    travel D.tape (D.tape.step s false) n=D.tape.step (travel D.tape s n) false := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih _

private theorem travel_exec (D : Device Q Γ) (x : Bits) (b : Nat → Bool) (n : Nat) :
    D.tape.execute x b n=travel D.tape (D.tape.start x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change D.tape.step (D.tape.execute x b n) (b n)=travel D.tape (D.tape.step (D.tape.start x) false) n
    rw [ih,travel_step]
    rfl

private theorem Stops.travel {D : Device Q Γ} (r : Stops D s n f) : travel D.tape s n=f := by
  induction r with
  | done => rfl
  | more _ _ ih => exact ih

theorem cook_execution [DecidableEq Q] [DecidableEq Γ] (D : Device Q Γ) (qs : Listing Q) (gs : Listing Γ)
    (x : Bits) (choice : Nat → Bool) (r : Stops D (D.tape.start x) n f) :
    (D.tape.compile qs (letterListing gs)).execute x choice n=f.encode qs (letterListing gs) := by
  rw [compile_execute,travel_exec,r.travel]

private theorem head_room (D : Device Q Γ) (s : Snapshot Q (Letter Γ)) :
    (D.tape.step s false).head ≤ s.head+1 := by
  change ((D.transition s.state (s.tape s.head)).2.2.move s.head) ≤ s.head+1
  cases (D.transition s.state (s.tape s.head)).2.2 <;> simp [Motion.move] <;> omega

private theorem Stops.untouched {D : Device Q Γ} (r : Stops D s n f) {i : Nat} (far : s.head+n≤i) :
    f.tape i=s.tape i := by
  induction r with
  | done => rfl
  | @more s n final _ _ ih =>
    have head := head_room D s
    rw [ih (by omega)]
    change (if i=s.head then _ else s.tape i)=s.tape i
    simp [show i≠s.head by omega]

theorem output_length {D : Device Q Γ} {x y : Bits} (r : Stops D (D.tape.start x) n f)
    (output : Clean f y) : y.length ≤ x.length+n := by
  by_cases le : y.length≤x.length+n
  · exact le
  · let i := x.length+n
    have prev := r.untouched (i:=i) (by change 0+n≤x.length+n; omega)
    have blank : contents Γ x i=.blank := by simp [contents,List.getElem?_eq_none_iff.mpr (show x.length≤i by dsimp [i]; omega)]
    have yi : i<y.length := by dsimp [i]; omega
    change f.tape i=contents Γ x i at prev
    rw [output.2,blank] at prev
    simp [contents,List.getElem?_eq_getElem yi] at prev

/-- A total bit function computed by a concrete finite-alphabet, one-tape
machine within a natural-coefficient polynomial. Output occupies cells
0,...,|f(x)|-1, the tape after it is blank, and the head has returned to 0. -/
structure Transduction (f : Bits → Bits) where
  Q : Type
  Γ : Type
  states : Listing Q
  alphabet : Listing Γ
  device : Device Q Γ
  clock : Polynomial
  total : ∀ x, ∃ n ≤ clock.eval x.length, ∃ final,
    Stops device (device.tape.start x) n final ∧ Clean final (f x)

theorem Transduction.size {f : Bits → Bits} (M : Transduction f) (x : Bits) :
    (f x).length≤x.length+M.clock.eval x.length := by
  obtain ⟨_,ht,_,r,o⟩ := M.total x
  exact Nat.le_trans (output_length r o) (Nat.add_le_add_left ht _)

end DiceReduction.Cook.Complexity
