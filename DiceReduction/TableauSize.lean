import DiceReduction.TuringSAT

namespace DiceReduction.Cook

/-- Number of clause headers plus literal occurrences. -/
def volume {A : Type} (F : CNF A) := (F.map List.length).sum + F.length

@[simp] theorem volume_nil : volume ([] : CNF A)=0 := rfl

@[simp] theorem volume_cons (c : List (Lit A)) (F : CNF A) :
    volume (c::F)=c.length+1+volume F := by simp [volume]; omega

theorem volume_append (F G : CNF A) : volume (F++G)=volume F+volume G := by
  induction F with
  | nil => simp
  | cons c F ih => simp [ih,Nat.add_assoc]

private theorem every_bound (n k : Nat) (f : Fin n → CNF A) (small : ∀ i, volume (f i)≤k) :
    volume (every n f)≤n*k := by
  have bound (is : List (Fin n)) : volume (is.flatMap f)≤is.length*k := by
    induction is with
    | nil => simp
    | cons i is ih =>
      simp only [List.flatMap_cons,volume_append,List.length_cons,Nat.succ_mul]
      have := small i; omega
  simpa [every] using bound (List.finRange n)

def choiceSize (n : Nat) := n+1+n*(n*3)

theorem choice_bound (n : Nat) (name : Fin n → A) : volume (choiceRow n name)≤choiceSize n := by
  simp only [choiceRow,volume_cons,List.length_map,List.length_finRange,choiceSize]
  apply Nat.add_le_add_left
  apply every_bound; intro i
  apply every_bound; intro j
  split <;> simp [volume]

def rowSize (q a w : Nat) := choiceSize q+choiceSize w+w*choiceSize a
def stepSize (q a w : Nat) := choiceSize 2+w*(q*(a*(2*18)))+w*(w*(a*4))

theorem row_bound (q a w t : Nat) : volume (rowC q a w t)≤rowSize q a w := by
  simp only [rowC,volume_append,rowSize]
  exact Nat.add_le_add (Nat.add_le_add (choice_bound ..) (choice_bound ..))
    (every_bound _ _ _ (fun _ => choice_bound ..))

theorem step_bound (M : Turing q a) (w t : Nat) : volume (stepC M w t)≤stepSize q a w := by
  simp only [stepC,volume_append,stepSize]
  apply Nat.add_le_add (Nat.add_le_add (choice_bound ..) _) _
  · apply every_bound; intro h
    apply every_bound; intro s
    apply every_bound; intro d
    apply every_bound; intro b
    exact Nat.le_refl 18
  · apply every_bound; intro h
    apply every_bound; intro j
    apply every_bound; intro d
    unfold copyC; split <;> simp [volume,impliesVar]

private theorem sum_flat_length (xs : List B) (f : B → List A) (k : Nat)
    (bound : ∀ x,(f x).length≤k) : (xs.flatMap f).length≤xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := bound x; omega

theorem final_bound (M : Turing q a) (T : Nat) : volume (acceptC M T)≤(T+1)*q+1 := by
  simp only [acceptC,volume_cons,volume_nil,Nat.add_zero]
  apply Nat.add_le_add_right
  have estimate := sum_flat_length (List.finRange (T+1))
    (fun t => ((List.finRange q).filter M.accept).map fun s => trueLit (Atom.state (a:=a) t.val s)) q
    (fun _ => by simpa using List.length_filter_le M.accept (List.finRange q))
  simpa using estimate

def tableauSize (q a T : Nat) :=
  let w := T+1
  (4+w*2)+w*rowSize q a w+T*stepSize q a w+(w*q+1)

theorem tableau_bound (M : Turing q a) (x : List Bool) (T : Nat) :
    volume (tableau M x T)≤tableauSize q a T := by
  have init : volume (initialC M x (T+1))≤4+(T+1)*2 := by
    simp only [initialC,volume_append]
    apply Nat.add_le_add (Nat.le_refl 4) (every_bound _ _ _ (fun _ => Nat.le_refl 2))
  simp only [tableau,volume_append,tableauSize]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add init
    (every_bound _ _ _ (fun _ => row_bound ..)))
    (every_bound _ _ _ (fun _ => step_bound ..))) (final_bound ..)

theorem tableau_3sat_bound (M : Turing q a) (x : List Bool) (T : Nat) :
    (sat3 (tableau M x T)).length≤3*tableauSize q a T := by
  rw [sat3_size]
  have := tableau_bound M x T
  unfold volume at this; omega

/-- Polynomials with natural coefficients, evaluated on the bit length
    of the input. -/
inductive Polynomial
  | constant (n : Nat) | input
  | add (p q : Polynomial) | mul (p q : Polynomial)

def Polynomial.eval (n : Nat) : Polynomial → Nat
  | .constant c => c
  | .input => n
  | .add a b => eval n a + eval n b
  | .mul a b => eval n a * eval n b

/-- Standard bounded nondeterministic acceptance on a one-tape machine.
    Left-end clamping and stay moves are specified in TableauClauses. -/
structure NPRecognizer (language : List Bool → Prop) where
  states : Nat
  symbols : Nat
  machine : Turing states symbols
  clock : Polynomial
  correct : ∀ x, language x ↔ machine.acceptsBy x (clock.eval x.length)

/-- A three-literal instance of polynomial size with exactly the Boolean
    acceptance condition of the nondeterministic computation. -/
theorem np_to_skeleton {L : List Bool → Prop} (r : NPRecognizer L) (x : List Bool) :
    let time := r.clock.eval x.length
    let F := sat3 (tableau r.machine x time)
    (L x ↔ Nonempty (Plesnik.Skeleton F)) ∧ F.length ≤ 3*tableauSize r.states r.symbols time := by
  exact ⟨((r.correct x).trans (bounded_machine_iff_3sat ..)).trans
    (Plesnik.skeleton_iff_satisfiable _).symm,tableau_3sat_bound ..⟩

end DiceReduction.Cook
