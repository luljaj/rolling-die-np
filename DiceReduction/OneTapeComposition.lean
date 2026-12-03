import DiceReduction.OneTapeTransducer

namespace DiceReduction.Cook

/-- Substitution of one natural-coefficient polynomial into another. -/
def Polynomial.comp (p q : Polynomial) : Polynomial :=
  match p with
  | .constant c => .constant c
  | .input => q
  | .add a b => .add (a.comp q) (b.comp q)
  | .mul a b => .mul (a.comp q) (b.comp q)

@[simp] theorem Polynomial.eval_comp (p q : Polynomial) (n : Nat) :
    (p.comp q).eval n = p.eval (q.eval n) := by
  induction p with
  | constant c => rfl
  | input => rfl
  | add a b iha ihb => simp [Polynomial.comp, Polynomial.eval, iha, ihb]
  | mul a b iha ihb => simp [Polynomial.comp, Polynomial.eval, iha, ihb]

theorem Polynomial.eval_mono (p : Polynomial) {a b : Nat} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p with
  | constant c => exact Nat.le_refl c
  | input => exact h
  | add p q ihp ihq => exact Nat.add_le_add ihp ihq
  | mul p q ihp ihq => exact Nat.mul_le_mul ihp ihq

namespace Complexity
open Tape

/-- Explicit finite enumeration of a disjoint union. -/
def listingSum {α β : Type} (l : Listing α) (r : Listing β) : Listing (α ⊕ β) :=
  ⟨l.values.map Sum.inl ++ r.values.map Sum.inr, fun s => by
    cases s with
    | inl a => simp [l.complete]
    | inr b => simp [r.complete]⟩

/-- Embed the first machine's tape alphabet into the disjoint-work sum alphabet,
sharing blank and bit symbols. -/
def liftLeft {Γ₁ Γ₂ : Type} : Letter Γ₁ → Letter (Γ₁ ⊕ Γ₂)
  | .blank => .blank
  | .bit b => .bit b
  | .work w => .work (.inl w)

/-- Embed the second machine's tape alphabet into the disjoint-work sum alphabet,
sharing blank and bit symbols. -/
def liftRight {Γ₁ Γ₂ : Type} : Letter Γ₂ → Letter (Γ₁ ⊕ Γ₂)
  | .blank => .blank
  | .bit b => .bit b
  | .work w => .work (.inr w)

/-- Project the disjoint-work sum alphabet back to the first machine's alphabet. -/
def projLeft {Γ₁ Γ₂ : Type} : Letter (Γ₁ ⊕ Γ₂) → Letter Γ₁
  | .blank => .blank
  | .bit b => .bit b
  | .work (.inl w) => .work w
  | .work (.inr _) => .blank

/-- Project the disjoint-work sum alphabet back to the second machine's alphabet. -/
def projRight {Γ₁ Γ₂ : Type} : Letter (Γ₁ ⊕ Γ₂) → Letter Γ₂
  | .blank => .blank
  | .bit b => .bit b
  | .work (.inl _) => .blank
  | .work (.inr w) => .work w

@[simp] theorem projLeft_liftLeft {Γ₁ Γ₂ : Type} (d : Letter Γ₁) :
    projLeft (Γ₂ := Γ₂) (liftLeft d) = d := by
  cases d <;> rfl

@[simp] theorem projRight_liftRight {Γ₁ Γ₂ : Type} (d : Letter Γ₂) :
    projRight (Γ₁ := Γ₁) (liftRight d) = d := by
  cases d <;> rfl

@[simp] theorem liftLeft_contents {Γ₁ Γ₂ : Type} (x : Bits) (j : Nat) :
    liftLeft (Γ₂ := Γ₂) (contents Γ₁ x j) = contents (Γ₁ ⊕ Γ₂) x j := by
  unfold contents
  cases x[j]? <;> rfl

@[simp] theorem liftRight_contents {Γ₁ Γ₂ : Type} (x : Bits) (j : Nat) :
    liftRight (Γ₁ := Γ₁) (contents Γ₂ x j) = contents (Γ₁ ⊕ Γ₂) x j := by
  unfold contents
  cases x[j]? <;> rfl

/-- Sequential composition of two one-tape devices over disjoint state sets and
disjoint work alphabets with shared blank/bit symbols. As soon as `D₁` enters a
halting state (including at time 0), control transfers directly to `D₂.initial`
with zero overhead steps. -/
def Device.seq {Q₁ Γ₁ Q₂ Γ₂ : Type} (D₁ : Device Q₁ Γ₁) (D₂ : Device Q₂ Γ₂) :
    Device (Q₁ ⊕ Q₂) (Γ₁ ⊕ Γ₂) where
  initial := if D₁.halt D₁.initial then .inr D₂.initial else .inl D₁.initial
  halt
    | .inl _ => false
    | .inr q => D₂.halt q
  transition
    | .inl q, d =>
        let (q', d', m) := D₁.transition q (projLeft d)
        (if D₁.halt q' then .inr D₂.initial else .inl q', liftLeft d', m)
    | .inr q, d =>
        let (q', d', m) := D₂.transition q (projRight d)
        (.inr q', liftRight d', m)

/-- Phase-1 snapshot embedding into the sequentially composed device. -/
def embedLeft {Q₁ Γ₁ Q₂ Γ₂ : Type} (D₁ : Device Q₁ Γ₁) (D₂ : Device Q₂ Γ₂)
    (s : Snapshot Q₁ (Letter Γ₁)) : Snapshot (Q₁ ⊕ Q₂) (Letter (Γ₁ ⊕ Γ₂)) where
  state := if D₁.halt s.state then .inr D₂.initial else .inl s.state
  head := s.head
  tape j := liftLeft (s.tape j)

/-- Phase-2 snapshot embedding into the sequentially composed device. -/
def embedRight {Q₁ Γ₁ Q₂ Γ₂ : Type} (_D₁ : Device Q₁ Γ₁) (_D₂ : Device Q₂ Γ₂)
    (s : Snapshot Q₂ (Letter Γ₂)) : Snapshot (Q₁ ⊕ Q₂) (Letter (Γ₁ ⊕ Γ₂)) where
  state := .inr s.state
  head := s.head
  tape j := liftRight (s.tape j)

theorem embedLeft_start {Q₁ Γ₁ Q₂ Γ₂ : Type} (D₁ : Device Q₁ Γ₁) (D₂ : Device Q₂ Γ₂) (x : Bits) :
    embedLeft D₁ D₂ (D₁.tape.start x) = (D₁.seq D₂).tape.start x := by
  unfold embedLeft Device.seq Device.tape Machine.start
  congr 1
  funext j
  exact liftLeft_contents x j

theorem embedLeft_handoff {Q₁ Γ₁ Q₂ Γ₂ : Type} (D₁ : Device Q₁ Γ₁) (D₂ : Device Q₂ Γ₂)
    {s : Snapshot Q₁ (Letter Γ₁)} {y : Bits}
    (hhalt : D₁.halt s.state = true) (hclean : Clean s y) :
    embedLeft D₁ D₂ s = embedRight D₁ D₂ (D₂.tape.start y) := by
  obtain ⟨hhead, htape⟩ := hclean
  unfold embedLeft embedRight Device.tape Machine.start
  simp only [hhalt, ↓reduceIte, hhead]
  congr 1
  funext j
  rw [htape, liftLeft_contents]
  exact (liftRight_contents y j).symm

theorem clean_embedRight {Q₁ Γ₁ Q₂ Γ₂ : Type} (D₁ : Device Q₁ Γ₁) (D₂ : Device Q₂ Γ₂)
    {s : Snapshot Q₂ (Letter Γ₂)} {z : Bits} (hclean : Clean s z) :
    Clean (embedRight D₁ D₂ s) z := by
  obtain ⟨hhead, htape⟩ := hclean
  refine ⟨hhead, ?_⟩
  funext j
  change liftRight (s.tape j) = contents (Γ₁ ⊕ Γ₂) z j
  rw [htape]
  exact liftRight_contents z j

theorem step_embedLeft {Q₁ Γ₁ Q₂ Γ₂ : Type} (D₁ : Device Q₁ Γ₁) (D₂ : Device Q₂ Γ₂)
    {s : Snapshot Q₁ (Letter Γ₁)} (hno : D₁.halt s.state = false) :
    (D₁.seq D₂).tape.step (embedLeft D₁ D₂ s) false = embedLeft D₁ D₂ (D₁.tape.step s false) := by
  unfold Machine.step Device.tape Device.seq embedLeft
  simp only [hno, Bool.false_eq_true, ↓reduceIte, projLeft_liftLeft]
  cases D₁.transition s.state (s.tape s.head) with
  | mk q' dm =>
    cases dm with
    | mk d' m =>
      congr 1
      funext j
      split <;> rfl

theorem step_embedRight {Q₁ Γ₁ Q₂ Γ₂ : Type} (D₁ : Device Q₁ Γ₁) (D₂ : Device Q₂ Γ₂)
    (s : Snapshot Q₂ (Letter Γ₂)) :
    (D₁.seq D₂).tape.step (embedRight D₁ D₂ s) false = embedRight D₁ D₂ (D₂.tape.step s false) := by
  unfold Machine.step Device.tape Device.seq embedRight
  simp only [projRight_liftRight]
  cases D₂.transition s.state (s.tape s.head) with
  | mk q' dm =>
    cases dm with
    | mk d' m =>
      congr 1
      funext j
      split <;> rfl

/-- Exact phase-2 simulation: once in `embedRight`, `D₁.seq D₂` simulates `D₂`
step-for-step with identical step count. -/
theorem stops_right {Q₁ Γ₁ Q₂ Γ₂ : Type} (D₁ : Device Q₁ Γ₁) {D₂ : Device Q₂ Γ₂}
    {s final : Snapshot Q₂ (Letter Γ₂)} {n : Nat}
    (r : Stops D₂ s n final) :
    Stops (D₁.seq D₂) (embedRight D₁ D₂ s) n (embedRight D₁ D₂ final) := by
  induction r with
  | @done s hhalt =>
    exact Stops.done hhalt
  | @more s k final hno _ ih =>
    have hstep := step_embedRight D₁ D₂ s
    exact Stops.more hno (by rw [hstep]; exact ih)

/-- Exact two-phase simulation from any phase-1 snapshot: if `D₁` halts cleanly
with output `y` in `n₁` steps and `D₂` halts from `y` in `n₂` steps, then
`D₁.seq D₂` halts in exactly `n₁ + n₂` steps at `embedRight D₁ D₂ final₂`. -/
theorem stops_seq_from {Q₁ Γ₁ Q₂ Γ₂ : Type} {D₁ : Device Q₁ Γ₁} {D₂ : Device Q₂ Γ₂}
    {s₁ final₁ : Snapshot Q₁ (Letter Γ₁)} {y : Bits} {final₂ : Snapshot Q₂ (Letter Γ₂)}
    {n₁ n₂ : Nat}
    (r₁ : Stops D₁ s₁ n₁ final₁) (c₁ : Clean final₁ y)
    (r₂ : Stops D₂ (D₂.tape.start y) n₂ final₂) :
    Stops (D₁.seq D₂) (embedLeft D₁ D₂ s₁) (n₁ + n₂) (embedRight D₁ D₂ final₂) := by
  induction r₁ with
  | @done s hhalt =>
    simpa [embedLeft_handoff D₁ D₂ hhalt c₁] using stops_right D₁ r₂
  | @more s k final hno _ ih =>
    have hhalt : (D₁.seq D₂).halt (embedLeft D₁ D₂ s).state = false := by
      simp [Device.seq, embedLeft, hno]
    have hstep := step_embedLeft D₁ D₂ hno
    rw [Nat.succ_add]
    exact Stops.more hhalt (by rw [hstep]; exact ih c₁)

/-- Exact two-phase simulation starting from input `x`. -/
theorem stops_seq {Q₁ Γ₁ Q₂ Γ₂ : Type} {D₁ : Device Q₁ Γ₁} {D₂ : Device Q₂ Γ₂}
    {x y : Bits} {final₁ : Snapshot Q₁ (Letter Γ₁)} {final₂ : Snapshot Q₂ (Letter Γ₂)}
    {n₁ n₂ : Nat}
    (r₁ : Stops D₁ (D₁.tape.start x) n₁ final₁) (c₁ : Clean final₁ y)
    (r₂ : Stops D₂ (D₂.tape.start y) n₂ final₂) :
    Stops (D₁.seq D₂) ((D₁.seq D₂).tape.start x) (n₁ + n₂) (embedRight D₁ D₂ final₂) := by
  rw [← embedLeft_start D₁ D₂ x]
  exact stops_seq_from r₁ c₁ r₂

/-- Exact uniqueness of the composed run's step count and final snapshot. -/
theorem stops_seq_unique {Q₁ Γ₁ Q₂ Γ₂ : Type} {D₁ : Device Q₁ Γ₁} {D₂ : Device Q₂ Γ₂}
    {x y : Bits} {final₁ : Snapshot Q₁ (Letter Γ₁)} {final₂ : Snapshot Q₂ (Letter Γ₂)}
    {n₁ n₂ k : Nat} {g : Snapshot (Q₁ ⊕ Q₂) (Letter (Γ₁ ⊕ Γ₂))}
    (r₁ : Stops D₁ (D₁.tape.start x) n₁ final₁) (c₁ : Clean final₁ y)
    (r₂ : Stops D₂ (D₂.tape.start y) n₂ final₂)
    (u : Stops (D₁.seq D₂) ((D₁.seq D₂).tape.start x) k g) :
    k = n₁ + n₂ ∧ g = embedRight D₁ D₂ final₂ :=
  u.unique (stops_seq r₁ c₁ r₂)

/-- Compiled Cook-machine execution of the sequentially composed device. -/
theorem cook_execution_seq {Q₁ Γ₁ Q₂ Γ₂ : Type}
    [DecidableEq Q₁] [DecidableEq Γ₁] [DecidableEq Q₂] [DecidableEq Γ₂]
    {D₁ : Device Q₁ Γ₁} {D₂ : Device Q₂ Γ₂}
    (qs₁ : Listing Q₁) (gs₁ : Listing Γ₁) (qs₂ : Listing Q₂) (gs₂ : Listing Γ₂)
    {x y : Bits} {final₁ : Snapshot Q₁ (Letter Γ₁)} {final₂ : Snapshot Q₂ (Letter Γ₂)}
    {n₁ n₂ : Nat} (choice : Nat → Bool)
    (r₁ : Stops D₁ (D₁.tape.start x) n₁ final₁) (c₁ : Clean final₁ y)
    (r₂ : Stops D₂ (D₂.tape.start y) n₂ final₂) :
    ((D₁.seq D₂).tape.compile (listingSum qs₁ qs₂) (letterListing (listingSum gs₁ gs₂))).execute
      x choice (n₁ + n₂) =
      (embedRight D₁ D₂ final₂).encode (listingSum qs₁ qs₂) (letterListing (listingSum gs₁ gs₂)) :=
  cook_execution (D₁.seq D₂) (listingSum qs₁ qs₂) (listingSum gs₁ gs₂) x choice
    (stops_seq r₁ c₁ r₂)

/-- Exact polynomial step bound for sequential composition:
if phase 1 runs within `p(|x|)` steps, its output has length at most `|x| + p(|x|)`,
so phase 2 runs within `q(|x| + p(|x|))` steps and the total is bounded by
`p(|x|) + q(|x| + p(|x|))`. -/
def composeClock (p q : Polynomial) : Polynomial :=
  Polynomial.add p (q.comp (Polynomial.add Polynomial.input p))

@[simp] theorem composeClock_eval (p q : Polynomial) (n : Nat) :
    (composeClock p q).eval n = p.eval n + q.eval (n + p.eval n) := by
  simp [composeClock, Polynomial.eval]

/-- Sequential composition of two polynomial-time one-tape transductions
(first `M` computing `f`, then `N` computing `g`). -/
def Transduction.seq {f g : Bits → Bits} (M : Transduction f) (N : Transduction g) :
    Transduction (fun x => g (f x)) where
  Q := M.Q ⊕ N.Q
  Γ := M.Γ ⊕ N.Γ
  states := listingSum M.states N.states
  alphabet := listingSum M.alphabet N.alphabet
  device := M.device.seq N.device
  clock := composeClock M.clock N.clock
  total x := by
    obtain ⟨n₁, hn₁, final₁, r₁, c₁⟩ := M.total x
    obtain ⟨n₂, hn₂, final₂, r₂, c₂⟩ := N.total (f x)
    refine ⟨n₁ + n₂, ?_, embedRight M.device N.device final₂,
      stops_seq r₁ c₁ r₂, clean_embedRight M.device N.device c₂⟩
    have hlen : (f x).length ≤ x.length + M.clock.eval x.length :=
      Nat.le_trans (output_length r₁ c₁) (Nat.add_le_add_left hn₁ x.length)
    have h₂ : n₂ ≤ N.clock.eval (x.length + M.clock.eval x.length) :=
      Nat.le_trans hn₂ (N.clock.eval_mono hlen)
    rw [composeClock_eval]
    exact Nat.add_le_add hn₁ h₂

/-- Functional composition of two polynomial-time one-tape transductions:
`N.comp M` computes `g ∘ f`. -/
def Transduction.comp {f g : Bits → Bits} (N : Transduction g) (M : Transduction f) :
    Transduction (g ∘ f) :=
  M.seq N

end Complexity
end DiceReduction.Cook
