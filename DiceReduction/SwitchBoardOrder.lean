import DiceSwitch.Wiring

namespace DiceReduction
open DiceSwitch

/-- In the full route, no third core cell is met between these two cells.
    Spacer visits and other non-core visits may intervene. -/
def ConsecutiveCores (position : Node → Nat) (u v : Node) : Prop :=
  let forward := fun a b => position a < position b ∧
    ∀ w, ¬ (position a < position w ∧ position w < position b)
  forward u v ∨ forward v u

private def isCoreTime (position : Node → Nat) (n : Nat) : Bool :=
  (List.ofFn fun l : Layer => (List.ofFn fun i : Cell => position (l,i))).flatten.contains n

private theorem isCoreTime_iff (position : Node → Nat) (n : Nat) :
    isCoreTime position n = true ↔ ∃ v, position v = n := by
  simp only [isCoreTime, List.contains_iff_mem, List.mem_flatten, List.mem_ofFn]
  constructor
  · rintro ⟨line, ⟨l, rfl⟩, h⟩
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
    exact ⟨(l,i), hi⟩
  · rintro ⟨⟨l,i⟩,rfl⟩
    exact ⟨_, ⟨l,rfl⟩, List.mem_ofFn.mpr ⟨i,rfl⟩⟩

def prefixCount (test : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => prefixCount test k + (if test k then 1 else 0)

private theorem count_mono (test : Nat → Bool) {a b : Nat} (h : a ≤ b) :
    prefixCount test a ≤ prefixCount test b := by
  induction b with
  | zero => have := Nat.eq_zero_of_le_zero h; subst a; exact Nat.le_refl _
  | succ k ih =>
    by_cases eq : a = k+1
    · subst a; exact Nat.le_refl _
    · have small := ih (by omega)
      simp only [prefixCount]
      omega

private theorem count_strict (test : Nat → Bool) {a b : Nat} (lt : a < b) (ha : test a = true) :
    prefixCount test a < prefixCount test b := by
  have h := count_mono test (a := a+1) (b := b) (by omega)
  simpa [prefixCount, ha] using h

private theorem count_gap (test : Nat → Bool) {a b : Nat} (lt : a < b) (ha : test a = true)
    (empty : ∀ k, a < k → k < b → test k = false) :
    prefixCount test a + 1 = prefixCount test b := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases eq : a = k
    · subst k; simp [prefixCount, ha]
    · have hk : a < k := by omega
      have step := ih hk (fun j hj h => empty j hj (by omega))
      simpa [prefixCount, empty k hk (by omega)] using step

/-- Contract the actual time indices of a spanning board route by discarding
    visits outside the forty cells. Edge adjacency for this order follows
    from a gap-free interval with respect to core visits. -/
def compressRoute (position : Node → Nat)
    (unique : ∀ {a b}, position a = position b → a = b) (m : Mates)
    (matching : ∀ v, ConsecutiveCores position (matched m v) v)
    (spacer : ∀ v, hasSeam v = true → ConsecutiveCores position (across v) v) :
    RouteOrder m := by
  let test := isCoreTime position
  let rank := fun v => prefixCount test (position v)
  have seen (v : Node) : test (position v) = true :=
    (isCoreTime_iff _ _).mpr ⟨v,rfl⟩
  have adjacent (u v : Node) (h : ConsecutiveCores position u v) : NextOn rank u v := by
    have forward (a b : Node) (lt : position a < position b)
        (empty : ∀ w, ¬ (position a < position w ∧ position w < position b)) :
        rank a + 1 = rank b := by
      apply count_gap test lt (seen a)
      intro k lo hi
      cases e : test k with
      | false => rfl
      | true =>
        obtain ⟨w,rfl⟩ := (isCoreTime_iff _ _).mp e
        exact (empty w ⟨lo,hi⟩).elim
    rcases h with ⟨lt,empty⟩ | ⟨lt,empty⟩
    · exact Or.inl (forward u v lt empty)
    · exact Or.inr (forward v u lt empty)
  refine ⟨rank, ?_, (fun v => adjacent _ _ (matching v)), (fun v h => adjacent _ _ (spacer v h))⟩
  intro a b eq
  apply unique
  rcases Nat.lt_trichotomy (position a) (position b) with lt | eq' | gt
  · exact (Nat.ne_of_lt (count_strict test lt (seen a)) eq).elim
  · exact eq'
  · exact (Nat.ne_of_lt (count_strict test gt (seen b)) eq.symm).elim

end DiceReduction
