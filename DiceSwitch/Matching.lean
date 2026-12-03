import DiceSwitch.Physical

namespace DiceSwitch

/-- The collar consumes one edge at each of the ten cells. Choosing the
    other edge therefore amounts to a roll-compatible reciprocal partner. -/
structure CoreCover (start : Fin 24) where
  mate : Cell → Cell
  legal : ∀ i, compatible (pose start) i (mate i) = true
  reciprocal : ∀ i, mate (mate i) = i

/-- false uses the rung at column zero, true the rung at column four. -/
def modeMate (rightRung : Bool) (i : Cell) : Cell :=
  if (i.val % 2 == 0) == rightRung then next i else prev i

private theorem prev_next : ∀ i : Cell, prev (next i) = i := by decide
private theorem neighbors_differ : ∀ i : Cell, next i ≠ prev i := by decide

private theorem mode_propagates : ∀ (b : Bool) (i : Cell),
    modeMate b (next i) = (if modeMate b i = next i then prev (next i) else next (next i)) := by
  decide

private theorem cover_propagates {s : Fin 24} (c : CoreCover s) (i : Cell) :
    c.mate (next i) = (if c.mate i = next i then prev (next i) else next (next i)) := by
  split <;> rename_i h
  · rw [← h, c.reciprocal, h, prev_next]
  · rcases (compatible_iff_perimeter _ _ _).mp (c.legal (next i)) with a | a
    · exact a
    · rw [prev_next] at a
      have z := c.reciprocal (next i)
      rw [a] at z
      exact (h z).elim

private def advance : Nat → Cell
  | 0 => 0
  | n + 1 => next (advance n)

private theorem advance_covers : ∀ i : Cell, advance i.val = i := by decide

/-- Classification of every reciprocal, legal choice, not just a count of
    two examples. Once the mate of cell zero is fixed, the next vertex's
    choice is forced, all the way around the perimeter. -/
theorem core_classification {s : Fin 24} (c : CoreCover s) :
    ∃ b : Bool, c.mate = modeMate b := by
  let b := decide (c.mate 0 = next 0)
  have initial : c.mate 0 = modeMate b 0 := by
    rcases (compatible_iff_perimeter _ _ _).mp (c.legal 0) with h | h
    · simp [b, h, modeMate]
    · have hne : prev (0 : Cell) ≠ next 0 := (neighbors_differ 0).symm
      simp [b, h, hne, modeMate]
  have along (n : Nat) : c.mate (advance n) = modeMate b (advance n) := by
    induction n with
    | zero => exact initial
    | succ n ih =>
      change c.mate (next (advance n)) = modeMate b (next (advance n))
      rw [cover_propagates, mode_propagates, ih]
  exact ⟨b, funext (fun i => (advance_covers i) ▸ along i.val)⟩

/-- Both alternating perimeter matchings are physically attainable at a core. -/
def realizeCore (s : Fin 24) (b : Bool) : CoreCover s where
  mate := modeMate b
  legal := (by decide : ∀ (s : Fin 24) (b : Bool) (i : Cell),
    compatible (pose s) i (modeMate b i) = true) s b
  reciprocal := (by decide : ∀ (b : Bool) (i : Cell),
    modeMate b (modeMate b i) = i) b

end DiceSwitch
