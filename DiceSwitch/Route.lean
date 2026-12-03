import Std

namespace DiceSwitch

/-- Record each cell's unique position along a route. If every cell of a
    nonempty set uses two distinct route neighbors inside the set, the route
    cannot be a simple path: its earliest visit to the set has at most one
    later neighbor. Works even for an infinite ambient type of cells. -/
theorem simple_path_excludes_closed_component {α : Type} (index : α → Nat)
    (unique : ∀ {a b}, index a = index b → a = b)
    (inside : α → Prop)
    (closed : ∀ c, inside c → ∃ a b, inside a ∧ inside b ∧ a ≠ b ∧
      (index a + 1 = index c ∨ index c + 1 = index a) ∧
      (index b + 1 = index c ∨ index c + 1 = index b)) :
    ∀ c, ¬inside c := by
  have emptyAt : ∀ n c, index c = n → inside c → False := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n earlier =>
      intro c hc hcInside
      obtain ⟨a, b, ha, hb, distinct, stepA, stepB⟩ := closed c hcInside
      rcases stepA with beforeA | afterA
      · exact earlier (index a) (by omega) a rfl ha
      rcases stepB with beforeB | afterB
      · exact earlier (index b) (by omega) b rfl hb
      exact distinct (unique (afterA.symm.trans afterB))
  intro c
  exact emptyAt (index c) c rfl

end DiceSwitch
