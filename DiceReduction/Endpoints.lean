import DiceReduction.Printer
import DiceReduction.SwitchBoardEdges

namespace DiceReduction

theorem Route.no_self_edge {b : Board} {vs : List Visit} (r : Route b vs) (p : Square) :
    ¬ Uses vs p p := by
  rintro ⟨i,j,hi,hj,adj⟩
  have same := r.unique_index i j (hi.trans hj.symm)
  subst j
  unfold NeighborTime at adj
  omega

/-- A horizontally uniform square in row zero has at most one route
    neighbor. Consequently its unique visit is the first or last. -/
theorem Route.top_end {b : Board} {vs : List Visit} (r : Route b vs) {c : Nat}
    (hp : b.inside (0,c)) (uniform : UniformAt b (0,c)) :
    let t := r.time (0,c) hp
    t.val = 0 ∨ t.val+1 = vs.length := by
  dsimp only
  let t := r.time (0,c) hp
  change t.val = 0 ∨ t.val+1 = vs.length
  by_cases early : t.val = 0
  · exact Or.inl early
  by_cases late : t.val+1 = vs.length
  · exact Or.inr late
  exfalso
  have middle : InternalVisit vs (0,c) := by
    intro i hi
    have eq := r.unique_index i t (hi.trans (r.time_square _ hp).symm)
    subst i
    have bound := t.isLt
    omega
  exact r.no_self_edge (0,c) (r.vertical_of_uniform hp middle uniform).1

namespace Printer

private theorem certified_top : ∀ i : Fin 3,
    (frameDigit 0 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩).val = 1 := by decide

private theorem first_three {w : Nat} (six : 6 ≤ w) (gs : List Strip.Gate)
    {x : Nat} (hx : x < 3) :
    (render w (by omega) gs).label (0,x) = 1 := by
  rw [render_label _ _ (by omega) (by omega)]
  simp [printed, show x < 6 by omega]
  exact certified_top ⟨x,hx⟩

theorem top_uniform {w : Nat} (six : 6 ≤ w) (gs : List Strip.Gate)
    {c : Nat} (hc : c < 2) :
    UniformAt (render w (by omega) gs) (0,c) := by
  rintro ⟨y,x⟩ _ (adj | adj)
  all_goals simp [RollDir.adjacent] at adj
  all_goals obtain ⟨rfl, num⟩ := adj
  all_goals rw [first_three six gs (by omega), first_three six gs (by omega)]

/-- Every printed board with the six-column frame forces its endpoints to
    (0,0) and (0,1), without prescribing the route order or initial pose. -/
theorem other_cells_internal {w : Nat} (six : 6 ≤ w) (gs : List Strip.Gate)
    {vs : List Visit} (r : Route (render w (by omega) gs) vs)
    {p : Square} (h0 : p ≠ (0,0)) (h1 : p ≠ (0,1)) : InternalVisit vs p := by
  let b := render w (by omega) gs
  have inner (c : Nat) (hc : c < 2) : b.inside (0,c) := by
    change 0 < 13 + spanSum gs ∧ c < w
    omega
  let t0 := r.time (0,0) (inner 0 (by decide))
  let t1 := r.time (0,1) (inner 1 (by decide))
  have z : vs[t0.val].square = (0,0) := r.time_square _ _
  have o : vs[t1.val].square = (0,1) := r.time_square _ _
  have ends0 : t0.val = 0 ∨ t0.val+1 = vs.length := r.top_end _ (top_uniform six gs (by decide))
  have ends1 : t1.val = 0 ∨ t1.val+1 = vs.length := r.top_end _ (top_uniform six gs (by decide))
  have neq : t0.val ≠ t1.val := by
    intro h
    have e : t0 = t1 := Fin.ext h
    have impossible : ((0,0) : Square) = (0,1) := z.symm.trans (e ▸ o)
    contradiction
  intro t ht
  have n0 : t.val ≠ t0.val := fun h => h0 (ht.symm.trans ((Fin.ext h : t=t0) ▸ z))
  have n1 : t.val ≠ t1.val := fun h => h1 (ht.symm.trans ((Fin.ext h : t=t1) ▸ o))
  have bound := t.isLt
  omega

end Printer
end DiceReduction
