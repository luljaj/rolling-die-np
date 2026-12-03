import DiceReduction.PlaneCaps
import DiceReduction.StrandCounts

namespace DiceReduction.Plane
open StrandCounts

/-- Indicator state for an entirely specified cut coloring. -/
def delta (word : List Bool) : State := fun sample => if sample = word then 1 else 0

def runCaps (positions : List Nat) (f : State) : State :=
  positions.foldl (fun g i => atLane i cap g) f

private theorem cap_zero (i : Nat) : atLane i cap (fun _ => 0) = fun _ => 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext xs
    cases xs with | nil => rfl | cons x xs => exact congrFun ih xs

private theorem runCaps_zero (p : List Nat) : runCaps p (fun _ => 0) = fun _ => 0 := by
  induction p with
  | nil => rfl
  | cons i p ih => simpa [runCaps,cap_zero] using ih

theorem cap_delta (pre rest : List Bool) (a b : Bool) :
    atLane pre.length cap (delta (pre ++ a::b::rest)) =
      if a = b then delta (pre++rest) else fun _ => 0 := by
  induction pre with
  | nil =>
    funext t
    cases a <;> cases b <;> simp [atLane,cap,delta]
  | cons x pre ih =>
    funext t
    cases t with
    | nil =>
      cases a <;> cases b <;> rfl
    | cons y t =>
      by_cases he : x = y
      · subst y
        by_cases hab : a = b <;> simpa [atLane,onRight,delta,hab] using congrFun ih t
      · have hne : y ≠ x := Ne.symm he
        by_cases hab : a = b <;> simp [atLane,onRight,delta,hne,hab,cap_zero]

/-- The state test for a specified coloring on this residual boundary. -/
def chordColors {A} (m : A → A) (c : A → Bool) (xs : List A) :=
  xs.all (fun x => c x == c (m x))

theorem capPlan_delta {A m off xs p} (plan : @CapPlan A m off xs p)
    (c : A → Bool) (inverse : ∀ x ∈ xs, m (m x) = x) (pre rest : List Bool)
    (position : pre.length = off) :
    runCaps p (delta (pre ++ xs.map c ++ rest)) =
      if chordColors m c xs then delta (pre++rest) else fun _ => 0 := by
  induction plan generalizing pre rest with
  | empty o => simp [runCaps,chordColors]
  | @nested a xs ys o p q _ _ il ir =>
    subst o
    have xi (x) (hx : x ∈ xs) := inverse x (by simp [hx])
    have yi (x) (hx : x ∈ ys) := inverse x (by simp [hx])
    have ai := inverse a (by simp)
    let extend := pre ++ [c a]
    let suffix := c (m a) :: (ys.map c ++ rest)
    have first := il xi extend suffix (by simp [extend])
    have second := ir yi pre rest rfl
    have start : pre ++ (a :: (xs ++ m a :: ys)).map c ++ rest =
        extend ++ xs.map c ++ suffix := by simp [extend,suffix,List.append_assoc]
    have middle : extend ++ suffix = pre ++ c a :: c (m a) :: (ys.map c ++ rest) := by
      simp [extend,suffix,List.append_assoc]
    rw [start]
    rw [show ∀ f, runCaps (p ++ pre.length :: q) f = runCaps q (atLane pre.length cap (runCaps p f)) by intro f; simp [runCaps,List.foldl_append]]
    rw [first]
    have factored : chordColors m c (a :: (xs ++ m a :: ys)) =
        ((c a == c (m a)) && chordColors m c xs && chordColors m c ys) := by
      simp only [chordColors,List.all_cons,List.all_append,ai]
      cases c a <;> cases c (m a) <;> simp
    rw [factored]
    cases hx : chordColors m c xs <;> cases hy : chordColors m c ys <;>
      by_cases ha : c a = c (m a) <;> simp [middle,cap_zero,runCaps_zero,cap_delta,ha,second,hy]
    all_goals simpa [List.append_assoc,hy] using second

end DiceReduction.Plane