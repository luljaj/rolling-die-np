import DiceReduction.StripSupport

namespace DiceReduction.StrandCounts

/-- Close the bottom with k adjacent caps. Each cap sums its color. -/
def close : Nat → State → Nat
  | 0, f => f []
  | k+1, f => close k (fun xs => f (false::false::xs)) +
                close k (fun xs => f (true::true::xs))

def oddGates (k : Nat) : List Nat := (List.range k).map fun j => 2*j+1

theorem rigid_list_before_cup (ids : List Nat) (a : Nat) (f : State)
    (fit : ∀ i ∈ ids, i+2 ≤ a) :
    runRigid ids (atLane a cup f) = atLane a cup (runRigid ids f) := by
  induction ids generalizing f with
  | nil => rfl
  | cons i ids ih =>
    change runRigid ids (atLane i rigid (atLane a cup f)) = atLane a cup (runRigid ids _)
    rw [rigid_before_cup (fit i (by simp))]
    exact ih _ (fun j hj => fit j (by simp [hj]))

theorem runRigid_support (ids : List Nat) (n : Nat) (f : State) (h : AtLeast (n+2) f) :
    AtLeast (n+2) (runRigid ids f) := by
  induction ids generalizing f with
  | nil => exact h
  | cons i ids ih => exact ih _ (rigid_support i h)

/-- On the final four lanes, the new cup joins the two adjacent caps into
    a single cap on the last two old lanes. The same holds with any number
    of already paired lanes to the left. -/
theorem close_last_cup (k : Nat) (f : State) :
    close (k+2) (atLane (2*k+1) cup f) = close (k+1) f := by
  induction k generalizing f with
  | zero => simp [close,atLane,onRight,cup]
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega]
    change close (k+2) (atLane (2*k+1) cup (fun z => f (false::false::z))) +
           close (k+2) (atLane (2*k+1) cup (fun z => f (true::true::z))) = _
    rw [ih,ih]
    rfl

/-- The odd-indexed final gates route the last two active strands through
    the entire bank. The final coloring count equals the ordinary final
    abstract cap, for all possible states at the cut. -/
theorem bottom_closure (k : Nat) (f : State) (live : AtLeast 2 f) :
    close (k+1) (runRigid (oddGates k) (bank 2 k f)) = cap f [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have move := bank_rightmost 2 k f
    have oldFits : ∀ i ∈ oddGates k, i+2 ≤ 2+2*k := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      have _ := List.mem_range.mp hj
      omega
    have supported : AtLeast (2*k+2) (runRigid (oddGates k) (bank 2 k f)) :=
      runRigid_support _ _ _ (by simpa only [Nat.add_comm 2 (2*k)] using bank_support 2 k live)
    have last : oddGates (k+1) = oddGates k ++ [2*k+1] := by
      simp [oddGates,List.range_succ]
    rw [last,move]
    simp only [runRigid,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change close (k+2) (atLane (2*k+1) rigid
      (runRigid (oddGates k) (atLane (2+2*k) cup (bank 2 k f)))) = _
    rw [rigid_list_before_cup _ _ _ oldFits, show 2+2*k=(2*k+1)+1 by omega,
      slide_left_global _ supported,close_last_cup,ih]

end DiceReduction.StrandCounts
