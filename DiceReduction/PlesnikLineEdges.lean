import DiceReduction.PlesnikRailVertices

namespace DiceReduction.Plesnik.Station

/-- The next station may be another copy in the row or the start of its
terminal block. These statements read the actual destinations and
enabled slots of the graph constructed by append and close. -/
def afterCell {V W} (k : Nat) (i : Fin k) (inside : V) (last : W) : Line V W k :=
  if h : i.val+1<k then atCell k ⟨i.val+1,h⟩ inside else atTail k last

private theorem after_succ {V W} {k} (i : Fin k) (v : V) (w : W) :
    afterCell (k+1) i.succ v w=.inr (afterCell k i v w) := by
  by_cases h : i.val+1<k
  · simp only [afterCell,dif_pos h,dif_pos (show i.succ.val+1<k+1 by simp [h])]
    change atCell (k+1) (Fin.succ ⟨i.val+1,h⟩) v=_
    simp [atCell]
  · simp [afterCell,h,atTail]

private theorem after_zero [DecidableEq V] (a : Station V) (b : Station W) (k) :
    afterCell (k+1) 0 a.entry b.entry=.inr (line a b k).entry := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [afterCell,dif_pos (show (0 : Fin (k+1+1)).val+1<k+1+1 by simp)]
    change atCell (k+1+1) (Fin.succ (0 : Fin (k+1))) a.entry=_
    simp only [atCell,Fin.cases_succ,Fin.cases_zero,line,append]

theorem line_cell_slots [DecidableEq V] (a : Station V) (b : Station W) (k) (i : Fin k) (u s) :
    (line a b k).enabled (atCell k i u) s=a.enabled u s ∧
    (line a b k).dest (atCell k i u) s=
      if u=a.exit then afterCell k i a.entry b.entry else atCell k i (a.dest u s) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · by_cases z : u=a.exit <;> simp [atCell,line,append,z,after_zero]
    · obtain ⟨en,dst⟩ := ih j
      constructor
      · simpa only [atCell,Fin.cases_succ,line,append,Sum.elim_inr] using en
      · simp only [atCell,Fin.cases_succ,line,append,dst,after_succ]
        split <;> rfl

theorem line_tail_slots [DecidableEq V] (a : Station V) (b : Station W) (k) (u s) :
    (line a b k).enabled (atTail k u) s=b.enabled u s ∧
    (line a b k).dest (atTail k u) s=atTail k (b.dest u s) := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => exact ⟨ih.1,congrArg Sum.inr ih.2⟩

end DiceReduction.Plesnik.Station
