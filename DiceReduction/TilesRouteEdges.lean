import DiceReduction.SwitchBoardEdges
import DiceReduction.Tiles

namespace DiceReduction.Tiles
open DiceSwitch

def dir : Dir → RollDir := fun d => match d.val with
  | 0 => .north | 1 => .east | 2 => .south | _ => .west

theorem dir_injective : ∀ d e : Dir, dir d = dir e → d = e := by decide

theorem roll_eq : ∀ (d : Dir) (s : Rotation), (dir d).roll (pose s) = roll d (pose s) := by decide

theorem sameDirection {d e : RollDir} {p q : Square}
    (h : d.adjacent p q) (k : e.adjacent p q) : d = e := by
  obtain ⟨y,x⟩ := p
  obtain ⟨z,u⟩ := q
  cases d <;> cases e <;> simp [RollDir.adjacent] at * <;> omega

theorem sameTarget {d : RollDir} {p q q' : Square}
    (h : d.adjacent p q) (k : d.adjacent p q') : q = q' := by
  obtain ⟨y,x⟩ := p
  obtain ⟨z,u⟩ := q
  obtain ⟨v,t⟩ := q'
  cases d <;> simp [RollDir.adjacent] at * <;> omega

theorem realDir {b : Board} {vs : List Visit} (r : Route b vs) {i j : Fin vs.length}
    (h : NeighborTime i j) : ∃ d : Dir, StepIn (dir d) vs[i.val] vs[j.val] := by
  rcases r.step_neighbor h with n | e | s | w
  · exact ⟨0,n⟩
  · exact ⟨1,e⟩
  · exact ⟨2,s⟩
  · exact ⟨3,w⟩

theorem pairOfDistinct (a b : Dir) (h : a ≠ b) : ∃ m : Pair,
    ∀ d : Dir, uses m d = true ↔ d = a ∨ d = b := by
  have test : ∀ a b : Dir, a ≠ b → (List.finRange 6).any
    (fun m => decide (∀ d : Dir, uses m d = true ↔ d = a ∨ d = b)) = true := by decide
  obtain ⟨m, _, hm⟩ := List.any_eq_true.mp (test a b h)
  exact ⟨m, of_decide_eq_true hm⟩

def actualDirection (vs : List Visit) (i : Fin vs.length) (d : Dir) : Prop :=
  ∃ j : Fin vs.length, NeighborTime i j ∧ (dir d).adjacent vs[i.val].square vs[j.val].square

theorem actual_iff_used {b : Board} {vs : List Visit} (r : Route b vs)
    {i : Fin vs.length} {d : Dir} {p q : Square} (hp : vs[i.val].square = p)
    (adj : (dir d).adjacent p q) : actualDirection vs i d ↔ Uses vs p q := by
  constructor
  · rintro ⟨j,h,side⟩
    rw [hp] at side
    exact ⟨i,j,hp,sameTarget side adj,h⟩
  · rintro ⟨i',j,hi,hj,h⟩
    have eq := r.unique_index i' i (hi.trans hp.symm)
    subst i'
    exact ⟨j,h,by simpa [hp,hj] using adj⟩

def isEnd {n : Nat} (i : Fin n) : Prop := i.val = 0 ∨ i.val + 1 = n

/-- Every interior visit has two actual directions. Each endpoint at the top
    of the board has one actual direction and a formal north half-edge. -/
theorem pairAtVisit {b : Board} {vs : List Visit} (r : Route b vs) (i : Fin vs.length)
    (long : 2 ≤ vs.length) (top : isEnd i → vs[i.val].square.1 = 0) :
    ∃ m : Pair, ∀ d, uses m d = true ↔ (isEnd i ∧ d = 0) ∨ actualDirection vs i d := by
  have bound := i.isLt
  by_cases last : isEnd i
  · have one : ∃ j : Fin vs.length, NeighborTime i j ∧
        ∀ k : Fin vs.length, NeighborTime i k → k = j := by
      rcases last with first | last
      · refine ⟨⟨1,by omega⟩, Or.inl (by dsimp; omega), ?_⟩
        intro k hk
        apply Fin.ext
        rcases hk with h | h <;> dsimp <;> omega
      · refine ⟨⟨i.val-1,by omega⟩, Or.inr (by dsimp; omega), ?_⟩
        intro k hk
        apply Fin.ext
        have := k.isLt
        rcases hk with h | h <;> dsimp <;> omega
    obtain ⟨j,step,only⟩ := one
    obtain ⟨e,he⟩ := realDir r step
    have diff : (0 : Dir) ≠ e := by
      rintro rfl
      have no : vs[i.val].square.1 = vs[j.val].square.1 + 1 := he.1.1
      have := top last
      omega
    obtain ⟨m,hm⟩ := pairOfDistinct 0 e diff
    refine ⟨m,fun d => (hm d).trans ?_⟩
    constructor
    · rintro (hz | rfl)
      · exact Or.inl ⟨last,hz⟩
      · exact Or.inr ⟨j,step,he.1⟩
    · rintro (⟨_,hz⟩ | ⟨k,hk,hdir⟩)
      · exact Or.inl hz
      · subst_vars
        have eq := only k hk
        subst k
        exact Or.inr (dir_injective _ _ (sameDirection hdir he.1))
  · have hl : 0 < i.val := by unfold isEnd at last; omega
    have hr : i.val+1 < vs.length := by unfold isEnd at last; omega
    let j : Fin vs.length := ⟨i.val-1,by omega⟩
    let k : Fin vs.length := ⟨i.val+1,hr⟩
    have sj : NeighborTime i j := Or.inr (by dsimp [j]; omega)
    have sk : NeighborTime i k := Or.inl rfl
    obtain ⟨a,ha⟩ := realDir r sj
    obtain ⟨b',hb⟩ := realDir r sk
    have diff : a ≠ b' := by
      rintro rfl
      have eq := r.unique_index j k (sameTarget ha.1 hb.1)
      have := congrArg Fin.val eq
      simp [j,k] at this
      omega
    obtain ⟨m,hm⟩ := pairOfDistinct a b' diff
    refine ⟨m,fun d => (hm d).trans ?_⟩
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr ⟨j,sj,ha.1⟩
      · exact Or.inr ⟨k,sk,hb.1⟩
    · rintro (⟨h,_⟩ | ⟨v,hv,dv⟩)
      · exact (last h).elim
      · rcases hv with right | left
        · have eq : v = k := Fin.ext right.symm
          subst v
          exact Or.inr (dir_injective _ _ (sameDirection dv hb.1))
        · have eq : v = j := Fin.ext (by dsimp [j]; omega)
          subst v
          exact Or.inl (dir_injective _ _ (sameDirection dv ha.1))

end DiceReduction.Tiles
