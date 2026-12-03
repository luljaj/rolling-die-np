import DiceReduction.BoardStackCursor

namespace DiceReduction.BoardStack

def linear (b : Board) (q : Square) := q.1*b.width+q.2
def atIndex (b : Board) (i : Nat) : Square := (i/b.width,i%b.width)

theorem linear_in (b : Board) {q : Square} (h : b.inside q) : linear b q<b.digits.length := by
  rw [b.size_eq]
  calc
    _ < q.1*b.width+b.width := Nat.add_lt_add_left h.2 _
    _ = (q.1+1)*b.width := (Nat.succ_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ h.1

theorem index_in (b : Board) {i : Nat} (h : i<b.digits.length) : b.inside (atIndex b i) := by
  rw [b.size_eq] at h
  exact ⟨(Nat.div_lt_iff_lt_mul b.width_pos).mpr h,Nat.mod_lt _ b.width_pos⟩

theorem linear_at (b : Board) (i : Nat) : linear b (atIndex b i)=i := by
  simpa [linear,atIndex,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div i b.width

theorem at_linear (b : Board) {q : Square} (h : b.inside q) : atIndex b (linear b q)=q := by
  apply Prod.ext
  · change (q.1*b.width+q.2)/b.width=q.1
    rw [Nat.mul_comm q.1 b.width,Nat.mul_add_div b.width_pos,Nat.div_eq_of_lt h.2,Nat.add_zero]
  · change (q.1*b.width+q.2)%b.width=q.2
    rw [Nat.mul_comm q.1 b.width,Nat.mul_add_mod,Nat.mod_eq_of_lt h.2]

theorem linear_inj (b : Board) {p q : Square} (a : b.inside p) (c : b.inside q) :
    linear b p=linear b q ↔ p=q := ⟨fun e => (at_linear b a).symm.trans ((congrArg (atIndex b) e).trans (at_linear b c)),by rintro rfl; rfl⟩

private theorem flat_at {A B} (f : List A → List B) (g : List (List A)) (w : Nat)
    (sizes : ∀ row∈g, (f row).length=w) (y x : Nat) (hy : y<g.length) (hx : x<w) :
    (g.flatMap f)[y*w+x]? = (f g[y])[x]? := by
  induction g generalizing y with
  | nil => simp at hy
  | cons row rs ih =>
    have sz := sizes row List.mem_cons_self
    cases y with
    | zero => simp [List.flatMap_cons,List.getElem?_append,sz,hx]
    | succ y =>
      have tail := ih (fun r h => sizes r (List.mem_cons_of_mem _ h)) y (by simpa using hy)
      simp only [List.flatMap_cons,Nat.succ_mul,List.getElem_cons_succ,List.getElem?_append,sz]
      have notlt : ¬ y*w+w+x<w := by omega
      simp [notlt,show y*w+w+x-w=y*w+x by omega,tail]

private theorem cell_at (first : Bool) (xs : List Digit) (x : Nat) (lo : x<xs.length) :
    (cells first xs)[x]? = some ⟨first && decide (x=0),decide (x+1=xs.length),xs[x]⟩ := by
  induction xs generalizing x first with
  | nil => simp at lo
  | cons d ds ih =>
    cases x with
    | zero => cases ds <;> simp [cells]
    | succ x => simpa [cells] using ih false x (by simpa using lo)

def cellFor (b : Board) (used : List Square) (q : Square) : Cell :=
  ⟨decide (q.2=0),decide (q.2+1=b.width),
    if q∈used then 0 else ⟨b.label q%7,Nat.mod_lt _ (by decide)⟩⟩

theorem layout_at (L : Layout) (q : Square) (within : L.board.inside q) :
    (tableCells L.grid)[linear L.board q]? = some (cellFor L.board [] q) := by
  obtain ⟨y,x⟩ := q
  obtain ⟨hy,hx⟩ := within
  change y<L.grid.length at hy
  change x<L.width at hx
  have width := L.rows L.grid[y] (List.getElem_mem hy)
  have hrow : x < L.grid[y].length := by omega
  have line := flat_at (cells true) L.grid L.width (fun row h => by simp [L.rows _ h]) y x hy hx
  have data := flat_at id L.grid L.width L.rows y x hy hx
  have data : L.grid.flatten[y*L.width+x]?=L.grid[y][x]? := by simpa using data
  rw [List.getElem?_eq_getElem hrow] at data
  have real : L.board.label (y,x)=L.grid[y][x].val := by
    unfold Board.label
    simp only [Prod.fst,Prod.snd,if_pos (show y<L.board.height ∧ x<L.board.width from ⟨hy,hx⟩)]
    change ((L.grid.flatten.map Fin.val)[y*L.width+x]?).getD 0 = _
    rw [List.getElem?_map,data]; rfl
  change (L.grid.flatMap (cells true))[y*L.width+x]?=_
  rw [line,cell_at true _ x hrow]
  unfold cellFor
  simp only [real]
  simp [Layout.board,width,Nat.mod_eq_of_lt (L.grid[y][x]).isLt]

/-- The physical zipper contains each board cell in row-major order. Earlier
visits replace only that cell's digit by zero. -/
structure World (L : Layout) (used : List Square) (s : Store) : Prop where
  width : s.width=L.width
  scratch : s.count=0
  tokens : s.remaining+used.length=L.grid.flatten.length
  length : (line s).length=L.grid.flatten.length
  entries : ∀ q, L.board.inside q → (line s)[linear L.board q]?=some (cellFor L.board used q)

theorem world_initial (L : Layout) : World L [] L.ready := by
  refine ⟨rfl,rfl,by simp [Layout.ready],by simp [line,Layout.ready],?_⟩
  intro q h; exact layout_at L q h

theorem World.still {L : Layout} (h : World L used s) (b : Bool) (n : Nat) :
    World L used (shifted b n s) := by
  have eq := shifted_line b n s
  cases b <;> exact ⟨h.width,h.scratch,h.tokens,eq ▸ h.length,fun q inside => eq ▸ h.entries q inside⟩

theorem at_head (s : Store) : (line s)[index s]?=s.right.head? := by
  simp [line,index,List.getElem?_append]
  cases s.right <;> rfl

theorem world_digits (L : Layout) : L.board.digits.length=L.grid.flatten.length := by simp only [Layout.board,labels,List.length_map]

theorem World.front {L : Layout} (h : World L used s) {p : Square} (within : L.board.inside p)
    (atP : index s=linear L.board p) : s.right.head?=some (cellFor L.board used p) := by
  rw [←at_head,atP,h.entries p within]

theorem World.inside_head {L : Layout} (h : World L used s) (live : s.right≠[]) :
    L.board.inside (atIndex L.board (index s)) := by
  apply index_in
  rw [world_digits,←h.length]
  simp [line,index]
  cases e : s.right <;> simp_all

end DiceReduction.BoardStack
