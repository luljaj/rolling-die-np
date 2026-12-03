import DiceReduction.BoardStackRows

namespace DiceReduction.BoardStack
open Cook.Tape.Stacks Cmd Encoding

def tableCells (grid : List (List Digit)) := grid.flatMap (cells true)
def tableEnd (s : Store) (grid : List (List Digit)) (tail : Bits) : Store :=
  {s with raw:=tail,height:=0,count:=0,remaining:=s.remaining+grid.flatten.length,left:=(tableCells grid).reverse++s.left}
def rowClock (w : Nat) := 40*w+10

private def rowBody (_ : Unit) : Cmd (Unit⊕Unit) :=
  Cmd.bind (.read rows) fun
    | none => .give (.inr ())
    | some () => Cmd.bind (transfer columns scratch) fun _ =>
      Cmd.bind (readRowCells true) fun _ => .give (.inl ())

private theorem rows_zero (s : Store) (h : s.height=0) :
    Delivers (rowBody ()) s 2 (.inr ()) s := by
  have same : rows.write s []=s := by simpa [rows,h] using rows.write_vals s
  have d : Delivers (.read rows) s 1 none s := by
    simpa only [show rows.vals s=[] by simp [rows,h],List.head?_nil,List.tail_nil,same] using popD rows s
  unfold rowBody
  apply Delivers.bind (u:=1) (v:=1) d
  exact retD _ _

private def prepRow (s : Store) (h : Nat) := {s with height:=h,width:=0,count:=s.width}
private theorem rows_one (s : Store) (h : s.height=k+1) :
    Delivers (.read rows) s 1 (some ()) {s with height:=k} := by
  simpa [rows,h,List.replicate_succ] using popD rows s

private theorem prep_one (s : Store) (k : Nat) (empty : s.count=0) :
    Delivers (transfer columns scratch) {s with height:=k} (3*s.width+2) () (prepRow s k) := by
  simpa [columns,scratch,empty,prepRow] using transfer_run columns scratch (by decide) {s with height:=k}

private theorem rows_one_good (s : Store) (h : s.height=k+1) (empty : s.count=0)
    (process : Delivers (readRowCells true) (prepRow s k) t () mid) :
    Delivers (rowBody ()) s ((1+t)+(3*s.width+2)+1) (.inl ()) mid := by
  unfold rowBody
  apply Delivers.bind (v:=1+t+(3*s.width+2)) (rows_one s h)
  apply Delivers.bind (v:=1+t) (prep_one s k empty)
  exact Delivers.bind (f:=fun _ => .give (.inl () : Unit⊕Unit)) process (retD _ _)

private theorem rows_one_bad (s : Store) (h : s.height=k+1) (empty : s.count=0)
    (bad : Rejects (readRowCells true) (prepRow s k)) : Rejects (rowBody ()) s := by
  unfold rowBody
  apply Delivers.bindR (rows_one s h)
  apply Delivers.bindR (prep_one s k empty)
  exact Rejects.bind bad

private theorem table_cons (s : Store) (k : Nat) (row : List Digit) (rest : List (List Digit)) (bits tail : Bits)
    (size : row.length=s.width) :
    tableEnd (rowEnd true (prepRow s k) row bits) rest tail = tableEnd s (row::rest) tail := by
  simp [tableEnd,rowEnd,prepRow,tableCells,size,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

def GridSuccess (s : Store) : Prop :=
  ∃ grid tail, grid.length=s.height ∧ (∀ row∈grid, row.length=s.width) ∧
    (∀ d∈grid.flatten,0<d.val) ∧ s.raw=numbers (labels grid.flatten)++tail ∧
    ∃ t ≤ s.height*rowClock s.width+2, Delivers readRows s t () (tableEnd s grid tail)

theorem grid_total (s : Store) (empty : s.count=0) : GridSuccess s ∨ Rejects readRows s := by
  generalize size : s.height=k
  induction k generalizing s with
  | zero =>
    left
    have same : tableEnd s [] s.raw=s := by cases s; simp_all [tableEnd,tableCells]
    exact ⟨[],s.raw,by simp [size],by simp,by simp,by simp [labels,numbers],2,by omega,
      same.symm ▸ (rows_zero s size).stop (a:=()) (body:=rowBody)⟩
  | succ k ih =>
    rcases row_total true (prepRow s k) with yes | bad
    · obtain ⟨row,bits,width,pos,input,t,ht,ev⟩ := yes
      have equal : row.length=s.width := width
      let mid := rowEnd true (prepRow s k) row bits
      have sameWidth : mid.width=s.width := by simp [mid,rowEnd,prepRow,equal]
      have round := rows_one_good s size empty ev
      rcases ih mid rfl rfl with yes | bad
      · left
        obtain ⟨rest,tail,rows,cols,positive,shape,j,hj,rec⟩ := yes
        rw [table_cons s k row rest bits tail equal] at rec
        have p1 : s.raw=numbers (labels row)++bits := input
        have p2 : bits=numbers (labels rest.flatten)++tail := shape
        refine ⟨row::rest,tail,by change rest.length=k at rows; simp [rows,size],?_,?_,?_,
          j+((1+t)+(3*s.width+2)+1),?_,round.again (a:=()) (body:=rowBody) rec⟩
        · intro a ha; rcases List.mem_cons.mp ha with rfl | ha
          · exact equal
          · exact (cols a ha).trans sameWidth
        · intro d hd; rcases List.mem_append.mp hd with hd|hd
          · exact pos _ hd
          · exact positive _ hd
        · simp [p1,p2,labels,numbers,List.flatten_cons,List.append_assoc]
        · rw [sameWidth] at hj
          change j ≤ k*rowClock s.width+2 at hj
          change t ≤ 36*s.width+2 at ht
          have mul : (k+1)*rowClock s.width = k*rowClock s.width+rowClock s.width := Nat.succ_mul ..
          rw [size,mul]; unfold rowClock at *; omega
      · right; exact round.againR (a:=()) (body:=rowBody) bad
    · right; intro t o z run
      exact (reject_loop (a:=()) (body:=rowBody) (rows_one_bad s size empty bad)) run

theorem grid_good (s : Store) (grid : List (List Digit)) (tail : Bits) (empty : s.count=0)
    (height : grid.length=s.height) (width : ∀ row∈grid, row.length=s.width)
    (valid : ∀ d∈grid.flatten,0<d.val) (input : s.raw=numbers (labels grid.flatten)++tail) :
    ∃ t ≤ s.height*rowClock s.width+2, Delivers readRows s t () (tableEnd s grid tail) := by
  induction grid generalizing s with
  | nil =>
    have zero : s.height=0 := height.symm
    have eq : s.raw=tail := input
    have same : tableEnd s [] tail=s := by cases s; simp_all [tableEnd,tableCells]
    exact ⟨2,by omega,same.symm ▸ (rows_zero s zero).stop (a:=()) (body:=rowBody)⟩
  | cons row grid ih =>
    have h : s.height=grid.length+1 := height.symm
    have w := width row List.mem_cons_self
    let bits := numbers (labels grid.flatten)++tail
    have split : s.raw=numbers (labels row)++bits := by
      simpa [numbers,labels,bits,List.append_assoc] using input
    have pos (d : Digit) (hd : d∈row) := valid d (List.mem_append_left _ hd)
    obtain ⟨t,ht,ev⟩ := row_good true (prepRow s grid.length) row bits w.symm pos split
    let mid := rowEnd true (prepRow s grid.length) row bits
    have sameWidth : mid.width=s.width := by simp [mid,rowEnd,prepRow,w]
    obtain ⟨j,hj,rec⟩ := ih mid rfl rfl
      (fun a ha => (width _ (List.mem_cons_of_mem _ ha)).trans sameWidth.symm)
      (fun d hd => valid d (List.mem_append_right _ hd)) rfl
    rw [table_cons s grid.length row grid bits tail w] at rec
    have round := rows_one_good s h empty ev
    refine ⟨_,?_,round.again (a:=()) (body:=rowBody) rec⟩
    rw [sameWidth] at hj
    change j ≤ grid.length*rowClock s.width+2 at hj
    have mul : (grid.length+1)*rowClock s.width = grid.length*rowClock s.width+rowClock s.width := Nat.succ_mul ..
    rw [h,mul]
    unfold rowClock at *
    omega

end DiceReduction.BoardStack
