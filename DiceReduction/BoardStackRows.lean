import DiceReduction.BoardStackDigit

namespace DiceReduction.BoardStack
open Cook.Tape.Stacks Cmd Encoding

def labels (xs : List Digit) := xs.map Fin.val

def cells (first : Bool) : List Digit → List Cell
  | [] => []
  | d::ds => ⟨first,ds.isEmpty,d⟩ :: cells false ds

def rowEnd (first : Bool) (s : Store) (xs : List Digit) (tail : Bits) : Store :=
  {s with raw:=tail, width:=s.width+xs.length, count:=0, remaining:=s.remaining+xs.length, left:=(cells first xs).reverse++s.left}

def RowSuccess (first : Bool) (s : Store) : Prop :=
  ∃ xs tail, xs.length=s.count ∧ (∀ d∈xs,0<d.val) ∧ s.raw=numbers (labels xs)++tail ∧
    ∃ t ≤ 36*s.count+2, Delivers (readRowCells first) s t () (rowEnd first s xs tail)

private def firstPart (s : Store) (k : Nat) : Store := {s with count:=k,width:=s.width+1}
private def rowMid (s : Store) (first : Bool) (k : Nat) (d : Digit) (tail : Bits) : Store :=
  {firstPart s k with raw:=tail,left:=⟨first,decide (k=0),d⟩::s.left,remaining:=s.remaining+1}

private def cellBody (atLeft : Bool) : Cmd (Bool⊕Unit) :=
  Cmd.bind (.read scratch) fun
    | none => .give (.inr ())
    | some () => Cmd.bind (.write columns ()) fun _ =>
      Cmd.bind readDigit fun d =>
      Cmd.bind (peek scratch) fun more =>
      Cmd.bind (.write before ⟨atLeft,more.isNone,d⟩) fun _ =>
      Cmd.bind (.write tokens ()) fun _ => .give (.inl false)

private theorem cell_zero (s : Store) (empty : s.count=0) (first : Bool) :
    Delivers (cellBody first) s 2 (.inr ()) s := by
  unfold cellBody
  have e : Delivers (.read scratch) s 1 none s := by
    have same : scratch.write s []=s := by simpa [scratch,empty] using scratch.write_vals s
    simpa only [show scratch.vals s=[] by simp [scratch,empty],List.head?_nil,List.tail_nil,same] using popD scratch s
  exact e.bind (retD _ _)

private theorem cell_read (s : Store) (count : s.count=k+1) :
    Delivers (.read scratch) s 1 (some ()) {s with count:=k} := by
  simpa [scratch,count,List.replicate_succ] using popD scratch s

private theorem cell_write (s : Store) (k : Nat) :
    Delivers (.write columns ()) {s with count:=k} 1 () (firstPart s k) := by
  simpa [columns,firstPart] using pushD columns {s with count:=k} ()

private theorem cell_good (first : Bool) (s : Store) (count : s.count=k+1) (d : Digit)
    (valid : 0<d.val) (shape : s.raw=unary d.val++tail) :
    ∃ t ≤ 36, Delivers (cellBody first) s t (.inl false) (rowMid s first k d tail) := by
  let sd := {(firstPart s k) with raw:=tail}
  have digit : Delivers readDigit (firstPart s k) (3*d.val+3) d sd :=
    digit_good (firstPart s k) _ shape ⟨valid,by have := d.isLt; omega⟩
  obtain ⟨p,hp,pk⟩ := peek_run scratch sd
  have leftFlag : (scratch.vals sd).head?.isNone=decide (k=0) := by
    cases k <;> simp [scratch,sd,firstPart,List.replicate_succ]
  refine ⟨1+1+1+p+(3*d.val+3)+1+1,by have := d.isLt; omega,?_⟩
  unfold cellBody
  apply Delivers.bind (u:=1) (v:=1+1+1+p+(3*d.val+3)+1) (cell_read s count)
  apply Delivers.bind (u:=1) (v:=1+1+1+p+(3*d.val+3)) (cell_write s k)
  apply Delivers.bind (u:=3*d.val+3) (v:=1+1+1+p) digit
  apply Delivers.bind (u:=p) (v:=1+1+1) pk
  rw [leftFlag]
  apply Delivers.bind (v:=1+1) (pushD before _ _)
  apply Delivers.bind (v:=1) (pushD tokens _ _)
  simpa [rowMid,sd,firstPart,before,tokens] using retD (rowMid s first k d tail) (Sum.inl false : Bool⊕Unit)

private theorem cell_bad (first : Bool) (s : Store) (count : s.count=k+1)
    (bad : Rejects readDigit (firstPart s k)) : Rejects (cellBody first) s := by
  unfold cellBody
  apply Delivers.bindR (cell_read s count)
  apply Delivers.bindR (cell_write s k)
  exact Rejects.bind bad

theorem row_total (first : Bool) (s : Store) :
    RowSuccess first s ∨ Rejects (readRowCells first) s := by
  generalize eq : s.count=k
  induction k generalizing s first with
  | zero =>
    left
    refine ⟨[],s.raw,by simp [eq],by simp,by simp [labels,numbers],2,by omega,?_⟩
    have r := (cell_zero s eq first).stop (a:=first) (body:=cellBody)
    have same : rowEnd first s [] s.raw=s := by cases s; simp_all [rowEnd,cells]
    rw [same]; exact r
  | succ k ih =>
    by_cases possible : ∃ d : Digit, ∃ tail, 0<d.val ∧ s.raw=unary d.val++tail
    · obtain ⟨d,tail,valid,shape⟩ := possible
      obtain ⟨t,ht,step⟩ := cell_good first s eq d valid shape
      let mid := rowMid s first k d tail
      rcases ih false mid rfl with yes | bad
      · left
        obtain ⟨xs,fin,len,positive,input,j,hj,more⟩ := yes
        have nlen : xs.length=k := len
        have part : tail=numbers (labels xs)++fin := input
        have flag : xs.isEmpty=decide (k=0) := by rw [←nlen]; cases xs <;> simp
        have equals : rowEnd false mid xs fin=rowEnd first s (d::xs) fin := by
          simp [rowEnd,mid,rowMid,firstPart,cells,flag,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        rw [equals] at more
        refine ⟨d::xs,fin,by simp [eq,nlen],?_,?_,j+t,?_,step.again (a:=first) (body:=cellBody) more⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hx
          · exact valid
          · exact positive _ hx
        · simp [shape,part,numbers,labels,List.append_assoc]
        · change j ≤ 36*k+2 at hj
          omega
      · right
        exact step.againR (a:=first) (body:=cellBody) bad
    · right
      have no : Rejects readDigit (firstPart s k) := by
        intro t d final run
        obtain ⟨tail,shape,valid,_⟩ := digit_sound _ run
        exact possible ⟨d,tail,valid,shape⟩
      intro t o z run
      exact (reject_loop (body:=cellBody) (a:=first) (s:=s) (cell_bad first s eq no)) run

theorem row_good (first : Bool) (s : Store) (xs : List Digit) (tail : Bits)
    (len : s.count=xs.length) (valid : ∀ d∈xs, 0<d.val) (shape : s.raw=numbers (labels xs)++tail) :
    ∃ t ≤ 36*xs.length+2, Delivers (readRowCells first) s t () (rowEnd first s xs tail) := by
  induction xs generalizing s first with
  | nil =>
    have empty : s.count=0 := len
    have eq : s.raw=tail := shape
    have same : rowEnd first s [] tail=s := by cases s; simp_all [rowEnd,cells]
    exact ⟨2,by simp,same.symm ▸ (cell_zero s empty first).stop (body:=cellBody)⟩
  | cons d xs ih =>
    have split : s.raw=unary d.val++(numbers (labels xs)++tail) := by
      simpa [numbers,labels,List.append_assoc] using shape
    obtain ⟨h,hh,head⟩ := cell_good first s len d (valid _ List.mem_cons_self) split
    let m := rowMid s first xs.length d (numbers (labels xs)++tail)
    obtain ⟨t,ht,rest⟩ := ih false m rfl (fun a h => valid a (List.mem_cons_of_mem _ h)) rfl
    have flag : xs.isEmpty = decide (xs.length=0) := by cases xs <;> simp
    have eq : rowEnd false m xs tail = rowEnd first s (d::xs) tail := by
      simp [rowEnd,m,rowMid,firstPart,cells,flag,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    rw [eq] at rest
    exact ⟨t+h,by simp; omega,head.again (a:=first) (body:=cellBody) rest⟩

end DiceReduction.BoardStack
