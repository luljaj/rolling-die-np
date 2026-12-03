import DiceReduction.BoardStackLoad

namespace DiceReduction.BoardStack
open Cook.Tape.Stacks Cmd

def source (fwd : Bool) := if fwd then after else before
def dest (fwd : Bool) := if fwd then before else after
def base (fwd : Bool) (s : Store) := if fwd then s.right else s.left
def index (s : Store) := s.left.length
def line (s : Store) := s.left.reverse++s.right

def shifted (fwd : Bool) (n : Nat) (s : Store) : Store := if fwd then
  {s with left:=(s.right.take n).reverse++s.left,right:=s.right.drop n}
  else {s with right:=(s.left.take n).reverse++s.right,left:=s.left.drop n}

@[simp] theorem shifted_zero (b : Bool) (s : Store) : shifted b 0 s=s := by cases b <;> simp [shifted]

theorem shifted_line (b : Bool) (n : Nat) (s : Store) : line (shifted b n s)=line s := by
  cases b with
  | true => simp [shifted,line,List.append_assoc]
  | false => simp [shifted,line,←List.append_assoc,←List.reverse_append]

theorem shifted_index {b : Bool} (h : n ≤ (base b s).length) :
    if b then index (shifted b n s) = index s+n else index (shifted b n s)+n=index s := by
  cases b <;> simp [index,shifted,base,Nat.min_eq_left] at * <;> omega

theorem shift_one_good (b : Bool) (s : Store) (h : 1≤(base b s).length) :
    Delivers (shiftOne (source b) (dest b)) s 3 () (shifted b 1 s) := by
  cases b with
  | true =>
    cases e : s.right with
    | nil => simp [base,e] at h
    | cons c cs =>
      unfold shiftOne
      apply Delivers.bind (v:=1) (must_some after s (show after.vals s=c::cs from e))
      simpa [after,before,e,shifted,dest] using pushD before (after.write s cs) c
  | false =>
    cases e : s.left with
    | nil => simp [base,e] at h
    | cons c cs =>
      unfold shiftOne
      apply Delivers.bind (v:=1) (must_some before s (show before.vals s=c::cs from e))
      simpa [after,before,e,shifted,dest] using pushD after (before.write s cs) c

theorem shift_one_bad (b : Bool) (s : Store) (h : (base b s).length=0) :
    Rejects (shiftOne (source b) (dest b)) s := by
  apply Rejects.bind
  apply must_none
  cases b <;> simpa [base,source,after,before] using h

private theorem shifted_succ (b : Bool) (k : Nat) (s : Store) (h : (base b s).length>0) :
    shifted b k (shifted b 1 s)=shifted b (k+1) s := by
  cases b with
  | true =>
    cases e : s.right with
    | nil => simp [base,e] at h
    | cons c cs => simp [shifted,e,List.append_assoc]
  | false =>
    cases e : s.left with
    | nil => simp [base,e] at h
    | cons c cs => simp [shifted,e,List.append_assoc]

private def verticalBody (b : Bool) (_ : Unit) : Cmd (Unit⊕Unit) :=
  Cmd.bind (.read columns) fun
    | none => .give (.inr ())
    | some () => Cmd.bind (shiftOne (source b) (dest b)) fun _ =>
      Cmd.bind (.write scratch ()) fun _ => .give (.inl ())

private def drained (b : Bool) (s : Store) : Store :=
  {shifted b s.width s with count:=s.count+s.width,width:=0}

private theorem vertical_zero (b : Bool) (s : Store) (eq : s.width=0) :
    Delivers (verticalBody b ()) s 2 (.inr ()) s := by
  have same := columns.write_vals s
  have nil : columns.vals s=[] := by simp [columns,eq]
  rw [nil] at same
  unfold verticalBody
  apply Delivers.bind (u:=1) (v:=1) (by simpa [nil,same] using popD columns s)
  exact retD _ _

private def oneMid (b : Bool) (s : Store) (k : Nat) :=
  {shifted b 1 s with width:=k,count:=s.count+1}

private theorem vertical_step (b : Bool) (s : Store) (eq : s.width=k+1)
    (room : 1 ≤ (base b s).length) :
    Delivers (verticalBody b ()) s 6 (.inl ()) (oneMid b s k) := by
  let sm := {s with width:=k}
  have take : Delivers (.read columns) s 1 (some ()) sm := by
    simpa [columns,eq,sm,List.replicate_succ] using popD columns s
  have space : 1 ≤ (base b sm).length := by cases b <;> exact room
  unfold verticalBody
  apply Delivers.bind (v:=5) take
  apply Delivers.bind (v:=2) (shift_one_good b sm space)
  apply Delivers.bind (v:=1) (pushD scratch _ ())
  cases b <;> simp [oneMid,shifted,sm,scratch] <;> exact retD _ _

private theorem vertical_bad_now (b : Bool) (s : Store) (eq : s.width=k+1) (empty : (base b s).length=0) :
    Rejects (verticalBody b ()) s := by
  let sm := {s with width:=k}
  have take : Delivers (.read columns) s 1 (some ()) sm := by
    simpa [columns,eq,sm,List.replicate_succ] using popD columns s
  have no : (base b sm).length=0 := by cases b <;> exact empty
  unfold verticalBody
  apply Delivers.bindR take
  exact Rejects.bind (shift_one_bad b sm no)

private theorem vertical_loop_good (b : Bool) (s : Store) (room : s.width≤(base b s).length) :
    Delivers (.loop (verticalBody b) ()) s (6*s.width+2) () (drained b s) := by
  generalize eq : s.width=k
  induction k generalizing s with
  | zero =>
    have same : drained b s=s := by simp [drained,eq]; cases s; simp_all
    exact same.symm ▸ (vertical_zero b s eq).stop (a:=()) (body:=verticalBody b)
  | succ k ih =>
    have pos : 1≤(base b s).length := by omega
    have head := vertical_step b s eq pos
    have rem : k≤(base b (oneMid b s k)).length := by
      cases b <;> simp [oneMid,base,shifted] at room ⊢ <;> omega
    have r := ih (oneMid b s k) rem rfl
    have same : drained b (oneMid b s k)=drained b s := by
      have shift := shifted_succ b k s pos
      cases b <;> simp [oneMid,drained,shifted,eq] at shift ⊢ <;> simp_all <;> omega
    rw [same] at r
    have all := head.again (a:=()) (body:=verticalBody b) r
    rw [show 6*k+2+6=6*(k+1)+2 by omega] at all; exact all

private theorem vertical_loop_bad (b : Bool) (s : Store) (no : (base b s).length<s.width) :
    Rejects (.loop (verticalBody b) ()) s := by
  generalize eq : s.width=k
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    by_cases pos : 1≤(base b s).length
    · have head := vertical_step b s eq pos
      have small : (base b (oneMid b s k)).length<k := by cases b <;> simp [oneMid,base,shifted] at no pos ⊢ <;> omega
      exact head.againR (a:=()) (body:=verticalBody b) (ih _ small rfl)
    · exact fun run => (reject_loop (a:=()) (body:=verticalBody b) (vertical_bad_now b s eq (by omega))) run

theorem width_good (b : Bool) (s : Store) (empty : s.count=0) (room : s.width≤(base b s).length) :
    Delivers (shiftWidth (source b) (dest b)) s (9*s.width+4) () (shifted b s.width s) := by
  have l := vertical_loop_good b s room
  have r := transfer_run scratch columns (by decide) (drained b s)
  have restore : Delivers (transfer scratch columns) (drained b s) (3*s.width+2) () (shifted b s.width s) := by
    cases b <;> simpa [drained,empty,scratch,columns,shifted] using r
  rw [show 9*s.width+4 = (3*s.width+2)+(6*s.width+2) by omega]
  exact Delivers.bind (f:=fun _ => transfer scratch columns) l restore

theorem width_bad (b : Bool) (s : Store) (no : (base b s).length<s.width) :
    Rejects (shiftWidth (source b) (dest b)) s := Rejects.bind (vertical_loop_bad b s no)

end DiceReduction.BoardStack
