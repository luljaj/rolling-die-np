import DiceReduction.BoardStackProgram

namespace DiceReduction.BoardStack
open Cook.Tape.Stacks Cmd Encoding

private def countEnd (dst : Field Unit) (s : Store) (n : Nat) (tail : Bits) :=
  dst.write (stream.write s tail) (List.replicate n ()++dst.vals s)

theorem readCount_good (dst : Field Unit) (diff : stream.reg ≠ dst.reg) (s : Store)
    (n : Nat) (tail : Bits) (bits : s.raw=unary n++tail) :
    Delivers (readCount dst) s (4*n+3) () (countEnd dst s n tail) := by
  induction n generalizing s with
  | zero =>
    have eq : stream.vals s=false::tail := bits
    have first := must_some stream s eq
    have ending : countEnd dst s 0 tail = stream.write s tail := by
      unfold countEnd
      simp only [List.replicate_zero,List.nil_append,←dst.vals_other stream (Ne.symm diff) s tail,
        dst.write_vals]
    rw [ending]
    apply Delivers.stop
    apply Delivers.bind (v:=1) first
    exact retD _ _
  | succ n ih =>
    have eq : stream.vals s=true::(unary n++tail) := bits
    have first := must_some stream s eq
    let s1 := stream.write s (unary n++tail)
    let mid := dst.write s1 (()::dst.vals s)
    have wrote : Delivers (.write dst ()) s1 1 () mid := by
      simpa [mid,s1,dst.vals_other stream (Ne.symm diff)] using pushD dst s1 ()
    have round : Delivers _ s 4 (.inl () : Unit⊕Unit) mid :=
      Delivers.bind (f:=fun bit => if bit then Cmd.bind (.write dst ()) (fun _ => .give (.inl ())) else .give (.inr ()))
        first (Delivers.bind (f:=fun _ => .give (.inl () : Unit⊕Unit)) wrote (retD _ _))
    have next : mid.raw=unary n++tail := by
      change stream.vals mid=_
      simp [mid,s1,stream.vals_other dst diff,stream.vals_write]
    have rest := ih mid next
    have endEq : countEnd dst mid n tail = countEnd dst s (n+1) tail := by
      simp only [countEnd,mid,s1,stream.write_swap dst diff,stream.write_write,dst.write_write,dst.vals_write]
      congr 1
      have lemma' (k : Nat) (l : List Unit) : List.replicate k () ++ ()::l = List.replicate (k+1) () ++ l := by
        induction k with
        | zero => rfl
        | succ k h => exact congrArg (()::·) h
      exact lemma' ..
    rw [endEq] at rest
    have result := Delivers.again (a:=()) (body:=fun _ : Unit =>
      mustRead stream |>.bind (fun bit => if bit then Cmd.bind (.write dst ()) (fun _ => .give (.inl ())) else .give (.inr ()))) round rest
    simpa [readCount,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using result

theorem readCount_bad (dst : Field Unit) (diff : stream.reg≠dst.reg) (s : Store)
    (bad : readUnary s.raw = none) : Rejects (readCount dst) s := by
  generalize eq : s.raw=bs at bad
  induction bs generalizing s with
  | nil =>
    apply reject_loop
    apply Rejects.bind
    exact must_none stream s eq
  | cons b bs ih =>
    cases b with
    | false => simp [readUnary] at bad
    | true =>
      have rec : readUnary bs=none := by cases h : readUnary bs <;> simp_all [readUnary]
      have eq' : stream.vals s=true::bs := eq
      let s1 := stream.write s bs
      let mid := dst.write s1 (()::dst.vals s)
      have wrote : Delivers (.write dst ()) s1 1 () mid := by
        simpa [mid,s1,dst.vals_other stream (Ne.symm diff)] using pushD dst s1 ()
      have first := must_some stream s eq'
      apply Delivers.againR (a':=()) (mid:=mid) (u:=4)
      · apply Delivers.bind (v:=2) first
        exact wrote.bind (retD _ _)
      · exact ih mid (show stream.vals mid=bs by simp [mid,s1,stream.vals_other dst diff,stream.vals_write]) rec

theorem readCount_rows (s : Store) (n : Nat) (tail : Bits) (bits : s.raw=unary n++tail) :
    Delivers (readCount rows) s (4*n+3) () {s with raw:=tail,height:=n+s.height} := by
  simpa [countEnd,rows,stream] using readCount_good rows (by decide) s n tail bits

theorem readCount_columns (s : Store) (n : Nat) (tail : Bits) (bits : s.raw=unary n++tail) :
    Delivers (readCount columns) s (4*n+3) () {s with raw:=tail,width:=n+s.width} := by
  simpa [countEnd,columns,stream] using readCount_good columns (by decide) s n tail bits

theorem nonempty_good (f : Field Unit) (s : Store) (non : f.vals s≠[]) :
    ∃ t ≤ 4, Delivers (nonempty f) s t () s := by
  obtain ⟨t,ht,read⟩ := peek_run f s
  cases e : f.vals s with
  | nil => contradiction
  | cons a xs =>
    refine ⟨1+t,by omega,?_⟩
    unfold nonempty
    exact read.bind (by simp [e]; exact retD s ())

theorem nonempty_bad (f : Field Unit) (s : Store) (emp : f.vals s=[]) :
    Rejects (nonempty f) s := by
  obtain ⟨t,_,read⟩ := peek_run f s
  unfold nonempty
  exact read.bindR (by simp [emp]; exact failR _)

end DiceReduction.BoardStack
