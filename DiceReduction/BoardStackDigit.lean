import DiceReduction.BoardStackHeader

namespace DiceReduction.BoardStack
open Cook.Tape.Stacks Cmd Encoding

private def digitBody (d : Digit) : Cmd (Digit⊕Digit) :=
  .bind (mustRead stream) fun bit => if bit then
    if small : d.val+1<7 then .give (.inl ⟨d.val+1,small⟩) else .fail
    else if 0<d.val then .give (.inr d) else .fail

private theorem yesBit (d : Digit) (s : Store) (h : s.raw=true::xs) (room : d.val+1<7) :
    Delivers (digitBody d) s 3 (.inl ⟨d.val+1,room⟩) {s with raw:=xs} := by
  unfold digitBody
  apply Delivers.bind (u:=2) (v:=1) (must_some stream s h)
  simp [room,stream]
  exact retD _ _

private theorem noBit (d : Digit) (s : Store) (h : s.raw=false::xs) (pos : 0<d.val) :
    Delivers (digitBody d) s 3 (.inr d) {s with raw:=xs} := by
  unfold digitBody
  apply Delivers.bind (u:=2) (v:=1) (must_some stream s h)
  simp [pos,stream]
  exact retD _ _

private theorem digit_from_good (d : Digit) (s : Store) (n : Nat) (bits : s.raw=unary n++tail)
    (small : d.val+n<7) (pos : 0<d.val+n) :
    Delivers (.loop digitBody d) s (3*n+3) ⟨d.val+n,small⟩ {s with raw:=tail} := by
  induction n generalizing s d with
  | zero => exact (noBit d s bits pos).stop
  | succ n ih =>
    have r := yesBit d s (xs:=unary n++tail) bits (by omega)
    have rec := ih ⟨d.val+1,by omega⟩ {s with raw:=unary n++tail} rfl
      (by change d.val+1+n<7; omega) (by change 0<d.val+1+n; omega)
    have e := Delivers.again (a:=d) r rec
    simpa [Nat.mul_add,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using e

theorem digit_good (s : Store) (n : Nat) (bits : s.raw=unary n++tail) (valid : 1≤n ∧ n≤6) :
    Delivers readDigit s (3*n+3) ⟨n,by omega⟩ {s with raw:=tail} := by
  simpa [readDigit,digitBody] using digit_from_good (0 : Digit) s n bits
    (by change 0+n<7; omega) (by change 0<0+n; omega)

private theorem digit_sound_from (d : Digit) (s : Store) (run : Eval (.loop digitBody d) s t out last) :
    ∃ n tail, s.raw=unary n++tail ∧ d.val+n=out.val ∧ 0<out.val ∧ last={s with raw:=tail} := by
  generalize fields : s.raw=xs
  induction xs generalizing s t out last d with
  | nil =>
    have bad : Rejects (digitBody d) s := Rejects.bind (must_none stream s fields)
    exact False.elim ((reject_loop bad) run)
  | cons bit xs ih =>
    cases bit with
    | false =>
      by_cases pos : 0<d.val
      · have r := (noBit d s fields pos).stop (body:=digitBody)
        obtain ⟨_,rfl,rfl⟩ := r.unique run
        exact ⟨0,xs,rfl,rfl,pos,rfl⟩
      · have bad : Rejects (digitBody d) s := by
          unfold digitBody
          apply Delivers.bindR (must_some stream s fields)
          simp [pos]; exact failR _
        exact False.elim ((reject_loop bad) run)
    | true =>
      by_cases room : d.val+1<7
      · have r := yesBit d s fields room
        obtain ⟨j,_,tailRun⟩ := r.nextEval (body:=digitBody) run
        obtain ⟨n,more,shape,num,pos,final⟩ := ih _ _ tailRun rfl
        refine ⟨n+1,more,?_,?_,pos,final⟩
        · change true::xs = true::(unary n++more); rw [shape]
        · change d.val+1+n=out.val at num; omega
      · have bad : Rejects (digitBody d) s := by
          unfold digitBody
          apply Delivers.bindR (must_some stream s fields)
          simp [room]; exact failR _
        exact False.elim ((reject_loop bad) run)

theorem digit_sound (s : Store) (run : Eval readDigit s t d last) :
    ∃ tail, s.raw=unary d.val++tail ∧ 0<d.val ∧ last={s with raw:=tail} := by
  obtain ⟨n,tail,shape,num,pos,final⟩ := digit_sound_from 0 s run
  have eq : n=d.val := by simpa using num
  exact ⟨tail,eq ▸ shape,pos,final⟩

end DiceReduction.BoardStack
