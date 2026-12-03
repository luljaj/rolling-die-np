import DiceReduction.BoardStackExec

namespace DiceReduction.BoardStack
open Cook.Tape.Stacks Cmd

def mustRead [Listed A] (f : Field A) : Cmd A :=
  .bind (.read f) fun | none => .fail | some a => .give a

theorem must_some [Listed A] (f : Field A) (s : Store) (h : f.vals s=a::as) :
    Delivers (mustRead f) s 2 a (f.write s as) := by
  unfold mustRead
  apply Delivers.bind (v:=1) (u:=1) (by simpa [h] using popD f s)
  exact retD _ _

theorem must_none [Listed A] (f : Field A) (s : Store) (h : f.vals s=[]) :
    Rejects (mustRead f) s := by
  unfold mustRead
  apply Delivers.bindR (by simpa [h] using popD f s)
  exact failR _

def peek [Listed A] (f : Field A) : Cmd (Option A) :=
  .bind (.read f) fun
    | none => .give none
    | some a => .bind (.write f a) fun _ => .give (some a)

theorem peek_run [Listed A] (f : Field A) (s : Store) :
    ∃ t ≤ 3, Delivers (peek f) s t (f.vals s).head? s := by
  unfold peek
  cases e : f.vals s with
  | nil =>
    refine ⟨2,by decide,?_⟩
    have unchanged := f.write_vals s
    rw [e] at unchanged
    apply Delivers.bind (v:=1) (u:=1) (by simpa [e,unchanged] using popD f s)
    exact retD _ _
  | cons a xs =>
    refine ⟨3,Nat.le_refl _,?_⟩
    apply Delivers.bind (v:=2) (u:=1) (by simpa [e] using popD f s)
    have restore := f.write_vals s
    rw [e] at restore
    apply Delivers.bind (v:=1) (u:=1) (by simpa [f.vals_write,f.write_write,restore] using pushD f (f.write s xs) a)
    exact retD _ _

def transferBody [Listed A] (src dst : Field A) (_ : Unit) : Cmd (Unit⊕Unit) :=
  .bind (.read src) fun
    | none => .give (.inr ())
    | some x => .bind (.write dst x) fun _ => .give (.inl ())

def transfer [Listed A] (src dst : Field A) : Cmd Unit := .loop (transferBody src dst) ()

theorem transfer_run [Listed A] (src dst : Field A) (disjoint : src.reg ≠ dst.reg) (s : Store) :
    Delivers (transfer src dst) s (3*(src.vals s).length+2) ()
      (dst.write (src.write s []) ((src.vals s).reverse++dst.vals s)) := by
  generalize list : src.vals s = xs
  induction xs generalizing s with
  | nil =>
    have unchanged := src.write_vals s
    rw [list] at unchanged
    simp only [List.length_nil,Nat.mul_zero,Nat.zero_add,List.reverse_nil,List.nil_append,
      unchanged,dst.write_vals]
    apply Delivers.stop
    unfold transferBody
    apply Delivers.bind (v:=1) (u:=1) (by simpa [list,unchanged] using popD src s)
    exact retD _ _
  | cons a xs ih =>
    let mid := dst.write (src.write s xs) (a::dst.vals s)
    have head : Delivers (transferBody src dst ()) s 3 (.inl ()) mid := by
      unfold transferBody
      apply Delivers.bind (v:=2) (u:=1) (by simpa [list] using popD src s)
      apply Delivers.bind (v:=1) (u:=1) (by simpa [mid,dst.vals_other src (Ne.symm disjoint)] using pushD dst (src.write s xs) a)
      exact retD _ _
    have readback : src.vals mid = xs := by simp [mid,src.vals_other dst disjoint,src.vals_write]
    have tail := ih mid readback
    have rwStore : dst.write (src.write mid []) (xs.reverse++dst.vals mid) =
        dst.write (src.write s []) ((a::xs).reverse++dst.vals s) := by
      simp [mid,src.write_swap dst disjoint,dst.vals_write,dst.write_write,src.write_write,List.append_assoc]
    rw [rwStore] at tail
    have r := head.again tail
    rw [show 3*xs.length+2+3=3*(a::xs).length+2 by simp; omega] at r
    exact r

/-- Choose an element of a fixed finite set of possible poses or directions.
Each path takes at most two stack clocks per listed alternative. -/
def chooseFrom [Listed A] : List A → Cmd A
  | [] => .fail
  | a::xs => .bind .toss fun pick => if pick then .give a else chooseFrom xs

theorem choose_complete [Listed A] (xs : List A) (mem : a ∈ xs) (s : Store) :
    ∃ t ≤ 2*xs.length, Eval (chooseFrom xs) s t a s := by
  induction xs with
  | nil => simp at mem
  | cons b xs ih =>
    rcases List.mem_cons.mp mem with eq | nxt
    · subst b; exact ⟨2,by simp; omega,.bind (.toss true _) (.give ..)⟩
    · obtain ⟨t,ht,ev⟩ := ih nxt
      exact ⟨t+1,by simp; omega,.bind (.toss false _) ev⟩

theorem choose_sound [Listed A] (xs : List A) (h : Eval (chooseFrom xs) s t a final) :
    a∈xs ∧ final=s := by
  induction xs generalizing t a s final with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | bind test second =>
      rename_i u mid v pick
      have lower := Cmd.complete test
      obtain ⟨_,b,e⟩ := (Cook.Tape.Stacks.Routine.atom_iff ..).mp lower
      simp only [Action.exec,Option.some.injEq,Prod.mk.injEq] at e
      have same : s=mid := Store.ext_contents e.2
      subst mid
      cases pick with
      | false => obtain ⟨mem,eq⟩ := ih second; exact ⟨List.mem_cons_of_mem _ mem,eq⟩
      | true => obtain ⟨_,rfl,rfl⟩ := (retD _ _).unique second; exact ⟨List.mem_cons_self,rfl⟩

end DiceReduction.BoardStack
