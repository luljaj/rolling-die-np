import DiceReduction.BoardStackWalk

namespace DiceReduction.BoardStack
open Cook.Tape.Stacks Cmd Encoding

private def cursorBody (_ : Unit) : Cmd (Unit⊕Unit) := Cmd.bind .toss fun go =>
  if go then Cmd.bind (shiftOne after before) (fun _ => .give (.inl ())) else .give (.inr ())

private theorem toss_same (h : Eval .toss s t b last) : last=s := by
  obtain ⟨_,bit,eq⟩ := (Cook.Tape.Stacks.Routine.atom_iff ..).mp (Cmd.complete h)
  have e := (Prod.mk.inj (Option.some.inj eq)).2
  exact Store.ext_contents e.symm

theorem cursor_sound {L : Layout} (world : World L used s) (h : Eval chooseCursor s t () last) :
    World L used last := by
  rcases unloop (body:=cursorBody) h with done | ⟨n,k,_,mid,_,step,rest⟩
  · obtain ⟨_,_,b,inter,_,toss,rem⟩ := unbind done
    have same := toss_same toss; subst inter
    cases b with
    | false => have eq := ((retD _ _).unique rem).2.2; exact eq.symm ▸ world
    | true =>
      obtain ⟨_,_,_,_,_,_,ret⟩ := unbind rem
      have eq := ((retD _ _).unique ret).2.1; contradiction
  · obtain ⟨_,_,b,inter,_,toss,rem⟩ := unbind step
    have same := toss_same toss; subst inter
    cases b with
    | false => have eq := ((retD _ _).unique rem).2.1; contradiction
    | true =>
      obtain ⟨_,_,_,moved,_,sh,ret⟩ := unbind rem
      have eq := ((retD _ _).unique ret).2.2; subst mid
      have pos : 1≤s.right.length := by
        by_cases ok : 1≤s.right.length
        · exact ok
        · exact False.elim (shift_one_bad true s (by change s.right.length=0; omega) sh)
      have sure := shift_one_good true s pos
      have es := (sure.unique sh).2.2; subst moved
      have smaller : (shifted true 1 s).right.length<s.right.length := by simp [shifted]; omega
      exact cursor_sound (world.still true 1) rest
termination_by s.right.length

theorem cursor_good (s : Store) (k : Nat) (room : k ≤ s.right.length) :
    Eval chooseCursor s (5*k+2) () (shifted true k s) := by
  induction k generalizing s with
  | zero =>
    rw [shifted_zero]
    apply Eval.done (body:=cursorBody)
    unfold cursorBody
    apply Eval.bind (u:=1) (v:=1) (.toss false s)
    exact .give ..
  | succ k ih =>
    have head := shift_one_good true s (show 1≤s.right.length by omega)
    have rt := ih (shifted true 1 s) (by simp [shifted]; omega)
    have eq : shifted true k (shifted true 1 s)=shifted true (k+1) s := by
      cases e : s.right with
      | nil => simp [e] at room
      | cons a xs => simp [shifted,e,List.append_assoc]
    rw [eq] at rt
    have go : Eval (cursorBody ()) s 5 (.inl ()) (shifted true 1 s) := by
      unfold cursorBody
      apply Eval.bind (.toss true s)
      exact Eval.bind (f:=fun _ => .give (.inl () : Unit⊕Unit)) head.eval (.give ..)
    rw [show 5*(k+1)+2=(5*k+2)+5 by omega]
    exact .more go rt

private theorem marked_of_walk (p : InitialFaces) (std : p.standard) {L : Layout} (w : World L [] s)
    (walk : Eval (.loop (walkBody p) q) s t () last) :
    ∃ tail, MarkedRoute p L.board (current L.board s q::tail) := by
  obtain ⟨tail,len,seg⟩ := walking_sound p w walk
  refine ⟨tail,(marked_iff_segment p std ..).mpr ⟨?_,seg⟩⟩
  have size := w.tokens; simp only [List.length_nil,Nat.add_zero] at size
  exact len.trans (size.trans (world_digits L).symm)

theorem solve_sound (p : InitialFaces) (std : p.standard) (fixed : Bool) (x : Bits)
    (h : Eval (solve p fixed) (Store.initial x) t () last) : Verifier.markedLanguage p fixed x := by
  obtain ⟨_,_,_,_,_,load,work⟩ := unbind h
  obtain ⟨L,hx,rfl⟩ := load_sound x load
  refine ⟨L.board,hx ▸ readBoard_input _,?_⟩
  cases fixed with
  | true =>
    obtain ⟨tail,route⟩ := marked_of_walk p std (world_initial L) work
    have start : current L.board L.ready 0=originVisit := by simp [current,atIndex,index,Layout.ready,originVisit]
    exact ⟨_,by simp [Verifier.starts,start],route⟩
  | false =>
    obtain ⟨_,_,_,s,_,cursor,rest⟩ := unbind work
    obtain ⟨_,_,q,mid,_,guess,walk⟩ := unbind rest
    have eq := (choose_sound (List.finRange 24) guess).2; subst mid
    obtain ⟨tail,route⟩ := marked_of_walk p std (cursor_sound (world_initial L) cursor) walk
    exact ⟨_,rfl,route⟩

def solveClock (n : Nat) := loadClock n + 5*n+50+n*(9*n+75)

theorem solve_complete (p : InitialFaces) (std : p.standard) (fixed : Bool) (x : Bits)
    (h : Verifier.markedLanguage p fixed x) :
    ∃ t ≤ solveClock x.length, ∃ last, Eval (solve p fixed) (Store.initial x) t () last := by
  obtain ⟨b,read,vs,start,route⟩ := h
  obtain ⟨L,rfl⟩ := every_board b
  rw [readBoard_sound read]
  obtain ⟨j,hj,load⟩ := load_good L
  obtain ⟨len,seg⟩ := (marked_iff_segment p std ..).mp route
  let n := (input L.board).length
  have digits : L.board.digits.length≤n := (input_bounds _).1
  have dims := (input_bounds L.board).2
  have wBound : L.width≤n := by change L.grid.length+L.width≤n at dims; omega
  have wr : roundBound L≤9*n+75 := by unfold roundBound; omega
  have ready := world_initial L
  cases vs with
  | nil =>
    have empty : L.grid.length*L.width=0 := L.board.size_eq.symm.trans len.symm
    have pos := Nat.mul_pos L.height_pos L.width_pos
    omega
  | cons v vs =>
    have ins := seg.inside v List.mem_cons_self
    have walkBound := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_eq len) digits) wr
    have lengthEq : (v::vs).length=L.grid.flatten.length := len.trans (world_digits L)
    cases fixed with
    | true =>
      have first : v=originVisit := by simpa [Verifier.starts] using start
      have atV : index L.ready=linear L.board v.square := by simp [first,originVisit,index,Layout.ready,linear]
      obtain ⟨t,ht,last,walk⟩ := walking_complete p v vs ready atV lengthEq seg
      refine ⟨t+j,?_,last,?_⟩
      · change t+j≤loadClock n+5*n+50+n*(9*n+75); change j≤loadClock n at hj; omega
      · unfold solve
        apply Eval.bind load.eval
        simpa [first,originVisit] using walk
    | false =>
      let k := linear L.board v.square
      have whereTo : k≤L.ready.right.length := by
        simpa only [Layout.ready,tableCells_len,←world_digits] using (Nat.le_of_lt (linear_in L.board ins))
      have cursor := cursor_good L.ready k whereTo
      let mid := shifted true k L.ready
      have atV : index mid=linear L.board v.square := by
        have ind := shifted_index (b:=true) (s:=L.ready) (n:=k) whereTo
        simpa [mid,index,Layout.ready] using ind
      have world := ready.still true k
      have cnt : (v::vs).length=mid.remaining := lengthEq
      obtain ⟨a,ha,pick⟩ := choose_complete (List.finRange 24) (Cook.fin_listed v.orientation) mid
      obtain ⟨t,ht,last,walk⟩ := walking_complete p v vs world atV cnt seg
      refine ⟨t+a+(5*k+2)+j,?_,last,?_⟩
      · have kbound := Nat.le_trans (Nat.le_of_lt (linear_in L.board ins)) digits
        simp at ha
        change t+a+(5*k+2)+j≤loadClock n+5*n+50+n*(9*n+75)
        change k≤n at kbound; change j≤loadClock n at hj; omega
      · unfold solve
        apply Eval.bind load.eval; apply Eval.bind cursor; apply Eval.bind pick; exact walk

end DiceReduction.BoardStack
