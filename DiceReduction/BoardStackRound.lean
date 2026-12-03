import DiceReduction.BoardStackTouch

namespace DiceReduction.BoardStack
open Cook.Tape.Stacks Cmd DiceSwitch

def current (b : Board) (s : Store) (q : Fin 24) : Visit := ⟨atIndex b (index s),q⟩
def roundBound (L : Layout) := 9*L.width+75

private theorem recolor_side (b : Board) (used : List Square) (u : Square) (d : RollDir) :
    openSide (cellFor b used u) d=openSide (cellFor b (u::used) u) d := by cases d <;> rfl

theorem round_sound (p : InitialFaces) {L : Layout} (world : World L used s)
    (run : Eval (walkBody p q) s t out dst) :
    let cur := current L.board s q
    L.board.inside cur.square ∧ cur.square∉used ∧ (p.mark (pose q)).top=L.board.label cur.square ∧
    match out with
    | .inr () => s.remaining=1
    | .inl z => 1<s.remaining ∧ World L (cur.square::used) dst ∧ ∀ u, L.board.inside u →
        index dst=linear L.board u → LegalMove cur ⟨u,z⟩ := by
  let cur := current L.board s q
  obtain ⟨_,_,result,mid,_,checked,rest⟩ := unbind run
  obtain ⟨c,cs,head,ok,positive,eq,eff⟩ := touch_sound p q s checked
  subst result; subst mid
  have within : L.board.inside cur.square := world.inside_head (by simp [head])
  have atP : index s=linear L.board cur.square := (linear_at ..).symm
  have real := world.front within atP
  simp [head] at real
  have yes := (cell_available (p:=p) (q:=q) (used:=used) within).mp (real ▸ ok)
  refine ⟨within,yes.1,yes.2,?_⟩
  by_cases finish : s.remaining=1
  · simp [finish] at rest
    obtain ⟨_,eq,_⟩ := (retD _ _).unique rest
    subst out
    exact finish
  · simp only [finish,decide_false,Bool.false_eq_true,if_false] at rest
    obtain ⟨_,_,z,afterStep,_,mv,ret⟩ := unbind rest
    obtain ⟨_,rfl,rfl⟩ := (retD _ _).unique ret
    have wm := world.mark cur.square within atP head positive
    have observed := chooseMove_sound wm cur within (show index (markedStore s c cs)=_ from atP) c
      (fun d => real ▸ recolor_side L.board used cur.square d) mv
    exact ⟨by omega,observed⟩

private theorem prepare_touch (p : InitialFaces) {L : Layout} (world : World L used s) (cur : Visit)
    (inside : L.board.inside cur.square) (atP : index s=linear L.board cur.square)
    (fresh : cur.square∉used) (label : (p.mark (pose cur.orientation)).top=L.board.label cur.square)
    (rem : 0<s.remaining) :
    ∃ c cs t, c=cellFor L.board used cur.square ∧ s.right=c::cs ∧ t≤9 ∧
      Delivers (touch p cur.orientation) s t (c,decide (s.remaining=1)) (markedStore s c cs) := by
  have head := world.front inside atP
  cases h : s.right with
  | nil => simp [h] at head
  | cons c cs =>
    simp [h] at head
    have ok := (cell_available (used:=used) inside).mpr ⟨fresh,label⟩
    obtain ⟨t,ht,touched⟩ := touch_good p cur.orientation s h (head.symm ▸ ok)
      rem
    exact ⟨c,cs,t,head,rfl,ht,touched⟩

theorem round_last (p : InitialFaces) {L : Layout} (world : World L used s) (cur : Visit)
    (inside : L.board.inside cur.square) (atP : index s=linear L.board cur.square)
    (fresh : cur.square∉used) (label : (p.mark (pose cur.orientation)).top=L.board.label cur.square)
    (rem : s.remaining=1) :
    ∃ t ≤ roundBound L, ∃ dst, Eval (walkBody p cur.orientation) s t (.inr ()) dst := by
  obtain ⟨c,cs,t,_,_,ht,ok⟩ := prepare_touch p world cur inside atP fresh label (by omega)
  refine ⟨1+t,by unfold roundBound; omega,markedStore s c cs,?_⟩
  unfold walkBody
  apply Eval.bind ok.eval
  simp [rem]; exact .give ..

theorem round_next (p : InitialFaces) {L : Layout} (world : World L used s) (cur nxt : Visit)
    (inside : L.board.inside cur.square) (atP : index s=linear L.board cur.square)
    (fresh : cur.square∉used) (label : (p.mark (pose cur.orientation)).top=L.board.label cur.square)
    (nin : L.board.inside nxt.square) (move : LegalMove cur nxt) (rem : 1<s.remaining) :
    ∃ t ≤ roundBound L, ∃ dst, Eval (walkBody p cur.orientation) s t (.inl nxt.orientation) dst ∧
      World L (cur.square::used) dst ∧ index dst=linear L.board nxt.square := by
  obtain ⟨c,cs,t,real,head,ht,ok⟩ := prepare_touch p world cur inside atP fresh label (by omega)
  have wm := world.mark cur.square inside atP head (by omega)
  obtain ⟨j,hj,dst,mv,ww,atN⟩ := chooseMove_good wm cur nxt inside nin atP move c
    (fun d => real ▸ recolor_side L.board used cur.square d)
  refine ⟨1+j+t,?_,dst,?_,ww,atN⟩
  · unfold moveClock at hj
    simp only [markedStore,world.width] at hj
    unfold roundBound; omega
  · unfold walkBody
    apply Eval.bind ok.eval
    simp [show s.remaining≠1 by omega]
    exact .bind mv (.give ..)

end DiceReduction.BoardStack
