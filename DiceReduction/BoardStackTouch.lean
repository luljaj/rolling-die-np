import DiceReduction.BoardStackMotion

namespace DiceReduction.BoardStack
open Cook.Tape.Stacks Cmd DiceSwitch

def acceptsDie (p : InitialFaces) (q : Fin 24) (c : Cell) :=
  0<c.digit.val ∧ c.digit.val=p.digit (pose q).top

private def closedCell (s : Store) (c : Cell) (cs : List Cell) :=
  {s with right:={c with digit:=0}::cs}

private theorem close_one (s : Store) (c : Cell) (cs : List Cell) :
    Delivers (.write after {c with digit:=0}) {s with right:=cs} 1 () (closedCell s c cs) :=
  pushD after _ _

theorem touch_good (p : InitialFaces) (q : Fin 24) (s : Store)
    (head : s.right=c::cs) (ok : acceptsDie p q c) (pos : 0<s.remaining) :
    ∃ t ≤ 9, Delivers (touch p q) s t (c,decide (s.remaining=1)) (markedStore s c cs) := by
  have first := must_some after s (show after.vals s=c::cs from head)
  let mid := closedCell s c cs
  let target := markedStore s c cs
  have ticks : tokens.vals mid=()::List.replicate (s.remaining-1) () := by
    change List.replicate s.remaining ()=_
    conv => lhs; rw [show s.remaining=s.remaining-1+1 by omega,List.replicate_succ]
  have token : Delivers (mustRead tokens) mid 2 () target := by
    simpa [mid,target,markedStore,closedCell,tokens] using must_some tokens mid ticks
  obtain ⟨k,hk,pk⟩ := peek_run tokens target
  have finish : (tokens.vals target).head?.isNone=decide (s.remaining=1) := by
    cases e : s.remaining-1 with
    | zero => simp [tokens,target,markedStore,e,show s.remaining=1 by omega]
    | succ n => simp [tokens,target,markedStore,e,List.replicate_succ,show s.remaining≠1 by omega]
  refine ⟨1+k+2+1+2,by omega,?_⟩
  unfold touch
  apply Delivers.bind (v:=1+k+2+1) first
  unfold acceptsDie at ok
  rw [if_pos ok]
  apply Delivers.bind (v:=1+k+2) (close_one s c cs)
  apply Delivers.bind (v:=1+k) token
  apply Delivers.bind (v:=1) pk
  rw [finish]
  exact retD _ _

theorem touch_sound (p : InitialFaces) (q : Fin 24) (s : Store) (h : Eval (touch p q) s n o dst) :
    ∃ c cs, s.right=c::cs ∧ acceptsDie p q c ∧ 0<s.remaining ∧
      o=(c,decide (s.remaining=1)) ∧ dst=markedStore s c cs := by
  cases e : s.right with
  | nil =>
    obtain ⟨_,_,_,_,_,read,_⟩ := unbind h
    exact False.elim (must_none after s e read)
  | cons c cs =>
    have head := must_some after s (show after.vals s=c::cs from e)
    obtain ⟨_,_,rest⟩ := head.after h
    by_cases ok : acceptsDie p q c
    · unfold acceptsDie at ok
      rw [if_pos ok] at rest
      have pos : 0<s.remaining := by
        by_cases no : s.remaining=0
        · obtain ⟨_,_,r⟩ := (close_one s c cs).after rest
          obtain ⟨_,_,_,_,_,read,_⟩ := unbind r
          exact False.elim (must_none tokens (closedCell s c cs) (by simp [tokens,closedCell,no]) read)
        · omega
      obtain ⟨_,_,actual⟩ := touch_good p q s e ok pos
      exact ⟨c,cs,rfl,ok,pos,(actual.unique h).2⟩
    · unfold acceptsDie at ok
      rw [if_neg ok] at rest; exact False.elim (failR _ rest)

theorem cell_available {L : Layout} {q : Fin 24} {p : InitialFaces} {used : List Square}
    {u : Square} (inside : L.board.inside u) :
    acceptsDie p q (cellFor L.board used u) ↔ u∉used ∧ (p.mark (pose q)).top=L.board.label u := by
  have valid := (L.board.valid_inside inside)
  unfold acceptsDie cellFor InitialFaces.mark
  by_cases h : u∈used
  · simp [h]
  · simp [h,Nat.mod_eq_of_lt (show L.board.label u<7 by omega),show 0<L.board.label u by omega,eq_comm]

def moveClock (s : Store) := 9*s.width+62

theorem chooseMove_good {L : Layout} (world : World L used s) (p q : Visit)
    (pin : L.board.inside p.square) (qin : L.board.inside q.square) (atP : index s=linear L.board p.square)
    (legal : LegalMove p q) (c : Cell) (side : ∀ d, openSide c d=openSide (cellFor L.board used p.square) d) :
    ∃ t ≤ moveClock s, ∃ dst, Eval (chooseMove p.orientation c) s t q.orientation dst ∧
      World L used dst ∧ index dst=linear L.board q.square := by
  have d : ∃ d : RollDir, d.adjacent p.square q.square ∧ d.roll (pose p.orientation)=pose q.orientation := by
    rcases legal with n|e|so|w
    · exact ⟨.north,n⟩
    · exact ⟨.east,e⟩
    · exact ⟨.south,so⟩
    · exact ⟨.west,w⟩
  obtain ⟨d,adj,rolled⟩ := d
  obtain ⟨k,hk,dir⟩ := choose_complete dirs ((show d∈dirs by cases d <;> simp [dirs])) s
  obtain ⟨j,hj,dst,moved,ww,atQ⟩ := move_to world d p.square q.square pin qin atP adj c (side d)
  obtain ⟨a,ha,rotation⟩ := choose_complete (List.finRange 24) (Cook.fin_listed q.orientation) dst
  refine ⟨1+a+j+k,?_,dst,?_,ww,atQ⟩
  · simp [dirs] at hk
    simp at ha
    unfold moveClock; omega
  · unfold chooseMove
    apply Eval.bind dir; apply Eval.bind moved.eval; apply Eval.bind rotation
    simp [rolled]; exact .give .. 

theorem chooseMove_sound {L : Layout} (world : World L used s) (cur : Visit)
    (pin : L.board.inside cur.square) (atP : index s=linear L.board cur.square)
    (c : Cell) (side : ∀ d, openSide c d=openSide (cellFor L.board used cur.square) d)
    (run : Eval (chooseMove cur.orientation c) s t out dst) :
    World L used dst ∧ ∀ q, L.board.inside q → index dst=linear L.board q →
      LegalMove cur ⟨q,out⟩ := by
  obtain ⟨_,_,d,mid,_,dir,rem⟩ := unbind run
  have same := (choose_sound dirs dir).2
  subst mid
  obtain ⟨_,_,_,moved,_,motion,rem⟩ := unbind rem
  have can : openSide c d=true ∧ stride s.width d≤(base (forward d) s).length := by
    by_cases yes : openSide c d=true ∧ stride s.width d≤(base (forward d) s).length
    · exact yes
    · exact False.elim (move_blocked d c s yes motion)
  obtain ⟨_,_,real⟩ := perform_move d c s world.scratch can.1 can.2
  obtain ⟨_,rfl,rfl⟩ := real.unique motion
  obtain ⟨_,_,z,afterPose,_,pick,check⟩ := unbind rem
  have same := (choose_sound (List.finRange 24) pick).2
  subst afterPose
  by_cases roll : d.roll (pose cur.orientation)=pose z
  · rw [if_pos roll] at check
    obtain ⟨_,rfl,rfl⟩ := (retD _ _).unique check
    refine ⟨world.still ..,?_⟩
    intro q inside addr
    have n := shifted_index can.2
    have geom : Delta L.board d cur.square q := by
      unfold Delta
      have width : L.board.width=s.width := world.width.symm
      rw [width,←atP,←addr]
      cases h : forward d <;> simp [h] at n ⊢ <;> omega
    have adj := (adjacent_iff L.board used d cur.square q pin inside).mpr ⟨(side d) ▸ can.1,geom⟩
    cases d with
    | north => exact Or.inl ⟨adj,roll⟩
    | east => exact Or.inr (.inl ⟨adj,roll⟩)
    | south => exact Or.inr (.inr (.inl ⟨adj,roll⟩))
    | west => exact Or.inr (.inr (.inr ⟨adj,roll⟩))
  · rw [if_neg roll] at check; exact False.elim (failR _ check)

end DiceReduction.BoardStack
