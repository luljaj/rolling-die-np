import DiceReduction.BoardStackGeometry

namespace DiceReduction.BoardStack
open Cook.Tape.Stacks Cmd

def markedStore (s : Store) (c : Cell) (tail : List Cell) : Store :=
  {s with right:={c with digit:=0}::tail,remaining:=s.remaining-1}

theorem World.mark {L : Layout} (world : World L used s) (p : Square) (within : L.board.inside p)
    (atP : index s=linear L.board p) (cells : s.right=c::tail) (pos : 0<s.remaining) :
    World L (p::used) (markedStore s c tail) := by
  have first := world.front within atP
  simp [cells] at first
  refine ⟨world.width,world.scratch,?_,?_,?_⟩
  · simp only [markedStore,List.length_cons]; have := world.tokens; omega
  · simpa [line,markedStore,cells] using world.length
  · intro q valid
    by_cases eq : q=p
    · subst q
      rw [←atP]
      simp [line,index,markedStore,List.getElem?_append,first,cellFor]
    · have diff : linear L.board q≠index s := by
        rw [atP]; exact fun equal => eq ((linear_inj L.board valid within).mp equal)
      have lo := world.entries q valid
      have no : cellFor L.board (p::used) q=cellFor L.board used q := by simp [cellFor,eq]
      rw [no,←lo]
      simp only [line,markedStore,cells,List.getElem?_append,List.length_reverse]
      split
      · rfl
      · have nz : linear L.board q-s.left.length ≠ 0 := by unfold index at diff; omega
        cases e : linear L.board q-s.left.length with
        | zero => contradiction
        | succ k => rfl

def forward : RollDir → Bool
  | .east | .south => true
  | _ => false
def stride (w : Nat) : RollDir → Nat
  | .north | .south => w
  | _ => 1
def openSide (c : Cell) : RollDir → Bool
  | .east => !c.last | .west => !c.first | _ => true

theorem perform_move (d : RollDir) (c : Cell) (s : Store) (empty : s.count=0)
    (flag : openSide c d=true) (space : stride s.width d ≤ (base (forward d) s).length) :
    ∃ t ≤ 9*s.width+4, Delivers (move d c) s t () (shifted (forward d) (stride s.width d) s) := by
  cases d with
  | north => exact ⟨_,Nat.le_refl _,width_good false s empty space⟩
  | south => exact ⟨_,Nat.le_refl _,width_good true s empty space⟩
  | east =>
    have h : c.last=false := by simpa [openSide] using flag
    exact ⟨3,by omega,by simpa [move,h] using shift_one_good true s space⟩
  | west =>
    have h : c.first=false := by simpa [openSide] using flag
    exact ⟨3,by omega,by simpa [move,h] using shift_one_good false s space⟩

theorem move_blocked (d : RollDir) (c : Cell) (s : Store)
    (no : ¬(openSide c d=true ∧ stride s.width d ≤ (base (forward d) s).length)) :
    Rejects (move d c) s := by
  cases d with
  | north => exact width_bad false s (by simp [openSide,forward,stride] at no; exact no)
  | south => exact width_bad true s (by simp [openSide,forward,stride] at no; exact no)
  | east =>
    cases h : c.last with
    | true => simp [move,h]; exact failR s
    | false =>
      simp [openSide,forward,stride,h] at no
      intro t o z run
      apply shift_one_bad true s _ (by simpa [move,h,source,dest] using run)
      cases e : base true s with
      | nil => rfl
      | cons a xs => simp [e] at no
  | west =>
    cases h : c.first with
    | true => simp [move,h]; exact failR s
    | false =>
      simp [openSide,forward,stride,h] at no
      intro t o z run
      apply shift_one_bad false s _ (by simpa [move,h,source,dest] using run)
      cases e : base false s with
      | nil => rfl
      | cons a xs => simp [e] at no

def Delta (b : Board) (d : RollDir) (p q : Square) : Prop :=
  if forward d then linear b q=linear b p+stride b.width d else linear b p=linear b q+stride b.width d

private theorem decode_coords (b : Board) (y x : Nat) (col : x<b.width) :
    atIndex b (linear b (y,x))=(y,x) := by
  apply Prod.ext
  · simp only [atIndex,linear,Prod.fst,Prod.snd,Nat.mul_comm y b.width,Nat.mul_add_div b.width_pos,Nat.div_eq_of_lt col,Nat.add_zero]
  · simp only [atIndex,linear,Prod.fst,Prod.snd,Nat.mul_comm y b.width,Nat.mul_add_mod,Nat.mod_eq_of_lt col]

theorem adjacent_iff (b : Board) (used : List Square) (d : RollDir) (p q : Square)
    (pin : b.inside p) (qin : b.inside q) :
    d.adjacent p q ↔ openSide (cellFor b used p) d=true ∧ Delta b d p q := by
  obtain ⟨y,x⟩ := p
  obtain ⟨v,u⟩ := q
  obtain ⟨py,px⟩ := pin
  obtain ⟨vy,ux⟩ := qin
  have decode {r c r' c' : Nat} (h : r*b.width+c=r'*b.width+c') (hc : c<b.width) (hc' : c'<b.width) :
      (r,c)=(r',c') := (decode_coords b r c hc).symm.trans ((congrArg (atIndex b) h).trans (decode_coords b r' c' hc'))
  have xlo : x<b.width := px
  have ulo : u<b.width := ux
  cases d <;> simp [RollDir.adjacent,openSide,cellFor,Delta,forward,stride,linear]
  case east =>
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨by omega,by omega⟩
    · rintro ⟨bound,h⟩
      exact Prod.mk.inj (decode (r:=y) (c:=x+1) (r':=v) (c':=u) (by omega) (by omega) ulo)
  case west =>
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨by omega,by omega⟩
    · rintro ⟨non,h⟩
      have eq := decode (r:=y) (c:=x-1) (r':=v) (c':=u) (by omega) (by omega) ulo
      obtain ⟨a,b⟩ := Prod.mk.inj eq
      exact ⟨a,by omega⟩
  case south =>
    constructor
    · rintro ⟨rfl,rfl⟩; simp [Nat.succ_mul]; omega
    · intro h
      exact Prod.mk.inj (decode (r:=y+1) (c:=x) (r':=v) (c':=u) (by rw [Nat.succ_mul]; omega) xlo ulo)
  case north =>
    constructor
    · rintro ⟨rfl,rfl⟩; simp [Nat.succ_mul]; omega
    · intro h
      exact Prod.mk.inj (decode (r:=y) (c:=x) (r':=v+1) (c':=u) (by rw [Nat.succ_mul]; omega) xlo ulo)

theorem move_to {L : Layout} (world : World L used s) (d : RollDir) (p q : Square)
    (pin : L.board.inside p) (qin : L.board.inside q) (atP : index s=linear L.board p)
    (adj : d.adjacent p q) (c : Cell) (side : openSide c d=openSide (cellFor L.board used p) d) :
    ∃ t ≤ 9*s.width+4, ∃ next, Delivers (move d c) s t () next ∧ World L used next ∧ index next=linear L.board q := by
  obtain ⟨openP,delta⟩ := (adjacent_iff L.board used d p q pin qin).mp adj
  let f := forward d
  let n := stride s.width d
  have boundary : if f then linear L.board q=index s+n else index s=linear L.board q+n := by
    simpa [f,n,Delta,atP,world.width,Layout.board] using delta
  have cell := linear_in L.board qin
  rw [world_digits,←world.length] at cell
  have space : n≤(base f s).length := by
    cases h : f <;> simp [h,base] at boundary ⊢ <;> simp [line,index] at * <;> omega
  obtain ⟨t,ht,run⟩ := perform_move d c s world.scratch (side ▸ openP) space
  refine ⟨t,ht,_,run,world.still f n,?_⟩
  have pos := shifted_index (b:=f) space
  change index (shifted f n s)=_
  cases h : f <;> simp [h] at pos boundary ⊢ <;> omega

end DiceReduction.BoardStack
