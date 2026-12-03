import DiceReduction.FixedStart

namespace DiceReduction
open DiceSwitch Printer

/-- The three faces visible in the prescribed initial pose determine all
    six labels, including the handedness of the die. -/
structure InitialFaces where
  top : Fin 7
  east : Fin 7
  south : Fin 7

def InitialFaces.labels (p : InitialFaces) : List Nat :=
  [p.top,p.east,p.south,7-p.south.val,7-p.east.val,7-p.top.val]

def InitialFaces.standard (p : InitialFaces) : Prop :=
  p.labels.Perm [1,2,3,4,5,6]

def InitialFaces.digit (p : InitialFaces) : Nat → Nat
  | 1 => p.top
  | 2 => p.east
  | 3 => p.south
  | 4 => 7-p.south.val
  | 5 => 7-p.east.val
  | 6 => 7-p.top.val
  | _ => 0

def InitialFaces.mark (p : InitialFaces) (q : Pose) : Pose :=
  ⟨p.digit q.top,p.digit q.eastFace,p.digit q.southFace⟩

theorem InitialFaces.valid {p : InitialFaces} (s : p.standard) {d : Nat} (hd : 1≤d ∧ d≤6) :
    1≤p.digit d ∧ p.digit d≤6 := by
  have inside : p.digit d ∈ p.labels := by
    match d with
    | 1 | 2 | 3 | 4 | 5 | 6 => simp [digit,labels]
    | 0 | _+7 => omega
  have := s.mem_iff.mp inside
  simp at this
  omega

private theorem digit_lookup (p : InitialFaces) (i : Fin 6) :
    p.digit (i.val+1)=p.labels[i.val]'(i.isLt) := by
  obtain ⟨n,h⟩ := i
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | _+6 => omega

theorem InitialFaces.inj {p : InitialFaces} (s : p.standard) {a b : Nat}
    (ha : 1≤a ∧ a≤6) (hb : 1≤b ∧ b≤6) (eq : p.digit a=p.digit b) : a=b := by
  let i : Fin 6 := ⟨a-1,by omega⟩
  let j : Fin 6 := ⟨b-1,by omega⟩
  have ia : i.val+1=a := by dsimp [i]; omega
  have jb : j.val+1=b := by dsimp [j]; omega
  have q : p.digit (i.val+1)=p.digit (j.val+1) := by rw [ia,jb,eq]
  have v := ((digit_lookup p i).symm.trans q).trans (digit_lookup p j)
  have nd := s.symm.nodup (by decide)
  have less := List.pairwise_iff_getElem.mp nd
  by_cases l : i.val<j.val
  · exact (less i j (by exact i.isLt) (by exact j.isLt) l v).elim
  by_cases r : j.val<i.val
  · exact (less j i (by exact j.isLt) (by exact i.isLt) r v.symm).elim
  omega

def InitialFaces.board (p : InitialFaces) (s : p.standard) (b : Board) : Board where
  width := b.width
  height := b.height
  digits := b.digits.map p.digit
  width_pos := b.width_pos
  height_pos := b.height_pos
  size_eq := by simp [b.size_eq]
  valid := by
    intro d hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    exact p.valid s (b.valid a ha)

theorem InitialFaces.label (p : InitialFaces) (s : p.standard) (b : Board) (q : Square) :
    (p.board s b).label q=p.digit (b.label q) := by
  simp only [Board.label,board,List.getElem?_map]
  split
  · cases b.digits[q.1*b.width+q.2]? <;> rfl
  · rfl

private theorem faces_bounds : ∀ i : Fin 24,
    1≤(pose i).top ∧ (pose i).top≤6 ∧ 1≤(pose i).eastFace ∧ (pose i).eastFace≤6 ∧
    1≤(pose i).southFace ∧ (pose i).southFace≤6 := by decide

theorem InitialFaces.commutes (p : InitialFaces) (i : Fin 24) (d : RollDir) :
    p.mark (d.roll (pose i))=d.roll (p.mark (pose i)) := by
  have opp (n : Nat) (h : 1≤n ∧ n≤6) : p.digit (7-n)=7-p.digit n := by
    match n with
    | 0 | _+7 => omega
    | 1 | 2 | 3 => rfl
    | 4 | 5 | 6 => simp [digit,Nat.sub_sub_self (Nat.le_of_lt (Fin.isLt _))]
  obtain ⟨t,T,e,E,f,F⟩ := faces_bounds i
  cases d <;> simp [RollDir.roll,mark,DiceSwitch.east,DiceSwitch.south,north,west,
    opp _ ⟨t,T⟩,opp _ ⟨e,E⟩,opp _ ⟨f,F⟩]

/-- Route on the physical die with the given face labels. Rotation indices
    refer to positions relative to the prescribed initial pose. -/
structure MarkedRoute (p : InitialFaces) (b : Board) (vs : List Visit) : Prop where
  squares : (vs.map Visit.square).Perm b.squares
  labels : ∀ v ∈ vs, (p.mark (pose v.orientation)).top=b.label v.square
  moves : Consecutive (fun u v => ∃ d : RollDir, d.adjacent u.square v.square ∧
    d.roll (p.mark (pose u.orientation))=p.mark (pose v.orientation)) vs

theorem Board.valid_inside {b : Board} {q : Square} (h : b.inside q) :
    1≤b.label q ∧ b.label q≤6 := by
  have next : (q.1+1)*b.width≤b.height*b.width := Nat.mul_le_mul_right b.width h.1
  have bound : q.1*b.width+q.2<b.digits.length := by
    have x := h.2
    rw [b.size_eq]
    rw [Nat.add_mul,Nat.one_mul] at next
    omega
  unfold Board.inside at h
  simp only [Board.label,if_pos h,List.getElem?_eq_getElem bound,Option.getD_some]
  exact b.valid _ (List.getElem_mem bound)

private theorem roll_index (d : RollDir) (i : Fin 24) : ∃ j, d.roll (pose i)=pose j := by
  obtain ⟨e,w,s,n⟩ := closed_under_rolls i
  cases d with
  | north => exact (List.mem_ofFn.mp n).imp fun _ h => h.symm
  | east => exact (List.mem_ofFn.mp e).imp fun _ h => h.symm
  | south => exact (List.mem_ofFn.mp s).imp fun _ h => h.symm
  | west => exact (List.mem_ofFn.mp w).imp fun _ h => h.symm

theorem marked_step_iff {p : InitialFaces} (s : p.standard) (u v : Visit) :
    (∃ d : RollDir, d.adjacent u.square v.square ∧
      d.roll (p.mark (pose u.orientation))=p.mark (pose v.orientation)) ↔ LegalMove u v := by
  have convert (d : RollDir) :
      d.roll (p.mark (pose u.orientation))=p.mark (pose v.orientation) ↔
      d.roll (pose u.orientation)=pose v.orientation := by
    obtain ⟨i,hi⟩ := roll_index d u.orientation
    rw [← p.commutes,hi]
    constructor
    · intro eq
      obtain ⟨a,b,c,d,e,f⟩ := faces_bounds i
      obtain ⟨a',b',c',d',e',f'⟩ := faces_bounds v.orientation
      have top := p.inj s ⟨a,b⟩ ⟨a',b'⟩ (congrArg Pose.top eq)
      have east := p.inj s ⟨c,d⟩ ⟨c',d'⟩ (congrArg Pose.eastFace eq)
      have south := p.inj s ⟨e,f⟩ ⟨e',f'⟩ (congrArg Pose.southFace eq)
      cases h : pose i; cases l : pose v.orientation; simp_all
    · exact congrArg _
  simp only [convert]
  constructor
  · rintro ⟨d,h⟩
    cases d with
    | north => exact Or.inl h
    | east => exact Or.inr (Or.inl h)
    | south => exact Or.inr (Or.inr (Or.inl h))
    | west => exact Or.inr (Or.inr (Or.inr h))
  · rintro (n|e|s|w)
    · exact ⟨.north,n⟩
    · exact ⟨.east,e⟩
    · exact ⟨.south,s⟩
    · exact ⟨.west,w⟩

private theorem consec_congr {α : Type} {r s : α → α → Prop} (same : ∀ a b, r a b ↔ s a b)
    (xs : List α) : Consecutive r xs ↔ Consecutive s xs := by
  match xs with
  | [] | [_] => rfl
  | a::b::more => exact and_congr (same a b) (consec_congr same (b::more))

/-- Reprinting each digit in the prescribed face labels preserves every
    route, including its full initial orientation. -/
theorem marked_route_iff (p : InitialFaces) (s : p.standard) (b : Board) (vs : List Visit) :
    MarkedRoute p (p.board s b) vs ↔ Route b vs := by
  have moves := consec_congr (marked_step_iff s) vs
  constructor
  · intro r
    refine ⟨r.squares,?_,moves.mp r.moves⟩
    intro v hv
    have inside := (b.mem_squares _).mp (r.squares.mem_iff.mp (List.mem_map.mpr ⟨v,hv,rfl⟩))
    have top := faces_bounds v.orientation
    exact p.inj s ⟨top.1,top.2.1⟩ (Board.valid_inside inside) (by
      simpa only [InitialFaces.mark,InitialFaces.label] using r.labels v hv)
  · intro r
    refine ⟨r.squares,?_,moves.mpr r.moves⟩
    intro v hv
    exact (congrArg p.digit (r.labels v hv)).trans (p.label s b _).symm

theorem compiled_marked_start_iff (p : InitialFaces) (s : p.standard) {w : Nat} (six : 6≤w)
    (gs : List Strip.Gate) :
    (∃ tail, MarkedRoute p (p.board s (render w (by omega) gs)) (originVisit::tail)) ↔
      Solvable (render w (by omega) gs) := by
  simp only [marked_route_iff]
  exact fixed_start_iff six gs

end DiceReduction
