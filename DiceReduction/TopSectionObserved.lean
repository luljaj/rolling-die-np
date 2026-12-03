import DiceReduction.TopPieces

namespace DiceReduction.Network
open Tiles Printer Strip DiceSwitch

private theorem frameColumn : ∀ y : Fin 10,
    (frameDigit y 5).val = (bg y.val 5).val := by decide

private theorem background_label {w} (six : 6≤w) (gs : List Gate)
    {y x : Nat} (hy : y < 12) (hx : x<w) (outer : 5 ≤ x ∨ 10 ≤ y) :
    (render w (by omega) gs).label (y,x) = (bg y x).val := by
  rw [render_label _ _ (by omega) hx]
  by_cases frame : y<10 ∧ x<6
  · have xx : x=5 := by omega
    subst x
    simp only [printed,dif_pos frame]
    exact frameColumn ⟨y,frame.1⟩
  · simp [printed,frame,hy]

private theorem odd_label (y x z : Nat) (h : y%2=1) : (bg y x).val = (bg y z).val := by
  have tab : ∀ (t p q : Phase), t.val%2=1 → (bgPose t p).top=(bgPose t q).top := by decide
  apply tab
  dsimp [phase]; omega

variable {w : Nat} (six : 6≤w) (gs : List Gate) {vs : List Visit}
variable (r : Route (render w (by omega) gs) vs)
include r

private theorem odd (y x : Nat) (short : y<12) (par : y%2=1) (bound : x<w)
    (bgCell : 6≤x ∨ 10≤y) : VerticalAt vs (y,x) := by
  have hp : (render w (by omega) gs).inside (y,x) := ⟨by change y<13+_; omega,bound⟩
  have mid := other_cells_internal six gs r (p:=(y,x))
    (by intro h; have := congrArg Prod.fst h; dsimp at this; omega)
    (by intro h; have := congrArg Prod.fst h; dsimp at this; omega)
  apply r.vertical_of_uniform hp mid
  rintro ⟨z,u⟩ hq (side|side)
  all_goals have row := side.1; change y=z at row; subst z
  all_goals
    have hor := side.2
    simp only at hor
    rw [background_label six gs short hq.2 (by omega),
      background_label six gs short bound (by omega)]
    exact odd_label _ _ _ par

private theorem verticalEdge {y x : Nat} (lo : 6≤x) (hi : x<w) (row : y<11) :
    Uses vs (y,x) (y+1,x) := by
  by_cases p : y%2=1
  · exact (odd six gs r y x (by omega) p hi (Or.inl lo)).2
  · have down := (odd six gs r (y+1) x (by omega) (by omega) hi (Or.inl lo)).1.symm
    simpa using down

private theorem upperNeighbor (x : Nat) (lo : 6≤x) (hi : x<w) :
    ∃ z, (x+1=z ∨ z+1=x) ∧ Uses vs (0,x) (0,z) := by
  have inside : (render w (by omega) gs).inside (0,x) := ⟨by change 0<13+_; omega,hi⟩
  let i := r.time (0,x) inside
  have pos : vs[i.val].square=(0,x) := r.time_square _ _
  have mid := other_cells_internal six gs r (p:=(0,x))
    (by intro h; have := congrArg Prod.snd h; dsimp at this; omega)
    (by intro h; have := congrArg Prod.snd h; dsimp at this; omega)
  obtain ⟨early,late⟩ := mid i pos
  let a : Fin vs.length := ⟨i.val-1,by omega⟩
  let b : Fin vs.length := ⟨i.val+1,late⟩
  have ea : Uses vs (0,x) vs[a.val].square := ⟨i,a,pos,rfl,Or.inr (by dsimp [a]; omega)⟩
  have eb : Uses vs (0,x) vs[b.val].square := ⟨i,b,pos,rfl,Or.inl rfl⟩
  have diff : vs[a.val].square ≠ vs[b.val].square := by
    intro h; have := congrArg Fin.val (r.unique_index a b h); dsimp [a,b] at this; omega
  have hor : ∃ q, Uses vs (0,x) q ∧ q ≠ (1,x) := by
    by_cases h : vs[a.val].square=(1,x)
    · exact ⟨_,eb,fun e => diff (h.trans e.symm)⟩
    · exact ⟨_,ea,h⟩
  obtain ⟨⟨y,z⟩,edge,hd⟩ := hor
  obtain ⟨d,h⟩ := edge.grid_step r
  cases d with
  | north => have bad := h.1; change 0=y+1 at bad; omega
  | south =>
    have eq : (y,z) = (1,x) := Prod.ext h.1.symm h.2.symm
    exact (hd eq).elim
  | east => have Y : y=0 := h.1.symm; subst y; exact ⟨z,Or.inl h.2,edge⟩
  | west => have Y : y=0 := h.1.symm; subst y; exact ⟨z,Or.inr h.2.symm,edge⟩

/-- The unique row-zero matching outside the frame starts at column 6.
    The local frame certificate excludes the sole alternative at column 5. -/
theorem top_pair_forced (i : Nat) (room : 6+2*i+1<w) :
    Uses vs (0,6+2*i) (0,6+2*i+1) := by
  induction i with
  | zero =>
    obtain ⟨z,h,edge⟩ := upperNeighbor six gs r 6 (by decide) (by omega)
    rcases h with yes | no
    · subst z; exact edge
    · have z5 : z=5 := by omega
      subst z
      let c : Tiles.FrameBoundary.FrameCell := ⟨5,by decide⟩
      have sq : Tiles.FrameBoundary.square c = (0,5) := by decide
      have impossible := (Tiles.FrameBoundary.uses_at_frame six gs r c 1 (0,6) (by decide)).mp
        (by rw [sq]; exact edge.symm)
      exact ((by decide : uses (Tiles.EndFrame.layout.pair c) 1 ≠ true) impossible).elim
  | succ i ih =>
    obtain ⟨z,h,edge⟩ := upperNeighbor six gs r (6+2*(i+1)) (by omega) (by omega)
    rcases h with yes | no
    · subst z; exact edge
    · have zval : z=6+2*i+1 := by omega
      subst z
      have vertical := verticalEdge six gs r (y:=0) (x:=6+2*i+1) (by omega) (by omega) (by decide)
      have paired := (ih (by omega)).symm
      rcases r.only_two vertical paired (by intro h; have := congrArg Prod.fst h; contradiction) edge.symm with eq | eq
      all_goals have X := congrArg Prod.snd eq; dsimp at X; omega

private def fromFrame (p q : Square) : Bool :=
  (List.finRange 60).any fun c => FrameBoundary.square c == p && (List.finRange 4).any fun d =>
    decide ((dir d).adjacent p q) && uses (EndFrame.layout.pair c) d

private theorem fromFrame_sound {p q : Square} (check : fromFrame p q=true) : Uses vs p q := by
  obtain ⟨c,_,matchC⟩ := List.any_eq_true.mp check
  obtain ⟨whereC,hasDir⟩ := Bool.and_eq_true_iff.mp matchC
  obtain ⟨d,_,data⟩ := List.any_eq_true.mp hasDir
  obtain ⟨adj,used⟩ := Bool.and_eq_true_iff.mp data
  have eq := beq_iff_eq.mp whereC; subst p
  exact (FrameBoundary.uses_at_frame six gs r c d q (of_decide_eq_true adj)).mpr used

private def padEdge (p q : Square) : Bool := p.1 == 10 && q.1 == 11 && p.2 == q.2 && p.2 < 6
private def innerEdge (p q : Square) : Bool :=
  fromFrame p q || fromFrame q p || padEdge p q || padEdge q p
private def innerEdges : List Visit → Bool
  | x::y::rest => innerEdge x.square y.square && innerEdges (y::rest)
  | _ => true

private theorem innerActual (p : List Visit) (h : innerEdges p = true) :
    Consecutive (fun u v : Visit => Uses vs u.square v.square) p := by
  match p with
  | [] | [_] => trivial
  | u :: v :: tail =>
    obtain ⟨cur,other⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨?_,innerActual (v::tail) other⟩
    have pad (p q : Square) (k : padEdge p q = true) : Uses vs p q := by
      obtain ⟨y,x⟩ := p; obtain ⟨z,j⟩ := q
      simp only [padEdge,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at k
      obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,bound⟩ := k
      exact (odd six gs r 11 x (by decide) (by decide) (by omega) (Or.inr (by decide))).1.symm
    simp only [innerEdge,Bool.or_eq_true] at cur
    rcases cur with (((l|rev)|pd)|other)
    · exact fromFrame_sound six gs r l
    · exact (fromFrame_sound six gs r rev).symm
    · exact pad _ _ pd
    · exact (pad _ _ other).symm

private theorem outerActual (x : Nat) (low : 6≤x) (room : x+1<w)
    (horizontal : Uses vs (0,x) (0,x+1)) :
    Consecutive (fun u v : Visit => Uses vs u.square v.square) (outerTop x) := by
  have column (z : Nat) (hlo : 6≤z) (hhi : z<w) :
      Consecutive (fun u v : Visit => Uses vs u.square v.square) ((List.range 12).map fun k => backgroundVisit k z) := by
    let rec lift (ks : List Nat) (hs : ∀ k∈ks,k<12)
        (incr : Consecutive (fun i j : Nat => i+1=j) ks) :
        Consecutive (fun u v : Visit => Uses vs u.square v.square) (ks.map fun k => backgroundVisit k z) := by
      match ks with
      | [] | [_] => trivial
      | a::b::more =>
        have hb := hs b (by simp)
        have eq := incr.1
        refine ⟨?_,lift (b::more) (fun k hk => hs k (by simp [hk])) incr.2⟩
        change Uses vs (a,z) (b,z)
        rw [←eq]
        exact verticalEdge six gs r hlo hhi (by omega)
    exact lift _ (fun k hk => List.mem_range.mp hk) (by repeat constructor)
  apply Consecutive.append_of_join
  · rw [List.map_reverse]
    exact (column x low (by omega)).reverse_symm (fun h => h.symm)
  · exact column (x+1) (by omega) room
  · intro u v hu hv
    have eq1 : u = backgroundVisit 0 x := by
      change some (backgroundVisit 0 x) = some u at hu
      exact (Option.some.inj hu).symm
    have eq2 : v = backgroundVisit 0 (x+1) := by
      change some (backgroundVisit 0 (x+1)) = some v at hv
      exact (Option.some.inj hv).symm
    simpa [eq1,eq2] using horizontal

theorem top_section_observed (even : w%2=0) (p : PhysicalPiece) (hp : p∈(topSection six even gs).pieces) :
    Consecutive (fun u v : Visit => Uses vs u.square v.square) p.visits ∧ 2 ≤ p.visits.length := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have room := List.mem_range.mp hj
  by_cases small : j<4
  · simp only [initialPiece,dif_pos small]
    let index : Fin 4 := ⟨j,small⟩
    have ok : ∀ i : Fin 4, innerEdges (innerTop i) = true ∧ 2 ≤ (innerTop i).length := by decide
    exact ⟨innerActual six gs r _ (ok index).1,(ok index).2⟩
  · simp only [initialPiece,dif_neg small]
    have xl : leftLane j=6+2*(j-4) := by unfold leftLane; omega
    have space : leftLane j+1<w := by unfold leftLane; omega
    refine ⟨outerActual six gs r _ (by omega) space (by rw [xl]; exact top_pair_forced six gs r _ (by omega)),?_⟩
    simp [outerTop]

theorem bottom_section_observed (even : w%2=0) (p : PhysicalPiece)
    (hp : p∈(bottomSection (w:=w) (by omega) gs even).pieces) :
    Consecutive (fun u v : Visit => Uses vs u.square v.square) p.visits ∧ 2 ≤ p.visits.length := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have size := List.mem_range.mp hi
  exact ⟨⟨bottom_pair_forced six gs r i (by omega),trivial⟩,Nat.le_refl 2⟩

end DiceReduction.Network
