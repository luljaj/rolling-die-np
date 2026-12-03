import DiceReduction.SwitchBand
import DiceReduction.PortNetwork

namespace DiceReduction.Printer
open DiceSwitch Strip Network

def endRow (gs : List Gate) : Nat := 12+spanSum gs

theorem bottom_digit {w} (wp : 0<w) (gs : List Gate) (x : Nat) (hx : x<w) :
    (render w wp gs).label (endRow gs,x) = (bg 0 x).val := by
  rw [render_label _ _ (by unfold endRow; omega) hx]
  simp only [endRow,printed,dif_neg (show ¬(12+spanSum gs<10 ∧ x<6) by omega),
    if_neg (show ¬12+spanSum gs<12 by omega)]
  have skip := body_skip w gs [] 0 x
  simp only [List.append_nil,Nat.add_zero,bodyDigit] at skip
  simpa [Nat.add_sub_cancel_left] using congrArg Subtype.val skip

private theorem penult_digit {w} (wp : 0<w) (gs : List Gate) (x : Nat) (hx : x<w) :
    (render w wp gs).label (11+spanSum gs,x) = 3 := by
  have before := label_before_body wp gs [] x hx
  rw [List.append_nil] at before
  exact before.trans ((by decide : ∀ x : Phase, (bgPose 3 x).top=3) _)

theorem bottom_up {w} (six : 6≤w) (gs : List Gate) {vs : List Visit}
    (r : Route (render w (by omega) gs) vs) (x : Nat) (hx : x<w) :
    Uses vs (endRow gs,x) (11+spanSum gs,x) := by
  let p : Square := (11+spanSum gs,x)
  have inside : (render w (by omega) gs).inside p := ⟨by change 11+_ < 13+_; omega,hx⟩
  have middle : InternalVisit vs p := other_cells_internal six _ r
    (by intro e; have := congrArg Prod.fst e; change 11+_ = 0 at this; omega)
    (by intro e; have := congrArg Prod.fst e; change 11+_ = 0 at this; omega)
  have uniform : UniformAt (render w (by omega) gs) p := by
    rintro ⟨y,z⟩ hq (adj|adj)
    all_goals have row : y=11+spanSum gs := adj.1.symm
    all_goals subst y; exact (penult_digit _ gs z hq.2).trans (penult_digit _ gs x hx).symm
  have edge := (r.vertical_of_uniform inside middle uniform).2.symm
  change Uses vs (11+spanSum gs+1,x) _ at edge
  rwa [show 11+spanSum gs+1=endRow gs by unfold endRow; omega] at edge

theorem bottom_neighbor {w} (six : 6≤w) (gs : List Gate) {vs : List Visit}
    (r : Route (render w (by omega) gs) vs) (x : Nat) (hx : x<w) :
    ∃ z, (x+1 = z ∨ z+1=x) ∧ Uses vs (endRow gs,x) (endRow gs,z) := by
  let b := render w (by omega) gs
  let p : Square := (endRow gs,x)
  have inside : b.inside p := ⟨by change 12+_ < 13+_; omega,hx⟩
  let t := r.time p inside
  have pos : vs[t.val].square=p := r.time_square _ _
  have mid : InternalVisit vs p := other_cells_internal six gs r
    (by intro eq; have := congrArg Prod.fst eq; change 12+_ = 0 at this; omega)
    (by intro eq; have := congrArg Prod.fst eq; change 12+_ = 0 at this; omega)
  obtain ⟨lo,hi⟩ := mid _ pos
  let u : Fin vs.length := ⟨t.val-1,by omega⟩
  let v : Fin vs.length := ⟨t.val+1,hi⟩
  have left : Uses vs p vs[u.val].square := ⟨_,_,pos,rfl,Or.inr (by dsimp [u]; omega)⟩
  have right : Uses vs p vs[v.val].square := ⟨_,_,pos,rfl,Or.inl rfl⟩
  have distinct : vs[u.val].square ≠ vs[v.val].square := by
    intro eq; have := congrArg Fin.val (r.unique_index u v eq); dsimp [u,v] at this; omega
  have rem : ∃ q, Uses vs p q ∧ q ≠ (11+spanSum gs,x) := by
    by_cases h : vs[u.val].square = (11+spanSum gs,x)
    · exact ⟨_,right,fun eq => distinct (h.trans eq.symm)⟩
    · exact ⟨_,left,h⟩
  obtain ⟨⟨y,z⟩,used,notUp⟩ := rem
  have inB := used.second_inside r
  have ylim : y<13+spanSum gs := inB.1
  obtain ⟨d,grid⟩ := used.grid_step r
  cases d with
  | north =>
    have row : 12+spanSum gs=y+1 := grid.1
    exact (notUp (Prod.ext (by dsimp;omega) grid.2.symm)).elim
  | south => have row : 12+spanSum gs+1=y := grid.1; omega
  | east =>
    have same : y=endRow gs := grid.1.symm
    subst y; exact ⟨z,Or.inl grid.2,used⟩
  | west =>
    have same : y=endRow gs := grid.1.symm
    subst y; exact ⟨z,Or.inr grid.2.symm,used⟩

/-- The bottom-row horizontal matching is forced from the left edge. -/
theorem bottom_pair_forced {w} (six : 6≤w) (gs : List Gate) {vs : List Visit}
    (r : Route (render w (by omega) gs) vs) (i : Nat) (bound : 2*i+1<w) :
    Uses vs (endRow gs,2*i) (endRow gs,2*i+1) := by
  induction i with
  | zero =>
    obtain ⟨z,step,edge⟩ := bottom_neighbor six gs r 0 (by omega)
    rcases step with e|e
    · subst z; exact edge
    · omega
  | succ i ih =>
    obtain ⟨z,step,edge⟩ := bottom_neighbor six gs r (2*(i+1)) (by omega)
    rcases step with e|e
    · subst z; exact edge
    · have prior : z=2*i+1 := by omega
      subst z
      have up := bottom_up six gs r (2*i+1) (by omega)
      have paired := (ih (by omega)).symm
      have distinct : (11+spanSum gs,2*i+1) ≠ (endRow gs,2*i) := by
        intro h; have := congrArg Prod.snd h; dsimp at this; omega
      rcases r.only_two up paired distinct edge.symm with a|a
      all_goals have := congrArg Prod.snd a; dsimp at this; omega

noncomputable def capVisit (gs : List Gate) (x : Nat) : Visit :=
  ⟨(endRow gs,x),bgRotation 0 x⟩

theorem bottom_poses {w} (six : 6≤w) (gs : List Gate) {vs : List Visit}
    (r : Route (render w (by omega) gs) vs) (x : Nat) (hx : x<w) :
    ∀ hp : (render w (by omega) gs).inside (endRow gs,x),
    r.orientationAt _ hp = (capVisit gs x).orientation := by
  intro hp
  have low : (render w (by omega) gs).inside (11+spanSum gs,x) := ⟨by change 11+_ < 13+_; omega,hx⟩
  have edge := bottom_up six gs r x hx
  have northStep := r.used_roll (d:=.north) hp low edge
    (show endRow gs=11+spanSum gs+1 ∧ x=x by unfold endRow; omega)
  have labels := (r.orientationAt_top _ hp).trans (bottom_digit _ gs x hx)
  have northLabel := (congrArg Pose.top northStep).trans ((r.orientationAt_top _ low).trans (penult_digit _ gs x hx))
  have pin : ∀ (p : Fin 24) (x : Phase), (pose p).top=(bgPose 0 x).top →
      (north (pose p)).top=3 → pose p=bgPose 0 x := by decide
  exact pose_injective _ _ ((pin _ _ labels northLabel).trans (bgRotation_eq 0 x).symm)

noncomputable def bottomPiece (gs : List Gate) (i : Nat) : PhysicalPiece :=
  ⟨⟨.seam (endRow gs) (2*i),.seam (endRow gs) (2*i+1)⟩,[capVisit gs (2*i),capVisit gs (2*i+1)]⟩

theorem bottom_valid {w} (wp : 0<w) (gs : List Gate) (i : Nat) (h : 2*i+1<w) :
    ValidStrand (render w wp gs) (bottomPiece gs i).visits := by
  have label (x : Nat) (hx : x<w) : (pose (capVisit gs x).orientation).top =
      (render w wp gs).label (capVisit gs x).square := by
    change (pose (bgRotation 0 x)).top=(render w wp gs).label (endRow gs,x)
    rw [bottom_digit _ _ _ hx]
    exact congrArg Pose.top (bgRotation_eq 0 x)
  refine ⟨by simp [bottomPiece],?_,?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl|tail
    · exact label _ (by omega)
    · rw [List.mem_singleton] at tail; subst v; exact label _ h
  · apply And.intro _ trivial
    apply Or.inr; apply Or.inl; constructor
    · exact ⟨rfl,rfl⟩
    · change east (pose (bgRotation 0 (2*i)))=pose (bgRotation 0 (2*i+1))
      rw [bgRotation_eq,bgRotation_eq]
      have phaseNext : phase (2*i+1) = phase ((phase (2*i)).val+1) := by apply Fin.ext; dsimp [phase]; omega
      rw [phaseNext]
      exact (by decide : ∀ q : Phase, east (bgPose 0 q)=bgPose 0 (phase (q.val+1))) _

private theorem all_pairs (k : Nat) : ((List.range k).flatMap (fun i => [2*i,2*i+1]))=List.range (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,ih,show 2*(k+1)=2*k+2 by omega]
    simp [List.range_succ,List.append_assoc]

theorem bottom_partition {w : Nat} (even : w%2=0) (gs : List Gate) :
    (((List.range (w/2)).map (bottomPiece gs)).flatMap PhysicalPiece.visits).map Visit.square =
      (List.range w).map (fun x => (endRow gs,x)) := by
  have eq := congrArg (List.map (fun x => (endRow gs,x))) (all_pairs (w/2))
  rw [show 2*(w/2)=w by omega] at eq
  simpa [List.flatMap_map,List.map_flatMap,bottomPiece,capVisit,Function.comp_def] using eq

end DiceReduction.Printer
