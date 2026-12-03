import DiceReduction.SwitchBoardStrip

namespace DiceReduction
open DiceSwitch

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem SwitchSite.core_injective (s : SwitchSite) {v w : Node} (eq : s.core v = s.core w) : v=w := by
  have y := congrArg Prod.fst eq
  have x := congrArg Prod.snd eq
  change s.row+coreRow v.1 v.2 = s.row+coreRow w.1 w.2 at y
  change s.column+col v.2 = s.column+col w.2 at x
  have inj : ∀ (a b : Layer) (i j : Cell), coreRow a i = coreRow b j → col i = col j →
      (a,i) = (b,j) := by decide
  exact inj _ _ _ _ (Nat.add_left_cancel y) (Nat.add_left_cancel x)

theorem PrintedSwitch.core_inside {b s ref} (h : PrintedSwitch b s ref) (v : Node) :
    b.inside (s.core v) := h.inside (switch_bounds.1 _ _).1 (switch_bounds.2 _)

theorem PrintedSwitch.collar_inside {b s ref} (h : PrintedSwitch b s ref) (l : Layer) (i : Cell) :
    b.inside (s.collar l i) := h.inside (switch_bounds.1 _ _).2 (switch_bounds.2 _)

theorem PrintedSwitch.collar_used {b s ref vs} (h : PrintedSwitch b s ref) (r : Route b vs)
    (ends : EndpointsOutside vs s) (l : Layer) (i : Cell) :
    Uses vs (s.core (l,i)) (s.collar l i) := by
  have vert := h.collar_vertical r ends l i
  by_cases top : i.val<5
  · simpa [VerticalAt, SwitchSite.core, SwitchSite.collar, SwitchSite.atRC, coreRow,
      collarRow,top,Nat.add_assoc] using vert.2.symm
  · have edge := vert.1.symm
    unfold SwitchSite.core SwitchSite.collar SwitchSite.atRC coreRow collarRow at *
    simp only [top,if_false] at *
    rwa [show s.row+(5*l.val+3)-1=s.row+(5*l.val+2) by omega] at edge

private theorem collar_ne_core (s : SwitchSite) (l : Layer) (i j : Cell) :
    s.collar l i ≠ s.core (l,j) := by
  intro eq
  have diff : ∀ (t : Layer) (a z : Cell), collarRow t a ≠ coreRow t z := by decide
  exact diff l i j (Nat.add_left_cancel (congrArg Prod.fst eq))

/-- Every in-window neighbor of a core square other than its own collar
    is another cell of the same core. -/
private theorem remaining_square {s : SwitchSite} {l : Layer} {i : Cell} {q : Square}
    (a : s.active q.2) (grid : ∃ d : RollDir, d.adjacent (s.core (l,i)) q)
    (distinct : q ≠ s.collar l i) : ∃ j, s.core (l,j)=q := by
  obtain ⟨d,adj⟩ := grid
  have y : q.1 = s.row+(5*l.val+1) ∨ q.1 = s.row+(5*l.val+2) := by
    have neq : ¬ (q.1 = s.row+collarRow l i ∧ q.2=s.column+col i) :=
      fun e => distinct (Prod.ext e.1 e.2)
    by_cases top : i.val<5 <;> cases d <;>
      simp [RollDir.adjacent,SwitchSite.core,SwitchSite.atRC,coreRow,collarRow,top] at adj neq <;> omega
  let x := q.2 - s.column
  have hx : x<5 := by unfold x; unfold SwitchSite.active at a; omega
  have coord : s.column+x=q.2 := by unfold x; unfold SwitchSite.active at a; omega
  rcases y with top | bot
  · refine ⟨⟨x,by omega⟩, Prod.ext ?_ ?_⟩
    · change s.row+coreRow l _ = _; simpa [coreRow,hx] using top.symm
    · change s.column+col _ = _; simpa [col,hx] using coord
  · refine ⟨⟨9-x,by omega⟩, Prod.ext ?_ ?_⟩
    · change s.row+coreRow l _ = _
      simpa [coreRow,show ¬ 9-x<5 by omega] using bot.symm
    · change s.column+col _ = _
      simpa [col,show ¬ 9-x<5 by omega,show 9-(9-x)=x by omega] using coord

theorem PrintedSwitch.core_neighbor {b s ref vs} (h : PrintedSwitch b s ref) (r : Route b vs)
    (ends : EndpointsOutside vs s) (l : Layer) (i : Cell) :
    ∃ j, Uses vs (s.core (l,i)) (s.core (l,j)) := by
  let p := s.core (l,i)
  let t := r.time p (h.core_inside _)
  have entry : vs[t.val].square = p := r.time_square _ _
  have inX : s.active (s.column+col i) := by unfold SwitchSite.active; have := switch_bounds.2 i; omega
  obtain ⟨lo,hi⟩ := ends _ _ (switch_bounds.1 l i).1 (Or.inl inX) t entry
  let pr : Fin vs.length := ⟨t.val-1,by omega⟩
  let nx : Fin vs.length := ⟨t.val+1,hi⟩
  have left : Uses vs p vs[pr.val].square := ⟨t,pr,entry,rfl,Or.inr (by dsimp [pr]; omega)⟩
  have right : Uses vs p vs[nx.val].square := ⟨t,nx,entry,rfl,Or.inl rfl⟩
  have distinct : vs[pr.val].square ≠ vs[nx.val].square := by
    intro e; have := congrArg Fin.val (r.unique_index _ _ e); dsimp [pr,nx] at this; omega
  have other : ∃ q, Uses vs p q ∧ q ≠ s.collar l i := by
    by_cases hc : vs[pr.val].square = s.collar l i
    · exact ⟨_,right,fun e => distinct (hc.trans e.symm)⟩
    · exact ⟨_,left,hc⟩
  obtain ⟨q,used,away⟩ := other
  have active := h.no_side_exit r ends (switch_bounds.1 l i).1 inX used
  obtain ⟨j,rfl⟩ := remaining_square active (used.grid_step r) away
  exact ⟨j,used⟩

theorem PrintedSwitch.core_neighbor_unique {b s ref vs} (h : PrintedSwitch b s ref) (r : Route b vs)
    (ends : EndpointsOutside vs s) {l : Layer} {i j k : Cell}
    (ej : Uses vs (s.core (l,i)) (s.core (l,j))) (ek : Uses vs (s.core (l,i)) (s.core (l,k))) : j=k := by
  rcases r.only_two (h.collar_used r ends l i) ek (collar_ne_core s l i k) ej with bad | eq
  · exact ((collar_ne_core s l i j) bad.symm).elim
  · exact congrArg Prod.snd (s.core_injective eq)

noncomputable def PrintedSwitch.mate {b s ref vs} (h : PrintedSwitch b s ref) (r : Route b vs)
    (ends : EndpointsOutside vs s) (l : Layer) (i : Cell) : Cell :=
  Classical.choose (h.core_neighbor r ends l i)

theorem PrintedSwitch.mate_used {b s ref vs} (h : PrintedSwitch b s ref) (r : Route b vs)
    (ends : EndpointsOutside vs s) (l : Layer) (i : Cell) :
    Uses vs (s.core (l,i)) (s.core (l,h.mate r ends l i)) :=
  Classical.choose_spec (h.core_neighbor r ends l i)

theorem PrintedSwitch.mate_reciprocal {b s ref vs} (h : PrintedSwitch b s ref) (r : Route b vs)
    (ends : EndpointsOutside vs s) (l : Layer) (i : Cell) :
    h.mate r ends l (h.mate r ends l i) = i :=
  h.core_neighbor_unique r ends (h.mate_used _ _ _ _) (h.mate_used _ _ _ _).symm

end DiceReduction
