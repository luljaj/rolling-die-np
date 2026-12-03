import DiceReduction.SwitchBoardCore

namespace DiceReduction
open DiceSwitch

set_option maxHeartbeats 0
set_option maxRecDepth 12000

noncomputable def Route.orientationAt {b vs} (r : Route b vs) (p : Square) (hp : b.inside p) :
    Fin 24 := vs[(r.time p hp).val].orientation

theorem Route.orientationAt_top {b vs} (r : Route b vs) (p : Square) (hp : b.inside p) :
    (pose (r.orientationAt p hp)).top = b.label p := by
  have eq := r.labels vs[(r.time p hp).val] (List.getElem_mem _)
  rwa [r.time_square _ _] at eq

private theorem unique_direction {d e : RollDir} {p q : Square}
    (h : d.adjacent p q) (g : e.adjacent p q) : d=e := by
  cases d <;> cases e <;> first | rfl | unfold RollDir.adjacent at *; omega

theorem Route.used_roll {b vs} (r : Route b vs) {p q} {d : RollDir} (hp : b.inside p)
    (hq : b.inside q) (edge : Uses vs p q) (adj : d.adjacent p q) :
    d.roll (pose (r.orientationAt p hp)) = pose (r.orientationAt q hq) := by
  have legal := r.step_neighbor ((r.uses_time hp hq).mp edge)
  have extract (e : RollDir) (v : StepIn e vs[(r.time p hp).val] vs[(r.time q hq).val]) := by
    have coord := v.1
    rw [r.time_square p hp,r.time_square q hq] at coord
    have eq := unique_direction coord adj
    subst e
    exact v.2
  rcases legal with n|e|s|w
  · exact extract _ n
  · exact extract _ e
  · exact extract _ s
  · exact extract _ w

private theorem collar_direction (s : SwitchSite) (l : Layer) (i : Cell) :
    (if i.val<5 then RollDir.north else RollDir.south).adjacent (s.core (l,i)) (s.collar l i) := by
  by_cases top : i.val<5 <;> simp [top,RollDir.adjacent,SwitchSite.core,SwitchSite.collar,SwitchSite.atRC,
    coreRow,collarRow,Nat.add_assoc]

private def ringDirection (d : RollDir) (i j : Cell) : Prop :=
  match d with
  | .east => ((i.val<5) ↔ (j.val<5)) ∧ col i+1=col j
  | .west => ((i.val<5) ↔ (j.val<5)) ∧ col j+1=col i
  | .south => i.val<5 ∧ ¬j.val<5 ∧ col i=col j
  | .north => ¬i.val<5 ∧ j.val<5 ∧ col i=col j

private theorem decode_direction (s : SwitchSite) (l : Layer) (i j : Cell) (d : RollDir)
    (adj : d.adjacent (s.core (l,i)) (s.core (l,j))) : ringDirection d i j := by
  have relative : d.adjacent (coreRow l i,col i) (coreRow l j,col j) := by
    cases d <;> simp only [RollDir.adjacent,SwitchSite.core,SwitchSite.atRC] at adj ⊢ <;> omega
  have tab : ∀ (l : Layer) (i j : Cell), ∀ d : RollDir,
      d.adjacent (coreRow l i,col i) (coreRow l j,col j) → ringDirection d i j := by
    intro l i j d
    cases d <;> revert j i l <;> unfold ringDirection <;> decide
  exact tab l i j d relative

private theorem compatible_of_ring {f : Cell → Pose} {i j : Cell} {d : RollDir}
    (coords : ringDirection d i j) (roll : d.roll (f i)=f j) :
    compatibleWith f i j=true := by
  unfold compatibleWith
  cases d with
  | east =>
    obtain ⟨same,x⟩ := coords
    simp [propext same,x,show east (f i)=f j from roll]
  | west =>
    obtain ⟨same,x⟩ := coords
    simp [propext same,x,show west (f i)=f j from roll]
  | south =>
    obtain ⟨it,jb,x⟩ := coords
    simp [it,jb,x,show south (f i)=f j from roll]
  | north =>
    obtain ⟨ib,jt,x⟩ := coords
    simp [ib,jt,x,show north (f i)=f j from roll]

/-- Extract the formal local observation from an arbitrary board route.
    The required collar roll and reciprocal within-core edge are consequences
    of the printed digits and the route, not supplied by the caller. -/
noncomputable def PrintedSwitch.observation {b s ref vs} (h : PrintedSwitch b s ref) (r : Route b vs)
    (ends : EndpointsOutside vs s) (l : Layer) : ObservedCore (layerStart ref l) where
  observed := fun i => r.orientationAt (s.core (l,i)) (h.core_inside _)
  mate := h.mate r ends l
  reciprocal := h.mate_reciprocal r ends l
  printed := fun i => (r.orientationAt_top _ _).trans (h.cores l i)
  collar := by
    intro i
    obtain roll := r.used_roll (h.core_inside (l,i)) (h.collar_inside l i)
      (h.collar_used r ends l i) (collar_direction s l i)
    have digit := (congrArg Pose.top roll).trans ((r.orientationAt_top _ _).trans (h.collars l i))
    by_cases top : i.val<5 <;> simpa [towardCollar,top,RollDir.roll] using digit
  rolls := by
    intro i
    let j := h.mate r ends l i
    have edge := h.mate_used r ends l i
    obtain ⟨d,adj⟩ := edge.grid_step r
    apply compatible_of_ring (d := d)
    · exact decode_direction s l i j d adj
    · exact r.used_roll _ _ edge adj

end DiceReduction
