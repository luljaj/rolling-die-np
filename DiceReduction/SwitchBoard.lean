import DiceReduction.SwitchBoardObserved

namespace DiceReduction
open DiceSwitch

set_option maxHeartbeats 0
set_option maxRecDepth 12000

def bottomNode (l : Fin 3) (x : Fin 5) : Node :=
  (⟨l.val,by omega⟩,⟨9-x.val,by omega⟩)
def upperNode (l : Fin 3) (x : Fin 5) : Node :=
  (⟨l.val+1,by omega⟩,⟨x.val,by omega⟩)

/-- Five successive squares of one seam, including the core cells at both
    ends. Its middle three visits are outside all cores. -/
def seamSquare (s : SwitchSite) (l : Fin 3) (x a : Fin 5) : Square :=
  s.atRC (5*l.val+2+a.val) x.val

private theorem seam_ends (s : SwitchSite) (l : Fin 3) (x : Fin 5) :
    seamSquare s l x 0=s.core (bottomNode l x) ∧ seamSquare s l x 4=s.core (upperNode l x) := by
  simp [SwitchSite.core,seamSquare,SwitchSite.atRC,bottomNode,upperNode,coreRow,col,
    show ¬9-x.val<5 by omega,x.isLt,show 9-(9-x.val)=x.val by omega] <;> omega

private theorem seam_interior (s : SwitchSite) (l : Fin 3) (x a : Fin 5)
    (edge : a.val=1 ∨ a.val=2 ∨ a.val=3) (v : Node) : seamSquare s l x a ≠ s.core v := by
  intro eq
  have y := Nat.add_left_cancel (congrArg Prod.fst eq)
  have different : ∀ (l : Fin 3) (a : Fin 5) (j : Layer) (i : Cell), a.val=1 ∨ a.val=2 ∨ a.val=3 →
      5*l.val+2+a.val ≠ coreRow j i := by decide
  exact different l a _ _ edge y

private theorem shape_of_seam : ∀ (l : Layer) (i : Cell), hasSeam (l,i)=true →
    let band : Fin 3 := ⟨(if i.val<5 then l.val-1 else l.val)%3,Nat.mod_lt _ (by decide)⟩
    let x : Fin 5 := ⟨col i % 5,Nat.mod_lt _ (by decide)⟩
    ((l,i)=bottomNode band x ∧ across (l,i)=upperNode band x) ∨
    ((l,i)=upperNode band x ∧ across (l,i)=bottomNode band x) := by decide

theorem PrintedSwitch.seam_inside {b s ref} (h : PrintedSwitch b s ref) (l : Fin 3) (x a : Fin 5) :
    b.inside (seamSquare s l x a) := h.inside (by omega) (by omega)

/-- Each of the four edges in the seam is forced. The two uniform collar
    cells occupy seam positions one and three, so together they already
    account for all four edges without making any assumption on position two. -/
theorem PrintedSwitch.seam_edges {b s ref vs} (h : PrintedSwitch b s ref) (r : Route b vs)
    (ends : EndpointsOutside vs s) (l : Fin 3) (x : Fin 5) (a : Fin 4) :
    Uses vs (seamSquare s l x ⟨a.val,by omega⟩) (seamSquare s l x ⟨a.val+1,by omega⟩) := by
  have low := h.collar_vertical r ends (bottomNode l x).1 (bottomNode l x).2
  have high := h.collar_vertical r ends (upperNode l x).1 (upperNode l x).2
  have l1 : s.collar (bottomNode l x).1 (bottomNode l x).2 = seamSquare s l x 1 := by
    simp [SwitchSite.collar,SwitchSite.atRC,seamSquare,bottomNode,collarRow,col,
      show ¬9-x.val<5 by omega,show 9-(9-x.val)=x.val by omega,Nat.add_assoc]
  have h3 : s.collar (upperNode l x).1 (upperNode l x).2 = seamSquare s l x 3 := by
    simp [SwitchSite.collar,SwitchSite.atRC,seamSquare,upperNode,collarRow,col,x.isLt]; omega
  rw [l1] at low
  rw [h3] at high
  have n0 := low.1.symm; have n1 := low.2
  have n2 := high.1.symm; have n3 := high.2
  have ax : ∀ a : Fin 4, a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by decide
  rcases ax a with q | q | q | q <;> subst a <;>
    simp [seamSquare,SwitchSite.atRC] at * <;>
    first | exact n0 | exact n1 | exact n2 | exact n3 |
      (first | apply n0 | apply n1 | apply n2 | apply n3)

noncomputable def PrintedSwitch.position {b s ref vs} (h : PrintedSwitch b s ref) (r : Route b vs)
    (v : Node) : Nat := (r.time (s.core v) (h.core_inside v)).val

theorem PrintedSwitch.position_injective {b s ref vs} (h : PrintedSwitch b s ref) (r : Route b vs)
    {v w} (eq : h.position r v=h.position r w) : v=w := by
  have t := Fin.ext eq
  apply s.core_injective
  exact (r.time_square _ (h.core_inside v)).symm.trans ((congrArg
    (fun i : Fin vs.length => vs[i.val].square) t).trans (r.time_square _ (h.core_inside w)))

private theorem contracted_seam {b s ref vs} (h : PrintedSwitch b s ref) (r : Route b vs)
    (ends : EndpointsOutside vs s) (l : Fin 3) (x : Fin 5) :
    ConsecutiveCores (h.position r) (bottomNode l x) (upperNode l x) := by
  let t (a : Fin 5) := r.time (seamSquare s l x a) (h.seam_inside l x a)
  have distinct {a z : Fin 5} (ne : a.val ≠ z.val) : (t a).val ≠ (t z).val := by
    intro eq
    have cells := (r.time_square _ (h.seam_inside l x a)).symm.trans
      ((congrArg (fun i : Fin vs.length => vs[i.val].square) (Fin.ext eq)).trans
      (r.time_square _ (h.seam_inside l x z)))
    have y := congrArg Prod.fst cells
    change s.row+(5*l.val+2+a.val)=s.row+(5*l.val+2+z.val) at y
    omega
  have edge (a : Fin 4) : NeighborTime (t ⟨a.val,by omega⟩) (t ⟨a.val+1,by omega⟩) :=
    (r.uses_time _ _).mp (h.seam_edges r ends l x a)
  have e01 : NeighborTime (t 0) (t 1) := edge 0
  have e12 : NeighborTime (t 1) (t 2) := edge 1
  have e23 : NeighborTime (t 2) (t 3) := edge 2
  have e34 : NeighborTime (t 3) (t 4) := edge 3
  have ne02 := distinct (a:=0) (z:=2) (by decide)
  have ne13 := distinct (a:=1) (z:=3) (by decide)
  have ne24 := distinct (a:=2) (z:=4) (by decide)
  have missing (a : Fin 5) (middle : a.val=1 ∨ a.val=2 ∨ a.val=3) (v : Node) :
      (t a).val ≠ h.position r v := by
    intro eq
    exact seam_interior s l x a middle v ((r.time_square _ (h.seam_inside l x a)).symm.trans
      ((congrArg (fun i : Fin vs.length => vs[i.val].square) (Fin.ext eq)).trans
      (r.time_square _ (h.core_inside v))))
  have same (a : Fin 5) (v : Node) (eq : seamSquare s l x a = s.core v) :
      h.position r v = (t a).val := congrArg Fin.val (r.unique_index _ _
        ((r.time_square _ _).trans (eq.symm.trans (r.time_square _ _).symm)))
  simp only [ConsecutiveCores]
  rw [same 0 _ (seam_ends s l x).1,same 4 _ (seam_ends s l x).2]
  unfold NeighborTime at e01 e12 e23 e34
  by_cases forward : (t 0).val < (t 4).val
  · left; refine ⟨forward,?_⟩
    intro v hv
    have a := missing 1 (by decide) v; have b := missing 2 (by decide) v; have c := missing 3 (by decide) v
    omega
  · right; refine ⟨by omega,?_⟩
    intro v hv
    have a := missing 1 (by decide) v; have b := missing 2 (by decide) v; have c := missing 3 (by decide) v
    omega

/-- From a genuine spanning route on any fully labeled rectangle containing
    this local pattern, construct a route order on the actual extracted mates. -/
noncomputable def PrintedSwitch.extractedOrder {b s ref vs} (h : PrintedSwitch b s ref) (r : Route b vs)
    (ends : EndpointsOutside vs s) : RouteOrder (h.mate r ends) := by
  apply compressRoute (h.position r) (h.position_injective r)
  · intro v
    have adj := (r.uses_time (h.core_inside _) (h.core_inside _)).mp (h.mate_used r ends v.1 v.2).symm
    change h.position r (matched (h.mate r ends) v)+1=h.position r v ∨
        h.position r v+1=h.position r (matched (h.mate r ends) v) at adj
    unfold ConsecutiveCores
    rcases adj with hf|hb
    · exact Or.inl ⟨by omega,fun w h => by omega⟩
    · exact Or.inr ⟨by omega,fun w h => by omega⟩
  · intro v seam
    rcases shape_of_seam v.1 v.2 seam with ⟨hv,ha⟩ | ⟨hv,ha⟩
    · change v = _ at hv; change across v = _ at ha
      exact (congr (congrArg (ConsecutiveCores _) ha) hv).mpr (contracted_seam h r ends _ _).symm
    · change v = _ at hv; change across v = _ at ha
      exact (congr (congrArg (ConsecutiveCores _) ha) hv).mpr (contracted_seam h r ends _ _)

/-- Main switch extraction on an arbitrary board. Its assumptions are the
    printed digits and fit of the patch, a complete legal board route, and
    locations of the two endpoints outside that patch and its side guards.
    No collar uses, seam edges, core matchings, poses or orders are assumed. -/
theorem printed_board_switch {b s ref vs} (h : PrintedSwitch b s ref) (r : Route b vs)
    (ends : EndpointsOutside vs s) :
    Covers (h.mate r ends) ∧
    (exitMap (h.mate r ends)=leftExits ∨ exitMap (h.mate r ends)=rightExits) :=
  observed_five_lane_switch ref (h.observation r ends) (h.extractedOrder r ends)

end DiceReduction
