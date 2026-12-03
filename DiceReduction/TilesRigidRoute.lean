import DiceReduction.TilesRigidPlacement
import DiceReduction.TilesRouteEdges

namespace DiceReduction.Tiles.RigidBoundary
open DiceSwitch
open Printer (render spanSum phase)

private theorem coords : ∀ c : C, y c < 15 ∧ x c < 3 := by decide
private theorem adjacentInWindow : ∀ (c : C) (d : Dir) (v : C),
    neighbor window c d = some v →
      (dir d).adjacent (y c,x c) (y v,x v) ∧
      (dir (opposite d)).adjacent (y v,x v) (y c,x c) := by decide
private theorem relativeHalo : ∀ (c : C) (d : Dir),
    (near c d).all (fun v => decide
      (v.1 < 15 ∧ v.2 < 5 ∧ (dir d).adjacent (y c+1,x c+1) (v.1+1,v.2))) = true := by decide

def site (pre : List Strip.Gate) (w a : Nat) (c : C) : Square :=
  (11+spanSum pre+y c,leftAt w a+x c)

private theorem translate {d : RollDir} {i j u v Y X : Nat} (h : d.adjacent (i,j) (u,v)) :
    d.adjacent (Y+i,X+j) (Y+u,X+v) := by cases d <;> simp [RollDir.adjacent] at * <;> omega

private theorem haloCoords {d : RollDir} {i j k u Y X : Nat} {p : Square}
    (small : d.adjacent (i+1,j+1) (k+1,u)) (global : d.adjacent (Y+i,X+j) p) :
    p.1 = Y+k ∧ p.2+1 = X+u := by
  obtain ⟨z,h⟩ := p
  cases d <;> simp [RollDir.adjacent] at * <;> omega

variable {w a : Nat} (six : 6 ≤ w) (fits : a+2 ≤ w) (pre tail : List Strip.Gate)
variable {vs : List Visit} (r : Route (render w (by omega) (pre ++ .rigid a :: tail)) vs)

include six fits
private theorem bound : leftAt w a + 3 ≤ w := by unfold leftAt; split <;> omega

private theorem inside (c : C) :
    (render w (by omega) (pre ++ .rigid a :: tail)).inside (site pre w a c) := by
  have := coords c
  have := bound six fits
  change 11+spanSum pre+y c < 13+spanSum (pre ++ .rigid a :: tail) ∧ leftAt w a+x c < w
  simp only [Printer.spanSum_append,Printer.spanSum_cons,Printer.span]
  omega

noncomputable def time (c : C) := r.time (site pre w a c) (inside six fits pre tail c)

private theorem timeSquare (c : C) :
    vs[(time six fits pre tail r c).val].square = site pre w a c := r.time_square _ _

private theorem pairSpec (c : C) : ∃ m : Pair, ∀ d,
    uses m d = true ↔ actualDirection vs (time six fits pre tail r c) d := by
  have mid : InternalVisit vs (site pre w a c) := by
    apply Printer.other_cells_internal six _ r <;>
      intro eq <;> have h := congrArg Prod.fst eq <;> change 11+spanSum pre+y c = 0 at h <;> omega
  have internal := mid _ (timeSquare six fits pre tail r c)
  have notEnd : ¬isEnd (time six fits pre tail r c) := by unfold isEnd; omega
  obtain ⟨m,hm⟩ := pairAtVisit r (time six fits pre tail r c) (by omega) (fun h => (notEnd h).elim)
  exact ⟨m, fun d => by simpa [notEnd] using hm d⟩

private theorem matchesHalo (c : C) (m : Pair)
    (spec : ∀ d, uses m d = true ↔ actualDirection vs (time six fits pre tail r c) d) :
    relaxed (phase (leftAt w a)) (mirrorAt w a) c
      vs[(time six fits pre tail r c).val].orientation m = true := by
  have ⟨cy,cx⟩ := coords c
  have base := bound six fits
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply beq_iff_eq.mpr
    rw [r.labels _ (List.getElem_mem _),timeSquare]
    exact halo_label six fits pre tail _ _ _ cy (by omega) (by omega) (by omega)
  · apply List.all_eq_true.mpr
    intro d _
    cases hv : near c d with
    | none => simp [hv]
    | some v =>
      obtain ⟨k,u⟩ := v
      simp only [hv]
      cases used : uses m d with
      | false => rfl
      | true =>
        simp only [Bool.not_true,Bool.false_or,beq_iff_eq]
        obtain ⟨j,steps,hdir⟩ := (spec d).mp used
        have hsmall := relativeHalo c d
        simp only [hv,Option.all_some,decide_eq_true_eq] at hsmall
        obtain ⟨hy,hx,sm⟩ := hsmall
        obtain ⟨e,move⟩ := realDir r steps
        have eq := sameDirection hdir move.1
        rw [← roll_eq,eq,move.2,r.labels _ (List.getElem_mem _)]
        rw [timeSquare] at hdir
        obtain ⟨Y,X⟩ := haloCoords sm hdir
        have isInside := r.inside (List.getElem_mem (l := vs) j.isLt)
        have hz : vs[j.val].square.2 < w := isInside.2
        have goal := halo_label six fits pre tail k u (vs[j.val].square.2) hy hx hz X
        rw [←Y] at goal
        exact goal

include r in
noncomputable def observeRoute : Observation (phase (leftAt w a)) (mirrorAt w a) where
  rotation c := vs[(time six fits pre tail r c).val].orientation
  pair c := Classical.choose (pairSpec six fits pre tail r c)
  digits c := matchesHalo six fits pre tail r c _ (Classical.choose_spec (pairSpec six fits pre tail r c))
  agree c d v h := by
    apply Bool.eq_iff_iff.mpr
    rw [Classical.choose_spec (pairSpec six fits pre tail r c),
      Classical.choose_spec (pairSpec six fits pre tail r v)]
    obtain ⟨f,b⟩ := adjacentInWindow c d v h
    rw [actual_iff_used r (timeSquare six fits pre tail r c) (translate f),
      actual_iff_used r (timeSquare six fits pre tail r v) (translate b)]
    exact ⟨Uses.symm,Uses.symm⟩

/-- Every route through a fitting, actual printed rigid band induces the
    intended rigid gate and its full port poses, including at either wall
    and in every orientation phase. No isolation condition is an input. -/
theorem rigid_from_route :
    (∀ c d, uses (expectedPair (mirrorAt w a) c) d = true ↔
      actualDirection vs (time six fits pre tail r c) d) ∧
    (∀ c, pose vs[(time six fits pre tail r c).val].orientation =
      expectedPose (phase (leftAt w a)) (mirrorAt w a) c) := by
  let obs := observeRoute six fits pre tail r
  constructor
  · intro c d
    rw [← forcedPairs obs]
    exact Classical.choose_spec (pairSpec six fits pre tail r c) d
  · exact forcedPose obs

include r in
theorem uses_at_rigid (c : C) (d : Dir) (v : Square)
    (neighboring : (dir d).adjacent (site pre w a c) v) :
    Uses vs (site pre w a c) v ↔ uses (expectedPair (mirrorAt w a) c) d = true := by
  rw [(rigid_from_route six fits pre tail r).1]
  exact (actual_iff_used r (timeSquare six fits pre tail r c) neighboring).symm

end DiceReduction.Tiles.RigidBoundary
