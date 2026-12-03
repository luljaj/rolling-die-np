import DiceReduction.PhysicalForward
import DiceReduction.SwitchReadback
import DiceReduction.TopSectionObserved
import DiceReduction.TilesRigidObserved

namespace DiceReduction.Network
open DiceSwitch Strip Printer

/-- Each consecutive edge of every strand is used by the observed board route. -/
structure ObservedSection (b : Board) (vs : List Visit) (ws : List Wire) (region : List Square)
    extends Section b ws region where
  traced : ∀ p ∈ pieces, Consecutive (fun u v : Visit => Uses vs u.square v.square) p.visits ∧
    2 ≤ p.visits.length

def ObservedSection.append {b vs w₁ w₂ r₁ r₂}
    (s : ObservedSection b vs w₁ r₁) (t : ObservedSection b vs w₂ r₂) :
    ObservedSection b vs (w₁++w₂) (r₁++r₂) where
  toSection := s.toSection.append t.toSection
  traced := fun p hp => (List.mem_append.mp hp).elim (s.traced p) (t.traced p)

private noncomputable def readBody {w} (six : 6≤w) (pre gs : List Gate)
    (fits : ∀ g ∈ gs, Fits w g) {vs : List Visit}
    (r : Route (render w (by omega) (pre++gs)) vs) :
    ObservedSection (render w (by omega) (pre++gs)) vs
      (bodyWires w (routeChoice (pre++gs) vs) (12+spanSum pre) gs)
      (rectRows (12+spanSum pre) (spanSum gs) w) := by
  match gs with
  | [] =>
    refine ⟨⟨[],List.Perm.nil,by simp,?_,by simp⟩,by simp⟩
    simp [rectRows]
  | g::tail =>
    have first : ObservedSection (render w (by omega) (pre++g::tail)) vs
        (gateWires w (12+spanSum pre) g (routeChoice (pre++g::tail) vs (12+spanSum pre)))
        (rectRows (12+spanSum pre) (span g) w) := by
      cases g with
      | rigid a =>
        have fit := fits (.rigid a) List.mem_cons_self
        exact ⟨Tiles.RigidBoundary.rigidSection six fit pre tail,
          Tiles.RigidBoundary.rigid_section_observed six fit pre tail r⟩
      | switch a =>
        have fit := fits (.switch a) List.mem_cons_self
        exact ⟨switchSection _ pre tail a fit _,switch_section_observed six pre tail a fit r⟩
    have rest := readBody six (pre++[g]) tail (fun z hz => fits z (List.mem_cons_of_mem _ hz))
      (vs:=vs) (by simpa using r)
    have after : 12+spanSum (pre++[g])=12+spanSum pre+span g := by simp [Nat.add_assoc]
    rw [after] at rest
    simp only [List.append_assoc,List.cons_append,List.nil_append] at rest
    have both := first.append rest
    rw [rectRows_append] at both
    exact both

noncomputable def observedFullBoard {w} (six : 6≤w) (even : w%2=0) (gs : List Gate)
    (fits : ∀ g∈gs, Fits w g) {vs : List Visit} (r : Route (render w (by omega) gs) vs) :
    ObservedSection (render w (by omega) gs) vs (circuitWires w gs (routeChoice gs vs))
      (render w (by omega) gs).squares := by
  let top : ObservedSection (render w (by omega) gs) vs _ _ :=
    ⟨topSection six even gs,top_section_observed six gs r even⟩
  have body := readBody six [] gs fits (vs:=vs) (by simpa using r)
  simp only [List.nil_append,spanSum_nil,Nat.add_zero] at body
  let bot : ObservedSection (render w (by omega) gs) vs _ _ :=
    ⟨bottomSection _ gs even,bottom_section_observed six gs r even⟩
  have sec := (top.append body).append bot
  have region : (rectRows 0 12 w ++ rectRows 12 (spanSum gs) w) ++ rectRows (endRow gs) 1 w =
      (render w (by omega) gs).squares := by
    rw [show 12=(0:Nat)+12 by rfl,rectRows_append]
    rw [show endRow gs=0+(12+spanSum gs) by simp [endRow]]
    change rectRows 0 (12+spanSum gs) w ++ rectRows (0+(12+spanSum gs)) 1 w=_
    rw [rectRows_append,show 12+spanSum gs+1=13+spanSum gs by omega]
    exact full_rectangle (render w (by omega) gs)
  rw [region] at sec
  exact sec

end DiceReduction.Network
