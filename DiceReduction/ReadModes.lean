import DiceReduction.BandSections

namespace DiceReduction.Printer
open DiceSwitch Strip

def gateAt : List Gate → Nat → Option Gate
  | [], _ => none
  | g::rest,y => if y<span g then some g else gateAt rest (y-span g)

theorem gateAt_start (pre : List Gate) (g : Gate) (tail : List Gate) :
    gateAt (pre++g::tail) (spanSum pre)=some g := by
  induction pre with
  | nil => cases g <;> rfl
  | cons h pre ih =>
    simp only [List.cons_append,spanSum_cons,gateAt]
    rw [if_neg (by omega),show span h+spanSum pre-span h=spanSum pre by omega]
    exact ih

/-- Recover the switch setting from the actual route's first core edge.
    Reading it requires only the first two upper cells, independently of
    any guesses used to compute the abstract network. -/
noncomputable def routeChoice (gs : List Gate) (vs : List Visit) (start : Nat) : Bool := by
  classical
  exact match gateAt gs (start-12) with
  | some (.switch a) => decide (Uses vs (start,a) (start,a+1))
  | _ => false

private theorem two_modes {s : Layer→Fin 24} (core : (l:Layer) → CoreCover (s l))
    (order : RouteOrder (fun l => (core l).mate)) :
    (fun l => (core l).mate)=matesFor leftFirst ∨ (fun l => (core l).mate)=matesFor rightFirst := by
  obtain ⟨a,ha⟩ := core_classification (core 0)
  obtain ⟨b,hb⟩ := core_classification (core 1)
  obtain ⟨c,hc⟩ := core_classification (core 2)
  obtain ⟨d,hd⟩ := core_classification (core 3)
  have eq : (fun l => (core l).mate)=matesFor (a,b,c,d) := by
    funext l
    have e : ∀ l : Layer, l=0 ∨ l=1 ∨ l=2 ∨ l=3 := by decide
    rcases e l with u|u|u|u <;> subst l
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  rw [eq] at order ⊢
  exact (ordered_modes order).imp (congrArg matesFor) (congrArg matesFor)

theorem recovered_mates {w : Nat} (six : 6≤w) (pre tail : List Gate) (a : Nat) (fit : a+5≤w)
    {vs : List Visit} (r : Route (render w (by omega) (pre ++ .switch a::tail)) vs) :
    let all := pre ++ .switch a::tail
    let h := switch_placement (by omega : 0<w) pre tail a fit
    let ends := switch_endpoints_outside six pre tail a r
    h.mate r ends = matesFor (gateModes (routeChoice all vs (12+spanSum pre))) := by
  classical
  dsimp only
  let s := site pre a
  let h := switch_placement (by omega : 0<w) pre tail a fit
  let ends := switch_endpoints_outside six pre tail a r
  have cases := two_modes (fun l => (h.observation r ends l).toCover) (h.extractedOrder r ends)
  change h.mate r ends=matesFor leftFirst ∨ h.mate r ends=matesFor rightFirst at cases
  have switch0 : s.core ((0:Layer),(0:Cell))=(12+spanSum pre,a) := by
    simp [s,site,SwitchSite.core,SwitchSite.atRC,coreRow,col]; omega
  have switch1 : s.core ((0:Layer),(1:Cell))=(12+spanSum pre,a+1) := by
    simp [s,site,SwitchSite.core,SwitchSite.atRC,coreRow,col]; omega
  change h.mate r ends = _
  rw [routeChoice,show 12+spanSum pre-12=spanSum pre by omega,gateAt_start]
  change h.mate r ends = matesFor (gateModes (decide (Uses vs _ _)))
  rcases cases with l|u
  · have no : ¬Uses vs (12+spanSum pre,a) (12+spanSum pre,a+1) := by
      intro e; rw [←switch0,←switch1] at e
      have eq : h.mate r ends 0 0=(1:Cell) := h.core_neighbor_unique r ends (h.mate_used _ _ _ _) e
      rw [l] at eq; exact (by decide : matesFor leftFirst 0 0≠1) eq
    simpa [no,gateModes] using l
  · have yes := h.mate_used r ends (0:Layer) (0:Cell)
    rw [u] at yes
    change Uses vs (s.core (0,0)) (s.core (0,1)) at yes
    rw [switch0,switch1] at yes
    simpa [yes,gateModes] using u

end DiceReduction.Printer
