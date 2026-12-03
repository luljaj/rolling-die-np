import DiceReduction.ObservedConnectivity
import DiceReduction.PhysicalSeams

namespace DiceReduction.Network
open Strip Printer

/-- Reading the horizontal mate at each switch's top-left cell suffices
    to recover a single abstract circuit from any physical spanning route. -/
theorem route_implies_circuit {w : Nat} (six : 6≤w) (even : w%2=0) (gs : List Gate)
    (fit : ∀ g∈gs, Fits w g) {vs : List Visit} (r : Route (render w (by omega) gs) vs) :
    OneCircuit (circuitWires w gs (routeChoice gs vs)) := by
  let choice := routeChoice gs vs
  let sections := observedFullBoard six even gs fit r
  have degree := canonical_degrees (choice:=choice) even (by omega : 2≤w) fit
  apply (oneCircuit_iff_monochrome _ degree.1 (degree.2 false)).mpr
  apply sections.monochrome_of_route r
  · exact circuit_no_self w gs choice
  · exact seam_degree_two (choice:=choice) even (by omega) fit
  · exact used_seam (choice:=choice) six even fit r
  · exact endpoint_colors even (by omega) fit

/-- Exact equivalence for any physically fitting list of bands at even width ≥6. -/
theorem solvable_iff_circuit {w : Nat} (six : 6≤w) (even : w%2=0) (gs : List Gate)
    (fit : ∀ g∈gs, Fits w g) :
    Solvable (render w (by omega) gs) ↔ ∃ choice : Nat→Bool, OneCircuit (circuitWires w gs choice) := by
  constructor
  · rintro ⟨vs,r⟩
    exact ⟨routeChoice gs vs,route_implies_circuit six even gs fit r⟩
  · rintro ⟨choice,h⟩
    exact circuit_implies_route six even gs fit choice h

theorem compiled_solvable_iff_circuit {es w gs} (ok : compile es=some (w,gs)) :
    Solvable (render w (by have := (compile_size ok).1; omega) gs) ↔
      ∃ choice : Nat→Bool, OneCircuit (circuitWires w gs choice) :=
  solvable_iff_circuit (compile_size ok).1 (compiled_width_even ok) gs (compile_fits ok)

end DiceReduction.Network
