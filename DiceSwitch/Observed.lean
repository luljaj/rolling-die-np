import DiceSwitch.Matching

namespace DiceSwitch

/-- Data recorded on the ten core cells of an arbitrary visit. The enclosing
    board must force one edge to the collar, leaving exactly one edge inside
    the core per cell. Both endpoints of a used core edge select each other.
    The recorded die poses are arbitrary orientations from the physical die. -/
structure ObservedCore (s : Fin 24) where
  observed : Cell → Fin 24
  mate : Cell → Cell
  printed : ∀ i, (pose (observed i)).top = coreDigit (pose s) i
  collar : ∀ i, (towardCollar i (pose (observed i))).top = collarDigit (pose s) i
  rolls : ∀ i, compatibleWith (fun j => pose (observed j)) i (mate i) = true
  reciprocal : ∀ i, mate (mate i) = i

/-- The printed core and collar labels force the poses; the visit does not
    have to start at a specified cell or enter through a specified port. -/
def ObservedCore.toCover {s : Fin 24} (obs : ObservedCore s) : CoreCover s where
  mate := obs.mate
  reciprocal := obs.reciprocal
  legal := by
    have pinned : (fun i => pose (obs.observed i)) = corePose (pose s) := by
      funext i
      exact (collar_pins_pose s i (obs.observed i)).mp ⟨obs.printed i, obs.collar i⟩
    intro i
    simpa only [compatible, ← pinned] using obs.rolls i

theorem observed_core_classification {s : Fin 24} (obs : ObservedCore s) :
    ∃ b : Bool, obs.mate = modeMate b :=
  core_classification obs.toCover

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Each claimed local choice has actual die poses exhibiting it. -/
theorem observed_mode_exists (s : Fin 24) (b : Bool) :
    ∃ obs : ObservedCore s, obs.mate = modeMate b := by
  have allPoses : ∀ (p : Fin 24) (i : Cell),
      corePose (pose p) i ∈ List.ofFn pose := by decide
  have reached (p : Fin 24) (i : Cell) := List.mem_ofFn.mp (allPoses p i)
  let state := fun i => Classical.choose (reached s i)
  have poses (i : Cell) : pose (state i) = corePose (pose s) i :=
    Classical.choose_spec (reached s i)
  have labels (i : Cell) := (collar_pins_pose s i (state i)).mpr (poses i)
  refine ⟨{ observed := state, mate := modeMate b,
            printed := fun i => (labels i).1, collar := fun i => (labels i).2,
            rolls := ?_, reciprocal := (realizeCore s b).reciprocal }, rfl⟩
  intro i
  rw [show (fun j => pose (state j)) = corePose (pose s) from funext poses]
  exact (realizeCore s b).legal i

end DiceSwitch
