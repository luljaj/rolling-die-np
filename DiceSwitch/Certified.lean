import DiceSwitch.Observed
import DiceSwitch.Wiring

namespace DiceSwitch

set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem layer_pose_reachable : ∀ (s : Fin 24) (l : Layer),
    turns south l.val (pose s) ∈ List.ofFn pose := by decide

/-- The four core reference poses in a printed switch are successive
    south rotations of its reference die. -/
noncomputable def layerStart (s : Fin 24) (l : Layer) : Fin 24 :=
  Classical.choose (List.mem_ofFn.mp (layer_pose_reachable s l))

theorem layerStart_pose (s : Fin 24) (l : Layer) :
    pose (layerStart s l) = turns south l.val (pose s) :=
  Classical.choose_spec (List.mem_ofFn.mp (layer_pose_reachable s l))

/-- The three straight spacer cells between successive cores can be inserted
    on each contracted seam, preserving the physical pose at both ends. -/
theorem printed_seam_agrees (s : Fin 24) (l : Fin 3) (x : Fin 5) :
    turns south 4 (corePose (pose (layerStart s ⟨l.val, by omega⟩)) ⟨9-x.val, by omega⟩) =
      corePose (pose (layerStart s ⟨l.val+1, by omega⟩)) ⟨x.val, by omega⟩ := by
  rw [spacer_pose_agrees, layerStart_pose, layerStart_pose]
  rfl

/-- Read the local data from a spanning path with the collar, side and
    straight-spacer conditions of the paper. Its four observed matchings
    cover the switch and give one of the paper's two exact port pairings. -/
theorem observed_five_lane_switch (s : Fin 24)
    (obs : (l : Layer) → ObservedCore (layerStart s l))
    (order : RouteOrder (fun l => (obs l).mate)) :
    Covers (fun l => (obs l).mate) ∧
      (exitMap (fun l => (obs l).mate) = leftExits ∨
       exitMap (fun l => (obs l).mate) = rightExits) :=
  five_lane_switch (fun l => (obs l).toCover) order

/-- A local realization consists of actual poses on the printed cells,
    reciprocal legal edges, and a route order along the contracted seams.
    The traces from the ports must reach every core cell. -/
def Realizable (s : Fin 24) (exits : List (Option Cell)) : Prop :=
  ∃ obs : (l : Layer) → ObservedCore (layerStart s l),
    Nonempty (RouteOrder (fun l => (obs l).mate)) ∧
    Covers (fun l => (obs l).mate) ∧ exitMap (fun l => (obs l).mate) = exits

private theorem realize_modes (s : Fin 24) (m : Modes)
    (order : RouteOrder (matesFor m)) (cover : Covers (matesFor m)) :
    Realizable s (exitMap (matesFor m)) := by
  let witnesses := fun l => observed_mode_exists (layerStart s l) (bits m l)
  let obs := fun l => Classical.choose (witnesses l)
  have same : (fun l => (obs l).mate) = matesFor m :=
    funext (fun l => Classical.choose_spec (witnesses l))
  exact ⟨obs, same ▸ ⟨order⟩, same ▸ cover, congrArg exitMap same⟩

/-- Exactly the two specified external wirings are locally realizable, for
    every one of the 24 possible reference poses. -/
theorem printed_switch_iff (s : Fin 24) (exits : List (Option Cell)) :
    Realizable s exits ↔ exits = leftExits ∨ exits = rightExits := by
  constructor
  · rintro ⟨obs, ⟨order⟩, _, rfl⟩
    exact (observed_five_lane_switch s obs order).2
  · rintro (rfl | rfl)
    · rw [← alternating_realizations.1.2]
      exact realize_modes s leftFirst leftOrder alternating_realizations.1.1
    · rw [← alternating_realizations.2.2]
      exact realize_modes s rightFirst rightOrder alternating_realizations.2.1

end DiceSwitch
