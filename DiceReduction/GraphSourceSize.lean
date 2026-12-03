import DiceReduction.GraphSourceDCEL
import DiceReduction.GraphRingMachine

namespace DiceReduction.Graph
open Plane Plane.Machine Verifier Encoding

theorem fan_ring_size {n O} (F : @Fan n O) (v : Vertex n) : (F.ring v).length ≤ 4 := by
  cases v with
  | main v =>
    cases o : outFan v <;> cases inc : inFan v with
    | none => simp [Fan.ring,o,inc]
    | some j => cases far : F.far j <;> simp [Fan.ring,Fan.mainContacts,o,inc,far]
  | proxy j =>
    cases far : F.far j <;> simp [Fan.ring,Fan.proxyContacts,far]

theorem fan_ring_counts {n O} (F : @Fan n O) :
    (rings F.lists).length = 2*n+1 ∧
    (rings F.lists).flatten.length ≤ 4*(2*n+1) := by
  have count (xs : List (Vertex n)) : (xs.map F.ring).flatten.length ≤ 4*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons,Nat.mul_add]
      have := fan_ring_size F x
      omega
  have sz : (vertices n).length=2*n+1 := by simp [vertices]; omega
  refine ⟨by simp [rings,sz],?_⟩
  simpa [← sz,rings,Fan.lists] using count (vertices n)

private theorem ring_clock_dom {contacts rows disks bound : Nat} (h : contacts≤bound) :
    ringBitClock contacts rows disks ≤ ringBitClock bound rows disks := by
  have g : growRound (contacts+2) (10*disks) ≤ growRound (bound+2) (10*disks) := by
    unfold growRound
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _) _
  have c : capRound (contacts+2) (10*disks) ≤ capRound (bound+2) (10*disks) := by
    unfold capRound; omega
  have d : diskClock (contacts+2) disks ≤ diskClock (bound+2) disks := by
    dsimp only [diskClock]
    have gg := Nat.mul_le_mul_left disks g
    have cc := Nat.mul_le_mul_left (10*disks) c
    omega
  unfold ringBitClock diskBitClock eventClock
  omega

def sourceRingClock (n : Nat) :=
  let k := 2*n+1
  ringBitClock (4*(2*k+1)) (2*k+1) (3*k+1)

/-- The existing compiler machine, from prepared rows and disks to
the output board bits, has an explicit polynomial transition bound in
the number of original vertices. -/
theorem from_cut_rows {n} (I : Incidence (n+1)) :
    ∃ t ≤ sourceRingClock n, Executes bitsStep
      (ringInitial (rings I.cut.fan.lists) (boxes I.cut.small)) t
      (diskBits (exterior I.cut.fan.lists.order) (boxes I.cut.small)) := by
  obtain ⟨t,clock,exec⟩ := ring_bits_exec I.cut.fan.lists (boxes I.cut.small)
  have rows := fan_ring_counts I.cut.fan
  refine ⟨t,Nat.le_trans clock ?_,exec⟩
  rw [rows.1,box_count]
  exact ring_clock_dom rows.2

end DiceReduction.Graph