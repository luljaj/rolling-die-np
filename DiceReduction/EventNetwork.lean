import DiceReduction.NetworkCount
import DiceReduction.PhysicalForward

namespace DiceReduction.Network
open Printer Strip StrandCounts

theorem chosen_congr {a b : Nat → Bool} (y : Nat) (gs : List Gate)
    (eq : ∀ z, y≤z → a z=b z) : chosenAt a y gs=chosenAt b y gs := by
  induction gs generalizing y with
  | nil => rfl
  | cons g gs ih =>
    simp [chosenAt,eq y (by omega),ih (y+span g) (fun z hz => eq z (by omega))]

theorem realize_tape (y : Nat) (gs : List Gate) (bs : List Bool) :
    ∃ choice, chosenAt choice y gs=withModes bs gs := by
  induction gs generalizing y bs with
  | nil => exact ⟨fun _ => false,rfl⟩
  | cons g gs ih =>
    obtain ⟨tail,ok⟩ := ih (y+span g) (gateBits bs g)
    let choice := fun z => if z=y then bs.headD false else tail z
    have h : chosenAt choice (y+span g) gs=chosenAt tail (y+span g) gs := by
      apply chosen_congr; intro z hz
      have ne : z≠y := by cases g <;> simp [span] at hz <;> omega
      simp [choice,ne]
    exact ⟨choice,by simp [chosenAt,withModes,h,ok,show choice y=bs.headD false by simp [choice]]⟩

def choiceBits (choice : Nat → Bool) : Nat → List Gate → List Bool
  | _, [] => []
  | y, .rigid a::gs => choiceBits choice (y+span (.rigid a)) gs
  | y, .switch a::gs => choice y :: choiceBits choice (y+span (.switch a)) gs

theorem choice_run (choice : Nat → Bool) (y : Nat) (gs : List Gate) (f : State) :
    gateRun (choiceBits choice y gs) gs f = advance (chosenAt choice y gs) f := by
  induction gs generalizing y f with
  | nil => rfl
  | cons g gs ih => cases g <;> exact ih _ _

/-- For any accepted event stream the abstract smoothing criterion and a
    spanning walk of the actual printed board's port network are equivalent. -/
theorem event_network_iff {es w gs} (ok : compile es=some (w,gs)) :
    (∃ bs, abstractRun bs es emptyState []=2) ↔ ∃ choice, OneCircuit (circuitWires w gs choice) := by
  have ev := compiled_width_even ok
  have six := (compile_size ok).1
  have size : 2*(w/2)=w := by omega
  have hc (choice : Nat → Bool) := history_count_iff (w/2) (by omega) gs choice
    (by simpa [size] using compile_fits ok)
  simp only [size,complete_count] at hc
  constructor
  · rintro ⟨bs,h⟩
    obtain ⟨c,eq⟩ := realize_tape 12 gs bs
    exact ⟨c,(hc c).mp (by rw [eq,withModes_run,compile_preserves ok,h])⟩
  · rintro ⟨c,one⟩
    exact ⟨choiceBits c 12 gs,by rw [← compile_preserves ok,choice_run]; exact (hc c).mpr one⟩

theorem abstract_implies_board {es b} (printed : compileBoard es=some b)
    (one : ∃ bs, abstractRun bs es emptyState []=2) : Solvable b := by
  cases hc : compile es with
  | none => simp [compileBoard,hc] at printed
  | some pair =>
    rcases pair with ⟨w,gs⟩
    obtain ⟨c,wire⟩ := (event_network_iff hc).mp one
    have pos : 0<w := by have := (compile_size hc).1; omega
    simp [compileBoard,hc,pos] at printed
    subst b
    exact compiled_circuit_implies_route hc c wire

end DiceReduction.Network
