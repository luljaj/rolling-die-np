import DiceReduction.ThreeMachine

namespace DiceReduction.Cook
open Plane.Machine (Proc Eval lenP eval_len)

def buildFormula (M : Turing q a) (clock : Polynomial) (x : List Bool) : Proc NumberedFormula :=
  .call (fun _ => lenP x 0) fun n =>
  .call (fun _ => (tableBuilder M x (clock.eval n)).code) fun F => threeP F

def formulaClock (q a : Nat) (clock : Polynomial) (n : Nat) :=
  let T := clock.eval n
  n+tableClock q a n T+threeClock (tableauSize q a T)+5

private theorem threeClock_mono {m n : Nat} (le : m≤n) : threeClock m≤threeClock n := by
  have i := Nat.mul_le_mul_left 3 le
  have k := Nat.mul_le_mul_left 9 le
  have l := Nat.mul_le_mul i (Nat.add_le_add_right (Nat.mul_le_mul_left 3 k) 16)
  unfold threeClock; omega

/-- A costed Cook–Levin reduction. The transition table and the polynomial
    clock belong to the fixed recognizer. The measured output includes the
    finite variable bound and every one of the three literals in each clause. -/
theorem np_to_3sat_machine {L : List Bool → Prop} (r : NPRecognizer L) (x : List Bool) :
    ∃ F : NumberedFormula, (L x ↔ ∃ v, Plesnik.satisfies v F.2) ∧
      (L x ↔ Nonempty (Plesnik.Skeleton F.2)) ∧
      ∃ t ≤ formulaClock r.states r.symbols r.clock x.length,
        Verifier.Executes Plane.Machine.step (.run (buildFormula r.machine r.clock x) .nil) t F := by
  let T := r.clock.eval x.length
  let F := tableau r.machine x T
  have iff := (r.correct x).trans (bounded_machine_iff_3sat r.machine x T)
  refine ⟨⟨_,sat3 F⟩,iff,iff.trans (Plesnik.skeleton_iff_satisfiable _).symm,?_⟩
  have len : Eval (lenP x 0) x.length x.length := by simpa using eval_len x 0
  obtain ⟨n,hn,tab⟩ := (tableBuilder r.machine x T).runs
  obtain ⟨s,hs,cnf⟩ := three_run F
  have program := Eval.call (p:=fun _ => lenP x 0) (f:=fun n =>
    Proc.call (fun _ => (tableBuilder r.machine x (r.clock.eval n)).code) threeP)
    len (Eval.call (p:=fun _ => (tableBuilder r.machine x T).code) (f:=threeP) tab cnf)
  have cap := threeClock_mono (tableau_bound r.machine x T)
  change threeClock (volume F) ≤ _ at cap
  refine ⟨_,?_,program.exec⟩
  change x.length+(n+s+2)+2+1 ≤ x.length+tableClock _ _ _ T+threeClock (tableauSize _ _ T)+5
  omega

end DiceReduction.Cook
