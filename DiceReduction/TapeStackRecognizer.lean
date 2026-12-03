import DiceReduction.TapeStackRuns

namespace DiceReduction.Cook.Tape.Stacks

/-- Nondeterministic finite control operating on a fixed finite number of
finite-alphabet stacks. The instruction table is closed: its only forms are
push a symbol, pop and branch on its value or emptiness, choose, and halt. -/
structure Recognizer (L : List Bool → Prop) where
  states : Nat
  symbols : Nat
  stacks : Nat
  program : Program (Fin states) (Fin symbols) (Fin stacks)
  clock : Polynomial
  complete : ∀ x, L x → ∃ t ≤ clock.eval x.length, ∃ out,
    SourceRun program (program.initial,initialMemory program x) t out ∧ program.accept out.1 = true
  sound : ∀ x t out, SourceRun program (program.initial,initialMemory program x) t out →
    program.accept out.1 = true → L x

def oneClock (p : Polynomial) : Polynomial := .add (.constant 1)
  (.mul p (.add (.mul (.constant 2) (.add .input p)) (.constant 4)))

/-- Uniform construction of an actual Cook.NPRecognizer. Each source step
costs at most two full stack scans plus four head/state transitions.
Every accepting one-tape run completes all of its simulated instructions. -/
noncomputable def programToOneTape {L : List Bool → Prop} {k : Nat}
    (states : Listing Q) (alphabet : Listing Γ) (P : Program Q Γ (Fin k)) (clock : Polynomial)
    (complete : ∀ x, L x → ∃ t ≤ clock.eval x.length, ∃ out,
      SourceRun P (P.initial,initialMemory P x) t out ∧ P.accept out.1 = true)
    (sound : ∀ x t out, SourceRun P (P.initial,initialMemory P x) t out → P.accept out.1 = true → L x) :
    NPRecognizer L := by
  classical
  let qs := controls states
  let gs := Listing.prod Listing.bool (Listing.fn (Listing.option alphabet) k)
  let M := machine P
  refine ⟨qs.values.length,gs.values.length,M.compile qs gs,oneClock clock,?_⟩
  intro x
  rw [accepts_iff_words]
  let start := (P.initial,initialMemory P x)
  have small (i : Fin k) : (start.2 i).length ≤ x.length := by
    by_cases hi : i=P.inputStack <;> simp [start,initialMemory,set,hi]
  constructor
  · intro yes
    obtain ⟨t,ht,out,run,accept⟩ := complete x yes
    obtain ⟨bs,hb,e⟩ := source_to_tape P start small run
    refine ⟨false::bs,?_,?_⟩
    · simp only [oneClock,Polynomial.eval,List.length_cons]
      have prod := Nat.mul_le_mul ht (show 2*(x.length+t)+4 ≤ 2*(x.length+clock.eval x.length)+4 by omega)
      omega
    · change (machine P).accept
        (follow (machine P) ((machine P).step ((machine P).start x) false) bs).state=true
      rw [initial_step,e]
      exact accept
  · rintro ⟨bs,_,accept⟩
    cases bs with
    | nil => contradiction
    | cons b bs =>
      change (machine P).accept
        (follow (machine P) ((machine P).step ((machine P).start x) b) bs).state=true at accept
      rw [initial_step] at accept
      obtain ⟨t,out,run,acc⟩ := tape_to_source P start small bs accept
      exact sound x t out run acc

noncomputable def Recognizer.toOneTape {L} (r : Recognizer L) : NPRecognizer L :=
  programToOneTape (Listing.fin _) (Listing.fin _) r.program r.clock r.complete r.sound

end DiceReduction.Cook.Tape.Stacks
