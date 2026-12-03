import DiceReduction.BoardNPRecognizer
import DiceReduction.CookBitCompiler

namespace DiceReduction.Cook.Complexity

/-- A Karp reduction between binary languages with a deterministic, polynomially
clocked one-tape implementation of its total output function. -/
structure ManyOne (L K : Language) where
  map : Bits → Bits
  machine : Transduction map
  correct : ∀ x, L x ↔ K (map x)

def ManyOne.comp {L K H : Language} (g : ManyOne K H) (f : ManyOne L K) :
    ManyOne L H :=
  ⟨g.map ∘ f.map, g.machine.comp f.machine, fun x => (f.correct x).trans (g.correct _)⟩

def NPHard (K : Language) : Prop := ∀ L, NPRecognizer L → Nonempty (ManyOne L K)

def NPComplete (K : Language) : Prop := Nonempty (NPRecognizer K) ∧ NPHard K

def reduceToThreeSAT {L : Language} (r : NPRecognizer L) : ManyOne L Bit.threeSATBits :=
  ⟨_, Bit.recognizerFormulaTransduction r, Bit.recognizerFormula_correct r⟩

theorem threeSAT_npHard : NPHard Bit.threeSATBits := fun _ r => ⟨reduceToThreeSAT r⟩

theorem board_npComplete_of_threeSAT (g : ManyOne Bit.threeSATBits Encoding.language) :
    NPComplete Encoding.language :=
  ⟨⟨BoardStack.recognizer⟩, fun _ r => ⟨g.comp (reduceToThreeSAT r)⟩⟩

/-- Every bitstring produced by the first stage is a canonical CNF. Therefore
the verified CNF-to-3CNF machine only needs its semantic specification on those
canonical inputs. Each machine still runs under its clock on all bitstrings. -/
def manyOne_of_tableau {L K : Language} (r : NPRecognizer L)
    (emitTableau : Transduction (fun x =>
      Bit.encodeCNF (Bit.numTableau r.machine x (r.clock.eval x.length))))
    (board : Bits → Bits) (emitBoard : Transduction board)
    (models : ∀ F : NumberedFormula,
      K (board (Bit.encodeFormula F)) ↔ ∃ a, Plesnik.satisfies a F.2) :
    ManyOne L K where
  map := board ∘ Bit.CNF3Stage.cnf3Bits ∘ (fun x =>
    Bit.encodeCNF (Bit.numTableau r.machine x (r.clock.eval x.length)))
  machine := emitBoard.comp (Bit.cnfTo3CNFTransduction.comp emitTableau)
  correct x := by
    simp only [Function.comp_apply, Bit.CNF3Stage.cnf3Bits_encodeCNF]
    exact ((r.correct x).trans (Bit.cookFormula_iff ..)).trans (models _).symm

theorem board_npComplete_of_machines
    (tableau : ∀ {L : Language} (r : NPRecognizer L), Nonempty (Transduction (fun x =>
      Bit.encodeCNF (Bit.numTableau r.machine x (r.clock.eval x.length)))))
    (board : Bits → Bits) (emit : Transduction board)
    (models : ∀ F : NumberedFormula,
      Encoding.language (board (Bit.encodeFormula F)) ↔ ∃ a, Plesnik.satisfies a F.2) :
    NPComplete Encoding.language := by
  refine ⟨⟨BoardStack.recognizer⟩, ?_⟩
  intro L r
  obtain ⟨t⟩ := tableau r
  exact ⟨manyOne_of_tableau r t board emit models⟩

end DiceReduction.Cook.Complexity
