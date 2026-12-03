import DiceReduction.PlesnikGlobalEdges
import DiceReduction.PlesnikBinarySize
import DiceReduction.PolynomialReduction
import DiceReduction.BoardBitEncoding

namespace DiceReduction.Plesnik.Layout
open Cook Graph Graph.Rotation Encoding Verifier

attribute [local irreducible] routedProgram hubPiece formulaSpokes

instance surfaceDartEq {F : Formula n} (s : SpokeData F) : DecidableEq (SurfaceDart s) := by
  letI : ∀ h : HubIndex F, DecidableEq (hubPiece s h).J := fun h => (hubPiece s h).decJ
  letI : DecidableEq (Sigma fun h : HubIndex F => (hubPiece s h).J) := sigmaEq
  unfold SurfaceDart
  infer_instance

/-- Compute the cyclic adjacency tables of the actual spherical graph for a
three-literal formula. No face certificate is an input to this function. -/
def formulaIncidence (F : Formula n) : Incidence (numbering F).size :=
  let s := formulaSpokes F
  @arrowIncidence _ _ _ (surfaceDartEq s) (surface s) F
    (surfaceArcWitnesses F s) (surface_sphere s) (surface_cubic s)

/-- Store each fan once before the sweep repeatedly looks up vertex neighbors. -/
def formulaTables (F : Formula n) : AdjacencyTables (numbering F).size :=
  tablesOf (formulaIncidence F)

theorem formulaTables_incidence (F : Formula n) :
    (formulaTables F).incidence = formulaIncidence F := tablesOf_incidence _

def formulaBoard (F : Formula n) : Option Board := rowBoard (formulaTables F).incidence

def formulaBits (F : Formula n) : Bits := rowBits (formulaTables F).incidence

theorem formulaBoard_correct (F : Formula n) :
    ∃ b, formulaBoard F = some b ∧ formulaBits F = input b ∧
      (Encoding.language (formulaBits F) ↔ ∃ a, satisfies a F) ∧
      ∀ p : InitialFaces, ∀ h : p.standard, ∀ fixed : Bool,
        markedLanguage p fixed (input (p.board h b)) ↔ ∃ a, satisfies a F := by
  let s := formulaSpokes F
  obtain ⟨b, hc, _, iffSat, marked⟩ := @bits_from_arrows _ _ _ (surfaceDartEq s)
    (surface s) F (surfaceArcWitnesses F s) (surface_sphere s) (surface_cubic s)
  change rowBoard (formulaIncidence F) = some b at hc
  change Encoding.language (rowBits (formulaIncidence F)) ↔ _ at iffSat
  simp only [formulaBits,formulaBoard,formulaTables_incidence]
  exact ⟨b,hc,by simp [rowBits,hc],iffSat,marked⟩

theorem formulaBits_length (F : Formula n) :
    (formulaBits F).length ≤ boardBitPolynomial.eval (Bit.encodeFormula ⟨n,F⟩).length := by
  rw [formulaBits,formulaTables_incidence]
  let s := formulaSpokes F
  exact @rowBits_formula_length _ _ _ (surfaceDartEq s) (surface s) F
    (surfaceArcWitnesses F s) (surface_sphere s) (surface_cubic s)

/-- A total function on binary strings. Malformed formula encodings map to the
empty word, which the board decoder rejects. -/
def binaryFormulaBoard (x : Bits) : Bits :=
  match Bit.decodeFormula x with
  | some F => formulaBits F.2
  | none => []

theorem binaryFormulaBoard_correct (x : Bits) :
    Bit.threeSATBits x ↔ Encoding.language (binaryFormulaBoard x) := by
  cases h : Bit.decodeFormula x with
  | none => simp [Bit.threeSATBits,binaryFormulaBoard,h,BoardBit.not_language_nil]
  | some F =>
    obtain ⟨_,_,_,spec,_⟩ := formulaBoard_correct F.2
    simpa [Bit.threeSATBits,binaryFormulaBoard,h] using spec.symm

theorem binaryFormulaBoard_length (x : Bits) :
    (binaryFormulaBoard x).length ≤ boardBitPolynomial.eval x.length := by
  cases h : Bit.decodeFormula x with
  | none => simp [binaryFormulaBoard,h]
  | some F =>
    obtain ⟨n,F⟩ := F
    simp only [binaryFormulaBoard,h]
    rw [Bit.decodeFormula_canonical h]
    exact formulaBits_length F

/-- A machine for this total parser-based map also gives a Karp reduction from the binary 3SAT language. -/
theorem board_npComplete_of_binaryFormulaBoard (machine : Complexity.Transduction binaryFormulaBoard) :
    Complexity.NPComplete Encoding.language :=
  Complexity.board_npComplete_of_threeSAT ⟨binaryFormulaBoard, machine, binaryFormulaBoard_correct⟩

end DiceReduction.Plesnik.Layout
