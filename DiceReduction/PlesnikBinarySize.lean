import DiceReduction.PlesnikBinaryCompiler
import DiceReduction.CookBitEncoding
import DiceReduction.OneTapeComposition

namespace DiceReduction.Plesnik.Layout
open Cook Encoding Graph Graph.Rotation

private theorem digits_bits_le (ds : List Nat) (ok : ∀ d ∈ ds, d ≤ 6) :
    (numbers ds).length ≤ 7 * ds.length := by
  induction ds with
  | nil => simp [numbers]
  | cons d rest ih =>
    have hd := ok d (by simp)
    have tail := ih (fun x hx => ok x (by simp [hx]))
    change (unary d ++ numbers rest).length ≤ _
    simp [unary, Nat.mul_succ] at ⊢
    omega

theorem board_bits_le (b : Board) : (input b).length ≤ 9*b.digits.length+2 := by
  have h := Nat.mul_le_mul_left b.height b.width_pos
  have w := Nat.mul_le_mul_right b.width b.height_pos
  simp only [Nat.mul_one, Nat.one_mul, ← b.size_eq] at h w
  have d := digits_bits_le b.digits fun x hx => (b.valid x hx).2
  simp [input, unary]
  omega

private def verticesPoly (n m : Polynomial) : Polynomial :=
  let lanes := Polynomial.mul (.constant 3) m
  let relays := Polynomial.mul (.add (.mul lanes lanes) (.constant 1)) lanes
  .add (.add (.add (.add (.mul (.constant 24) m) (.mul (.constant 2) relays))
    (.mul (.constant 4) n)) (.constant 4))
    (.mul (.constant 56) (.add (.add (.add relays lanes) n) (.constant 1)))

private def cellsPoly (k : Polynomial) : Polynomial :=
  let size := Polynomial.mul (.constant 32)
    (.add (.mul (.constant 3) (.add (.mul (.constant 2) k) (.constant 1))) (.constant 1))
  .mul (.add (.constant 13) (.mul (.constant 20)
    (.mul size (.add (.constant 7) (.mul (.constant 2) size)))))
    (.add (.constant 6) (.mul (.constant 2) size))

/-- Bound on the bit length of a printed board, as a polynomial in the
length of its self-delimiting three-literal formula input. -/
def boardBitPolynomial : Polynomial :=
  .add (.mul (.constant 9) (cellsPoly (verticesPoly .input .input))) (.constant 2)

private theorem vertexBound_mono {n m a b : Nat} (na : n ≤ a) (mb : m ≤ b) :
    vertexBound n m ≤ vertexBound a b := by
  unfold vertexBound
  repeat first | assumption | apply Nat.le_refl | apply Nat.add_le_add | apply Nat.mul_le_mul

theorem cells_le_formula_polynomial (F : Formula n) :
    9 * cellBound ((numbering F).size - 1) + 2 ≤
      boardBitPolynomial.eval (Cook.Bit.encodeFormula ⟨n,F⟩).length := by
  let len := (Cook.Bit.encodeFormula ⟨n,F⟩).length
  have he : len = n + 1 + (Cook.Bit.encodeTriples F).length + 1 := by
    simp [len, Cook.Bit.encodeFormula, unary] <;> omega
  have clauses := Cook.Bit.encodeTriples_ge_len F
  have v : (numbering F).size-1 ≤ vertexBound len len :=
    Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (numbered_vertex_bound F)
      (vertexBound_mono (by omega) (by omega)))
  have c := (cellsPoly .input).eval_mono v
  change cellBound ((numbering F).size-1) ≤ cellBound (vertexBound len len) at c
  change 9 * _ + 2 ≤ 9 * cellBound (vertexBound len len) + 2
  omega

theorem rowBits_formula_length [DecidableEq D] {R : Rotation.Map D K} (F : Formula n)
    (w : ArcWitnesses R (Degree.incidence F (fun _ => false) (fun _ => false)))
    (sphere : Sphere R) (cubic : CubicRows R.rings) :
    (rowBits (arrowIncidence F w sphere cubic)).length ≤
      boardBitPolynomial.eval (Cook.Bit.encodeFormula ⟨n,F⟩).length := by
  obtain ⟨b, compiled, area, _⟩ := bits_from_arrows F w sphere cubic
  simp only [rowBits,compiled, Option.map_some,Option.getD_some]
  exact Nat.le_trans (board_bits_le b) (Nat.le_trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left 9 area) 2) (cells_le_formula_polynomial F))

end DiceReduction.Plesnik.Layout
