import DiceReduction.BitStreamMachine
import DiceReduction.BoardBitEncoding

namespace DiceReduction.BoardBit
open Cook.Bit Encoding Printer Strip

/-- States read the width, a gate marker, the gate kind, its unary anchor, or
the end of the stream, respectively. -/
private inductive Field | width | marker | kind | anchor | stop

private instance : Cook.Tape.Stacks.Listed Field :=
  ⟨⟨[.width,.marker,.kind,.anchor,.stop], fun f => by cases f <;> simp⟩⟩

private def heightScan : BitStream Field where
  next
    | .width, b => if b then .width else .marker
    | .marker, b => if b then .kind else .stop
    | .kind, _ => .anchor
    | .anchor, b => if b then .anchor else .marker
    | .stop, _ => .stop
  emit
    | .kind, b => List.replicate (if b then 20 else 16) true
    | _, _ => []
  bound := 20
  bounded q b := by cases q <;> cases b <;> decide

private theorem skip_width (w : Nat) (rest : Bits) :
    heightScan.write .width (unary w ++ rest) = heightScan.write .marker rest := by
  induction w with
  | zero => rfl
  | succ w ih => exact ih

private theorem skip_anchor (a : Nat) (rest : Bits) :
    heightScan.write .anchor (unary a ++ rest) = heightScan.write .marker rest := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih

private theorem count_gates (gs : List Gate) :
    heightScan.write .marker (encodeGates gs ++ [false]) = List.replicate (spanSum gs) true := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change heightScan.write .marker ((true :: encodeGate g ++ encodeGates gs) ++ [false]) = _
    cases g with
    | rigid a =>
      change List.replicate 16 true ++ heightScan.write .anchor ((unary a ++ encodeGates gs) ++ [false]) =
        List.replicate (16 + spanSum gs) true
      rw [List.append_assoc, skip_anchor, ih, List.replicate_append_replicate]
    | switch a =>
      change List.replicate 20 true ++ heightScan.write .anchor ((unary a ++ encodeGates gs) ++ [false]) =
        List.replicate (20 + spanSum gs) true
      rw [List.append_assoc, skip_anchor, ih, List.replicate_append_replicate]

/-- Prefix the rectangle height while retaining the entire original gate program. -/
def prependHeight : Bits → Bits := heightScan.output .width (List.replicate 13 true) [false] true

def heightTransduction : Cook.Complexity.Transduction prependHeight :=
  heightScan.transduction .width (List.replicate 13 true) [false] true

theorem prependHeight_encode (w : Nat) (gs : List Gate) :
    prependHeight (encodeProgram w gs) = unary (13+spanSum gs) ++ encodeProgram w gs := by
  unfold prependHeight BitStream.output
  rw [show heightScan.write .width (encodeProgram w gs) = List.replicate (spanSum gs) true from by
    rw [encodeProgram,List.append_assoc,skip_width,count_gates]]
  simp only [Bool.true_eq, if_true, unary, List.replicate_append_replicate]

/-- The height scan always preserves the entire input after its unary prefix. -/
theorem prependHeight_suffix (x : Bits) : ∃ h, prependHeight x = unary h ++ x := by
  have ones (q : Field) (bs : Bits) : ∃ n, heightScan.write q bs = List.replicate n true := by
    induction bs generalizing q with
    | nil => exact ⟨0,rfl⟩
    | cons b bs ih =>
      obtain ⟨n,hn⟩ := ih (heightScan.next q b)
      rw [BitStream.write,hn]
      cases q <;> cases b <;>
        first | exact ⟨n,rfl⟩ | exact ⟨_,List.replicate_append_replicate⟩
  obtain ⟨n,hn⟩ := ones .width x
  refine ⟨13+n,?_⟩
  simp only [prependHeight,BitStream.output,hn,unary,List.replicate_append_replicate,
    Bool.true_eq,if_true]

end DiceReduction.BoardBit
