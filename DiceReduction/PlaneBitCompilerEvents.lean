import DiceReduction.PlaneBitCompilerEncoding
import DiceReduction.BitStreamMachine

namespace DiceReduction.Plane.BitCompiler
open Cook Cook.Bit Cook.Bit.DRoutine Encoding BoardBit Strip

/-- Lengths of rotations in the sweep are strictly below ten, the largest box arity.
A box's local event pattern can therefore be held in finite control. -/
structure EmitRegs (k : Nat) where
  offset : Fin k
  out : Fin k
  tmp : Fin k
  diff : offset ≠ out
  scratch : offset ≠ tmp
  output : out ≠ tmp

private def eventPrefix : Event → Bits
  | .birth _ => [true,false,false]
  | .death _ => [true,false,true]
  | .switch _ => [true,true,false]

private def lane : Event → Nat
  | .birth a | .death a | .switch a => a

def emitEvent (r : EmitRegs k) (e : Event) : DRoutine k Unit :=
  seq (pushWord r.out (eventPrefix e)) (seq (copyAll r.offset r.out r.tmp)
    (seq (pushN r.out (lane e) true) (push r.out false)))

private theorem eventForm (e : Event) (i : Nat) :
    true :: encodeEvent (liftEvent i e) = eventPrefix e ++ (List.replicate (i+lane e) true ++ [false]) := by
  cases e <;> simp [encodeEvent,liftEvent,eventPrefix,lane,unary]

theorem emitEvent_run (r : EmitRegs k) (e : Event) (i : Nat) (m : Mem k)
    (h : m r.offset = List.replicate i true) (ht : m r.tmp = []) :
    (emitEvent r e).Within m (7*i + lane e + 10) ()
      (mset m r.out ((true :: encodeEvent (liftEvent i e)).reverse ++ m r.out)) := by
  have hp := within_pushWord r.out (eventPrefix e) m
  let u := mset m r.out ((eventPrefix e).reverse ++ m r.out)
  have hc := within_copyAll r.diff r.scratch r.output u (by simp [u,r.output.symm,ht])
  rw [show u r.offset = List.replicate i true from by simp [u,r.diff,h],
    List.length_replicate] at hc
  have hn := within_pushN r.out (lane e) true (mset u r.out (List.replicate i true ++ u r.out))
  have hb := within_push r.out false (mset (mset u r.out (List.replicate i true ++ u r.out)) r.out
    (List.replicate (lane e) true ++ (List.replicate i true ++ u r.out)))
  simp only [mset_same] at hn hb
  have total := hp.seq (hc.seq (hn.seq hb))
  have len : (eventPrefix e).length = 3 := by cases e <;> rfl
  rw [eventForm]
  have rep : List.replicate (i+lane e) true =
      List.replicate (lane e) true ++ List.replicate i true := by
    rw [List.replicate_append_replicate,Nat.add_comm]
  simp only [List.reverse_append,List.reverse_replicate,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append,List.cons_append,List.append_assoc]
  rw [rep,List.append_assoc]
  simpa [emitEvent,u] using total.mono (show (eventPrefix e).length+1+(7*i+4+(lane e+1+1)) ≤ 7*i+lane e+10 by omega)

def emitChunk (r : EmitRegs k) (es : List Event) : DRoutine k Unit :=
  forList es (emitEvent r)

private def chunkCost (i : Nat) (es : List Event) :=
  (es.map (fun e => 7*i + lane e + 10)).sum + 1

private theorem chunk_run (r : EmitRegs k) (es : List Event) (i : Nat) (m : Mem k)
    (h : m r.offset = List.replicate i true) (ht : m r.tmp = []) :
    (emitChunk r es).Within m (chunkCost i es) ()
      (mset m r.out ((encodeEventList (es.map (liftEvent i))).reverse ++ m r.out)) := by
  induction es generalizing m with
  | nil =>
    simpa [emitChunk,forList,chunkCost,mset_self_eq] using within_pure () m
  | cons e es ih =>
    have first := emitEvent_run r e i m h ht
    let u := mset m r.out ((true :: encodeEvent (liftEvent i e)).reverse ++ m r.out)
    have tail := ih u (by simp [u,r.diff,h]) (by simp [u,r.output.symm,ht])
    simpa [emitChunk,forList,chunkCost,u,List.reverse_append,List.append_assoc,Nat.add_assoc] using first.seq tail

def emitBox (r : EmitRegs k) (kind : BoxKind) (turns : Fin 10) : DRoutine k Unit :=
  emitChunk r (rotateBox turns.val kind)

theorem box_run (id : Nat) (r : EmitRegs k) (kind : BoxKind) (turns : Fin 10) (i : Nat) (m : Mem k)
    (h : m r.offset = List.replicate i true) (ht : m r.tmp = []) :
    (emitBox r kind turns).Within m (200*i+1000) ()
      (mset m r.out ((encodeEventList (Macro.box id kind turns.val i).events).reverse ++ m r.out)) := by
  apply (chunk_run r (rotateBox turns.val kind) i m h ht).mono
  have bound : ∀ (j : Fin 10) (k : BoxKind),
      (rotateBox j.val k).length ≤ 24 ∧ ((rotateBox j.val k).map (fun e => lane e + 10)).sum ≤ 990 := by
    intro j k
    cases k <;> revert j <;> decide
  have formula (es : List Event) : chunkCost i es = 7*i*es.length + (es.map (fun e => lane e+10)).sum + 1 := by
    induction es with
    | nil => simp [chunkCost]
    | cons e es ih =>
      simp only [chunkCost,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at *
      omega
  obtain ⟨len,sum⟩ := bound turns kind
  rw [formula]
  have small := Nat.mul_le_mul_left (7*i) len
  omega

end DiceReduction.Plane.BitCompiler
