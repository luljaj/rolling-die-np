import DiceReduction.PlaneBitCompilerRegisters

namespace DiceReduction.Plane.BitCompiler.SweepMachine
open Cook Cook.Bit Cook.Bit.DRoutine Encoding Words BoardBit Strip

def emitAddition (k : BoxKind) (j : Fin 10) : Routine Unit :=
  (Op.putBit offset true).code.seq ((emitBox emit k j).seq
    ((Op.getBit offset).code.bind fun _ => emitEvent emit (.death 0)))

theorem emitAddition_run (r : Registers) (id : Nat) (k : BoxKind) (j : Fin 10) (i : Nat)
    (hc : r.offset = List.replicate i true) (ht : r.work = []) :
    let new := (encodeEventList ((Macro.box id k j.val (i+1)).events ++ (Macro.join i).events)).reverse ++ r.output
    (emitAddition k j).Within (view r.store) (210*i+1300) () (view ({r with output := new} : Registers).store) := by
  let pre : Registers := {r with offset := true :: r.offset}
  have inc := (Op.putBit offset true).run r.store trivial
  have inc' : (Op.putBit offset true).code.Within (view r.store) 1 () (view pre.store) := by
    simpa [Op.putBit,pre] using inc
  have box := box_run id emit k j (i+1) (view pre.store)
    (by simpa [emit,pre,List.replicate_succ] using hc) ht
  let body := (encodeEventList (Macro.box id k j.val (i+1)).events).reverse
  let mid : Registers := {pre with output := body ++ r.output}
  have box' : (emitBox emit k j).Within (view pre.store) (200*(i+1)+1000) () (view mid.store) := by
    simpa [emit,view_set,mid,body,pre] using box
  let post : Registers := {r with output := body ++ r.output}
  have dec := (Op.getBit offset).run mid.store trivial
  have dec' : (Op.getBit offset).code.Within (view mid.store) 1 (some true) (view post.store) := by
    simpa [Op.getBit,mid,post,pre] using dec
  have joint := emitEvent_run emit (.death 0) i (view post.store) hc ht
  have whole := inc'.seq (box'.seq (Within.bind (f:=fun _ => emitEvent emit (.death 0)) dec' joint))
  have bud : 1+(200*(i+1)+1000+(1+(7*i+0+10))) ≤ 210*i+1300 := by omega
  simpa [emitAddition,emit,view_set,post,body,Macro.events,encodeEventList,liftEvent,List.append_assoc]
    using whole.mono bud

end DiceReduction.Plane.BitCompiler.SweepMachine
