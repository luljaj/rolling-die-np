import DiceReduction.PlaneBitCompilerSplice

namespace DiceReduction.Plane.BitCompiler.SweepMachine
open Cook Cook.Bit Cook.Bit.DRoutine Encoding Words BoardBit

private def peekTodo : Op K (Option Bool) :=
  (Op.getBit todo).bind fun b => match b with
  | none => Op.pure none
  | some v => (Op.putBit todo v).seq (Op.pure (some v))

private def prepare := Op.copy ends endCursor (by decide)

private def onAttachment : DiskCursor.Result → Routine (Option Bool)
  | none => pure (some false)
  | some (k,j) => (splice k j).seq (pure none)

private def growAction : Option Bool → Routine (Option Bool)
  | some true => prepare.code.seq (findAttachment.bind onAttachment)
  | _ => pure (some true)

def growMachine := loop (peekTodo.code.bind growAction)

def stepCost (N : Nat) := (N+1)*frontCost N+900*N+1700

def completes (table : List (Nat × Nat)) (xs : List Key) (ds : List (Disk Key)) (out : Bits) (budget : Nat) :
    Growth Key → Prop
  | .success cs final => growMachine.Within (view (mainRegs table ds xs out).store) budget true
      (view (mainRegs table [] final ((encodeEventList (cs.flatMap Macro.events)).reverse ++ out)).store)
  | .disconnected => ∃ m, growMachine.Within (view (mainRegs table ds xs out).store) budget false m ∧ m (reg work4) = []
  | .fuelExhausted => False

private theorem grow_nil (table : List (Nat × Nat)) (xs : List Key) (out : Bits) (fuel N : Nat) :
    completes table xs [] out (([].length (α := Disk Key)+1)*stepCost N) (grow (tableMate table) fuel xs []) := by
  let ctx := mainRegs table [] xs out
  have peek := peekTodo.run ctx.store (by simp [peekTodo,Op.bind,Op.getBit,Op.putBit,Op.seq,Op.pure,ctx,mainRegs,sceneRegs,encodeList])
  have read : peekTodo.code.Within (view ctx.store) 3 (some false) (view ctx.store) := by
    simpa [peekTodo,Op.bind,Op.getBit,Op.putBit,Op.seq,Op.pure,ctx,mainRegs,sceneRegs,encodeList] using peek
  have run := Within.loop_done (Within.bind (f:=growAction) read (within_pure _ _))
  simpa [completes,grow,growMachine,ctx,encodeEventList] using run.mono (show 3+1 ≤ stepCost N by unfold stepCost; omega)

theorem grow_run (table : List (Nat × Nat)) (N : Nat) (ht : (encodeList encodePair table).length ≤ N)
    (fuel : Nat) (ds : List (Disk Key)) (xs : List Key) (out : Bits)
    (enough : ds.length ≤ fuel) (bound : weight xs ds ≤ N) :
    completes table xs ds out ((ds.length+1)*stepCost N) (grow (tableMate table) fuel xs ds) := by
  induction fuel generalizing xs ds out with
  | zero =>
    cases ds with
    | nil => exact grow_nil table xs out 0 N
    | cons b bs => simp at enough
  | succ fuel ih =>
    cases ds with
    | nil => exact grow_nil table xs out (fuel+1) N
    | cons b bs =>
      let ds := b::bs
      let ctx := mainRegs table ds xs out
      have peek := peekTodo.run ctx.store (by simp [peekTodo,Op.bind,Op.getBit,Op.putBit,Op.seq,Op.pure,ctx,mainRegs,sceneRegs,ds,encodeList])
      have read : peekTodo.code.Within (view ctx.store) 3 (some true) (view ctx.store) := by
        simpa [peekTodo,Op.bind,Op.getBit,Op.putBit,Op.seq,Op.pure,ctx,mainRegs,sceneRegs,ds,encodeList] using peek
      have copyRun := prepare.run ctx.store trivial
      have copy : prepare.code.Within (view ctx.store) (7*(xs.flatMap encodeKey).length+4) ()
          (view (frontierRegs ctx table ds xs 0).store) := by
        simpa [prepare,Op.copy,ctx,frontierRegs,mainRegs,sceneRegs] using copyRun
      have eb : (xs.flatMap encodeKey).length ≤ N := by unfold weight at bound; omega
      have db : (encodeList encodeDisk ds).length ≤ N := by dsimp [ds]; unfold weight at bound; omega
      have scan := front_run ctx table ds xs 0 N ht db eb
      have lenX := Nat.le_trans (keys_count xs) eb
      have fc := Nat.mul_le_mul_right (frontCost N) (Nat.succ_le_succ lenX)
      change (xs.length+1)*frontCost N ≤ (N+1)*frontCost N at fc
      cases atch : attachment (tableMate table) xs ds with
      | none =>
        rw [atch] at scan
        have part := Within.bind (f:=growAction) read (copy.seq (Within.bind (f:=onAttachment) scan (within_pure _ _)))
        have result := Within.loop_done part
        have lim : 3+(7*(xs.flatMap encodeKey).length+4+((xs.length+1)*frontCost N+1)) ≤ stepCost N := by unfold stepCost; omega
        have large : stepCost N ≤ ((b::bs).length+1)*stepCost N := Nat.le_mul_of_pos_left _ (by simp)
        change attachment (tableMate table) xs (b::bs) = none at atch
        simp only [grow,atch,completes]
        exact ⟨_,result.mono (Nat.le_trans lim large),rfl⟩
      | some h =>
        rw [atch] at scan
        let next := openEnds h
        let todo' := remaining h
        let word := encodeEventList ((additions h).flatMap Macro.events)
        let output' := word.reverse ++ out
        have sp := splice_run table xs ds out h atch N bound
        have part := Within.bind (f:=growAction) read (copy.seq (Within.bind (f:=onAttachment) scan
          (sp.seq (within_pure none (view (mainRegs table todo' next output').store)))))
        have cut := (attach_spec atch).2.1
        have lenD : todo'.length+1 = ds.length := by rw [cut]; simp [todo',remaining]; omega
        have reduced := weight_splice table xs ds h atch
        have recurse := ih todo' next output' (by change ds.length ≤ fuel+1 at enough; omega) (Nat.le_trans reduced bound)
        have first : 3+(7*(xs.flatMap encodeKey).length+4+((xs.length+1)*frontCost N+(800*N+1600+1))) ≤ stepCost N := by
          unfold stepCost; omega
        have budget : 3+(7*(xs.flatMap encodeKey).length+4+((xs.length+1)*frontCost N+(800*N+1600+1)))+
            (todo'.length+1)*stepCost N ≤ (ds.length+1)*stepCost N := by rw [lenD,Nat.add_mul ds.length 1 (stepCost N),Nat.one_mul]; omega
        change attachment (tableMate table) xs (b::bs) = some h at atch
        simp only [grow,atch]
        cases done : grow (tableMate table) fuel next todo' with
        | fuelExhausted => rw [done] at recurse; exact False.elim recurse
        | disconnected =>
          rw [done] at recurse
          obtain ⟨last,rec,hw⟩ := recurse
          exact ⟨last,(Within.loop_more part rec).mono budget,hw⟩
        | success cs final =>
          rw [done] at recurse
          have all := (Within.loop_more part recurse).mono budget
          simpa [completes,growMachine,ctx,output',word,todo',next,List.flatMap_append,List.append_assoc] using all

end DiceReduction.Plane.BitCompiler.SweepMachine
