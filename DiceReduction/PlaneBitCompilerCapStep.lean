import DiceReduction.PlaneBitCompilerCapSearch

namespace DiceReduction.Plane.BitCompiler.SweepMachine
open Cook Cook.Bit Cook.Bit.DRoutine Encoding Words BoardBit Strip

def capRegs (table : List (Nat × Nat)) (stream : Bits) (i : Nat) (out : Bits) : Registers :=
  {mainRegs table [] [] out with ends := stream, offset := List.replicate i true}

private def prepareMate : Op K Unit :=
  (Op.unaryTo ends pinValue (by decide)).seq (Op.copy pairs tableCursor (by decide))

private def opened : Bool → Routine (Option Bool)
  | false => pure (some false)
  | true => ((Op.clear mateValue).seq (Op.putBit offset true)).code.seq (pure none)

private def openKey : Option Bool → Routine (Option Bool)
  | some dir => prepareMate.code.seq ((lookupMate dir).seq ((Op.clear pinValue).code.seq ((splitMate (!dir)).bind opened)))
  | none => pure (some false)

private def capAction : Option Bool → Routine (Option Bool)
  | none => pure (some true)
  | some false => (Op.getBit offset).code.bind fun _ => (emitEvent emit (.death 0)).seq (pure none)
  | some true => (Op.getBit ends).code.bind openKey

def capStep := (Op.getBit ends).code.bind capAction
def capMachine := loop capStep

def capStepCost (N : Nat) := (N+1)*(120*N+250)+100*N+200

theorem marked_len (xs : List Key) : (marked xs).length = (xs.flatMap encodeKey).length+xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [marked,List.flatMap_cons,List.length_cons,List.length_append] at ih ⊢
    omega

theorem open_run (table : List (Nat × Nat)) (a : Key) (xs : List Key) (tail out : Bits) (i N : Nat)
    (stop : tail.head? ≠ some true) (ht : (encodeList encodePair table).length ≤ N) (hs : (marked (a::xs)).length ≤ N) :
    let src := capRegs table (marked (a::xs) ++ tail) i out
    match splitAtMate (tableMate table a) xs with
    | none => ∃ last, capStep.Within (view src.store) (capStepCost N) (some false) last ∧ last (reg work4) = []
    | some (left,right) => capStep.Within (view src.store) (capStepCost N) none
        (view (capRegs table (marked left ++ false :: (marked right ++ tail)) (i+1) out).store) := by
  let rest := marked xs ++ tail
  let src := capRegs table (marked (a::xs) ++ tail) i out
  let first := capRegs table (encodeKey a ++ rest) i out
  let second := capRegs table (unary a.2 ++ rest) i out
  let ctx := capRegs table rest i out
  let loaded : Registers := {ctx with pinValue := (unary a.2).reverse, tableCursor := encodeList encodePair table}
  let key := tableMate table a
  let mid : Registers := {ctx with pinValue := (unary a.2).reverse, mateValue := (unary key.2).reverse}
  let acc := matchingRegs ctx key rest []
  have pop := (Op.getBit ends).run src.store trivial
  have flag : (Op.getBit ends).code.Within (view src.store) 1 (some true) (view first.store) := by
    simpa [Op.getBit,src,capRegs,first,marked,List.flatMap_cons,rest,List.append_assoc] using pop
  have peek := (Op.getBit ends).run first.store trivial
  have side : (Op.getBit ends).code.Within (view first.store) 1 (some a.1) (view second.store) := by
    simpa [Op.getBit,first,second,capRegs,encodeKey] using peek
  have read := Op.unary_run ends pinValue (by decide) a.2 rest second.store rfl
  have ready := prepareMate.run second.store (by simp [prepareMate,Op.seq,Op.bind,Op.copy,read.1])
  have load : prepareMate.code.Within (view second.store) (4*(a.2+2)+(7*(encodeList encodePair table).length+4)) ()
      (view loaded.store) := by
    simp only [prepareMate,Op.seq,Op.bind,read.2.1,read.2.2] at ready
    simpa [prepareMate,Op.seq,Op.bind,advance,Op.copy,loaded,ctx,second,capRegs,mainRegs,sceneRegs,BoardBit.unary_length] using ready
  have sizes : a.2 + xs.length + (xs.flatMap encodeKey).length ≤ N := by
    simp only [marked_len,List.flatMap_cons,List.length_append,encodeKey,List.length_cons,BoardBit.unary_length] at hs; omega
  have lookup := mate_run a.1 table a.2 N loaded.store rfl rfl rfl rfl rfl (by omega) ht
  have pair : (lookupMate a.1).Within (view loaded.store) ((table.length+1)*(60*N+102)) () (view mid.store) := by
    simpa [loaded,mid,ctx,capRegs,mainRegs,sceneRegs,key,tableMate] using lookup
  have clr := (Op.clear pinValue).run mid.store trivial
  have clear : (Op.clear pinValue).code.Within (view mid.store) (3*(a.2+1)+2) () (view acc.store) := by
    simpa [Op.clear,mid,acc,matchingRegs,ctx,capRegs,mainRegs,sceneRegs,BoardBit.unary_length] using clr
  have splitRun := splitMate_run ctx key xs tail [] stop N (by simp only [List.length_nil,Nat.zero_add,marked_len]; omega)
  have keySize := neighbor_le a.1 table a.2 N (by omega) ht
  change key.2 ≤ N at keySize
  have tableSize : table.length+1 ≤ N+1 := by have := encLen encodePair table; omega
  have xsSize : xs.length+1 ≤ N+1 := by omega
  have mulA := Nat.mul_le_mul_right (60*N+102) tableSize
  have mulB := Nat.mul_le_mul_right (50*N+100) xsSize
  have sum : (N+1)*(60*N+102)+(N+1)*(50*N+100) ≤ (N+1)*(120*N+250) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  cases spl : splitAtMate (tableMate table a) xs with
  | none =>
    change splitAtMate key xs = none at spl
    rw [spl] at splitRun
    obtain ⟨last,hr,hw⟩ := splitRun
    have finish := Within.bind (f:=capAction) flag (Within.bind (f:=openKey) side
      (load.seq (pair.seq (clear.seq (Within.bind (f:=opened) hr (within_pure _ _))))))
    exact ⟨last,finish.mono (by unfold capStepCost; omega),hw⟩
  | some pairSplit =>
    obtain ⟨left,right⟩ := pairSplit
    change splitAtMate key xs = some (left,right) at spl
    rw [spl] at splitRun
    let after := matchingRegs ctx key (marked left ++ false::(marked right ++ tail)) []
    have endOp := ((Op.clear mateValue).seq (Op.putBit offset true)).run after.store (by trivial)
    have raise : ((Op.clear mateValue).seq (Op.putBit offset true)).code.Within (view after.store) (3*(key.2+1)+2+1) ()
        (view (capRegs table (marked left ++ false::(marked right ++ tail)) (i+1) out).store) := by
      simpa [Op.seq,Op.bind,Op.clear,Op.putBit,after,matchingRegs,ctx,capRegs,mainRegs,sceneRegs,List.replicate_succ,BoardBit.unary_length] using endOp
    have finish := Within.bind (f:=capAction) flag (Within.bind (f:=openKey) side
      (load.seq (pair.seq (clear.seq (Within.bind (f:=opened) splitRun (raise.seq (within_pure _ _)))))))
    exact finish.mono (by unfold capStepCost; omega)

theorem close_run (table : List (Nat × Nat)) (tail out : Bits) (i : Nat) :
    capStep.Within (view (capRegs table (false::tail) (i+1) out).store) (7*i+14) none
      (view (capRegs table tail i ((true :: encodeEvent (.death i)).reverse ++ out)).store) := by
  let src := capRegs table (false::tail) (i+1) out
  let pre := capRegs table tail (i+1) out
  let ctx := capRegs table tail i out
  have pop := (Op.getBit ends).run src.store trivial
  have flag : (Op.getBit ends).code.Within (view src.store) 1 (some false) (view pre.store) := by
    simpa [Op.getBit,src,pre,capRegs] using pop
  have tick := (Op.getBit offset).run pre.store trivial
  have dec : (Op.getBit offset).code.Within (view pre.store) 1 (some true) (view ctx.store) := by
    simpa [Op.getBit,pre,ctx,capRegs,List.replicate_succ] using tick
  have emit := emitEvent_run emit (.death 0) i (view ctx.store) rfl rfl
  have full := Within.bind (f:=capAction) flag (Within.bind (f:=fun _ => (emitEvent SweepMachine.emit (.death 0)).seq (pure none))
    dec (emit.seq (within_pure _ _)))
  simpa [capStep,SweepMachine.emit,view_set,ctx,capRegs,mainRegs,sceneRegs,liftEvent] using
    full.mono (show 1+(1+(7*i+0+10+1)) ≤ 7*i+14 by omega)

theorem end_run (table : List (Nat × Nat)) (out : Bits) (i : Nat) :
    capMachine.Within (view (capRegs table [] i out).store) 2 true (view (capRegs table [] i out).store) := by
  let src := capRegs table [] i out
  have pop := (Op.getBit ends).run src.store trivial
  have done : (Op.getBit ends).code.Within (view src.store) 1 none (view src.store) := by
    simpa [Op.getBit,src,capRegs] using pop
  exact Within.loop_done (Within.bind (f:=capAction) done (within_pure _ _))

end DiceReduction.Plane.BitCompiler.SweepMachine
