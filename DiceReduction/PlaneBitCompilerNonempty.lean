import DiceReduction.PlaneBitCompilerBegin

namespace DiceReduction.Plane.BitCompiler.SweepMachine
open Cook Cook.Bit Cook.Bit.DRoutine Encoding Words BoardBit Strip

private def rejectWord := encodeEvents ((constantWord false).flatMap Macro.events)

private def afterCaps : Bool → Routine Unit
  | false => pure ()
  | true => (Op.copy output work4 (by decide)).code.seq ((Op.putBit work4 false).code)

private def afterGrowth : Bool → Routine Unit
  | false => pushWord (reg work4) rejectWord
  | true => markKeys.seq (capMachine.bind afterCaps)

def runNonempty := seed.seq (growMachine.bind afterGrowth)

private def assemblyTime (N : Nat) := 9*N+1100 + (N+1)*stepCost N +
  ((2*N+1)*(8*(2*N)+20) + (2*N*capStepCost (2*N)+2))

local instance (n : Nat) : OfNat Polynomial n := ⟨.constant n⟩
local instance : Add Polynomial := ⟨.add⟩
local instance : Mul Polynomial := ⟨.mul⟩

def nonemptyClock : Polynomial :=
  let n := Polynomial.input
  let q := (n+1)*(60*n+102)+100*n+200
  let f := q+12*n+22
  let s := (n+1)*f+900*n+1700
  let m := 2*n
  let cap := (m+1)*(120*m+250)+100*m+200
  let assembly := 9*n+1100 + (n+1)*s + ((m+1)*(8*m+20)+(m*cap+2))
  10*assembly + .constant rejectWord.length + 10

private theorem clock_eq (n : Nat) : nonemptyClock.eval n = 10*assemblyTime n+rejectWord.length+10 := rfl

private theorem caps_events (cs : List Nat) : (cs.map Macro.join).flatMap Macro.events = cs.map Event.death := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [Macro.events,ih]

theorem nonempty_run (table : List (Nat × Nat)) (b : Disk Key) (ds : List (Disk Key)) :
    let x := tableBits table (b::ds)
    let r : Registers := {mainRegs table ds [] [] with todo := encodeDisk b ++ encodeList encodeDisk ds}
    ∃ m, runNonempty.Within (view r.store) (nonemptyClock.eval x.length) () m ∧
      (m (reg work4)).reverse = ((compileDisks (tableMate table) (b::ds)).map
        (fun cs => BoardBit.encodeEvents (cs.flatMap Macro.events))).getD [] := by
  let x := tableBits table (b::ds)
  let N := x.length
  let r : Registers := {mainRegs table ds [] [] with todo := encodeDisk b ++ encodeList encodeDisk ds}
  let first := (encodeEventList (Macro.box b.id b.kind 0 0).events).reverse
  let seedLimit := 9*(encodeDisk b).length+1100
  let growthLimit := (ds.length+1)*stepCost N
  have beginRun := seed_run table b ds
  have seed : seed.Within (view r.store) seedLimit () (view (mainRegs table ds b.pins first).store) := beginRun
  have size : N = (encodeList encodePair table).length+((encodeDisk b).length+(encodeList encodeDisk ds).length+1) := by
    simp [N,x,tableBits,encodeList]
  have tab : (encodeList encodePair table).length ≤ N := by omega
  have weight0 : weight b.pins ds ≤ N := by
    unfold weight
    simp only [encodeDisk,List.length_append] at size
    omega
  have se : seedLimit ≤ 9*N+1100 := by dsimp [seedLimit]; omega
  have st : ds.length+1 ≤ N+1 := by have := encLen encodeDisk ds; omega
  have growLimit : growthLimit ≤ (N+1)*stepCost N := Nat.mul_le_mul_right _ st
  have g := grow_run table N tab ds.length ds b.pins first (Nat.le_refl _) weight0
  dsimp only
  change ∃ m, runNonempty.Within (view r.store) (nonemptyClock.eval N) () m ∧ _
  rw [clock_eq]
  cases eqg : grow (tableMate table) ds.length b.pins ds with
  | fuelExhausted => rw [eqg] at g; exact False.elim g
  | disconnected =>
    rw [eqg] at g
    obtain ⟨last,run,hw⟩ := g
    have output := within_pushWord (reg work4) rejectWord last
    have all := seed.seq (Within.bind (f:=afterGrowth) run output)
    have limits : seedLimit+((ds.length+1)*stepCost N+(rejectWord.length+1)) ≤
        10*assemblyTime N+rejectWord.length+10 := by unfold assemblyTime; change (ds.length+1)*stepCost N ≤ _ at growLimit; omega
    exact ⟨_,all.mono limits,by simp [compileDisks,eqg,hw,rejectWord]⟩
  | success cs final =>
    rw [eqg] at g
    let after := (encodeEventList (cs.flatMap Macro.events)).reverse ++ first
    have grow : growMachine.Within (view (mainRegs table ds b.pins first).store) growthLimit true
        (view (mainRegs table [] final after).store) := g
    have weigh := Nat.le_trans (growth_weight table ds.length b.pins ds cs final eqg) weight0
    have len : (final.flatMap encodeKey).length ≤ N := by unfold weight at weigh; omega
    have form := keys_count final
    have bound : (marked final).length ≤ 2*N := by rw [marked_len]; omega
    have tsize : (encodeList encodePair table).length ≤ 2*N := by omega
    have mark := mark_start table final after (2*N) bound
    have cap := caps_run table final after (2*N) tsize bound
    have markSize := Nat.mul_le_mul_right (8*(2*N)+20) (show final.length+1 ≤ 2*N+1 by omega)
    have capSize := Nat.mul_le_mul_right (capStepCost (2*N)) (show final.length ≤ 2*N by omega)
    have boundTime : seedLimit+(growthLimit+((final.length+1)*(8*(2*N)+20)+(final.length*capStepCost (2*N)+2)))
        ≤ assemblyTime N := by unfold assemblyTime; omega
    cases e : capPositions (tableMate table) final.length 0 final with
    | none =>
      rw [e] at cap
      obtain ⟨v,run,hv⟩ := cap
      have all := seed.seq (Within.bind (f:=afterGrowth) grow (mark.seq (Within.bind (f:=afterCaps) run (within_pure _ _))))
      exact ⟨v,all.mono (by omega),by simp [compileDisks,eqg,e,hv]⟩
    | some pos =>
      rw [e] at cap
      let value := (capWord pos).reverse ++ after
      let finish := capRegs table [] 0 value
      have complete : capMachine.Within (view (capRegs table (marked final) 0 after).store)
          (final.length*capStepCost (2*N)+2) true (view finish.store) := cap
      have firstLen := stack_bound seed (reg output)
      have intermediate := stack_bound grow (reg output)
      have finalLen := stack_bound complete (reg output)
      change first.length ≤ 0+seedLimit at firstLen
      change after.length ≤ first.length+growthLimit at intermediate
      change value.length ≤ after.length+(final.length*capStepCost (2*N)+2) at finalLen
      have copy := (Op.copy output work4 (by decide)).run finish.store trivial
      let dest : Registers := {finish with work4 := value}
      have transfer : (Op.copy output work4 (by decide)).code.Within (view finish.store) (7*value.length+4) ()
          (view dest.store) := by simpa [Op.copy,finish,dest,capRegs,mainRegs,sceneRegs] using copy
      have marker := (Op.putBit work4 false).run dest.store trivial
      have all := seed.seq (Within.bind (f:=afterGrowth) grow (mark.seq (Within.bind (f:=afterCaps) complete (transfer.seq marker))))
      refine ⟨_,all.mono ?_,?_⟩
      · change seedLimit+(growthLimit+((final.length+1)*(8*(2*N)+20)+(final.length*capStepCost (2*N)+2+(7*value.length+4+1)))) ≤ _
        omega
      · simp [Op.putBit,dest,finish,value,capWord,after,first,compileDisks,eqg,e,encodeEvents,caps_events,List.append_assoc]

end DiceReduction.Plane.BitCompiler.SweepMachine
