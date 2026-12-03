import DiceReduction.PlaneBitCompilerCaps

namespace DiceReduction.Plane.BitCompiler.SweepMachine
open Cook Cook.Bit Cook.Bit.DRoutine Encoding Words

private def markAction : Option Bool → Op K (Option Unit)
  | none => (Op.move endPrefix ends (by decide)).seq (Op.pure (some ()))
  | some s => (Op.putBit endPrefix true).seq ((Op.putBit endPrefix s).seq
      ((Op.unaryTo ends endPrefix (by decide)).seq (Op.pure none)))

private def markStep := (Op.getBit ends).bind markAction
def markKeys := loop markStep.code

private theorem mark_run (table : List (Nat × Nat)) (xs : List Key) (out acc : Bits) (N : Nat)
    (bound : acc.length+(marked xs).length ≤ N) :
    let start : Registers := {mainRegs table [] xs out with endPrefix := acc}
    markKeys.Within (view start.store) ((xs.length+1)*(8*N+20)) ()
      (view (capRegs table (acc.reverse ++ marked xs) 0 out).store) := by
  induction xs generalizing acc with
  | nil =>
    let src : Registers := {mainRegs table [] [] out with endPrefix := acc}
    have m := markStep.run src.store (by simp [markStep,Op.bind,Op.getBit,markAction,Op.seq,Op.move,Op.pure,src,mainRegs,sceneRegs])
    have step : markStep.code.Within (view src.store) (1+(3*acc.length+2+1)) (some ())
        (view (capRegs table acc.reverse 0 out).store) := by
      simpa [markStep,Op.bind,Op.getBit,markAction,Op.seq,Op.move,Op.pure,src,capRegs,mainRegs,sceneRegs] using m
    simp only [marked,List.flatMap_nil,List.length_nil,Nat.add_zero] at bound
    simpa [markKeys,marked] using (Within.loop_done step).mono (show _ ≤ 8*N+20 by omega)
  | cons p xs ih =>
    let src : Registers := {mainRegs table [] (p::xs) out with endPrefix := acc}
    let tail := xs.flatMap encodeKey
    let input : Registers := {src with ends := unary p.2 ++ tail, endPrefix := p.1 :: true :: acc}
    have u := Op.unary_run ends endPrefix (by decide) p.2 tail input.store rfl
    let next := (true :: encodeKey p).reverse ++ acc
    let final : Registers := {mainRegs table [] xs out with endPrefix := next}
    have pre : markStep.pre src.store := by
      simpa [markStep,Op.bind,Op.getBit,markAction,Op.seq,Op.putBit,Op.pure,src,mainRegs,sceneRegs,encodeKey,List.flatMap_cons]
        using u.1
    have m := markStep.run src.store pre
    have step : markStep.code.Within (view src.store) (1+(1+(1+(4*((unary p.2).length+1)+1)))) none (view final.store) := by
      have eq := u.2.1
      have len := u.2.2
      simp only [input,src,tail,mainRegs,sceneRegs] at eq len
      simpa [markStep,Op.bind,Op.getBit,markAction,Op.seq,Op.putBit,Op.pure,src,mainRegs,sceneRegs,encodeKey,List.flatMap_cons,
        eq,len,advance,final,next,List.append_assoc] using m
    have size : acc.length+((encodeKey p).length+1+(marked xs).length) ≤ N := by
      simpa only [marked,List.flatMap_cons,List.length_append,List.length_cons] using bound
    have further := ih next (by simpa [next,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using size)
    have all := Within.loop_more step further
    simpa [markKeys,next,marked,List.flatMap_cons,List.append_assoc] using
      all.mono (show _ ≤ ((p::xs).length+1)*(8*N+20) by
        simp only [encodeKey,List.length_cons] at size
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul]; omega)

theorem mark_start (table : List (Nat × Nat)) (xs : List Key) (out : Bits) (N : Nat)
    (bound : (marked xs).length ≤ N) :
    markKeys.Within (view (mainRegs table [] xs out).store) ((xs.length+1)*(8*N+20)) ()
      (view (capRegs table (marked xs) 0 out).store) := by
  simpa using mark_run table xs out [] N (by simpa using bound)

theorem growth_weight (table : List (Nat × Nat)) (fuel : Nat) (xs : List Key) (ds : List (Disk Key)) (cs final)
    (h : grow (tableMate table) fuel xs ds = .success cs final) : weight final [] ≤ weight xs ds := by
  induction fuel generalizing xs ds cs final with
  | zero =>
    cases ds <;> simp [grow] at h
    obtain ⟨rfl,rfl⟩ := h; exact Nat.le_refl _
  | succ n ih =>
    cases ds with
    | nil => simp [grow] at h; obtain ⟨rfl,rfl⟩ := h; exact Nat.le_refl _
    | cons d ds =>
      simp only [grow] at h
      cases hit : attachment (tableMate table) xs (d::ds) with
      | none => simp [hit] at h
      | some a =>
        cases more : grow (tableMate table) n (openEnds a) (remaining a) with
        | disconnected | fuelExhausted => simp [hit,more] at h
        | success cmds ends =>
          simp [hit,more] at h
          obtain ⟨rfl,rfl⟩ := h
          exact Nat.le_trans (ih _ _ _ _ more) (weight_splice table xs _ a hit)

end DiceReduction.Plane.BitCompiler.SweepMachine
