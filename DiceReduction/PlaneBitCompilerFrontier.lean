import DiceReduction.PlaneBitCompilerQuery

namespace DiceReduction.Plane.BitCompiler.SweepMachine
open Cook Cook.Bit Cook.Bit.DRoutine Encoding Words

private def afterQuery : DiskCursor.Result → Routine (Option DiskCursor.Result)
  | some hit => pure (some (some hit))
  | none => ((Op.clear diskIndex).seq (Op.putBit offset true)).code.seq (pure none)

private def frontAction : Option Bool → Routine (Option DiskCursor.Result)
  | none => pure (some none)
  | some dir => (Op.unaryTo endCursor pinValue (by decide)).code.seq ((query dir).bind afterQuery)

def findAttachment := loop ((Op.getBit endCursor).code.bind frontAction)

def frontierRegs (r : Registers) (table : List (Nat × Nat)) (ds : List (Disk Key)) (xs : List Key) (n : Nat) :=
  {sceneRegs r table ds with endCursor := xs.flatMap encodeKey, offset := List.replicate n true}

def attachmentResult (opt : Option (Attachment Key)) : DiskCursor.Result :=
  opt.map (fun h => (h.info.val.kind,DiskCursor.turn h.info.info))

def frontEnd (r : Registers) (table : List (Nat × Nat)) (ds : List (Disk Key)) (xs : List Key) (n : Nat)
    (opt : Option (Attachment Key)) : Registers :=
  match opt with
  | none => frontierRegs r table ds [] (n+xs.length)
  | some h => {frontierRegs r table ds h.post (n+h.pre.length) with diskIndex := List.replicate h.info.pre.length true}

def frontCost (N : Nat) := queryCost N+12*N+22

theorem front_run (r : Registers) (table : List (Nat × Nat)) (ds : List (Disk Key)) (xs : List Key) (n N : Nat)
    (ht : (encodeList encodePair table).length ≤ N) (hd : (encodeList encodeDisk ds).length ≤ N)
    (hx : (xs.flatMap encodeKey).length ≤ N) :
    let hit := attachment (tableMate table) xs ds
    findAttachment.Within (view (frontierRegs r table ds xs n).store) ((xs.length+1)*frontCost N)
      (attachmentResult hit) (view (frontEnd r table ds xs n hit).store) := by
  induction xs generalizing n with
  | nil =>
    let m := frontierRegs r table ds [] n
    have pop := (Op.getBit endCursor).run m.store trivial
    have empty : (Op.getBit endCursor).code.Within (view m.store) 1 none (view m.store) := by
      simpa [Op.getBit,m,frontierRegs] using pop
    have done := Within.loop_done (Within.bind (f:=frontAction) empty (within_pure _ _))
    simpa [findAttachment,attachment,search,attachmentResult,frontEnd] using
      done.mono (show 1+1 ≤ ([] : List Key).length.succ*frontCost N by simp [frontCost])
  | cons p xs ih =>
    let ctx := frontierRegs r table ds xs n
    let m := frontierRegs r table ds (p::xs) n
    let after : Registers := {ctx with endCursor := unary p.2 ++ xs.flatMap encodeKey}
    let loaded : Registers := {ctx with pinValue := (unary p.2).reverse}
    let key := tableMate table p
    let d := DiskCursor.consumed key ds
    let last : Registers := {ctx with diskIndex := List.replicate d true}
    have pop := (Op.getBit endCursor).run m.store trivial
    have get : (Op.getBit endCursor).code.Within (view m.store) 1 (some p.1) (view after.store) := by
      simpa [Op.getBit,m,after,ctx,frontierRegs,encodeKey,List.flatMap_cons] using pop
    have scan := Op.unary_run endCursor pinValue (by decide) p.2 (xs.flatMap encodeKey) after.store rfl
    have read := (Op.unaryTo endCursor pinValue (by decide)).run after.store scan.1
    rw [scan.2.1,scan.2.2] at read
    have value : (Op.unaryTo endCursor pinValue (by decide)).code.Within (view after.store)
        (4*(p.2+2)) () (view loaded.store) := by
      simpa [advance,after,loaded,ctx,frontierRegs,sceneRegs,BoardBit.unary_length] using read
    simp only [List.flatMap_cons,encodeKey,List.length_append,List.length_cons,BoardBit.unary_length] at hx
    have probeRun : (query p.1).Within (view loaded.store) (queryCost N) (DiskCursor.outcome key ds)
        (view last.store) := query_run p table ds ctx N (by omega) ht hd
    let original := DiskCursor.original key ds
    cases ok : DiskCursor.original key ds with
    | some h =>
      obtain ⟨eqval,eqd,_⟩ := DiskCursor.outcome_some key ds h ok
      rw [eqval] at probeRun
      have part := Within.bind (f:=frontAction) get (value.seq (Within.bind (f:=afterQuery) probeRun (within_pure _ _)))
      have finished := Within.loop_done part
      have hs : attachment (tableMate table) (p::xs) ds = some ⟨[],p,xs,h⟩ := by
        unfold DiskCursor.original at ok
        dsimp only [key] at ok
        simp only [attachment,search,ok]
      simpa [findAttachment,hs,attachmentResult,frontEnd,last,ctx,d,eqd,m] using
        finished.mono (show 1+(4*(p.2+2)+(queryCost N+1)) ≤ ((p::xs).length+1)*frontCost N by
          have lt : frontCost N ≤ ((p::xs).length+1)*frontCost N := Nat.le_mul_of_pos_left _ (by simp)
          apply Nat.le_trans _ lt
          unfold frontCost
          omega)
    | none =>
      obtain ⟨eqval,eqd,_⟩ := DiskCursor.outcome_none key ds ok
      rw [eqval] at probeRun
      have skip := ((Op.clear diskIndex).seq (Op.putBit offset true)).run last.store (by trivial)
      let next := frontierRegs r table ds xs (n+1)
      have counted : ((Op.clear diskIndex).seq (Op.putBit offset true)).code.Within (view last.store)
          (3*ds.length+2+1) () (view next.store) := by
        simpa [Op.seq,Op.bind,Op.clear,Op.putBit,last,ctx,d,eqd,frontierRegs,sceneRegs,next,List.replicate_succ] using skip
      have part := Within.bind (f:=frontAction) get (value.seq (Within.bind (f:=afterQuery) probeRun
        (counted.seq (within_pure _ _))))
      have rec := ih (n+1) (by omega)
      have all := Within.loop_more part rec
      have hs : attachment (tableMate table) (p::xs) ds =
          (attachment (tableMate table) xs ds).map (fun h => {h with pre := p::h.pre}) := by
        unfold DiskCursor.original at ok
        simpa only [attachment,search,key,ok] using (by rfl : _ = _)
      have small : 1+(4*(p.2+2)+(queryCost N+(3*ds.length+2+1+1)))+((xs.length+1)*frontCost N)
          ≤ ((p::xs).length+1)*frontCost N := by
        have dslen := Nat.le_trans (encLen encodeDisk ds) hd
        simp only [List.length_cons,Nat.succ_mul]
        change _ ≤ xs.length*frontCost N+frontCost N+frontCost N
        have step : 1+(4*(p.2+2)+(queryCost N+(3*ds.length+2+1+1))) ≤ frontCost N := by unfold frontCost; omega
        omega
      have run := all.mono small
      rw [hs]
      cases ha : attachment (tableMate table) xs ds <;>
        simpa [findAttachment,ha,attachmentResult,frontEnd,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,m,next] using run

end DiceReduction.Plane.BitCompiler.SweepMachine
