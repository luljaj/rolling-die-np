import DiceReduction.PlaneBitCompilerRegisters

namespace DiceReduction.Plane.BitCompiler.SweepMachine
open Cook Cook.Bit Cook.Bit.DRoutine Encoding Words

def tableMate (table : List (Nat × Nat)) (p : Key) : Key :=
  (!p.1,neighbor p.1 p.2 table)

theorem neighbor_le (dir : Bool) (table : List (Nat × Nat)) (q N : Nat) (hand : q ≤ N)
    (hsize : (encodeList encodePair table).length ≤ N) : neighbor dir q table ≤ N := by
  induction table with
  | nil => exact hand
  | cons ab table ih =>
    obtain ⟨a,b⟩ := ab
    simp only [encodeList,encodePair,List.length_cons,List.length_append,BoardBit.unary_length] at hsize
    have small := ih (by omega)
    cases dir <;> simp only [neighbor,Bool.false_eq_true,if_false,if_true] <;> split <;> omega

def sceneRegs (r : Registers) (table : List (Nat × Nat)) (ds : List (Disk Key)) : Registers :=
  { r with
    pairs := encodeList encodePair table
    todo := encodeList encodeDisk ds
    tableCursor := [], pinValue := [], firstValue := [], secondValue := [], mateValue := []
    diskCursor := [], diskTmp := [], diskIndex := [] }

private def copyInputs : Op K Unit :=
  (Op.copy pairs tableCursor (by decide)).seq (Op.copy todo diskCursor (by decide))

private def cleanQuery : Op K Unit :=
  (Op.clear pinValue).seq ((Op.clear mateValue).seq (Op.clear diskCursor))

def query (dir : Bool) : Routine DiskCursor.Result :=
  copyInputs.code.seq ((lookupMate dir).seq ((probe.seek (!dir)).bind fun hit =>
    cleanQuery.code.seq (pure hit)))

def queryCost (N : Nat) := (N+1)*(60*N+102)+100*N+200

theorem query_run (q : Key) (table : List (Nat × Nat)) (ds : List (Disk Key)) (r : Registers) (N : Nat)
    (hq : q.2 ≤ N) (ht : (encodeList encodePair table).length ≤ N) (hd : (encodeList encodeDisk ds).length ≤ N) :
    let ctx := sceneRegs r table ds
    let src : Registers := {ctx with pinValue := (unary q.2).reverse}
    let key := tableMate table q
    let dst : Registers := {ctx with diskIndex := List.replicate (DiskCursor.consumed key ds) true}
    (query q.1).Within (view src.store) (queryCost N) (DiskCursor.outcome key ds) (view dst.store) := by
  dsimp only
  let ctx := sceneRegs r table ds
  let src : Registers := {ctx with pinValue := (unary q.2).reverse}
  let next : Registers := {src with tableCursor := encodeList encodePair table, diskCursor := encodeList encodeDisk ds}
  let key := tableMate table q
  let mid : Registers := {src with mateValue := (unary key.2).reverse, diskCursor := encodeList encodeDisk ds}
  let loc := DiskCursor.consumed key ds
  let rest := DiskCursor.remainder key ds
  let last : Registers := {mid with diskCursor := rest, diskIndex := List.replicate loc true}
  let dst : Registers := {ctx with diskIndex := List.replicate loc true}
  have hcopy := copyInputs.run src.store (by trivial)
  have copy : copyInputs.code.Within (view src.store)
      (7*(encodeList encodePair table).length+4+(7*(encodeList encodeDisk ds).length+4)) () (view next.store) := by
    simpa [copyInputs,Op.seq,Op.bind,Op.copy,src,ctx,next,sceneRegs] using hcopy
  have locRun := mate_run q.1 table q.2 N next.store rfl rfl rfl rfl rfl hq ht
  have start := probe.seek_run key ds 0 mid.store (by rfl) (by rfl)
  have scan : (probe.seek (!q.1)).Within (view mid.store) (54*((encodeList encodeDisk ds).length+1))
      (DiskCursor.outcome key ds) (view last.store) := by
    simpa [probe,DiskCursor.atCursor,loc,rest,last,mid] using start
  have mate : (lookupMate q.1).Within (view next.store) ((table.length+1)*(60*N+102)) () (view mid.store) := by
    simpa [next,mid,src,ctx,sceneRegs,key,tableMate] using locRun
  have hclean := cleanQuery.run last.store (by trivial)
  have clean : cleanQuery.code.Within (view last.store)
      (3*(q.2+1)+2+(3*(key.2+1)+2+(3*rest.length+2))) () (view dst.store) := by
    simpa [cleanQuery,Op.seq,Op.bind,Op.clear,last,mid,src,dst,ctx,sceneRegs,BoardBit.unary_length] using hclean
  have finish := Within.bind (f := fun h => cleanQuery.code.seq (pure h)) scan
    (clean.seq (within_pure (DiskCursor.outcome key ds) (view dst.store)))
  have all := copy.seq (mate.seq finish)
  have limit := Nat.mul_le_mul_right (60*N+102) (Nat.le_trans (encLen encodePair table) ht)
  have a := neighbor_le q.1 table q.2 N hq ht
  have b := Nat.le_trans (DiskCursor.output_size key ds).1 hd
  change key.2 ≤ N at a
  change rest.length ≤ N at b
  have factor := Nat.mul_le_mul_right (60*N+102) (show table.length+1 ≤ N+1 by have := encLen encodePair table; omega)
  exact all.mono (by unfold queryCost; omega)

end DiceReduction.Plane.BitCompiler.SweepMachine
