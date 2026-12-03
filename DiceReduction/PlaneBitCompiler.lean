import DiceReduction.PlaneBitCompilerNonempty
import DiceReduction.PlaneBitCompilerGraph

namespace DiceReduction.Plane.BitCompiler
open Cook Cook.Bit Cook.Bit.DRoutine Encoding Graph GraphBit Words

namespace SweepMachine

private def emptyWord := BoardBit.encodeEvents ((constantWord false).flatMap Macro.events)

private def handleMarker : Option Bool → Routine Unit
  | some true => runNonempty
  | _ => pushWord (reg work4) emptyWord

private def rawProgram : Routine Unit :=
  unpack.seq ((Op.getBit todo).code.bind handleMarker)

private def rawClock : Polynomial :=
  .add (.add (.mul (.constant 20) .input) (.constant (43+emptyWord.length))) nonemptyClock

private def tableOutput :=
  rawProgram.clockedOutput (reg work3) (reg work4) rawClock

private def tableTransduction :
    Complexity.Transduction tableOutput :=
  rawProgram.clockedTransduction (reg work3) (reg work4) rawClock

private def emitted (table : List (Nat×Nat)) (ds : List (Disk Key)) :=
  ((compileDisks (tableMate table) ds).map (fun cs => BoardBit.encodeEvents (cs.flatMap Macro.events))).getD []

private theorem tableOutput_correct (table : List (Nat×Nat)) (ds : List (Disk Key)) :
    tableOutput (tableBits table ds)=emitted table ds := by
  let x := tableBits table ds
  let m0 := mainRegs table ds [] []
  have read := unpack_run table ds
  have mark := (Op.getBit todo).run m0.store trivial
  cases ds with
  | nil =>
    let after : Registers := {mainRegs table [] [] [] with todo := []}
    have tag : (Op.getBit todo).code.Within (view m0.store) 1 (some false) (view after.store) := by
      simpa [Op.getBit,m0,mainRegs,sceneRegs,encodeList,after] using mark
    have put := within_pushWord (reg work4) emptyWord (view after.store)
    have body := Within.bind (f:=handleMarker) tag put
    have all := read.seq body
    have bounded := all.mono (show _ ≤ rawClock.eval x.length by
      change 20*x.length+40+(1+(emptyWord.length+1)) ≤ 20*x.length+(43+emptyWord.length)+nonemptyClock.eval x.length
      omega)
    have h := rawProgram.clockedOutput_eq (reg work3) (reg work4) rawClock bounded
    simpa only [tableOutput,mset_same,view_reg,get_work4,after,mainRegs,sceneRegs,List.append_nil,
      List.reverse_reverse,emitted,compileDisks,Option.map_some,Option.getD_some,emptyWord] using h
  | cons b ds =>
    let after : Registers := {mainRegs table ds [] [] with todo := encodeDisk b ++ encodeList encodeDisk ds}
    have tag : (Op.getBit todo).code.Within (view m0.store) 1 (some true) (view after.store) := by
      simpa [Op.getBit,m0,mainRegs,sceneRegs,encodeList,after] using mark
    obtain ⟨m,steps,out⟩ := nonempty_run table b ds
    have body := Within.bind (f:=handleMarker) tag steps
    have all := read.seq body
    have bounded := all.mono (show _ ≤ rawClock.eval x.length by
      change 20*x.length+40+(1+nonemptyClock.eval x.length) ≤ 20*x.length+(43+emptyWord.length)+nonemptyClock.eval x.length
      omega)
    exact (rawProgram.clockedOutput_eq (reg work3) (reg work4) rawClock bounded).trans out

private theorem diskBits_noId (ds : List (Disk Key)) :
    encodeList encodeDisk (ds.map noId)=encodeList encodeDisk ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [encodeList,encodeDisk,noId,ih]

private theorem scene_of_table (f : Bits→Bits) (correct : ∀ table ds,f (tableBits table ds)=emitted table ds)
    (rows : List (List Nat)) (ds : List (Disk Key)) :
    f (RingMachine.lowerRings (encodeScene rows ds))=sweepBits (encodeScene rows ds) := by
  rw [RingMachine.lower_encode,sweepBits,scene_roundtrip]
  let t := rows.flatMap ringPairs
  have same : tableScene rows ds=tableBits t (ds.map noId) := by
    simp [tableScene,tableBits,t,diskBits_noId]
  have link : tableMate t=numericMate rows := funext fun p => (numericMate_neighbor rows p).symm
  rw [same,correct,emitted,link]
  change _ = sceneEvents rows (ds.map noId)
  unfold sceneEvents
  cases compileDisks (numericMate rows) (ds.map noId) <;> rfl

end SweepMachine

/-- Binary output of the clocked ring-table pass followed by the clocked disk sweep. -/
def sweepOutput : Bits → Bits := SweepMachine.tableOutput ∘ RingMachine.lowerRings

def sweepTransduction : Complexity.Transduction sweepOutput :=
  RingMachine.transduction.seq SweepMachine.tableTransduction

theorem sweepOutput_encodeScene (rows : List (List Nat)) (ds : List (Disk Key)) :
    sweepOutput (encodeScene rows ds)=sweepBits (encodeScene rows ds) :=
  SweepMachine.scene_of_table _ SweepMachine.tableOutput_correct _ _

theorem sweepOutput_graphScene {n} (t : AdjacencyTables (n+1)) :
    sweepOutput (graphScene t)=sweepBits (graphScene t) :=
  sweepOutput_encodeScene _ _
end DiceReduction.Plane.BitCompiler
