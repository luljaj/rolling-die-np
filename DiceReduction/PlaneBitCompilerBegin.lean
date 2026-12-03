import DiceReduction.PlaneBitCompilerMark

namespace DiceReduction.Plane.BitCompiler.SweepMachine
open Cook Cook.Bit Cook.Bit.DRoutine Encoding Words BoardBit

private def pairScan := (Scanner.cat (by decide) (Scanner.nat (reg todo) (reg endPrefix) (by decide))
  (Scanner.nat (reg todo) (reg endPrefix) (by decide))).adapt id (g := encodePair) (by intro p; rfl)

private def tableScan := Scanner.list (by decide) pairScan

def unpack := (Op.move work3 todo (by decide)).code.seq (tableScan.code.seq ((Op.move endPrefix pairs (by decide)).code))

def tableBits (table : List (Nat × Nat)) (ds : List (Disk Key)) :=
  encodeList encodePair table ++ encodeList encodeDisk ds

theorem unpack_run (table : List (Nat × Nat)) (ds : List (Disk Key)) :
    let x := tableBits table ds
    unpack.Within (initMem (reg work3) x) (20*x.length+40) () (view (mainRegs table ds [] []).store) := by
  let x := tableBits table ds
  let raw : Registers := {work3 := x.reverse}
  have memory : initMem (reg work3) x = view raw.store := by
    funext ⟨i,hi⟩
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 => rfl
    | _+22 => change _ < 22 at hi; omega
  let ready : Registers := {todo := x}
  have move := (Op.move work3 todo (by decide)).run raw.store trivial
  have pull : (Op.move work3 todo (by decide)).code.Within (initMem (reg work3) x) (3*x.length+2) () (view ready.store) := by
    rw [memory]; simpa [Op.move,raw,ready] using move
  let t := encodeList encodePair table
  let d := encodeList encodeDisk ds
  let mid : Registers := {todo := d, endPrefix := t.reverse}
  have read := tableScan.run table d (view ready.store) rfl
  have scan : tableScan.code.Within (view ready.store) (12*(t.length+1)) () (view mid.store) := by
    simpa [tableScan,pairScan,Scanner.list,Scanner.adapt,Scanner.cat,Scanner.nat,advance,view_set,ready,mid,t] using read
  have flush := (Op.move endPrefix pairs (by decide)).run mid.store trivial
  have write : (Op.move endPrefix pairs (by decide)).code.Within (view mid.store) (3*t.length+2) () (view (mainRegs table ds [] []).store) := by
    simpa [Op.move,mid,t,d,mainRegs,sceneRegs] using flush
  have hx : x.length = t.length+d.length := List.length_append
  change unpack.Within (initMem (reg work3) x) (20*x.length+40) () _
  exact (pull.seq (scan.seq write)).mono (by omega)

def initialProbe : ProbeRegs K := ⟨todo,pinValue,work,by decide,by decide,by decide⟩

private def pinScan := Scanner.key (reg todo) (reg endPrefix) (by decide)

def firstBox (k : BoxKind) := (repeatN (arity k) pinScan.code).seq
  ((Op.move endPrefix ends (by decide)).code.seq (emitBox emit k 0))

def seed := initialProbe.kind.code.bind firstBox

theorem seed_run (table : List (Nat × Nat)) (b : Disk Key) (ds : List (Disk Key)) :
    let r : Registers := {mainRegs table ds [] [] with todo := encodeDisk b ++ encodeList encodeDisk ds}
    let out := (encodeEventList (Macro.box b.id b.kind 0 0).events).reverse
    seed.Within (view r.store) (9*(encodeDisk b).length+1100) () (view (mainRegs table ds b.pins out).store) := by
  let tail := encodeList encodeDisk ds
  let pins := b.pins.flatMap encodeKey
  let r := mainRegs table ds [] []
  let src : Registers := {r with todo := encodeDisk b ++ tail}
  let after : Registers := {r with todo := pins ++ tail}
  let mid : Registers := {r with endPrefix := pins.reverse}
  let final := mainRegs table ds b.pins []
  have tag := initialProbe.kind_spec b.kind (pins++tail) src.store (by simp [initialProbe,src,encodeDisk,pins,List.append_assoc])
  have read := initialProbe.kind.run src.store tag.1
  rw [tag.2.1,tag.2.2] at read
  have getKind : initialProbe.kind.code.Within (view src.store) 3 b.kind (view after.store) := by
    simpa [initialProbe,src,after] using read
  have scan := Scanner.repeat_run pinScan (by decide) b.pins tail (view after.store) rfl
  have copyPins : (repeatN (arity b.kind) pinScan.code).Within (view after.store) (5*(pins.length+b.pins.length)+1) () (view mid.store) := by
    simpa [← b.size,pinScan,Scanner.key,Scanner.adapt,Scanner.cat,Scanner.bit,Scanner.nat,advance,view_set,
      after,mid,r,mainRegs,sceneRegs,pins,tail] using scan
  have flush := (Op.move endPrefix ends (by decide)).run mid.store trivial
  have move : (Op.move endPrefix ends (by decide)).code.Within (view mid.store) (3*pins.length+2) () (view final.store) := by
    simpa [Op.move,mid,r,final,mainRegs,sceneRegs,pins] using flush
  have box := box_run b.id emit b.kind 0 0 (view final.store) rfl rfl
  have all := Within.bind (f:=firstBox) getKind (copyPins.seq (move.seq box))
  have ar : arity b.kind ≤ 10 := by cases b.kind <;> decide
  have hc := b.size
  have bound : pins.length ≤ (encodeDisk b).length := by simp [encodeDisk,pins]
  simpa [seed,firstBox,emit,view_set,final,mainRegs,sceneRegs] using all.mono (show _ ≤ 9*(encodeDisk b).length+1100 by omega)

theorem stack_bound {P : DRoutine k A} {m v : Mem k} {budget : Nat} {x : A}
    (r : P.Within m budget x v) (s : Fin k) : (v s).length ≤ (m s).length+budget := by
  have one {X : Type} (op : DAction k X) (u : Mem k) : ((op.exec u).2 s).length ≤ (u s).length+1 := by
    cases op with
    | send _ => simp [DAction.exec]
    | push i b _ => by_cases h : s=i <;> simp [DAction.exec,h]
    | pop i f => by_cases h : s=i <;> simp [DAction.exec,h] <;> omega
  obtain ⟨t,ht,run⟩ := r
  have aux {q m t out v} (hr : P.Runs q m t out v) : (v s).length ≤ (m s).length+t := by
    induction hr with
    | @done q m x v h => simpa [h] using one (P.op q) m
    | @more q m z n t out v h _ ih =>
      have step := one (P.op q) m
      rw [h] at step
      simp only at step
      omega
  exact Nat.le_trans (aux run) (Nat.add_le_add_left ht _)

end DiceReduction.Plane.BitCompiler.SweepMachine
