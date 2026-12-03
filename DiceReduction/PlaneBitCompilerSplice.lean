import DiceReduction.PlaneBitCompilerFrontier
import DiceReduction.PlaneBitCompilerRotate
import DiceReduction.PlaneBitCompilerAdditions

namespace DiceReduction.Plane.BitCompiler.SweepMachine
open Cook Cook.Bit Cook.Bit.DRoutine Encoding Words BoardBit

def mainRegs (table : List (Nat × Nat)) (ds : List (Disk Key)) (xs : List Key) (out : Bits) : Registers :=
  sceneRegs {ends := xs.flatMap encodeKey, output := out} table ds

def weight (xs : List Key) (ds : List (Disk Key)) := (xs.flatMap encodeKey).length + (encodeList encodeDisk ds).length

private def rebuild : Op K Unit :=
  (Op.move work ends (by decide)).seq ((Op.move work2 ends (by decide)).seq
    ((Op.move endPrefix ends (by decide)).seq ((Op.move diskPrefix todo (by decide)).seq
      ((Op.clear endCursor).seq (Op.clear work3)))))

def splice (k : BoxKind) (j : Fin 10) : Routine Unit :=
  (emitAddition k j).seq (splitEnds.seq (splitDisks.seq ((extract k j).seq rebuild.code)))

theorem keys_count (xs : List Key) : xs.length ≤ (xs.flatMap encodeKey).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons p xs ih => simp only [List.flatMap_cons,List.length_append,encodeKey,List.length_cons]; omega

private theorem marked_count (xs : List (Disk Key)) :
    xs.length ≤ (xs.flatMap (fun d => true :: encodeDisk d)).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons p xs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons]; omega

theorem splice_run (table : List (Nat × Nat)) (xs : List Key) (ds : List (Disk Key)) (out : Bits) (h : Attachment Key)
    (ok : attachment (tableMate table) xs ds = some h) (N : Nat) (bound : weight xs ds ≤ N) :
    let r := mainRegs table ds xs out
    let start := frontEnd r table ds xs 0 (some h)
    let word := encodeEventList ((additions h).flatMap Macro.events)
    (splice h.info.val.kind (DiskCursor.turn h.info.info)).Within (view start.store) (800*N+1600) ()
      (view (mainRegs table (remaining h) (openEnds h) (word.reverse ++ out)).store) := by
  obtain ⟨hx,hd,hp⟩ := attach_spec ok
  let e := h.pre.flatMap encodeKey
  let f := h.post.flatMap encodeKey
  let l := h.info.info.pre.flatMap encodeKey
  let rr := h.info.info.post.flatMap encodeKey
  let p := h.val
  let u := tableMate table p
  let d := h.info.val
  let dpre := h.info.pre.flatMap (fun v => true :: encodeDisk v)
  let dpost := encodeList encodeDisk h.info.post
  let word := encodeEventList ((Macro.box d.id d.kind h.info.info.pre.length (h.pre.length+1)).events ++
    (Macro.join h.pre.length).events)
  let r := mainRegs table ds xs out
  let start := frontEnd r table ds xs 0 (some h)
  let after : Registers := {start with output := word.reverse ++ out}
  let first : Registers := {after with ends := encodeKey p ++ f, offset := [], endPrefix := e.reverse}
  let second : Registers := {first with todo := true :: (encodeDisk d ++ dpost), diskIndex := [], diskPrefix := dpre.reverse}
  let final : Registers := {second with
    ends := f, todo := dpost, work := l.reverse, work2 := rr.reverse
    work3 := (encodeKey u).reverse ++ (encodeKey p).reverse }
  have size := d.size
  have sl : arity d.kind = h.info.info.pre.length+1+h.info.info.post.length := by
    change d.pins = _ at hp
    rw [hp,List.length_append,List.length_cons] at size
    omega
  have ar : arity d.kind ≤ 10 := by cases d.kind <;> decide
  have turn : (DiskCursor.turn h.info.info).val = h.info.info.pre.length := Nat.mod_eq_of_lt (by omega)
  have endForm : xs.flatMap encodeKey = e ++ (encodeKey p ++ f) := by rw [hx]; simp [e,f,p]
  have diskForm : encodeList encodeDisk ds = dpre ++ (true :: (encodeDisk d ++ dpost)) := by
    rw [hd,segment_append]; rfl
  have boxForm : encodeDisk d = encodeKind d.kind ++ (l ++ (encodeKey u ++ rr)) := by
    unfold encodeDisk
    change d.pins = _ at hp
    rw [hp]
    simp [l,rr,u,p]
  have totals : e.length+(encodeKey p).length+f.length+dpre.length+l.length+(encodeKey u).length+rr.length ≤ N := by
    unfold weight at bound
    rw [endForm,diskForm,boxForm] at bound
    simp only [List.length_append,List.length_cons] at bound
    omega
  have npre := keys_count h.pre
  change h.pre.length ≤ e.length at npre
  have dcount := marked_count h.info.pre
  change h.info.pre.length ≤ dpre.length at dcount
  have emit := emitAddition_run start d.id d.kind (DiskCursor.turn h.info.info) h.pre.length (by simp [start,frontEnd,frontierRegs]) rfl
  have write : (emitAddition d.kind (DiskCursor.turn h.info.info)).Within (view start.store) (210*h.pre.length+1300) ()
      (view after.store) := by simpa [turn,word,after,start,frontEnd,frontierRegs,r,mainRegs,sceneRegs] using emit
  have endsRead := splitEnds_run h.pre (encodeKey p ++ f) after endForm (by simp [after,start,frontEnd,frontierRegs])
  have endsRead' : splitEnds.Within (view after.store) (5*(e.length+h.pre.length)+2*h.pre.length+2) () (view first.store) := by
    simpa [first,after,start,frontEnd,frontierRegs,r,mainRegs,sceneRegs,e] using endsRead
  have disksRead := splitDisks_run h.info.pre (true :: (encodeDisk d ++ dpost)) first diskForm rfl
  have disksRead' : splitDisks.Within (view first.store) (181*(dpre.length+h.info.pre.length)+2*h.info.pre.length+2) ()
      (view second.store) := by simpa [second,first,after,start,frontEnd,frontierRegs,r,mainRegs,sceneRegs,dpre] using disksRead
  have parts := extract_run second h.info.info.pre h.info.info.post p u d.kind (DiskCursor.turn h.info.info) f dpost turn sl rfl
    (by simp [second,boxForm,l,rr,List.append_assoc]) N (by omega) (by omega) (by change l.length ≤ N; omega)
    (by change rr.length ≤ N; omega)
  have take : (extract d.kind (DiskCursor.turn h.info.info)).Within (view second.store) (30*N+100) () (view final.store) := by
    simpa [final,second,first,after,start,frontEnd,frontierRegs,r,mainRegs,sceneRegs,l,rr] using parts
  have flush := rebuild.run final.store (by trivial)
  have flush' : rebuild.code.Within (view final.store)
      (3*l.length+2+(3*rr.length+2+(3*e.length+2+(3*dpre.length+2+(3*f.length+2+(3*((encodeKey u).length+(encodeKey p).length)+2))))))
      () (view (mainRegs table (remaining h) (openEnds h) (word.reverse ++ out)).store) := by
    simpa [rebuild,Op.seq,Op.bind,Op.move,Op.clear,final,second,first,after,start,frontEnd,frontierRegs,r,mainRegs,
      sceneRegs,openEnds,remaining,segment_append,e,f,l,rr,dpre,dpost,List.append_assoc] using flush
  have all := write.seq (endsRead'.seq (disksRead'.seq (take.seq flush')))
  simpa [splice,word,additions,Macro.events,d] using all.mono (show _ ≤ 800*N+1600 by omega)

theorem weight_splice (table : List (Nat × Nat)) (xs : List Key) (ds : List (Disk Key)) (h : Attachment Key)
    (ok : attachment (tableMate table) xs ds = some h) : weight (openEnds h) (remaining h) ≤ weight xs ds := by
  obtain ⟨hx,hd,hp⟩ := attach_spec ok
  rw [hx,hd]
  simp only [weight,remaining,openEnds,segment_append,encodeList,List.flatMap_append,List.flatMap_cons,
    encodeDisk,hp,List.length_append,List.length_cons]
  omega

end DiceReduction.Plane.BitCompiler.SweepMachine
