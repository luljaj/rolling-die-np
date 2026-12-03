import DiceReduction.PlaneBitCompilerSearch

namespace DiceReduction.Plane.BitCompiler
open Cook Cook.Bit Cook.Bit.DRoutine Cook.Tape.Stacks Encoding Words

structure DiskCursor (k : Nat) extends ProbeRegs k where
  index : Fin k
  ix_src : index ≠ src
  ix_query : index ≠ query
  ix_tmp : index ≠ tmp

namespace DiskCursor

abbrev Result := Option (BoxKind × Fin 10)

private def step (r : DiskCursor k) (side : Bool) : Op k (Option Result) :=
  (Op.getBit r.src).bind fun b =>
  if b == some true then (r.diskProbe side).bind fun hit =>
    match hit with
    | none => (Op.putBit r.index true).seq (Op.pure none)
    | some a => Op.pure (some (some a))
  else Op.pure (some none)

def seek (r : DiskCursor k) (side : Bool) := loop (r.step side).code

def atCursor (r : DiskCursor k) (m : Mem k) (unread : Bits) (n : Nat) :=
  mset (mset m r.index (List.replicate n true)) r.src unread

def found (q : Key) (ds : List (Disk Key)) := search (ProbeRegs.diskHit q) ds

def outcome (q : Key) (ds : List (Disk Key)) := (found q ds).map Hit.info

def consumed (q : Key) (ds : List (Disk Key)) :=
  ((found q ds).map (fun h => h.pre.length)).getD ds.length

def remainder (q : Key) (ds : List (Disk Key)) :=
  ((found q ds).map (fun h => encodeList encodeDisk h.post)).getD []

private theorem inc (r : DiskCursor k) (m : Mem k) (xs : Bits) (n : Nat) :
    mset (atCursor r m xs n) r.index (true :: List.replicate n true) = atCursor r m xs (n+1) := by
  simp only [atCursor,mset_comm _ r.ix_src.symm,mset_mset_same,List.replicate_succ]

theorem seek_run (r : DiskCursor k) (q : Key) (ds : List (Disk Key)) (n : Nat) (m : Mem k)
    (hk : m r.query = (unary q.2).reverse) (ht : m r.tmp = []) :
    (r.seek q.1).Within (view (r.atCursor m (encodeList encodeDisk ds) n))
      (54*((encodeList encodeDisk ds).length+1)) (outcome q ds)
      (view (r.atCursor m (remainder q ds) (n+consumed q ds))) := by
  induction ds generalizing n with
  | nil =>
    let v := r.atCursor m [false] n
    have one := (r.step q.1).run v (by simp [step,Op.bind,Op.getBit,v,atCursor,Op.pure])
    have checked : (r.step q.1).code.Within (view v) 2 (some none) (view (r.atCursor m [] n)) := by
      simpa [step,Op.bind,Op.getBit,Op.pure,v,atCursor] using one
    simpa [seek,v,encodeList,found,search,outcome,consumed,remainder] using
      (Within.loop_done checked).mono (show 2 ≤ 54*2 by decide)
  | cons d ds ih =>
    let tail := encodeList encodeDisk ds
    let start := r.atCursor m (true :: (encodeDisk d ++ tail)) n
    let mid := r.atCursor m (encodeDisk d ++ tail) n
    let post := r.atCursor m tail n
    have tag := (Op.getBit r.src).run start trivial
    have rt : (Op.getBit r.src).code.Within (view start) 1 (some true) (view mid) := by
      simpa [Op.getBit,start,mid,atCursor] using tag
    have spec := r.disk_spec q d tail mid (by simp [mid,atCursor])
      (by simp [mid,atCursor,r.sq.symm,r.ix_query.symm,hk])
      (by simp [mid,atCursor,r.st.symm,r.ix_tmp.symm,ht])
    have disk := ((r.diskProbe q.1).run mid spec.1).mono spec.2.2
    rw [spec.2.1] at disk
    change (r.diskProbe q.1).code.Within (view mid) _ (ProbeRegs.diskHit q d) _ at disk
    have fix : mset mid r.src tail = post := by simp [post,mid,atCursor]
    rw [fix] at disk
    cases hit : ProbeRegs.diskHit q d with
    | some a =>
      rw [hit] at disk
      have s : (r.step q.1).code.Within (view start) (1+(50*((encodeDisk d).length+1)+1))
          (some (some a)) (view post) := Within.bind rt (Within.bind disk (within_pure _ _))
      have run := Within.loop_done s
      simpa [seek,start,post,found,search,outcome,consumed,remainder,hit,tail,encodeList]
        using run.mono (show _ ≤ 54*((encodeList encodeDisk (d::ds)).length+1) by
          simp only [encodeList,List.length_cons,List.length_append]; omega)
    | none =>
      rw [hit] at disk
      have push := (Op.putBit r.index true).run post trivial
      have pushed : (Op.putBit r.index true).code.Within (view post) 1 ()
          (view (r.atCursor m tail (n+1))) := by
        simpa [Op.putBit,post,atCursor,r.ix_src,mset_comm _ r.ix_src.symm,List.replicate_succ] using push
      have s : (r.step q.1).code.Within (view start) (1+(50*((encodeDisk d).length+1)+(1+1)))
          none (view (r.atCursor m tail (n+1))) := Within.bind rt
            (Within.bind disk (Within.bind pushed (within_pure _ _)))
      have run := Within.loop_more s (ih (n+1))
      have small : 1+(50*((encodeDisk d).length+1)+(1+1))+54*((encodeList encodeDisk ds).length+1)
          ≤ 54*((encodeList encodeDisk (d::ds)).length+1) := by
        simp only [encodeList,List.length_cons,List.length_append]; omega
      have eqs : outcome q (d::ds) = outcome q ds ∧ remainder q (d::ds) = remainder q ds ∧
          consumed q (d::ds) = consumed q ds+1 := by
        simp only [outcome,found,search,hit,consumed,remainder]
        cases search (ProbeRegs.diskHit q) ds <;> simp
      simpa [start,tail,seek,encodeList,eqs.1,eqs.2.1,eqs.2.2,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using run.mono small

theorem output_size (q : Key) (ds : List (Disk Key)) :
    (remainder q ds).length ≤ (encodeList encodeDisk ds).length ∧ consumed q ds ≤ ds.length := by
  induction ds with
  | nil => simp [remainder,consumed,found,search,encodeList]
  | cons d ds ih =>
    cases h : ProbeRegs.diskHit q d with
    | some v => simp [remainder,consumed,found,search,h,encodeList]; omega
    | none =>
      simp only [remainder,consumed,found,search,h] at *
      cases hh : search (ProbeRegs.diskHit q) ds <;> simp_all [encodeList] <;> omega

def turn (h : Hit Key Unit) : Fin 10 := ⟨h.pre.length % 10, Nat.mod_lt _ (by decide)⟩

private theorem probe_lookup (q : Key) (d : Disk Key) :
    ProbeRegs.diskHit q d = (lookupPin q d.pins).map (fun h => (d.kind,turn h)) := by
  have rel := ProbeRegs.first_lookup q d.pins
  unfold ProbeRegs.diskHit
  cases a : ProbeRegs.first q d.pins <;> cases b : lookupPin q d.pins <;> simp_all
  rename_i i h
  apply Fin.ext
  change i.val = h.pre.length % 10
  have hi := i.isLt
  have size := d.size
  have ar : arity d.kind ≤ 10 := by cases d.kind <;> decide
  rw [Nat.mod_eq_of_lt (by omega)]
  exact rel

def original (q : Key) (ds : List (Disk Key)) := search (fun d : Disk Key => lookupPin q d.pins) ds

theorem found_original (q : Key) (ds : List (Disk Key)) :
    found q ds = (original q ds).map (fun h => ⟨h.pre,h.val,h.post,(h.val.kind,turn h.info)⟩) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [found,original,search,probe_lookup] at ih ⊢
    cases lookupPin q d.pins <;> simp [ih]
    cases search (fun d : Disk Key => lookupPin q d.pins) ds <;> rfl

theorem outcome_some (q : Key) (ds : List (Disk Key)) (h) (ok : original q ds = some h) :
    outcome q ds = some (h.val.kind,turn h.info) ∧ consumed q ds = h.pre.length ∧
      remainder q ds = encodeList encodeDisk h.post := by
  simp [outcome,consumed,remainder,found_original,ok]

theorem outcome_none (q : Key) (ds : List (Disk Key)) (ok : original q ds = none) :
    outcome q ds = none ∧ consumed q ds = ds.length ∧ remainder q ds = [] := by
  simp [outcome,consumed,remainder,found_original,ok]

end DiskCursor
end DiceReduction.Plane.BitCompiler
