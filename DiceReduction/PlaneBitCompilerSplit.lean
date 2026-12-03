import DiceReduction.PlaneBitCompilerRegisters

namespace DiceReduction.Plane.BitCompiler
open Cook Cook.Bit Cook.Bit.DRoutine Encoding Words

namespace Scanner
variable {s d : Fin k} {enc : A → Bits}

private def countAction (p : DRoutine k Unit) : Option Bool → DRoutine k (Option Unit)
  | some _ => p.seq (pure none)
  | none => pure (some ())

def counted (c : Fin k) (p : Scanner s d enc) := loop ((pop c).bind (countAction p.code))

theorem counted_run (c : Fin k) (cs : c ≠ s) (cd : c ≠ d) (sd : s ≠ d) (p : Scanner s d enc)
    (xs : List A) (tail : Bits) (m : Mem k)
    (hc : m c = List.replicate xs.length true) (hs : m s = xs.flatMap enc ++ tail) :
    (p.counted c).Within m (p.rate*((xs.flatMap enc).length+xs.length)+2*xs.length+2) ()
      (advance (mset m c []) s d tail (xs.flatMap enc)) := by
  induction xs generalizing m with
  | nil =>
    have get := within_pop c m
    simp only [List.length_nil,List.replicate_zero] at hc
    simp only [List.flatMap_nil,List.nil_append] at hs
    simp only [hc,List.head?_nil,List.tail_nil,mset_self_eq m c hc] at get
    have done := Within.loop_done (Within.bind (f:=countAction p.code) get (within_pure _ _))
    simpa [counted,advance,mset_self_eq m c hc,mset_self_eq m s hs,mset_self_eq] using done
  | cons a xs ih =>
    let count := List.replicate xs.length true
    let rest := xs.flatMap enc ++ tail
    let mid := mset m c count
    have popRun := within_pop_cons c (show m c = true :: count by simpa [count,List.replicate_succ] using hc)
    have recRun := p.run a rest mid (by simpa [mid,cs.symm,List.flatMap_cons,rest,List.append_assoc] using hs)
    let next := advance mid s d rest (enc a)
    have recur := ih next (by simp [next,advance,cs,cd,mid,count]) (by simp [next,advance,sd,rest])
    have step := Within.bind (f:=countAction p.code) popRun (recRun.seq (within_pure none next))
    have run := Within.loop_more step recur
    have inter : mset next c [] = advance (mset m c []) s d rest (enc a) := by
      simp only [next,mid,advance,mset_other _ cd.symm,mset_comm _ cd.symm,mset_comm _ cs.symm,mset_mset_same]
    rw [inter,advance_next _ sd] at run
    simpa only [counted,List.flatMap_cons] using run.mono (show _ ≤
      p.rate*((enc a ++ xs.flatMap enc).length+(a::xs).length)+2*(a::xs).length+2 by
        simp only [List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]; omega)

def listItem (p : Scanner s d enc) (sd : s ≠ d) : Scanner s d (fun a => true :: enc a) :=
  (cat sd (bit s d sd) p).adapt (fun a => (true,a)) (by intro a; rfl)

end Scanner

theorem segment_append (enc : A → Bits) (xs ys : List A) :
    encodeList enc (xs++ys) = xs.flatMap (fun a => true :: enc a) ++ encodeList enc ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [encodeList,ih,List.append_assoc]

namespace SweepMachine

def splitEnds := (Scanner.key (reg ends) (reg endPrefix) (by decide)).counted (reg offset)

def splitDisks := ((Scanner.disk (reg todo) (reg diskPrefix) (by decide)).listItem (by decide)).counted (reg diskIndex)

theorem splitEnds_run (left : List Key) (tail : Bits) (r : Registers)
    (hs : r.ends = left.flatMap encodeKey ++ tail) (hi : r.offset = List.replicate left.length true) :
    splitEnds.Within (view r.store) (5*((left.flatMap encodeKey).length+left.length)+2*left.length+2) ()
      (view ({r with ends := tail, offset := [], endPrefix := (left.flatMap encodeKey).reverse ++ r.endPrefix} : Registers).store) := by
  have run := Scanner.counted_run (reg offset) (by decide) (by decide) (by decide)
    (Scanner.key (reg ends) (reg endPrefix) (by decide)) left tail (view r.store) hi hs
  simpa [splitEnds,advance,view_set,Scanner.key,Scanner.adapt,Scanner.cat,Scanner.bit,Scanner.nat] using run

theorem splitDisks_run (left : List (Disk Key)) (tail : Bits) (r : Registers)
    (hs : r.todo = left.flatMap (fun a => true :: encodeDisk a) ++ tail)
    (hi : r.diskIndex = List.replicate left.length true) :
    splitDisks.Within (view r.store)
      (181*((left.flatMap (fun a => true :: encodeDisk a)).length+left.length)+2*left.length+2) ()
      (view ({r with
        todo := tail, diskIndex := []
        diskPrefix := (left.flatMap (fun a => true :: encodeDisk a)).reverse ++ r.diskPrefix} : Registers).store) := by
  let scanner := (Scanner.disk (reg todo) (reg diskPrefix) (by decide)).listItem (by decide)
  have run := Scanner.counted_run (reg diskIndex) (by decide) (by decide) (by decide)
    scanner left tail (view r.store) hi hs
  simpa [splitDisks,advance,view_set,scanner,Scanner.listItem,Scanner.adapt,Scanner.cat,Scanner.bit,Scanner.disk] using run

end SweepMachine
end DiceReduction.Plane.BitCompiler
