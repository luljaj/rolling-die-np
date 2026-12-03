import DiceReduction.PlaneBitCompilerGrowth

namespace DiceReduction.Plane.BitCompiler.SweepMachine
open Cook Cook.Bit Cook.Bit.DRoutine Encoding Words

def marked (xs : List Key) : Bits := xs.flatMap (fun p => true :: encodeKey p)

private def compareCap (dir : Bool) (side : Option Bool) : Op K (Option Bool) :=
  (Op.unaryTo ends pinValue (by decide)).seq ((Op.equalLen pinValue mateValue (by decide)).bind fun same =>
    if same && side == some dir then
      (Op.clear pinValue).seq ((Op.putBit ends false).seq ((Op.move endPrefix ends (by decide)).seq (Op.pure (some true))))
    else
      (Op.putBit endPrefix true).seq ((Op.putBit endPrefix (side.getD false)).seq
        ((Op.copy pinValue endPrefix (by decide)).seq ((Op.clear pinValue).seq (Op.pure none)))))

private def seekAction (dir : Bool) : Option Bool → Op K (Option Bool)
  | some true => (Op.getBit ends).bind (compareCap dir)
  | _ => Op.pure (some false)

private def seekStep (dir : Bool) := (Op.getBit ends).bind (seekAction dir)
def splitMate (dir : Bool) := loop (seekStep dir).code

def matchingRegs (r : Registers) (q : Key) (xs : Bits) (acc : Bits) : Registers :=
  {r with ends := xs, pinValue := [], mateValue := (unary q.2).reverse, endPrefix := acc}

private theorem capItem (r : Registers) (q p : Key) (tail acc : Bits) :
    let src := matchingRegs r q (true :: (encodeKey p ++ tail)) acc
    let hit := decide (p=q)
    let dst := if p=q then matchingRegs r q (acc.reverse ++ false :: tail) []
      else matchingRegs r q tail ((true :: encodeKey p).reverse ++ acc)
    (seekStep q.1).code.Within (view src.store) (40*((encodeKey p).length+1)+4*acc.length+40)
      (if hit then some true else none) (view dst.store) := by
  obtain ⟨s,n⟩ := p
  obtain ⟨t,b⟩ := q
  let src := matchingRegs r (t,b) (true :: s :: (unary n ++ tail)) acc
  let mid := matchingRegs r (t,b) (unary n ++ tail) acc
  have read := Op.unary_run ends pinValue (by decide) n tail mid.store rfl
  simp only [advance,get_pinValue,set_ends,set_pinValue,mid,matchingRegs,List.append_nil] at read
  have spec : (seekStep t).pre src.store ∧
      (seekStep t).eval src.store =
        (if (s,n)=(t,b) then some true else none,
        (if (s,n)=(t,b) then matchingRegs r (t,b) (acc.reverse ++ false::tail) []
         else matchingRegs r (t,b) tail ((true :: encodeKey (s,n)).reverse ++ acc)).store) ∧
      (seekStep t).cost src.store ≤ 40*((encodeKey (s,n)).length+1)+4*acc.length+40 := by
    simp only [seekStep,Op.bind,Op.getBit,src,matchingRegs,get_ends,List.head?_cons,List.tail_cons,
      set_ends,seekAction,compareCap,Op.seq,Op.bind,read.1,read.2.1,read.2.2,Op.equalLen,get_pinValue,
      get_mateValue,List.length_reverse,BoardBit.unary_length,Prod.mk.injEq] at *
    cases s <;> cases t <;> by_cases hn : n=b <;>
      simp [hn,Op.bind,Op.seq,Op.pure,Op.putBit,Op.move,Op.clear,Op.copy,encodeKey,BoardBit.unary_length,List.append_assoc] <;> omega
  have run := ((seekStep t).run src.store spec.1).mono spec.2.2
  rw [spec.2.1] at run
  simpa [src] using run

theorem splitMate_run (r : Registers) (q : Key) (xs : List Key) (tail acc : Bits)
    (stop : tail.head? ≠ some true) (N : Nat) (big : acc.length+(marked xs).length ≤ N) :
    let src := matchingRegs r q (marked xs ++ tail) acc
    let budget := (xs.length+1)*(50*N+100)
    match splitAtMate q xs with
    | none => ∃ final, (splitMate q.1).Within (view src.store) budget false final ∧ final (reg work4) = r.work4
    | some (l,v) => (splitMate q.1).Within (view src.store) budget true
        (view (matchingRegs r q (acc.reverse ++ marked l ++ false :: (marked v ++ tail)) []).store) := by
  induction xs generalizing acc with
  | nil =>
    simp only [splitAtMate]
    let src := matchingRegs r q tail acc
    have stopStep : (seekStep q.1).code.Within (view src.store) 2 (some false)
        (view ({src with ends := tail.tail} : Registers).store) := by
      cases ht : tail.head? with
      | none | some val =>
        all_goals first | cases val | skip
        all_goals first | contradiction | skip
        all_goals
          have run := (seekStep q.1).run src.store (by simp [seekStep,src,matchingRegs,Op.bind,Op.getBit,ht,seekAction,Op.pure])
          simpa [seekStep,src,matchingRegs,Op.bind,Op.getBit,ht,seekAction,Op.pure] using run
    exact ⟨_,(Within.loop_done stopStep).mono (by simp),rfl⟩
  | cons p xs ih =>
    let rest := marked xs ++ tail
    have form : marked (p::xs) = (true::encodeKey p) ++ marked xs := by rfl
    rw [form,List.length_append] at big
    have one := capItem r q p rest acc
    have small : 40*((encodeKey p).length+1)+4*acc.length+40 ≤ 50*N+100 := by
      simp only [List.length_cons] at big; omega
    by_cases hit : p=q
    · subst p
      simp only [decide_true,if_true] at one
      simp only [splitAtMate,if_true]
      simpa [splitMate,form,marked,rest,List.append_assoc] using (Within.loop_done one).mono
        (Nat.le_trans small (Nat.le_mul_of_pos_left (50*N+100) (show 0 < (q::xs).length+1 by omega)))
    · simp only [hit,decide_false,Bool.false_eq_true,if_false] at one
      let new := (true::encodeKey p).reverse ++ acc
      have more := ih new (by simpa [new,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using big)
      have budget : 40*((encodeKey p).length+1)+4*acc.length+40+(xs.length+1)*(50*N+100)
          ≤ ((p::xs).length+1)*(50*N+100) := by simp only [List.length_cons,Nat.add_mul,Nat.one_mul]; omega
      simp only [splitAtMate,hit,if_false]
      cases e : splitAtMate q xs with
      | none =>
        rw [e] at more
        obtain ⟨final,hr,hf⟩ := more
        exact ⟨final,by simpa [splitMate,form,rest,List.append_assoc] using (Within.loop_more one hr).mono budget,hf⟩
      | some v =>
        obtain ⟨l,v⟩ := v
        rw [e] at more
        have all := (Within.loop_more one more).mono budget
        simpa [splitMate,form,rest,new,marked,List.append_assoc,List.flatMap_cons] using all

end DiceReduction.Plane.BitCompiler.SweepMachine
