import DiceReduction.PlaneBitCompilerSplit

namespace DiceReduction.Plane.BitCompiler.SweepMachine
open Cook Cook.Bit Cook.Bit.DRoutine Encoding Words

private def dropTag : Op K Unit :=
  (Op.getBit todo).bind fun _ => (Op.getBit todo).bind fun _ => (Op.getBit todo).bind fun _ => Op.pure ()

private theorem dropTag_run (k : BoxKind) (tail : Bits) (r : Registers)
    (h : r.todo = true :: (encodeKind k ++ tail)) :
    dropTag.code.Within (view r.store) 4 () (view ({r with todo := tail} : Registers).store) := by
  have run := dropTag.run r.store (by trivial)
  cases k <;> simpa [dropTag,Op.bind,Op.getBit,Op.pure,h,encodeKind] using run

private def keys (s d : Fin K) (ne : reg s ≠ reg d) (n : Nat) : Routine Unit :=
  repeatN n (Scanner.key (reg s) (reg d) ne).code

private theorem keys_run (s d : Fin K) (ne : reg s ≠ reg d) (xs : List Key) (tail : Bits) (m : Store)
    (hm : m s = xs.flatMap encodeKey ++ tail) :
    (keys s d ne xs.length).Within (view m) (5*((xs.flatMap encodeKey).length+xs.length)+1) ()
      (view (advance m s d tail (xs.flatMap encodeKey))) := by
  have run := Scanner.repeat_run (Scanner.key (reg s) (reg d) ne) ne xs tail (view m) hm
  simpa only [advance,view_set,view_reg] using run

private def takeOne (s d : Fin K) (ne : reg s ≠ reg d) : Routine Unit := (Scanner.key (reg s) (reg d) ne).code

private theorem one_run (s d : Fin K) (ne : reg s ≠ reg d) (p : Key) (tail : Bits) (m : Store)
    (hm : m s = encodeKey p ++ tail) :
    (takeOne s d ne).Within (view m) (5*((encodeKey p).length+1)) () (view (advance m s d tail (encodeKey p))) := by
  have run := (Scanner.key (reg s) (reg d) ne).run p tail (view m) hm
  simpa only [advance,view_set,view_reg] using run

def extract (k : BoxKind) (j : Fin 10) : Routine Unit :=
  (takeOne ends work3 (by decide)).seq (dropTag.code.seq
    ((keys todo work (by decide) j.val).seq ((takeOne todo work3 (by decide)).seq
      (keys todo work2 (by decide) (arity k-j.val-1)))))

theorem extract_run (r : Registers) (left right : List Key) (p u : Key) (k : BoxKind) (j : Fin 10)
    (suffixEnd suffixDisk : Bits) (hj : j.val = left.length)
    (arityEq : arity k = left.length+1+right.length)
    (he : r.ends = encodeKey p ++ suffixEnd)
    (hd : r.todo = true :: (encodeKind k ++ left.flatMap encodeKey ++ encodeKey u ++ right.flatMap encodeKey ++ suffixDisk))
    (N : Nat) (ep : (encodeKey p).length ≤ N) (eu : (encodeKey u).length ≤ N)
    (el : (left.flatMap encodeKey).length ≤ N) (er : (right.flatMap encodeKey).length ≤ N) :
    let dest : Registers := {r with
      ends := suffixEnd, todo := suffixDisk
      work := (left.flatMap encodeKey).reverse ++ r.work
      work2 := (right.flatMap encodeKey).reverse ++ r.work2
      work3 := (encodeKey u).reverse ++ (encodeKey p).reverse ++ r.work3 }
    (extract k j).Within (view r.store) (30*N+100) () (view dest.store) := by
  let l := left.flatMap encodeKey
  let rr := right.flatMap encodeKey
  let rem := encodeKey u ++ (rr ++ suffixDisk)
  let as : Registers := {r with ends := suffixEnd, work3 := (encodeKey p).reverse ++ r.work3}
  let bs : Registers := {as with todo := l ++ rem}
  let cs : Registers := {bs with todo := rem, work := l.reverse ++ r.work}
  let ds : Registers := {cs with todo := rr ++ suffixDisk, work3 := (encodeKey u).reverse ++ as.work3}
  have takeA := one_run ends work3 (by decide) p suffixEnd r.store he
  have takeA' : (takeOne ends work3 (by decide)).Within (view r.store) (5*((encodeKey p).length+1)) () (view as.store) := by
    simpa [advance,as] using takeA
  have tag := dropTag_run k (l++rem) as (by simpa [as,l,rem,rr,List.append_assoc] using hd)
  have takeL := keys_run todo work (by decide) left rem bs.store rfl
  have takeL' : (keys todo work (by decide) j.val).Within (view bs.store)
      (5*((left.flatMap encodeKey).length+left.length)+1) () (view cs.store) := by
    simpa [hj,advance,cs,bs,as,l] using takeL
  have takeU := one_run todo work3 (by decide) u (rr++suffixDisk) cs.store rfl
  have takeU' : (takeOne todo work3 (by decide)).Within (view cs.store)
      (5*((encodeKey u).length+1)) () (view ds.store) := by simpa [advance,ds,cs,bs] using takeU
  have takeR := keys_run todo work2 (by decide) right suffixDisk ds.store rfl
  have remSize : arity k-j.val-1 = right.length := by omega
  rw [← remSize] at takeR
  have all := takeA'.seq (tag.seq (takeL'.seq (takeU'.seq takeR)))
  have small : arity k ≤ 10 := by cases k <;> decide
  simpa [extract,advance,ds,cs,bs,as,l,rr,List.append_assoc] using
    all.mono (show _ ≤ 30*N+100 by omega)

end DiceReduction.Plane.BitCompiler.SweepMachine
