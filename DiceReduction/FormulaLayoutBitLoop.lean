import DiceReduction.CookBitWriter
import DiceReduction.BitStreamMachine

namespace DiceReduction.FormulaLayoutBit
open Cook Cook.Bit Cook.Bit.DRoutine
open Cook.Complexity (Bits)

def enumerate (i : Nat) (f : Nat → Bool → Bits) : Bits → Bits
  | [] => []
  | b::xs => f i b ++ enumerate (i+1) f xs

def loopFrame (r : RangeRegs k out) (W : PrintFrame E k) (xs : E → Bits) :
    PrintFrame (E × Nat × Bits) k where
  base z := mset (mset (W.base z.1) r.idx (List.replicate z.2.1 true)) r.left z.2.2
  size z := W.size z.1
  valid z := W.valid z.1 ∧ z.2.1+z.2.2.length+1=(xs z.1).length

private def mem (r : RangeRegs k out) (m : Mem k) (i : Nat) (tail acc : Bits) : Mem k :=
  mset (mset (mset m r.idx (List.replicate i true)) r.left tail) out acc

private def action (r : RangeRegs k out) (p : Bool → DRoutine k Unit) : Option Bool → DRoutine k (Option Unit)
  | none => pure (some ())
  | some b => seq (p b) (seq (push r.idx true) (pure none))

private theorem scanWord (r : RangeRegs k out) {W : PrintFrame E k} {xs : E → Bits}
    {f : E → Nat → Bool → Bits}
    (p : (b : Bool) → Printer (loopFrame r W xs) out (fun z => f z.1 z.2.1 b))
    (e : E) (he : W.valid e) (i : Nat) (tl : Bits) (hi : i+tl.length=(xs e).length) (acc : Bits) :
    (loop (bind (pop r.left) (action r (fun b => (p b).code)))).Within (mem r (W.base e) i tl acc)
      (tl.length*((p true).clock.eval (W.size e)+(p false).clock.eval (W.size e)+3)+2) ()
      (mem r (W.base e) (i+tl.length) [] ((enumerate i (f e) tl).reverse++acc)) := by
  let act := action r (fun b => (p b).code)
  induction tl generalizing i acc with
  | nil =>
    let m := mem r (W.base e) i [] acc
    have hp := within_pop_nil r.left (m:=m) (by simp [m,mem,r.lo])
    have h := Within.bind (f:=act) hp (within_pure (some ()) m)
    simpa [m,enumerate] using Within.loop_done h
  | cons b tl ih =>
    let m := mem r (W.base e) i (b::tl) acc
    have hp := within_pop_cons r.left (m:=m) (b:=b) (bs:=tl) (by simp [m,mem,r.lo])
    have ham : mset m r.left tl = mem r (W.base e) i tl acc := by
      simp only [m,mem,mset_comm _ r.lo.symm,mset_mset_same]
    rw [ham] at hp
    let acc' := (f e i b).reverse++acc
    have hr := (p b).run (e,i,tl) ⟨he,by change i+tl.length+1=(xs e).length; simp at hi; omega⟩ acc
    have hinc := within_push r.idx true (mem r (W.base e) i tl acc')
    have heq : mset (mem r (W.base e) i tl acc') r.idx (true :: mem r (W.base e) i tl acc' r.idx) =
        mem r (W.base e) (i+1) tl acc' := by
      simp only [mem,mset_other _ r.io,mset_other _ r.il,mset_same,List.replicate_succ]
      rw [mset_comm _ r.io.symm,mset_comm _ r.il.symm,mset_mset_same]
    rw [heq] at hinc
    have hp' : ((pop r.left).bind act).Within m
        (1+((p b).clock.eval (W.size e)+(1+1))) none (mem r (W.base e) (i+1) tl acc') :=
      Within.bind (f:=act) hp (hr.seq (hinc.seq (within_pure none _)))
    have tail := ih (i+1) (by simp at hi;omega) acc'
    have h := Within.loop_more hp' tail
    have clock : (p b).clock.eval (W.size e) ≤ (p true).clock.eval (W.size e)+(p false).clock.eval (W.size e) := by
      cases b <;> omega
    have hh := h.mono (show _ ≤ (tl.length+1)*((p true).clock.eval (W.size e)+(p false).clock.eval (W.size e)+3)+2
      by rw [Nat.succ_mul]; omega)
    simpa [m,acc',enumerate,List.reverse_append,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

def eachWord (r : RangeRegs k out) (W : PrintFrame E k) (xs : E → Bits)
    (hs : ∀ e, W.valid e → W.base e r.src=xs e)
    (hi : ∀ e, W.valid e → W.base e r.idx=[]) (hl : ∀ e, W.valid e → W.base e r.left=[])
    (ht : ∀ e, W.valid e → W.base e r.tmp=[])
    (limit : Polynomial) (le : ∀ e, W.valid e → (xs e).length≤limit.eval (W.size e))
    {f : E → Nat → Bool → Bits}
    (p : (b : Bool) → Printer (loopFrame r W xs) out (fun z => f z.1 z.2.1 b)) :
    Printer W out (fun e => enumerate 0 (f e) (xs e)) where
  code := seq (copyAll r.src r.left r.tmp) (seq
    (loop (bind (pop r.left) (action r (fun b => (p b).code)))) (clearStack r.idx))
  clock := .add (.mul limit (.add (.add (p true).clock (p false).clock) (.constant 13))) (.constant 8)
  run e h acc := by
    let m := W.base e
    let n := (xs e).length
    have hc := within_copyAll r.sl r.st r.lt' (mset m out acc) (by simp [m,r.to',ht e h])
    have hm : mset (mset m out acc) r.left (mset m out acc r.src ++ mset m out acc r.left) =
        mem r m 0 (xs e) acc := by
      simp only [mem,mset_other _ r.so,mset_other _ r.lo,m,hs e h,hl e h,List.append_nil,List.replicate_zero,
        mset_self_eq (W.base e) r.idx (hi e h)]
      rw [mset_comm _ r.lo.symm]
    rw [hm] at hc
    have hloop := scanWord r p e h 0 (xs e) (by simp) acc
    simp only [Nat.zero_add] at hloop
    let bits := (enumerate 0 (f e) (xs e)).reverse++acc
    have hclear := within_clearStack r.idx (mem r m n [] bits)
    have hlen : (mem r m n [] bits r.idx).length=n := by simp [mem,r.io,r.il]
    have heq : mset (mem r m n [] bits) r.idx []=mset m out bits := by
      rw [mem,mset_comm _ r.io.symm,mset_comm _ r.il.symm,mset_mset_same]
      simp only [m,mset_self_eq (W.base e) r.idx (hi e h),mset_self_eq (W.base e) r.left (hl e h)]
    rw [hlen,heq] at hclear
    have run := hc.seq (hloop.seq hclear)
    refine run.mono ?_
    simp only [Polynomial.eval,mset_other _ r.so,m,hs e h]
    have hle := Nat.mul_le_mul_right ((p true).clock.eval (W.size e)+(p false).clock.eval (W.size e)+13) (le e h)
    dsimp [n] at *
    rw [Nat.mul_add] at hle
    rw [Nat.mul_add (xs e).length]; omega

end DiceReduction.FormulaLayoutBit
