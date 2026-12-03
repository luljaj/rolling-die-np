import DiceReduction.CookBitStack

namespace DiceReduction.Cook.Bit

open Complexity (Bits)
open DRoutine

/-- The register file before writing, the common clock parameter, and the
    admissible inputs for a family of calls to one fixed finite routine. -/
structure PrintFrame (E : Type) (k : Nat) where
  base : E → Mem k
  size : E → Nat
  valid : E → Prop

/-- A finite-state writer appends its output in forward order to the logical
    stream. The physical output stack stores that stream in reverse. -/
structure Printer (W : PrintFrame E k) (out : Fin k) (f : E → Bits) where
  code : DRoutine k Unit
  clock : Polynomial
  run : ∀ e, W.valid e → ∀ acc,
    code.Within (mset (W.base e) out acc) (clock.eval (W.size e)) ()
      (mset (W.base e) out ((f e).reverse ++ acc))

namespace Printer

def empty (W : PrintFrame E k) (out : Fin k) : Printer W out (fun _ => []) :=
  ⟨pure (), .constant 1, fun e _ acc => by simpa using within_pure () (mset (W.base e) out acc)⟩

def bit (W : PrintFrame E k) (out : Fin k) (b : Bool) : Printer W out (fun _ => [b]) :=
  ⟨push out b, .constant 1, fun e _ acc => by simpa using within_push out b (mset (W.base e) out acc)⟩

def cat {W : PrintFrame E k} {out : Fin k} {f g : E → Bits}
    (p : Printer W out f) (q : Printer W out g) : Printer W out (fun e => f e ++ g e) :=
  ⟨seq p.code q.code, .add p.clock q.clock, fun e h acc => by
    simpa [List.reverse_append, List.append_assoc] using
      (p.run e h acc).seq (q.run e h ((f e).reverse ++ acc))⟩

def congr {W : PrintFrame E k} {out : Fin k} {f g : E → Bits}
    (p : Printer W out f) (eq : ∀ e, W.valid e → f e = g e) : Printer W out g :=
  ⟨p.code, p.clock, fun e h acc => eq e h ▸ p.run e h acc⟩

/-- A fixed list is unrolled in the finite control, independently of the input. -/
def eachFixed {W : PrintFrame E k} {out : Fin k} {f : A → E → Bits}
    (p : ∀ a, Printer W out (f a)) : (xs : List A) → Printer W out (fun e => xs.flatMap (fun a => f a e))
  | [] => empty W out
  | a :: xs => (p a).cat (eachFixed p xs)

end Printer

/-- Fixed register names for one counted loop. The source survives the loop,
    the counter, remaining iterations and copying workspace are restored. -/
structure RangeRegs (k : Nat) (out : Fin k) where
  src : Fin k
  idx : Fin k
  left : Fin k
  tmp : Fin k
  si : src ≠ idx
  sl : src ≠ left
  st : src ≠ tmp
  il : idx ≠ left
  it : idx ≠ tmp
  lt' : left ≠ tmp
  so : src ≠ out
  io : idx ≠ out
  lo : left ≠ out
  to' : tmp ≠ out

namespace RangeRegs

def mem (r : RangeRegs k out) (m : Mem k) (i n : Nat) (acc : Bits) : Mem k :=
  mset (mset (mset m r.idx (List.replicate i true)) r.left (List.replicate n true)) out acc

def frame (r : RangeRegs k out) (W : PrintFrame E k) (count : E → Nat) :
    PrintFrame (E × Nat × Nat) k where
  base x := mset (mset (W.base x.1) r.idx (List.replicate x.2.1 true))
                r.left (List.replicate x.2.2 true)
  size x := W.size x.1
  valid x := W.valid x.1 ∧ x.2.1 + x.2.2 + 1 = count x.1

private theorem after_pop (r : RangeRegs k out) (m : Mem k) (i n : Nat) (acc : Bits) :
    mset (r.mem m i (n+1) acc) r.left (List.replicate n true) = r.mem m i n acc := by
  rw [mem, mset_comm _ r.lo.symm, mset_mset_same]
  rfl

private theorem after_inc (r : RangeRegs k out) (m : Mem k) (i n : Nat) (acc : Bits) :
    mset (r.mem m i n acc) r.idx (true :: (r.mem m i n acc) r.idx) = r.mem m (i+1) n acc := by
  simp only [mem, mset_other _ r.io, mset_other _ r.il, mset_same, List.replicate_succ]
  rw [mset_comm _ r.io.symm, mset_comm _ r.il.symm, mset_mset_same]

def next (r : RangeRegs k out) (p : DRoutine k Unit) : Option Bool → DRoutine k (Option Unit)
    | none => pure (some ())
    | some _ => seq p (seq (push r.idx true) (pure none))

def body (r : RangeRegs k out) (p : DRoutine k Unit) : DRoutine k (Option Unit) :=
  bind (pop r.left) (r.next p)

private theorem scan (r : RangeRegs k out) {W : PrintFrame E k} {count : E → Nat}
    {f : E → Nat → Bits} (p : Printer (r.frame W count) out (fun x => f x.1 x.2.1))
    (e : E) (h : W.valid e) (i n : Nat) (hi : i+n = count e) (acc : Bits) :
    (loop (r.body p.code)).Within (r.mem (W.base e) i n acc)
      (n * (p.clock.eval (W.size e) + 3) + 2) ()
      (r.mem (W.base e) (i+n) 0 (((List.range' i n).flatMap (f e)).reverse ++ acc)) := by
  induction n generalizing i acc with
  | zero =>
    let m := r.mem (W.base e) i 0 acc
    have hpop := within_pop_nil r.left (m := m) (by simp [m, mem, r.lo])
    have hs : (r.body p.code).Within m 2 (some ()) m :=
      Within.bind (f := r.next p.code)
        hpop (within_pure (some ()) m)
    simpa [m] using Within.loop_done hs
  | succ n ih =>
    let m := r.mem (W.base e) i (n+1) acc
    have hpop := within_pop_cons r.left (m := m) (b := true) (bs := List.replicate n true)
      (by simp [m, mem, r.lo, List.replicate_succ])
    rw [show mset m r.left _ = _ from r.after_pop (W.base e) i n acc] at hpop
    let acc' := (f e i).reverse ++ acc
    have hp := p.run (e,i,n) ⟨h, by change i+n+1=count e; omega⟩ acc
    have hin := within_push r.idx true (r.mem (W.base e) i n acc')
    rw [r.after_inc] at hin
    have hs : (r.body p.code).Within m (1 + (p.clock.eval (W.size e) + (1+1))) none
        (r.mem (W.base e) (i+1) n acc') :=
      Within.bind (f := r.next p.code)
        hpop (hp.seq (hin.seq (within_pure none _)))
    have hr := ih (i+1) (by omega) acc'
    have hl := Within.loop_more hs hr
    have hc := hl.mono (show _ ≤ (n+1) * (p.clock.eval (W.size e)+3)+2 by rw [Nat.succ_mul]; omega)
    simpa [acc', List.range'_succ, List.reverse_append, List.append_assoc, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using hc

/-- Run the body once for each index strictly below the dynamic unary count.
    The output of consecutive iterations is concatenated in increasing order. -/
def each (r : RangeRegs k out) (W : PrintFrame E k) (count : E → Nat)
    (hs : ∀ e, W.valid e → W.base e r.src = List.replicate (count e) true)
    (hidx : ∀ e, W.valid e → W.base e r.idx = [])
    (hlft : ∀ e, W.valid e → W.base e r.left = [])
    (htmp : ∀ e, W.valid e → W.base e r.tmp = [])
    (limit : Polynomial) (le : ∀ e, W.valid e → count e ≤ limit.eval (W.size e))
    {f : E → Nat → Bits}
    (p : Printer (r.frame W count) out (fun x => f x.1 x.2.1)) :
    Printer W out (fun e => (List.range' 0 (count e)).flatMap (f e)) where
  code := seq (copyAll r.src r.left r.tmp) (seq (loop (r.body p.code)) (clearStack r.idx))
  clock := .add (.mul limit (.add p.clock (.constant 13))) (.constant 8)
  run e h acc := by
    let n := count e
    let m := W.base e
    have hcpy := within_copyAll r.sl r.st r.lt' (mset m out acc) (by simp [m,r.to',htmp e h])
    have hmid : mset (mset m out acc) r.left
          (mset m out acc r.src ++ mset m out acc r.left) = r.mem m 0 n acc := by
      simp only [mem, List.replicate_zero, mset_other _ r.so, mset_other _ r.lo, m, hs e h,
        hlft e h, List.append_nil, mset_self_eq (W.base e) r.idx (hidx e h)]
      rw [mset_comm _ r.lo.symm]
    rw [hmid] at hcpy
    have hloop := r.scan p e h 0 n (by simp [n]) acc
    let bits := ((List.range' 0 n).flatMap (f e)).reverse ++ acc
    have hc := within_clearStack r.idx (r.mem m n 0 bits)
    have heq : mset (r.mem m n 0 bits) r.idx [] = mset m out bits := by
      rw [mem, mset_comm _ r.io.symm, mset_comm _ r.il.symm, mset_mset_same]
      simp only [m, List.replicate_zero, mset_self_eq (W.base e) r.idx (hidx e h),
        mset_self_eq (W.base e) r.left (hlft e h)]
    have hlen : (r.mem m n 0 bits r.idx).length = n := by simp [mem, r.io, r.il]
    rw [hlen] at hc
    rw [show mset (r.mem m n 0 bits) r.idx [] = _ from heq] at hc
    simp only [Nat.zero_add] at hloop
    have all := hcpy.seq (hloop.seq hc)
    refine all.mono ?_
    simp only [Polynomial.eval, mset_other _ r.so, m, hs e h, List.length_replicate]
    have hle := Nat.mul_le_mul_right (p.clock.eval (W.size e)+13) (le e h)
    dsimp [n] at *
    rw [Nat.mul_add] at hle
    rw [Nat.mul_add (count e)]
    omega

end RangeRegs
end DiceReduction.Cook.Bit
