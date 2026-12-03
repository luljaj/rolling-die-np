import DiceReduction.CookBitEncoding
import DiceReduction.CookBitStack

namespace DiceReduction.Cook.Bit

open DiceReduction.Encoding (unary)
open DiceReduction.Cook
open DiceReduction.Cook.Complexity (Bits Transduction)
open DRoutine

/-!
# Stage 1: Polynomial clock prefix transducer

For any natural-coefficient polynomial `p : Polynomial`, `clockTransduction p` is a
concrete one-tape `Transduction` computing:

  `x ↦ unary (p.eval x.length) ++ x`

It compiles `p` into a finite-state 6-stack RPN unary evaluator and lowers it via
`CookBitStack` to a `OneTapeTransducer.Transduction`.
-/

namespace PolyStage

abbrev kPoly : Nat := 6
abbrev sIn  : Fin 6 := 0
abbrev sVal : Fin 6 := 1
abbrev sA   : Fin 6 := 2
abbrev sB   : Fin 6 := 3
abbrev sTmp : Fin 6 := 4
abbrev sOut : Fin 6 := 5

/-- Push `true` onto `dst` once for each element of `src`, preserving `src` and
using empty `tmp`. -/
def copyLen {k : Nat} (src dst tmp : Fin k) : DRoutine k Unit :=
  seq (moveAll src tmp)
    (whileSome tmp (fun b => seq (push src b) (push dst true)))

theorem within_copyLen {k : Nat} {src dst tmp : Fin k}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (m : Mem k) (htmp : m tmp = []) :
    (copyLen src dst tmp).Within m (7 * (m src).length + 4) ()
      (mset m dst (List.replicate (m src).length true ++ m dst)) := by
  have h1 := within_moveAll hst m
  rw [htmp, List.append_nil] at h1
  let m1 := mset (mset m src []) tmp (m src).reverse
  let f : Option Bool → DRoutine k (Option Unit) := fun
    | none => pure (some ())
    | some b => seq (seq (push src b) (push dst true)) (pure none)
  have hloop : ∀ (xs : List Bool) (cur : Mem k), cur tmp = xs →
      (loop (bind (pop tmp) f)).Within cur (4 * xs.length + 2) ()
        (mset (mset (mset cur tmp []) src (xs.reverse ++ cur src)) dst
          (List.replicate xs.length true ++ cur dst)) := by
    intro xs
    induction xs with
    | nil =>
        intro cur hcur
        have hstep : (bind (pop tmp) f).Within cur 2 (some ()) cur :=
          Within.bind (f := f) (within_pop_nil tmp hcur) (within_pure (some ()) cur)
        have hmem : mset (mset (mset cur tmp []) src (([] : List Bool).reverse ++ cur src)) dst
            (List.replicate ([] : List Bool).length true ++ cur dst) = cur := by
          funext r
          by_cases hr1 : r = dst
          · subst hr1; simp
          · by_cases hr2 : r = src
            · subst hr2; simp [hr1]
            · by_cases hr3 : r = tmp
              · subst hr3; simp [hr1, hr2, hcur]
              · simp [hr1, hr2, hr3]
        rw [hmem]
        exact Within.loop_done hstep
    | cons b bs ih =>
        intro cur hcur
        let c1 := mset cur tmp bs
        let c2 := mset c1 src (b :: c1 src)
        let c3 := mset c2 dst (true :: c2 dst)
        have hstep : (bind (pop tmp) f).Within cur 4 none c3 :=
          Within.bind (f := f) (within_pop_cons tmp hcur)
            (((within_push src b c1).seq (within_push dst true c2)).seq (within_pure none c3))
        have hc3 : c3 tmp = bs := by simp [c3, c2, c1, hdt.symm, hst.symm]
        have hrec := ih c3 hc3
        have hcomb := Within.loop_more hstep hrec
        have hrep : ∀ (n : Nat) (xs : List Bool),
            List.replicate n true ++ true :: xs = List.replicate (n + 1) true ++ xs := by
          intro n xs
          induction n with
          | zero => rfl
          | succ n ihn =>
              simp only [List.replicate_succ, List.cons_append] at ihn ⊢
              exact congrArg (true :: ·) ihn
        have hc3dst : c3 dst = true :: cur dst := by simp [c3, c2, c1, hdt, hsd.symm]
        have hmem : mset (mset (mset c3 tmp []) src (bs.reverse ++ c3 src)) dst
            (List.replicate bs.length true ++ c3 dst) =
            mset (mset (mset cur tmp []) src ((b :: bs).reverse ++ cur src)) dst
              (List.replicate (b :: bs).length true ++ cur dst) := by
          funext r
          by_cases hr1 : r = dst
          · subst hr1
            simp [hc3dst, hrep]
          · by_cases hr2 : r = src
            · subst hr2; simp [c3, c2, c1, hr1, hst, hsd, List.append_assoc]
            · by_cases hr3 : r = tmp
              · subst hr3; simp [c3, c2, c1, hr1, hr2]
              · simp [c3, c2, c1, hr1, hr2, hr3]
        rw [hmem] at hcomb
        exact hcomb.mono (by simp; omega)
  have h2 := hloop (m src).reverse m1 (by simp [m1])
  have hfin : mset (mset (mset m1 tmp []) src ((m src).reverse.reverse ++ m1 src)) dst
      (List.replicate (m src).reverse.length true ++ m1 dst) =
      mset m dst (List.replicate (m src).length true ++ m dst) := by
    funext r
    by_cases hr1 : r = dst
    · subst hr1; simp [m1, hdt, hsd.symm]
    · by_cases hr2 : r = src
      · subst hr2; simp [m1, hr1, hsd, hst]
      · by_cases hr3 : r = tmp
        · subst hr3; simp [m1, hr1, hr2, hdt, hst, htmp]
        · simp [m1, hr1, hr2, hr3]
  rw [hfin] at h2
  exact (h1.seq h2).mono (by simp; omega)

/-- Pop a `false`-terminated unary block `1^v ++ [false]` from `src`, pushing `1^v` onto `dst`. -/
def popUnaryTo {k : Nat} (src dst : Fin k) : DRoutine k Unit :=
  whileTrue src (push dst true)

theorem within_popUnaryTo {k : Nat} {src dst : Fin k} (hne : src ≠ dst)
    (v : Nat) (rest : List Bool) (m : Mem k)
    (hsrc : m src = List.replicate v true ++ false :: rest) :
    (popUnaryTo src dst).Within m (3 * v + 2) ()
      (mset (mset m src rest) dst (List.replicate v true ++ m dst)) := by
  let f : Option Bool → DRoutine k (Option Unit) := fun
    | some true => seq (push dst true) (pure none)
    | _ => pure (some ())
  induction v generalizing m with
  | zero =>
      simp only [List.replicate_zero, List.nil_append] at hsrc ⊢
      have hstep : (bind (pop src) f).Within m 2 (some ()) (mset m src rest) :=
        Within.bind (f := f) (within_pop_cons src hsrc) (within_pure (some ()) _)
      have hmem : mset (mset m src rest) dst (m dst) = mset m src rest := by
        funext r; by_cases hr : r = dst
        · subst hr; simp [hne.symm]
        · simp [hr]
      rw [hmem]
      exact Within.loop_done hstep
  | succ v ih =>
      simp only [List.replicate_succ, List.cons_append] at hsrc
      let m1 := mset m src (List.replicate v true ++ false :: rest)
      let m2 := mset m1 dst (true :: m1 dst)
      have hstep : (bind (pop src) f).Within m 3 none m2 :=
        Within.bind (f := f) (within_pop_cons src hsrc)
          ((within_push dst true m1).seq (within_pure none m2))
      have hrec := ih m2 (by simp [m2, m1, hne])
      have hcomb := Within.loop_more hstep hrec
      have hrep : ∀ (n : Nat) (xs : List Bool),
          List.replicate n true ++ true :: xs = List.replicate (n + 1) true ++ xs := by
        intro n xs
        induction n with
        | zero => rfl
        | succ n ih2 =>
            simp only [List.replicate_succ, List.cons_append] at ih2 ⊢
            exact congrArg (true :: ·) ih2
      have hm2dst : m2 dst = true :: m dst := by simp [m2, m1, hne.symm]
      have hmem : mset (mset m2 src rest) dst (List.replicate v true ++ m2 dst) =
          mset (mset m src rest) dst (List.replicate (v + 1) true ++ m dst) := by
        funext r
        by_cases hr1 : r = dst
        · subst hr1
          simp [hm2dst, hrep]
        · by_cases hr2 : r = src
          · subst hr2; simp [m2, m1, hr1]
          · simp [m2, m1, hr1, hr2]
      rw [hmem] at hcomb
      exact hcomb.mono (by omega)

/-- Compile any `p : Polynomial` to a finite-state 6-stack RPN routine pushing
`1^(p.eval |x|) ++ [false]` onto `sVal` while preserving all other stacks. -/
def evalPoly : Polynomial → DRoutine kPoly Unit
  | .constant c =>
      seq (push sVal false) (pushN sVal c true)
  | .input =>
      seq (push sVal false) (copyLen sIn sVal sTmp)
  | .add p q =>
      seq (evalPoly p)
        (seq (evalPoly q)
          (seq (popUnaryTo sVal sTmp)
            (moveAll sTmp sVal)))
  | .mul p q =>
      seq (evalPoly p)
        (seq (evalPoly q)
          (seq (popUnaryTo sVal sB)
            (seq (popUnaryTo sVal sA)
              (seq (push sVal false)
                (seq (whileSome sA (fun _ => copyAll sB sVal sTmp))
                  (clearStack sB))))))

def evalPolyClock : Polynomial → Polynomial
  | .constant c => .constant (c + 2)
  | .input => .add (.mul (.constant 7) .input) (.constant 5)
  | .add p q =>
      .add (evalPolyClock p)
        (.add (evalPolyClock q)
          (.add (.mul (.constant 6) q) (.constant 4)))
  | .mul p q =>
      .add (evalPolyClock p)
        (.add (evalPolyClock q)
          (.add (.mul (.constant 7) (.mul p q))
            (.add (.mul (.constant 9) p)
              (.add (.mul (.constant 6) q) (.constant 9)))))

private theorem rep_add (a b : Nat) (x : Bool) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ a ih => simp [List.replicate_succ, Nat.succ_add, ih]

theorem within_evalPoly (p : Polynomial) (m : Mem kPoly)
    (hA : m sA = []) (hB : m sB = []) (hTmp : m sTmp = []) :
    (evalPoly p).Within m ((evalPolyClock p).eval (m sIn).length) ()
      (mset m sVal (List.replicate (p.eval (m sIn).length) true ++ false :: m sVal)) := by
  induction p generalizing m with
  | constant c =>
      have h1 := within_push sVal false m
      have h2 := within_pushN sVal c true (mset m sVal (false :: m sVal))
      have hcomb := h1.seq h2
      simpa [evalPoly, evalPolyClock, Polynomial.eval, mset_mset_same] using
        hcomb.mono (by omega)
  | input =>
      have h1 := within_push sVal false m
      have h2 := within_copyLen (src := sIn) (dst := sVal) (tmp := sTmp)
        (by decide) (by decide) (by decide)
        (mset m sVal (false :: m sVal)) (by simp [hTmp, sTmp, sVal])
      have hcomb := h1.seq h2
      have hin : mset m sVal (false :: m sVal) sIn = m sIn := by simp [sIn, sVal]
      rw [hin] at hcomb
      simpa [evalPoly, evalPolyClock, Polynomial.eval, mset_mset_same, Nat.add_comm] using
        hcomb.mono (by omega)
  | add p q ihp ihq =>
      let vp := p.eval (m sIn).length
      let vq := q.eval (m sIn).length
      have hp := ihp m hA hB hTmp
      let m1 := mset m sVal (List.replicate vp true ++ false :: m sVal)
      have hm1in : m1 sIn = m sIn := by simp [m1, sIn, sVal]
      have hq := ihq m1 (by simp [m1, hA, sA, sVal]) (by simp [m1, hB, sB, sVal]) (by simp [m1, hTmp, sTmp, sVal])
      rw [hm1in] at hq
      let m2 := mset m1 sVal (List.replicate vq true ++ false :: m1 sVal)
      have hpop := within_popUnaryTo (src := sVal) (dst := sTmp) (by decide)
        vq (List.replicate vp true ++ false :: m sVal) m2 (by simp [m2, m1])
      let m3 := mset (mset m2 sVal (List.replicate vp true ++ false :: m sVal))
        sTmp (List.replicate vq true ++ m2 sTmp)
      have hmov := within_moveAll (src := sTmp) (dst := sVal) (by decide) m3
      have hm3tmp : m3 sTmp = List.replicate vq true := by simp [m3, m2, m1, hTmp, sTmp, sVal]
      rw [hm3tmp] at hmov
      have hfin : mset (mset m3 sTmp []) sVal ((List.replicate vq true).reverse ++ m3 sVal) =
          mset m sVal (List.replicate (vp + vq) true ++ false :: m sVal) := by
        funext r
        by_cases h1 : r = sVal
        · subst h1
          have hrev : (List.replicate vq true).reverse = List.replicate vq true := List.reverse_replicate ..
          have hadd : List.replicate vq true ++ List.replicate vp true = List.replicate (vp + vq) true := by
            rw [rep_add, Nat.add_comm]
          simp [m3, hrev, sVal, sTmp, List.append_assoc]
          rw [← List.append_assoc, hadd]
        · by_cases h2 : r = sTmp
          · subst h2; simp [h1, hTmp]
          · simp [m3, m2, m1, h1, h2]
      rw [hfin] at hmov
      have hcomb := hp.seq (hq.seq (hpop.seq hmov))
      refine hcomb.mono ?_
      simp [evalPolyClock, Polynomial.eval, vp, vq]
      omega
  | mul p q ihp ihq =>
      let vp := p.eval (m sIn).length
      let vq := q.eval (m sIn).length
      have hp := ihp m hA hB hTmp
      let m1 := mset m sVal (List.replicate vp true ++ false :: m sVal)
      have hm1in : m1 sIn = m sIn := by simp [m1, sIn, sVal]
      have hq := ihq m1 (by simp [m1, hA, sA, sVal]) (by simp [m1, hB, sB, sVal]) (by simp [m1, hTmp, sTmp, sVal])
      rw [hm1in] at hq
      let m2 := mset m1 sVal (List.replicate vq true ++ false :: m1 sVal)
      have hpopB := within_popUnaryTo (src := sVal) (dst := sB) (by decide)
        vq (List.replicate vp true ++ false :: m sVal) m2 (by simp [m2, m1])
      let m3 := mset (mset m2 sVal (List.replicate vp true ++ false :: m sVal))
        sB (List.replicate vq true ++ m2 sB)
      have hpopA := within_popUnaryTo (src := sVal) (dst := sA) (by decide)
        vp (m sVal) m3 (by simp [m3, sVal, sB])
      let m4 := mset (mset m3 sVal (m sVal)) sA (List.replicate vp true ++ m3 sA)
      have hpush0 := within_push sVal false m4
      let m5 := mset m4 sVal (false :: m4 sVal)
      -- Inner multiplication loop: repeat `vp` times copying `sB` (length `vq`) onto `sVal`
      let fmul : Option Bool → DRoutine kPoly (Option Unit) := fun
        | none => pure (some ())
        | some _ => seq (copyAll sB sVal sTmp) (pure none)
      have hmulLoop : ∀ (n : Nat) (cur : Mem kPoly),
          cur sA = List.replicate n true →
          cur sB = List.replicate vq true →
          cur sTmp = [] →
          (loop (bind (pop sA) fmul)).Within cur (n * (7 * vq + 6) + 2) ()
            (mset (mset cur sA []) sVal (List.replicate (n * vq) true ++ cur sVal)) := by
        intro n
        induction n with
        | zero =>
            intro cur hcA _ _
            have hstep : (bind (pop sA) fmul).Within cur 2 (some ()) cur :=
              Within.bind (f := fmul) (within_pop_nil sA hcA) (within_pure (some ()) cur)
            have hmem : mset (mset cur sA []) sVal (List.replicate 0 true ++ cur sVal) = cur := by
              funext r; by_cases r1 : r = sVal
              · subst r1; simp [sVal, sA]
              · by_cases r2 : r = sA
                · subst r2; simp [r1, hcA]
                · simp [r1, r2]
            simp only [Nat.zero_mul, Nat.zero_add]
            rw [hmem]
            exact Within.loop_done hstep
        | succ n ihn =>
            intro cur hcA hcB hcT
            let c1 := mset cur sA (List.replicate n true)
            have hcopy := within_copyAll (src := sB) (dst := sVal) (tmp := sTmp)
              (by decide) (by decide) (by decide) c1 (by simp [c1, hcT, sTmp, sA])
            have hc1B : c1 sB = List.replicate vq true := by simp [c1, hcB, sB, sA]
            rw [hc1B] at hcopy
            let c2 := mset c1 sVal (List.replicate vq true ++ c1 sVal)
            have hstep : (bind (pop sA) fmul).Within cur (7 * vq + 6) none c2 := by
              have hb := Within.bind (f := fmul) (within_pop_cons sA hcA)
                (hcopy.seq (within_pure none c2))
              exact hb.mono (by simp; omega)
            have hrec := ihn c2 (by simp [c2, c1, sA, sVal]) (by simp [c2, c1, hcB, sB, sVal, sA])
              (by simp [c2, c1, hcT, sTmp, sVal, sA])
            have hcomb := Within.loop_more hstep hrec
            have hmem : mset (mset c2 sA []) sVal (List.replicate (n * vq) true ++ c2 sVal) =
                mset (mset cur sA []) sVal (List.replicate ((n + 1) * vq) true ++ cur sVal) := by
              funext r
              by_cases r1 : r = sVal
              · subst r1
                have hadd : List.replicate (n * vq) true ++ List.replicate vq true =
                    List.replicate ((n + 1) * vq) true := by
                  rw [rep_add, Nat.succ_mul]
                simp [c2, c1, sVal, sA]
                rw [← List.append_assoc, hadd]
              · by_cases r2 : r = sA
                · subst r2; simp [r1]
                · simp [c2, c1, r1, r2]
            rw [hmem] at hcomb
            refine hcomb.mono ?_
            have hsuc : (n + 1) * (7 * vq + 6) = n * (7 * vq + 6) + (7 * vq + 6) := Nat.succ_mul ..
            omega
      have hm5A : m5 sA = List.replicate vp true := by simp [m5, m4, m3, m2, m1, hA, sA, sVal, sB]
      have hm5B : m5 sB = List.replicate vq true := by simp [m5, m4, m3, m2, m1, hB, sB, sVal, sA]
      have hm5T : m5 sTmp = [] := by simp [m5, m4, m3, m2, m1, hTmp, sTmp, sVal, sA, sB]
      have hmul := hmulLoop vp m5 hm5A hm5B hm5T
      let m6 := mset (mset m5 sA []) sVal (List.replicate (vp * vq) true ++ m5 sVal)
      have hclr := within_clearStack sB m6
      have hm6B : m6 sB = List.replicate vq true := by simp [m6, hm5B, sB, sVal, sA]
      rw [hm6B] at hclr
      have hfin : mset m6 sB [] = mset m sVal (List.replicate (vp * vq) true ++ false :: m sVal) := by
        funext r
        by_cases r1 : r = sVal
        · subst r1
          have hm5v : m5 sVal = false :: m sVal := by simp [m5, m4, sVal, sA]
          simp [m6, hm5v, sVal, sB]
        · by_cases r2 : r = sB
          · subst r2; simp [hB, r1]
          · by_cases r3 : r = sA
            · subst r3; simp [m6, hA, r1, r2]
            · simp [m6, m5, m4, m3, m2, m1, r1, r2, r3]
      rw [hfin] at hclr
      have hcomb := hp.seq (hq.seq (hpopB.seq (hpopA.seq (hpush0.seq (hmul.seq hclr)))))
      refine hcomb.mono ?_
      simp only [evalPolyClock, Polynomial.eval, List.length_replicate]
      have hdist : vp * (7 * vq + 6) = 7 * (vp * vq) + 6 * vp := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm vp 7, Nat.mul_assoc, Nat.mul_comm vp 6]
      change _ ≤ (evalPolyClock p).eval (m sIn).length +
        ((evalPolyClock q).eval (m sIn).length +
          (7 * (vp * vq) + (9 * vp + (6 * vq + 9))))
      omega

def clockRoutine (p : Polynomial) : DRoutine kPoly Unit :=
  seq (evalPoly p)
    (seq (popUnaryTo sVal sOut)
      (seq (push sOut false)
        (copyAll sIn sOut sTmp)))

def clockRoutinePoly (p : Polynomial) : Polynomial :=
  .add (evalPolyClock p)
    (.add (.mul (.constant 3) p)
      (.add (.mul (.constant 7) .input) (.constant 7)))

theorem within_clockRoutine (p : Polynomial) (x : Bits) :
    ∃ m, (clockRoutine p).Within (initMem sIn x) ((clockRoutinePoly p).eval x.length) () m ∧
      (m sOut).reverse = unary (p.eval x.length) ++ x := by
  let m0 := initMem sIn x
  have hm0in : m0 sIn = x.reverse := by simp [m0]
  have hp := within_evalPoly p m0 (by simp [m0, sA, sIn]) (by simp [m0, sB, sIn]) (by simp [m0, sTmp, sIn])
  rw [hm0in, List.length_reverse] at hp
  let T := p.eval x.length
  let m1 := mset m0 sVal (List.replicate T true ++ false :: m0 sVal)
  have hpop := within_popUnaryTo (src := sVal) (dst := sOut) (by decide) T (m0 sVal) m1 (by simp [m1])
  let m2 := mset (mset m1 sVal (m0 sVal)) sOut (List.replicate T true ++ m1 sOut)
  have hpush0 := within_push sOut false m2
  let m3 := mset m2 sOut (false :: m2 sOut)
  have hcopy := within_copyAll (src := sIn) (dst := sOut) (tmp := sTmp)
    (by decide) (by decide) (by decide) m3 (by simp [m3, m2, m1, m0, sTmp, sOut, sVal, sIn])
  have hm3in : m3 sIn = x.reverse := by simp [m3, m2, m1, m0, sIn, sOut, sVal]
  rw [hm3in] at hcopy
  let m4 := mset m3 sOut (x.reverse ++ m3 sOut)
  refine ⟨m4, (hp.seq (hpop.seq (hpush0.seq hcopy))).mono ?_, ?_⟩
  · simp [clockRoutinePoly, Polynomial.eval, T]; omega
  · have hm3out : m3 sOut = false :: List.replicate T true := by
      simp [m3, m2, m1, m0, mset_other _ (show sOut ≠ sVal by decide),
        initMem_ne (show sOut ≠ sIn by decide)]
    simp [m4, hm3out, unary, List.reverse_append, List.reverse_replicate, T]

end PolyStage

/-- Stage 1 genuine polynomial one-tape `Transduction` computing `x ↦ unary (p.eval |x|) ++ x`. -/
def clockTransduction (p : Polynomial) :
    Transduction (fun x => unary (p.eval x.length) ++ x) :=
  (PolyStage.clockRoutine p).toTransduction PolyStage.sIn PolyStage.sOut
    (fun x => unary (p.eval x.length) ++ x)
    (PolyStage.clockRoutinePoly p)
    (PolyStage.within_clockRoutine p)

end DiceReduction.Cook.Bit
