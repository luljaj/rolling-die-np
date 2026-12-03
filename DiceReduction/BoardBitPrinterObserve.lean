import DiceReduction.BitStreamMachine
import DiceReduction.CookBitWriter
import DiceReduction.BoardBitEncoding

namespace DiceReduction.BoardBit.RowMachine
open Cook Cook.Bit Cook.Bit.DRoutine Cook.Tape.Stacks Encoding

/-- A finite observation of a unary count, updated one tick at a time. -/
structure Counter (Q : Type) where
  view : Nat → Q
  tick : Q → Q
  step : ∀ n, tick (view n) = view (n+1)

private def observeNext (c : Counter Q) (q : Q) : Option Bool → DRoutine 12 (Q ⊕ Q)
    | none => pure (.inr q)
    | some _ => pure (.inl (c.tick q))

private def observeBody (c : Counter Q) (q : Q) := bind (pop 7) (observeNext c q)

private theorem observe_run [Listed Q] (c : Counter Q) (m : Mem 12) (n p : Nat) :
    (iterateState (observeBody c) (c.view p)).Within
      (mset m 7 (List.replicate n true)) (2*n+2) (c.view (p+n)) (mset m 7 []) := by
  induction n generalizing p with
  | zero =>
    let u := mset m 7 []
    have h : (observeBody c (c.view p)).Within u 2 (.inr (c.view p)) u :=
      Within.bind (f := observeNext c (c.view p)) (within_pop_nil (m := u) 7 (by simp [u])) (within_pure _ _)
    obtain ⟨t, ht, hr⟩ := h
    exact ⟨t, ht, iterate_done (observeBody c) (c.view p) hr⟩
  | succ n ih =>
    let u := mset m 7 (List.replicate (n+1) true)
    let v := mset m 7 (List.replicate n true)
    have popRun := within_pop_cons (m := u) 7 (b := true) (bs := List.replicate n true)
      (by simp [u, List.replicate_succ])
    simp only [u, mset_mset_same] at popRun
    have h : (observeBody c (c.view p)).Within u 2 (.inl (c.view (p+1))) v := by
      rw [← c.step]
      exact Within.bind (f := observeNext c (c.view p)) popRun (within_pure _ _)
    obtain ⟨t, ht, hr⟩ := h
    obtain ⟨t', ht', hr'⟩ := ih (p+1)
    have rr := iterate_more (start := c.view p) (observeBody c) (c.view p) hr
      (iterate_transfer (observeBody c) (c.view (p+1)) (c.view p) hr')
    exact ⟨t+t', by omega, by rw [show p+(n+1)=(p+1)+n by omega]; exact rr⟩

private def cancelNext : Option Bool → DRoutine 12 (Option Unit)
    | none => pure (some ())
    | some _ => bind (pop 7) fun _ => pure none

private def cancelBody := bind (pop 8) cancelNext

private def counters (m : Mem 12) (n b : Nat) :=
  mset (mset m 7 (List.replicate n true)) 8 (List.replicate b true)

private theorem cancel_run (m : Mem 12) (n b : Nat) :
    (loop cancelBody).Within (counters m n b) (3*b+2) () (counters m (n-b) 0) := by
  induction b generalizing n with
  | zero =>
    let u := counters m n 0
    have h : cancelBody.Within u 2 (some ()) u :=
      Within.bind (f := cancelNext) (within_pop_nil (m := u) 8 (by simp [u,counters])) (within_pure _ _)
    simpa using Within.loop_done h
  | succ b ih =>
    let u := counters m n (b+1)
    let v := counters m n b
    have hb := within_pop_cons (m := u) 8 (b := true) (bs := List.replicate b true)
      (by simp [u,counters,List.replicate_succ])
    simp only [u,counters,mset_mset_same] at hb
    have hh : cancelBody.Within u 3 none (counters m (n-1) b) := by
      cases n with
      | zero =>
        exact Within.bind (f := cancelNext) hb (Within.bind (f := fun _ => pure (none : Option Unit)) (within_pop_nil (m := v) 7 (by simp [v,counters])) (within_pure _ _))
      | succ k =>
        have ha := within_pop_cons (m := v) 7 (b := true) (bs := List.replicate k true)
          (by simp [v,counters,List.replicate_succ])
        rw [show mset v 7 (List.replicate k true) = counters m k b from by
          unfold v counters
          rw [mset_comm _ (show (8 : Fin 12) ≠ 7 by decide), mset_mset_same]] at ha
        exact Within.bind (f := cancelNext) hb (Within.bind (f := fun _ => pure (none : Option Unit)) ha (within_pure _ _))
    have rec := ih (n-1)
    rw [show n-1-b = n-(b+1) by omega] at rec
    exact (Within.loop_more hh rec).mono (by omega)

/-- Read a finite function of the truncated difference between two unary registers.
The original operands and all scratch registers are restored. -/
def difference [Listed Q] (c : Counter Q) (a b : Fin 12) : DRoutine 12 Q :=
  seq (copyAll a 7 9) (seq (copyAll b 8 9)
    (seq (loop cancelBody) (iterateState (observeBody c) (c.view 0))))

theorem within_difference [Listed Q] (c : Counter Q) (a b : Fin 12) (m : Mem 12) (u v : Nat)
    (ha : a ≠ 7 ∧ a ≠ 9) (hb : b ≠ 7 ∧ b ≠ 8 ∧ b ≠ 9)
    (hm : m a = List.replicate u true) (hn : m b = List.replicate v true)
    (h7 : m 7 = []) (h8 : m 8 = []) (h9 : m 9 = []) :
    (difference c a b).Within m (12*(u+v)+12) (c.view (u-v)) m := by
  have h1 := within_copyAll (src := a) (dst := (7 : Fin 12)) (tmp := 9) ha.1 ha.2 (by decide) m h9
  rw [hm,h7,List.append_nil,List.length_replicate] at h1
  let m1 := mset m 7 (List.replicate u true)
  have h2 := within_copyAll (src := b) (dst := (8 : Fin 12)) (tmp := 9) hb.2.1 hb.2.2
    (by decide) m1 (by simp [m1,h9])
  rw [show m1 b = List.replicate v true from by simp [m1,hb.1,hn],
    show m1 8 = [] from by simp [m1,h8],List.append_nil,List.length_replicate] at h2
  have hs := cancel_run m u v
  have ho := observe_run c m (u-v) 0
  have hmMid : counters m (u-v) 0 = mset m 7 (List.replicate (u-v) true) := by
    unfold counters
    apply mset_self_eq
    simp [h8]
  rw [hmMid] at hs
  rw [mset_self_eq m 7 h7, Nat.zero_add] at ho
  exact (h1.seq (h2.seq (hs.seq ho))).mono (by omega)

end DiceReduction.BoardBit.RowMachine
