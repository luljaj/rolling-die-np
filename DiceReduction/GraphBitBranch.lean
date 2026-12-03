import DiceReduction.GraphBitTableRead

namespace DiceReduction.GraphBit.TableRead
open Cook Cook.Bit Cook.Bit.DRoutine

def testNonempty (r : Fin K) : DRoutine K Bool :=
  bind (pop r) fun
    | none => pure false
    | some v => seq (push r v) (pure true)

theorem within_nonempty (r : Fin K) (m : Mem K) :
    (testNonempty r).Within m 3 (!(m r).isEmpty) m := by
  let f : Option Bool → DRoutine K Bool := fun
    | none => pure false
    | some v => seq (push r v) (pure true)
  cases he : m r with
  | nil => exact (Within.bind (f:=f) (within_pop_nil r he) (within_pure false m)).mono (by decide)
  | cons b xs =>
    have hp := within_push r b (mset m r xs)
    rw [mset_same,mset_mset_same,mset_self_eq m r he] at hp
    exact Within.bind (f:=f) (within_pop_cons r he) (hp.seq (within_pure true m))

private def cmpNext : Option Bool → DRoutine K (Option Bool)
  | none => bind (pop 15) fun bit => pure (some bit.isSome)
  | some _ => bind (pop 15) fun bit => pure (if bit.isSome then none else some false)

private def cmp := loop (bind (pop 14) cmpNext)
private def work (m : Mem K) (a b : Nat) := mset (mset m 14 (ticks a)) 15 (ticks b)

private theorem cmp_run (m : Mem K) (a b : Nat) :
    ∃ x y, x+y ≤ a+b ∧ cmp.Within (work m a b) (3*(a+b)+3) (decide (a<b)) (work m x y) := by
  induction a generalizing b with
  | zero =>
    let u := work m 0 b
    have hp := within_pop_nil (m:=u) 14 (by simp [u,work])
    cases b with
    | zero =>
      refine ⟨0,0,by omega,?_⟩
      have hq := within_pop_nil (m:=u) 15 (by simp [u,work])
      have run := Within.loop_done (Within.bind (f:=cmpNext) hp (Within.bind (f:=fun z : Option Bool => pure (some z.isSome)) hq (within_pure (some false) _)))
      exact run
    | succ n =>
      refine ⟨0,n,by omega,?_⟩
      have hq := within_pop_cons (m:=u) 15 (b:=true) (bs:=ticks n) (by simp [u,work,ticks,List.replicate_succ])
      simp only [u,work,mset_mset_same] at hq
      have h := Within.loop_done (Within.bind (f:=cmpNext) hp (Within.bind (f:=fun z : Option Bool => pure (some z.isSome)) hq (within_pure _ _)))
      simpa using h.mono (show _ ≤ 3*(0+(n+1))+3 by omega)
  | succ a ih =>
    let u := work m (a+1) b
    let v := work m a b
    have hp := within_pop_cons (m:=u) 14 (b:=true) (bs:=ticks a) (by simp [u,work,ticks,List.replicate_succ])
    rw [show mset u 14 (ticks a) = v from by
      unfold u v work
      rw [mset_comm _ (show (15 : Fin K) ≠ 14 by decide),mset_mset_same]] at hp
    cases b with
    | zero =>
      refine ⟨a,0,by omega,?_⟩
      have hq := within_pop_nil (m:=v) 15 (by simp [v,work])
      have h := Within.loop_done (Within.bind (f:=cmpNext) hp (Within.bind
        (f:=fun z : Option Bool => pure (if z.isSome then none else some false)) hq (within_pure _ _)))
      exact h.mono (by omega)
    | succ b =>
      have hq := within_pop_cons (m:=v) 15 (b:=true) (bs:=ticks b) (by simp [v,work,ticks,List.replicate_succ])
      simp only [v,work,mset_mset_same] at hq
      have st := Within.bind (f:=cmpNext) hp (Within.bind (f:=fun z : Option Bool => pure (if z.isSome then none else some false)) hq (within_pure _ _))
      obtain ⟨x,y,le,tail⟩ := ih b
      refine ⟨x,y,by omega,?_⟩
      simpa using (Within.loop_more st tail).mono (show _ ≤ 3*(a+1+(b+1))+3 by omega)

def less (a b : Fin K) : DRoutine K Bool :=
  seq (copyAll a 14 17) (seq (copyAll b 15 17)
    (bind cmp fun v => seq (clearStack 14) (seq (clearStack 15) (pure v))))

theorem within_less (a b : Fin K) (m : Mem K) (u v : Nat)
    (ha : a ≠ 14 ∧ a ≠ 17) (hb : b ≠ 14 ∧ b ≠ 15 ∧ b ≠ 17)
    (hu : m a=ticks u) (hv : m b=ticks v) (h14 : m 14=[]) (h15 : m 15=[]) (h17 : m 17=[]) :
    (less a b).Within m (14*(u+v)+16) (decide (u<v)) m := by
  have h1 := within_copyAll (src:=a) (dst:=(14:Fin K)) (tmp:=17) ha.1 ha.2 (by decide) m h17
  rw [hu,h14,List.append_nil,List.length_replicate] at h1
  let m1 := mset m 14 (ticks u)
  have h2 := within_copyAll (src:=b) (dst:=(15:Fin K)) (tmp:=17) hb.2.1 hb.2.2 (by decide) m1 (by simp [m1,h17])
  rw [show m1 b=ticks v from by simp [m1,hb.1,hv],show m1 15=[] from by simp [m1,h15],List.append_nil,List.length_replicate] at h2
  obtain ⟨x,y,le,scan⟩ := cmp_run m u v
  have cl := within_clearStack 14 (work m x y)
  simp only [work,mset_other _ (show (14:Fin K)≠15 by decide),mset_same,List.length_replicate,
    mset_comm (mset m 14 (ticks x)) (show (15:Fin K)≠14 by decide),mset_mset_same,mset_self_eq m 14 h14] at cl
  have cr := within_clearStack 15 (mset m 15 (ticks y))
  simp only [mset_same,List.length_replicate,mset_mset_same,mset_self_eq m 15 h15] at cr
  have rest := Within.bind (f:=fun z => seq (clearStack 14) (seq (clearStack 15) (pure z))) scan
    (cl.seq (cr.seq (within_pure (decide (u<v)) m)))
  exact (h1.seq (h2.seq rest)).mono (by omega)

end DiceReduction.GraphBit.TableRead