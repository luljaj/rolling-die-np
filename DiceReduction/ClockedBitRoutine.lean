import DiceReduction.CookBitPoly

namespace DiceReduction.Cook.Bit.DRoutine
open Complexity Tape.Stacks
open Encoding (unary)

/-- Execute at most the given number of stack instructions. The unused fuel
remains available when the routine finishes early. -/
def limited (P : DRoutine k Unit) : Nat → P.S → Mem k → Mem k × Nat
  | 0, _, m => (m,0)
  | n+1, q, m =>
    let (result,after) := (P.op q).exec m
    match result with
    | .inl q' => P.limited n q' after
    | .inr _ => (after,n)

private theorem limited_runs (P : DRoutine k Unit) {q : P.S} {m last : Mem k} {t : Nat}
    {returned : Unit} (h : P.Runs q m t returned last) (f : Nat) (le : t ≤ f) : (P.limited f q m).1 = last := by
  induction h generalizing f with
  | done hd => cases f with
    | zero => omega
    | succ f => simp [limited,hd]
  | more hd _ ih => cases f with
    | zero => omega
    | succ f => simpa [limited,hd] using ih f (by omega)

def clockedOutput (P : DRoutine k Unit) (i o : Fin k) (p : Polynomial) (x : Bits) : Bits :=
  ((P.limited (p.eval x.length) P.init (initMem i x)).1 o).reverse

theorem clockedOutput_eq (P : DRoutine k Unit) (i o : Fin k) (p : Polynomial) {x : Bits} {m : Mem k}
    (run : P.Within (initMem i x) (p.eval x.length) () m) :
    P.clockedOutput i o p x = (m o).reverse := by
  obtain ⟨t,ht,hr⟩ := run
  unfold clockedOutput
  rw [limited_runs P hr _ ht]

private abbrev K (k : Nat) := k+3
private def old {k} (j : Fin k) : Fin (K k) := j.succ.succ.succ
private def bank (m : Mem k) (input rest ticks : Bits) : Mem (K k) :=
  Fin.cases input (Fin.cases rest (Fin.cases ticks m))

@[simp] private theorem bank_old (m : Mem k) (a b c : Bits) (j : Fin k) :
    bank m a b c (old j) = m j := rfl

private theorem bank_ext {u v : Mem (K k)}
    (z : u 0 = v 0) (o : u 1 = v 1) (t : u 2 = v 2)
    (rest : ∀ j, u (old j) = v (old j)) : u = v := by
  funext j
  exact Fin.cases z (Fin.cases o (Fin.cases t rest)) j

@[simp] private theorem bank0 (m : Mem k) (a b c : Bits) : bank m a b c 0 = a := rfl
@[simp] private theorem bank1 (m : Mem k) (a b c : Bits) : bank m a b c 1 = b := rfl
@[simp] private theorem bank2 (m : Mem k) (a b c : Bits) : bank m a b c 2 = c := rfl

private theorem indices (k : Nat) :
    (0 : Fin (K k)) ≠ 1 ∧ (0 : Fin (K k)) ≠ 2 ∧ (1 : Fin (K k)) ≠ 2 := by
  constructor
  · intro h; have hv := congrArg Fin.val h; change 0=1 at hv; contradiction
  constructor
  · intro h; have hv := congrArg Fin.val h; change 0=2 at hv; contradiction
  · intro h; have hv := congrArg Fin.val h; change 1=2 at hv; contradiction

private theorem old_ne (j : Fin k) :
    old j ≠ 0 ∧ old j ≠ 1 ∧ old j ≠ 2 := by
  constructor
  · intro h; have hv := congrArg Fin.val h; change j.val+3=0 at hv; omega
  constructor
  · intro h; have hv := congrArg Fin.val h; change j.val+3=1 at hv; omega
  · intro h; have hv := congrArg Fin.val h; change j.val+3=2 at hv; omega

private theorem set0 (m : Mem k) (a b c v : Bits) :
    mset (bank m a b c) 0 v = bank m v b c := by
  obtain ⟨h01,h02,h12⟩ := indices k
  apply bank_ext <;> try simp only [mset_same,bank0,bank1,bank2,mset_other _ h01,
    mset_other _ h02,mset_other _ h12,mset_other _ h01.symm,mset_other _ h02.symm,mset_other _ h12.symm]
  intro j'
  obtain ⟨a0,a1,a2⟩ := old_ne j'
  simp [a0,a1,a2]
private theorem set1 (m : Mem k) (a b c v : Bits) :
    mset (bank m a b c) 1 v = bank m a v c := by
  obtain ⟨h01,h02,h12⟩ := indices k
  apply bank_ext <;> try simp only [mset_same,bank0,bank1,bank2,mset_other _ h01,
    mset_other _ h02,mset_other _ h12,mset_other _ h01.symm,mset_other _ h02.symm,mset_other _ h12.symm]
  intro j'
  obtain ⟨a0,a1,a2⟩ := old_ne j'
  simp [a0,a1,a2]
private theorem set2 (m : Mem k) (a b c v : Bits) :
    mset (bank m a b c) 2 v = bank m a b v := by
  obtain ⟨h01,h02,h12⟩ := indices k
  apply bank_ext <;> try simp only [mset_same,bank0,bank1,bank2,mset_other _ h01,
    mset_other _ h02,mset_other _ h12,mset_other _ h01.symm,mset_other _ h02.symm,mset_other _ h12.symm]
  intro j'
  obtain ⟨a0,a1,a2⟩ := old_ne j'
  simp [a0,a1,a2]
private theorem setOld (m : Mem k) (a b c v : Bits) (j : Fin k) :
    mset (bank m a b c) (old j) v = bank (mset m j v) a b c := by
  obtain ⟨a0,a1,a2⟩ := old_ne j
  apply bank_ext
  · simp [a0.symm]
  · simp [a1.symm]
  · simp [a2.symm]
  · intro r
    by_cases same : r=j
    · subst r; simp
    · have ne : old r ≠ old j := fun eq => same (Fin.ext (by have hv := congrArg Fin.val eq; change r.val+3=j.val+3 at hv; omega))
      simp [ne,same]


private def liftAct (d : DAction k X) : DAction (K k) X :=
  match d with
  | .send x => .send x
  | .push i b x => .push (old i) b x
  | .pop i f => .pop (old i) f

private theorem lift_exec (d : DAction k X) (m : Mem k) (a b c : Bits) :
    (liftAct d).exec (bank m a b c) = ((d.exec m).1,bank (d.exec m).2 a b c) := by
  cases d <;> simp [liftAct,DAction.exec,setOld]

private def timed (P : DRoutine k Unit) : DRoutine (K k) Unit where
  S := Bool × P.S
  states := Tape.Listing.prod Tape.Listing.bool P.states
  init := (false,P.init)
  op
    | (false,q) => .pop 2 fun
      | none => .inr ()
      | some _ => .inl (true,q)
    | (true,q) => (liftAct (P.op q)).map fun
      | .inl q' => .inl (false,q')
      | .inr _ => .inr ()

private theorem timed_runs (P : DRoutine k Unit) (f : Nat) (q : P.S) (m : Mem k) :
    ∃ t ≤ 2*f+1, (timed P).Runs (false,q) (bank m [] [] (List.replicate f true)) t ()
      (bank (P.limited f q m).1 [] [] (List.replicate (P.limited f q m).2 true)) := by
  induction f generalizing q m with
  | zero =>
    exact ⟨1,by decide,.done (by simp [timed,DAction.exec,limited,set2])⟩
  | succ f ih =>
    let ticks := List.replicate f true
    have pay : ((timed P).op (false,q)).exec (bank m [] [] (true::ticks)) =
        (.inl (true,q),bank m [] [] ticks) := by
      change (_,mset (bank m [] [] (true::ticks)) 2 ticks) = _
      rw [set2]; rfl
    cases hs : (P.op q).exec m with
    | mk r nxt =>
      cases r with
      | inl q' =>
        obtain ⟨t,ht,tail⟩ := ih q' nxt
        have doStep : ((timed P).op (true,q)).exec (bank m [] [] ticks) =
            (.inl (false,q'),bank nxt [] [] ticks) := by
          simp [timed,DAction.map_exec,lift_exec,hs]
        exact ⟨t+1+1,by omega,by simpa [limited,hs,List.replicate_succ,ticks] using Runs.more pay (.more doStep tail)⟩
      | inr u =>
        have doStep : ((timed P).op (true,q)).exec (bank m [] [] ticks) = (.inr (),bank nxt [] [] ticks) := by
          simp [timed,DAction.map_exec,lift_exec,hs]
        exact ⟨2,by omega,by simpa [limited,hs,List.replicate_succ,ticks] using Runs.more pay (.done doStep)⟩

private def splitClock : Bits → Nat × Bits
  | [] => (0,[])
  | false :: bs => (0,bs)
  | true :: bs => let (n,x) := splitClock bs; (n+1,x)

private theorem splitClock_unary (n : Nat) (x : Bits) : splitClock (unary n ++ x) = (n,x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((splitClock (unary n ++ x)).1+1,(splitClock (unary n ++ x)).2) = _
    rw [ih]

private theorem splitClock_length (xs : Bits) : (splitClock xs).1 + (splitClock xs).2.length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons b bs ih =>
    cases b
    · simp [splitClock]
    · cases he : splitClock bs with
      | mk n rem => simp [splitClock,he] at *; omega

private def clockAction : Option Bool → DRoutine (K k) (Option Unit)
  | some true => seq (push 2 true) (pure none)
  | _ => pure (some ())

private theorem load_clock (xs : Bits) (m : Mem k) (d : Nat) :
    (loop (bind (pop 1) clockAction)).Within (bank m [] xs (List.replicate d true)) (3*xs.length+2) ()
      (bank m [] (splitClock xs).2 (List.replicate (d+(splitClock xs).1) true)) := by
  induction xs generalizing d with
  | nil =>
    let u := bank m [] [] (List.replicate d true)
    have run := Within.loop_done (Within.bind (f:=clockAction) (within_pop_nil (m:=u) 1 rfl) (within_pure (some ()) u))
    exact run
  | cons b bs ih =>
    let u := bank m [] (b::bs) (List.replicate d true)
    have hp := within_pop_cons (m := u) 1 (b:=b) (bs:=bs) rfl
    simp only [u,set1] at hp
    cases b with
    | false =>
      exact (Within.loop_done (Within.bind (f:=clockAction) hp (within_pure _ _))).mono (by simp)
    | true =>
      have ht := within_push (2 : Fin (K k)) true (bank m [] bs (List.replicate d true))
      simp only [bank2,set2,← List.replicate_succ] at ht
      have hs := Within.bind (f:=clockAction) hp (ht.seq (within_pure none _))
      have rec := ih (d+1)
      have rr := (Within.loop_more hs rec).mono (show 1+(1+1)+(3*bs.length+2) ≤ 3*(true::bs).length+2 by simp; omega)
      cases he : splitClock bs with
      | mk n ys => simpa [splitClock,he,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using rr

private def evaluator (P : DRoutine k Unit) (i : Fin k) : DRoutine (K k) Unit :=
  seq (moveAll 0 1) (seq (loop (bind (pop 1) clockAction)) (seq (moveAll 1 (old i)) (timed P)))

private def evaluateOutput (P : DRoutine k Unit) (i o : Fin k) (xs : Bits) : Bits :=
  let (n,raw) := splitClock xs
  ((P.limited n P.init (initMem i raw)).1 o).reverse

private theorem initial_bank (x : Bits) : initMem (0 : Fin (K k)) x = bank (fun _ => []) x.reverse [] [] := by
  obtain ⟨h01,h02,_⟩ := indices k
  apply bank_ext
  · simp
  · simp [h01.symm]
  · simp [h02.symm]
  · intro j; simp [(old_ne j).1]

private def evaluatorTransduction (P : DRoutine k Unit) (i o : Fin k) :
    Transduction (evaluateOutput P i o) :=
  (evaluator P i).toTransduction 0 (old o) _ (.add (.mul (.constant 12) .input) (.constant 10)) (by
    intro xs
    let empty : Mem k := fun _ => []
    let m0 := bank empty xs.reverse [] []
    have h1 := within_moveAll (src := (0 : Fin (K k))) (dst:=1) (indices k).1 m0
    simp only [m0,bank0,bank1,set0,set1,List.reverse_reverse,List.append_nil,List.length_reverse] at h1
    have h2 := load_clock xs empty 0
    simp only [List.replicate_zero,Nat.zero_add] at h2
    rcases he : splitClock xs with ⟨n,raw⟩
    rw [he] at h2
    let m2 := bank empty [] raw (List.replicate n true)
    have h3 := within_moveAll (src := (1 : Fin (K k))) (dst:=old i) (old_ne i).2.1.symm m2
    simp only [m2,bank1,bank_old,set1,setOld,empty,List.append_nil] at h3
    obtain ⟨t,ht,hs⟩ := timed_runs P n P.init (initMem i raw)
    have h4 : (timed P).Within (bank (initMem i raw) [] [] (List.replicate n true)) (2*n+1) () _ := ⟨t,ht,hs⟩
    have total := h1.seq (h2.seq (h3.seq h4))
    rw [← initial_bank xs] at total
    refine ⟨_,total.mono ?_,?_⟩
    · have size := splitClock_length xs
      rw [he] at size
      simp only [Polynomial.eval]; dsimp at *; omega
    · simp [evaluateOutput,he])

/-- A genuine one-tape transducer for a stack program with an externally specified
polynomial fuel budget. On timeout it returns the output stack reached so far. -/
def clockedTransduction (P : DRoutine k Unit) (i o : Fin k) (p : Polynomial) :
    Transduction (P.clockedOutput i o p) := by
  have eqv : (fun x => evaluateOutput P i o (unary (p.eval x.length) ++ x)) =
      P.clockedOutput i o p := by
    funext x
    simp [evaluateOutput,splitClock_unary,clockedOutput]
  exact eqv ▸ (clockTransduction p).seq (evaluatorTransduction P i o)

end DiceReduction.Cook.Bit.DRoutine