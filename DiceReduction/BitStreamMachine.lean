import DiceReduction.CookBitStack

namespace DiceReduction.Cook.Bit
open Complexity (Bits Transduction)
open Tape.Stacks (Listed listSigma)
open DRoutine

/-- Run a family of finite routines, passing a finite control value from one
iteration to the next. Each branch uses exactly the transitions it executes. -/
def iterateState [Listed Q] (body : Q → DRoutine k (Q ⊕ R)) (start : Q) : DRoutine k R where
  S := (q : Q) × (body q).S
  states := listSigma Listed.listing fun q => (body q).states
  init := ⟨start,(body start).init⟩
  op s := ((body s.1).op s.2).map fun
    | .inl t => .inl ⟨s.1,t⟩
    | .inr (.inl q) => .inl ⟨q,(body q).init⟩
    | .inr (.inr r) => .inr r

theorem iterate_done [Listed Q] (f : Q → DRoutine k (Q ⊕ R)) (q : Q)
    {s : (f q).S} {r : R} {m last : Mem k} {t : Nat}
    (run : (f q).Runs s m t (.inr r) last) :
    (iterateState f start).Runs ⟨q,s⟩ m t r last := by
  generalize he : (Sum.inr r : Q ⊕ R) = v at run
  induction run with
  | done hd => subst he; exact .done (by simp [iterateState, hd])
  | more hd _ ih => exact .more (by simp [iterateState, hd]) (ih he)

theorem iterate_transfer [Listed Q] (f : Q → DRoutine k (Q ⊕ R)) (a b : Q)
    {s : (q : Q) × (f q).S} {m last : Mem k} {t : Nat}
    (run : (iterateState f a).Runs s m t r last) :
    (iterateState f b).Runs s m t r last := by
  induction run with
  | done hd => exact .done hd
  | more hd _ ih => exact .more hd ih

theorem iterate_more [Listed Q] (f : Q → DRoutine k (Q ⊕ R)) (q : Q)
    {s : (f q).S} {q' : Q} {m mid last : Mem k} {t u : Nat}
    (run : (f q).Runs s m t (.inl q') mid)
    (tail : (iterateState f start).Runs ⟨q',(f q').init⟩ mid u r last) :
    (iterateState f start).Runs ⟨q,s⟩ m (t+u) r last := by
  generalize he : (Sum.inl q' : Q ⊕ R) = v at run
  induction run with
  | done hd =>
    subst he
    rw [Nat.add_comm 1 u]
    exact .more (by simp [iterateState, hd]) tail
  | more hd _ ih => rw [Nat.add_right_comm]; exact .more (by simp [iterateState, hd]) (ih tail he)

def pushWord (dst : Fin k) (word : Bits) : DRoutine k Unit := forList word (push dst)

theorem within_pushWord (dst : Fin k) (word : Bits) (m : Mem k) :
    (pushWord dst word).Within m (word.length+1) () (mset m dst (word.reverse ++ m dst)) := by
  induction word generalizing m with
  | nil => simpa [pushWord,forList,mset_self_eq] using within_pure () m
  | cons b bs ih =>
    have run := (within_push dst b m).seq (ih (mset m dst (b :: m dst)))
    simpa [pushWord,forList,List.reverse_cons,List.append_assoc,Nat.add_comm,
      Nat.add_left_comm,Nat.add_assoc] using run

/-- A finite-state stream transducer emits a bounded chunk per input symbol. -/
structure BitStream (Q : Type) where
  next : Q → Bool → Q
  emit : Q → Bool → Bits
  bound : Nat
  bounded : ∀ q b, (emit q b).length ≤ bound

namespace BitStream

def write (a : BitStream Q) : Q → Bits → Bits
  | _, [] => []
  | q, b :: bs => a.emit q b ++ a.write (a.next q b) bs

def action (a : BitStream Q) (dst : Fin k) (q : Q) : Option Bool → DRoutine k (Q ⊕ Unit)
  | none => pure (.inr ())
  | some b => seq (pushWord dst (a.emit q b)) (pure (.inl (a.next q b)))

def scan [Listed Q] (a : BitStream Q) (src dst : Fin k) (q : Q) : DRoutine k Unit :=
  iterateState (fun t => bind (pop src) (a.action dst t)) q

theorem within_scan [Listed Q] (a : BitStream Q) {src dst : Fin k} (ne : src ≠ dst)
    (q : Q) (xs : Bits) (m : Mem k) (hm : m src = xs) :
    (a.scan src dst q).Within m (xs.length*(a.bound+3)+2) ()
      (mset (mset m src []) dst ((a.write q xs).reverse ++ m dst)) := by
  let f := fun t => bind (pop src) (a.action dst t)
  induction xs generalizing q m with
  | nil =>
    have h := Within.bind (f := a.action dst q) (within_pop_nil src hm)
      (within_pure (Sum.inr () : Q ⊕ Unit) m)
    obtain ⟨t, ht, run⟩ := h
    have out := iterate_done (start:=q) f q run
    have mm : mset (mset m src []) dst ((a.write q []).reverse ++ m dst) = m := by
      simp [write, mset_self_eq m src hm, mset_self_eq]
    rw [mm]
    exact ⟨t,by simpa using ht,out⟩
  | cons b bs ih =>
    let p := mset m src bs
    let acc := (a.emit q b).reverse ++ m dst
    let u := mset p dst acc
    have hp := within_pop_cons src hm
    have he := within_pushWord dst (a.emit q b) p
    have pd : p dst = m dst := mset_other m ne.symm _
    rw [pd] at he
    have step := Within.bind (f := a.action dst q) hp
      (he.seq (within_pure (Sum.inl (a.next q b) : Q ⊕ Unit) u))
    have rec := ih (a.next q b) u (by simp [u,p,ne])
    obtain ⟨t, ht, run⟩ := step
    obtain ⟨v, hv, tail⟩ := rec
    have whole := iterate_more (start:=q) f q run (iterate_transfer f (a.next q b) q tail)
    have mem : mset (mset u src []) dst ((a.write (a.next q b) bs).reverse ++ u dst) =
        mset (mset m src []) dst ((a.write q (b::bs)).reverse ++ m dst) := by
      simp only [write, List.reverse_append, List.append_assoc, u, acc, mset_same]
      rw [mset_comm _ ne.symm, mset_mset_same]
      simp [p]
    rw [mem] at whole
    refine ⟨t+v, ?_, whole⟩
    have bounded := a.bounded q b
    simp only [List.length_cons,Nat.succ_mul]
    omega

/-- Print two fixed delimiters around the streamed output and optionally append
the original input. All four working stacks have Boolean alphabets. -/
def program [Listed Q] (a : BitStream Q) (q : Q) (before after : Bits) (replay : Bool) :
    DRoutine 4 Unit :=
  seq (copyAll 0 1 3) (seq (moveAll 1 3) (seq (pushWord 2 before)
    (seq (a.scan 3 2 q) (seq (pushWord 2 after) (if replay then copyAll 0 2 1 else pure ())))))

def output (a : BitStream Q) (q : Q) (before after : Bits) (replay : Bool) (x : Bits) :=
  before ++ a.write q x ++ after ++ (if replay then x else [])

def transduction [Listed Q] (a : BitStream Q) (q : Q) (before after : Bits) (replay : Bool) :
    Transduction (a.output q before after replay) :=
  (a.program q before after replay).toTransduction 0 2 _ (.add
    (.mul .input (.constant (a.bound+20))) (.constant (before.length+after.length+20))) (by
    intro x
    let m := initMem (0 : Fin 4) x
    have hc := within_copyAll (src:=(0 : Fin 4)) (dst:=1) (tmp:=3)
      (by decide) (by decide) (by decide) m (by simp [m])
    let m1 := mset m 1 x.reverse
    change (copyAll 0 1 3).Within m _ () _ at hc
    rw [show m 0 = x.reverse from by simp [m], show m 1 = [] from by simp [m],
      List.append_nil,List.length_reverse] at hc
    have hm := within_moveAll (src:=(1 : Fin 4)) (dst:=3) (by decide) m1
    rw [show m1 1 = x.reverse from by simp [m1],show m1 3 = [] from by simp [m1,m],
      List.reverse_reverse,List.append_nil,List.length_reverse] at hm
    let m2 := mset (mset m1 1 []) 3 x
    have hb := within_pushWord (2 : Fin 4) before m2
    rw [show m2 2 = [] from by simp [m2,m1,m],List.append_nil] at hb
    let m3 := mset m2 2 before.reverse
    have hs := a.within_scan (src:=(3 : Fin 4)) (dst:=2) (by decide) q x m3 (by simp [m3,m2])
    let m4 := mset (mset m3 3 []) 2 ((a.write q x).reverse ++ before.reverse)
    simp only [m3, mset_same] at hs
    have ha := within_pushWord (2 : Fin 4) after m4
    simp only [m4,mset_same] at ha
    let m5 := mset m4 2 (after.reverse ++ ((a.write q x).reverse ++ before.reverse))
    cases replay with
    | false =>
      refine ⟨m5,(hc.seq (hm.seq (hb.seq (hs.seq (ha.seq (within_pure () m5)))))).mono ?_, ?_⟩
      · simp only [Polynomial.eval, Nat.mul_add] <;> omega
      · simp [m5,output,List.reverse_append,List.append_assoc]
    | true =>
      have hr := within_copyAll (src:=(0 : Fin 4)) (dst:=2) (tmp:=1)
        (by decide) (by decide) (by decide) m5 (by simp [m5,m4,m3,m2])
      refine ⟨_,(hc.seq (hm.seq (hb.seq (hs.seq (ha.seq hr))))).mono ?_, ?_⟩
      · simp [m5,m4,m3,m2,m1,m,Polynomial.eval,Nat.mul_add] <;> omega
      · simp [m5,m4,m3,m2,m1,m,output,List.reverse_append,List.append_assoc])

end BitStream
end DiceReduction.Cook.Bit
