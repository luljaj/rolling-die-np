import DiceReduction.BitStreamMachine
import DiceReduction.BoardBitEncoding

namespace DiceReduction.StripBit
open Cook Cook.Bit Cook.Bit.DRoutine
open Strip Encoding BoardBit

abbrev R := Fin 6
abbrev K := 12
abbrev U (n : Nat) := List.replicate n true
def cell (r : R) : Fin K := ⟨r.val+2,by have := r.isLt; unfold K; omega⟩
def setR (v : R → Nat) (r : R) (n : Nat) := fun k => if k=r then n else v k

structure Store where
  input : Bits
  output : Bits
  val : R → Nat

def Store.mem (s : Store) : Mem K := fun j =>
  if j.val=0 then s.input else if j.val=1 then s.output else
  if h : 2 ≤ j.val ∧ j.val < 8 then U (s.val ⟨j.val-2,by omega⟩) else []

def Store.put (s : Store) (r : R) (n : Nat) : Store := {s with val := setR s.val r n}
def Store.emit (s : Store) (bs : Bits) : Store := {s with output := bs.reverse ++ s.output}
def Store.read (s : Store) (bs : Bits) : Store := {s with input := bs}

@[simp] theorem Store.mem_input (s : Store) : s.mem 0 = s.input := rfl
@[simp] theorem Store.mem_output (s : Store) : s.mem 1 = s.output := rfl
@[simp] theorem Store.mem_reg (s : Store) (r : R) : s.mem (cell r) = U (s.val r) := by
  have h := r.isLt
  simp [Store.mem, cell, show r.val+2≠0 by omega, show r.val+2≠1 by omega,
    show r.val+2<8 by omega]
theorem Store.mem_put (s : Store) (r : R) (n : Nat) :
    mset s.mem (cell r) (U n) = (s.put r n).mem := by
  funext j
  by_cases he : j=cell r
  · subst j; simp [Store.put,setR]
  · have hne : j.val ≠ r.val+2 := fun v => he (Fin.ext v)
    simp only [mset_other _ he,Store.mem,Store.put,setR]
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    rename_i h
    rw [if_neg]; intro e; have hh := congrArg Fin.val e
    dsimp at hh; omega

theorem Store.mem_emit (s : Store) (bs : Bits) :
    mset s.mem 1 (bs.reverse ++ s.output) = (s.emit bs).mem := by
  funext j
  by_cases e : j=1
  · subst j; rfl
  · have ne : j.val ≠ 1 := fun v => e (Fin.ext v)
    simp [Store.mem,Store.emit,mset,e,ne]

theorem Store.mem_read (s : Store) (bs : Bits) :
    mset s.mem 0 bs = (s.read bs).mem := by
  funext j
  by_cases e : j=0
  · subst j; rfl
  · have ne : j.val ≠ 0 := fun v => e (Fin.ext v)
    simp [Store.mem,Store.read,mset,e,ne]

/-- Each instruction has an implementation on twelve Boolean stacks. The
    interpreter below charges the proved transition count of every instruction. -/
structure Op (A : Type) where
  code : DRoutine K A
  eval : Store → A × Store
  cost : Store → Nat
  run : ∀ s, code.Within s.mem (cost s) (eval s).1 (eval s).2.mem

namespace Op

def pure (a : A) : Op A := ⟨DRoutine.pure a, fun s => (a,s), fun _ => 1, fun _ => within_pure ..⟩

def bind [Cook.Tape.Stacks.Listed A] (p : Op A) (f : A → Op B) : Op B where
  code := p.code.bind (fun r => (f r).code)
  eval s := let (r,t) := p.eval s; (f r).eval t
  cost s := p.cost s + (f (p.eval s).1).cost (p.eval s).2
  run s := Within.bind (f:=fun r => (f r).code) (p.run s) ((f _).run _)

def seq (p : Op Unit) (q : Op B) := p.bind fun _ => q

def inc (r : R) : Op Unit where
  code := push (cell r) true
  eval s := ((), s.put r (s.val r+1))
  cost _ := 1
  run s := by
    have h := within_push (cell r) true s.mem
    rw [Store.mem_reg, ← List.replicate_succ, Store.mem_put] at h
    exact h

def dec (r : R) : Op Bool where
  code := (pop (cell r)).bind (fun x => DRoutine.pure x.isSome)
  eval s := (decide (0<s.val r),s.put r (s.val r-1))
  cost _ := 2
  run s := by
    have hp := within_pop (cell r) s.mem
    rw [Store.mem_reg] at hp
    have ht : (U (s.val r)).tail = U (s.val r-1) := by cases s.val r <;> rfl
    rw [ht,Store.mem_put] at hp
    have hs : (U (s.val r)).head?.isSome = decide (0<s.val r) := by cases s.val r <;> simp [U,List.replicate_succ]
    exact hs ▸ Within.bind (f:=fun x => DRoutine.pure x.isSome) hp (within_pure _ _)

def clear (r : R) : Op Unit where
  code := clearStack (cell r)
  eval s := ((),s.put r 0)
  cost s := 3*s.val r+2
  run s := by
    have hc := within_clearStack (cell r) s.mem
    rw [Store.mem_reg,List.length_replicate,show mset s.mem (cell r) [] = _ from s.mem_put r 0] at hc
    exact hc

def add (a b : R) (ne : a ≠ b) : Op Unit where
  code := copyAll (cell a) (cell b) 8
  eval s := ((),s.put b (s.val a+s.val b))
  cost s := 7*s.val a+4
  run s := by
    have diff (r : R) : cell r ≠ 8 := by
      intro h; have eq := congrArg Fin.val h; change r.val+2=8 at eq; have := r.isLt; omega
    have dis : cell a ≠ cell b := by
      intro h; have eq := congrArg Fin.val h; apply ne; apply Fin.ext; change a.val+2=b.val+2 at eq; omega
    have hc := within_copyAll dis (diff a) (diff b) s.mem (by rfl)
    have rep (u v : Nat) : U u ++ U v = U (u+v) := by
      induction u with
      | zero => simp [U]
      | succ u ih => simp only [U,List.replicate_succ,List.cons_append,Nat.succ_add]; rw [ih]
    rw [Store.mem_reg,Store.mem_reg,List.length_replicate,rep,Store.mem_put] at hc
    exact hc

def word (bs : Bits) : Op Unit where
  code := pushWord 1 bs
  eval s := ((),s.emit bs)
  cost _ := bs.length+1
  run s := by simpa only [Store.mem_output,Store.mem_emit] using within_pushWord (1 : Fin K) bs s.mem

def ones (r : R) : Op Unit where
  code := copyAll (cell r) 1 8
  eval s := ((),s.emit (U (s.val r)))
  cost s := 7*s.val r+4
  run s := by
    have h1 : cell r ≠ 1 := by intro h; have e := congrArg Fin.val h; change r.val+2=1 at e; omega
    have h8 : cell r ≠ 8 := by intro h; have e := congrArg Fin.val h; change r.val+2=8 at e; have := r.isLt; omega
    have hc := within_copyAll h1 h8 (show (1:Fin K) ≠ 8 by decide) s.mem (by rfl)
    rw [Store.mem_reg,List.length_replicate,Store.mem_output] at hc
    simpa only [← Store.mem_emit,List.reverse_replicate] using hc

def popIn : Op (Option Bool) where
  code := pop 0
  eval s := (s.input.head?,s.read s.input.tail)
  cost _ := 1
  run s := by simpa [Store.mem_read] using within_pop (0:Fin K) s.mem


/-- A well-founded loop over an instruction with a finite result. Its computed
    cost is the sum of the costs of its invocations. -/
def trace (p : Op (Option A)) (v : Store → Nat)
    (lt : ∀ s, (p.eval s).1=none → v (p.eval s).2 < v s) (s : Store) : Nat × A × Store :=
  if h : (p.eval s).1.isSome then (p.cost s,(p.eval s).1.get h,(p.eval s).2)
  else
    let tail := trace p v lt (p.eval s).2
    (p.cost s+tail.1, tail.2)
termination_by v s
decreasing_by apply lt; cases e : (p.eval s).1 <;> simp_all

theorem trace_run (p : Op (Option A)) (v : Store → Nat)
    (lt : ∀ s, (p.eval s).1=none → v (p.eval s).2 < v s) (s : Store) :
    (loop p.code).Within s.mem (trace p v lt s).1 (trace p v lt s).2.1 (trace p v lt s).2.2.mem := by
  rw [trace.eq_1]
  cases he : (p.eval s).1 with
  | some a => simp [he]; exact Within.loop_done (he ▸ p.run s)
  | none =>
    simp [he]
    exact Within.loop_more (he ▸ p.run s) (trace_run p v lt (p.eval s).2)
termination_by v s
decreasing_by exact lt s he

def looping (p : Op (Option A)) (v : Store → Nat)
    (lt : ∀ s, (p.eval s).1=none → v (p.eval s).2 < v s) : Op A :=
  ⟨loop p.code, fun s => (trace p v lt s).2, fun s => (trace p v lt s).1, trace_run p v lt⟩

def ifPos (r : R) (yes no : Op B) : Op B := (dec r).bind fun b => if b then yes else no

private theorem counted_lt (r : R) (p : Op Unit) (preserve : ∀ s, (p.eval s).2.val r = s.val r) :
    ∀ s, ((ifPos r (p.seq (pure none)) (pure (some ()))).eval s).1=none →
    ((ifPos r (p.seq (pure none)) (pure (some ()))).eval s).2.val r<s.val r := by
    intro s h
    by_cases z : 0<s.val r
    · simp [ifPos, bind,dec,seq,pure,z,preserve,Store.put,setR]; omega
    · simp [ifPos,bind,dec,z,pure] at h

def counted (r : R) (p : Op Unit) (preserve : ∀ s, (p.eval s).2.val r = s.val r) : Op Unit :=
  looping (ifPos r (p.seq (pure none)) (pure (some ()))) (fun s => s.val r) (counted_lt r p preserve)

def setConst (r : R) (n : Nat) : Op Unit where
  code := DRoutine.seq (clear r).code (pushN (cell r) n true)
  eval s := ((),s.put r n)
  cost s := 3*s.val r+n+3
  run s := by
    have hc := (clear r).run s
    have hp := within_pushN (cell r) n true (s.put r 0).mem
    have h0 : (s.put r 0).mem (cell r) = [] := by simp [Store.put,setR,U]
    rw [h0,List.append_nil,Store.mem_put] at hp
    have he : (s.put r 0).put r n = s.put r n := by simp [Store.put,setR]; funext i; by_cases e : i=r <;> simp [setR,e]
    rw [he] at hp
    exact (hc.seq hp).mono (by change (3*s.val r+2)+(n+1)≤3*s.val r+n+3;omega)


def assign (dst src : R) (ne : src≠dst) : Op Unit := (clear dst).seq (add src dst ne)

private def subLoop (dst : Fin K) := whileSome (9 : Fin K) (fun _ => (pop dst).bind fun _ => DRoutine.pure ())

private theorem sub_run (m : Mem K) (dst : Fin K) (diff : dst ≠ 9) (a b : Nat)
    (h9 : m 9=U a) (hd : m dst=U b) :
    (subLoop dst).Within m (4*a+2) ()
      (mset (mset m 9 []) dst (U (b-a))) := by
  let next : Option Bool → DRoutine K (Option Unit) := fun
    | none => DRoutine.pure (some ())
    | some _ => DRoutine.seq ((pop dst).bind fun _ => DRoutine.pure ()) (DRoutine.pure none)
  induction a generalizing m b with
  | zero =>
    have hs : ((pop 9).bind next).Within m 2 (some ()) m :=
      Within.bind (f:=next) (within_pop_nil 9 h9) (within_pure _ _)
    have hnil : m 9=[] := h9
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.sub_zero,mset_self_eq m 9 hnil,
      mset_self_eq m dst hd] using Within.loop_done hs
  | succ a ih =>
    let m1 := mset m 9 (U a)
    let m2 := mset m1 dst (U (b-1))
    have p9 := within_pop_cons 9 (m:=m) (b:=true) (bs:=U a) (by simpa [U,List.replicate_succ] using h9)
    have pd := within_pop dst m1
    rw [show m1 dst = U b from by simp [m1,diff,hd]] at pd
    have ht : (U b).tail = U (b-1) := by cases b <;> rfl
    rw [ht] at pd
    have hs : ((pop 9).bind next).Within m 4 none m2 :=
      Within.bind (f:=next) p9 ((Within.bind (f:=fun _ => DRoutine.pure ()) pd
        (within_pure () m2)).seq (within_pure none m2))
    have hr := ih m2 (b-1) (by simp [m2,m1,diff.symm]) (by simp [m2])
    have hm : mset (mset m2 9 []) dst (U (b-1-a)) = mset (mset m 9 []) dst (U (b-(a+1))) := by
      rw [show b-1-a=b-(a+1) by omega]
      simp only [m2,m1,mset_comm _ diff, mset_mset_same]
    rw [hm] at hr
    exact (Within.loop_more hs hr).mono (by omega)

private theorem cell_hi (r : R) (i : Fin K) (hi : 8 ≤ i.val) : cell r ≠ i := by
  intro h; have he := congrArg Fin.val h; change r.val+2=i.val at he; have := r.isLt; omega

def sub (dst src : R) : Op Unit where
  code := DRoutine.seq (copyAll (cell src) 9 8) (subLoop (cell dst))
  eval s := ((),s.put dst (s.val dst-s.val src))
  cost s := 11*s.val src+6
  run s := by
    have hs := within_copyAll (cell_hi src 9 (by decide)) (cell_hi src 8 (by decide))
      (show (9:Fin K)≠8 by decide) s.mem (by rfl)
    have h9 : s.mem 9=[] := rfl
    rw [Store.mem_reg,h9,List.append_nil,List.length_replicate] at hs
    have h := sub_run (mset s.mem 9 (U (s.val src))) (cell dst) (cell_hi dst 9 (by decide))
      (s.val src) (s.val dst) (by simp) (by simp [cell_hi dst 9 (by decide)])
    rw [mset_mset_same,mset_self_eq s.mem 9 h9,Store.mem_put] at h
    exact (hs.seq h).mono (by omega)

def equal (a b : R) (ne : a≠b) : Op Bool where
  code := eqLen (cell a) (cell b) 8 9
  eval s := (decide (s.val a=s.val b),s)
  cost s := 11*s.val a+11
  run s := by
    have dis : cell a ≠ cell b := by
      intro h; have e := congrArg Fin.val h; change a.val+2=b.val+2 at e; exact ne (Fin.ext (by omega))
    simpa only [Store.mem_reg,List.length_replicate] using
      within_eqLen dis (cell_hi a 8 (by decide)) (cell_hi a 9 (by decide))
        (cell_hi b 8 (by decide)) (cell_hi b 9 (by decide)) (by decide) s.mem (by rfl) (by rfl)

theorem looping_done (p : Op (Option A)) (v : Store → Nat) (lt) (s : Store)
    (h : (p.eval s).1 = some a) :
    (looping p v lt).eval s = (a,(p.eval s).2) ∧ (looping p v lt).cost s = p.cost s := by
  simp only [looping]
  rw [trace.eq_1]; simp [h]

theorem looping_more (p : Op (Option A)) (v : Store → Nat) (lt) (s : Store)
    (h : (p.eval s).1 = none) :
    (looping p v lt).eval s = (looping p v lt).eval (p.eval s).2 ∧
    (looping p v lt).cost s = p.cost s + (looping p v lt).cost (p.eval s).2 := by
  change (trace p v lt s).2 = _ ∧ (trace p v lt s).1 = _
  rw [trace.eq_1]; simp [h,looping]

theorem counted_zero (r : R) (p : Op Unit) (preserve) (s : Store) (hz : s.val r=0) :
    (counted r p preserve).eval s = ((), s.put r 0) ∧ (counted r p preserve).cost s = 3 := by
  let B := ifPos r (p.seq (pure none)) (pure (some ()))
  have he : B.eval s=(some (),s.put r 0) := by simp [B,ifPos,bind,dec,hz,pure]
  have hc : B.cost s=3 := by simp [B,ifPos,bind,dec,hz,pure]
  have h := looping_done B (fun s => s.val r) (counted_lt r p preserve) s (a:=()) (by rw [he])
  rw [he,hc] at h; exact h

theorem counted_succ (r : R) (p : Op Unit) (preserve) (s : Store) (hn : 0<s.val r) :
    let mid := (p.eval (s.put r (s.val r-1))).2
    (counted r p preserve).eval s = (counted r p preserve).eval mid ∧
    (counted r p preserve).cost s = p.cost (s.put r (s.val r-1)) + 3 + (counted r p preserve).cost mid := by
  let B := ifPos r (p.seq (pure none)) (pure (some ()))
  let t := s.put r (s.val r-1)
  have he : B.eval s=(none,(p.eval t).2) := by simp [B,t,ifPos,bind,dec,hn,seq,pure]
  have hc : B.cost s=p.cost t+3 := by simp [B,t,ifPos,bind,dec,hn,seq,pure]; omega
  have h := looping_more B (fun s => s.val r) (counted_lt r p preserve) s (by rw [he])
  rw [he,hc] at h; exact h

end Op
end DiceReduction.StripBit
