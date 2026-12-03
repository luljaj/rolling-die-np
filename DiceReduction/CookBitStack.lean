import DiceReduction.OneTapeComposition
import DiceReduction.StackRoutine

namespace DiceReduction.Cook.Bit

open DiceReduction.Cook
open DiceReduction.Cook.Tape
open DiceReduction.Cook.Tape.Stacks (Listed listSum listSigma)
open DiceReduction.Cook.Complexity

/-!
# Deterministic multi-stack machine compiler to `OneTapeTransducer.Transduction`

This file provides a self-contained, fully verified compiler from deterministic
finite-state multi-stack machines (over `Fin k` Boolean stacks) to genuine
one-tape deterministic transducers (`OneTapeTransducer.Transduction`) with a
provable natural-coefficient polynomial clock.

It also provides a structured deterministic routine DSL (`DRoutine`) with
`pure`, `push`, `pop`, `bind`, `seq`, `loop`, `forList`, and verified stack
primitives (`moveAll`, `clearStack`, `copyAll`, `eqUnary`, `whileSome`, `whileTrue`).
-/

def mset {I A : Type} [DecidableEq I] (f : I → A) (i : I) (v : A) : I → A :=
  fun j => if j = i then v else f j

abbrev Mem (k : Nat) := Fin k → List Bool

def initMem {k : Nat} (inStack : Fin k) (x : Bits) : Mem k :=
  mset (fun _ => []) inStack x.reverse

@[simp] theorem initMem_self {k : Nat} (inStack : Fin k) (x : Bits) :
    initMem inStack x inStack = x.reverse := by
  simp [initMem, mset]

@[simp] theorem initMem_ne {k : Nat} {inStack i : Fin k} (h : i ≠ inStack) (x : Bits) :
    initMem inStack x i = [] := by
  simp [initMem, mset, h]

theorem mset_self_eq {k : Nat} (m : Mem k) (i : Fin k) (h : m i = v) :
    mset m i v = m := by
  funext j
  by_cases eq : j = i <;> simp [mset, eq, h]

@[simp] theorem mset_same {I A : Type} [DecidableEq I] (f : I → A) (i : I) (v : A) :
    mset f i v i = v := by
  simp [mset]

@[simp] theorem mset_other {I A : Type} [DecidableEq I] (f : I → A) {i j : I} (h : j ≠ i) (v : A) :
    mset f i v j = f j := by
  simp [mset, h]

@[simp] theorem mset_mset_same {I A : Type} [DecidableEq I] (f : I → A) (i : I) (v w : A) :
    mset (mset f i v) i w = mset f i w := by
  funext j
  by_cases eq : j = i <;> simp [mset, eq]

theorem mset_comm {I A : Type} [DecidableEq I] (f : I → A) {i j : I} (h : i ≠ j) (v w : A) :
    mset (mset f i v) j w = mset (mset f j w) i v := by
  funext r
  by_cases h1 : r = i <;> by_cases h2 : r = j
  · subst h1; exact (h h2).elim
  · subst h1; simp [mset, h, h2]
  · subst h2; simp [mset, h.symm, h1]
  · simp [mset, h1, h2]

/-! ## Deterministic multi-stack machine (`SProgram`) -/

inductive SInstr (Q : Type) (k : Nat)
  | goto (next : Q)
  | push (stack : Fin k) (b : Bool) (next : Q)
  | pop (stack : Fin k) (next : Option Bool → Q)
  | halt

structure SProgram (Q : Type) (k : Nat) where
  initial : Q
  inStack : Fin k
  outStack : Fin k
  code : Q → SInstr Q k

def sstep {Q : Type} {k : Nat} (P : SProgram Q k) (q : Q) (m : Mem k) : Q × Mem k :=
  match P.code q with
  | .halt => (q, m)
  | .goto nq => (nq, m)
  | .push i b nq => (nq, mset m i (b :: m i))
  | .pop i branch => (branch (m i).head?, mset m i (m i).tail)

inductive SRuns {Q : Type} {k : Nat} (P : SProgram Q k) : Q → Mem k → Nat → Mem k → Prop
  | done {q m} : P.code q = .halt → SRuns P q m 0 m
  | more {q m n final} : P.code q ≠ .halt →
      SRuns P (sstep P q m).1 (sstep P q m).2 n final →
      SRuns P q m (n + 1) final

/-! ## Compilation of `SProgram` to a one-tape `Device` -/

abbrev WorkCell (k : Nat) := Bool × (Fin k → Option Bool)

def workCellListing (k : Nat) : Listing (WorkCell k) :=
  Listing.prod Listing.bool (Listing.fn (Listing.option Listing.bool) k)

inductive SControl (Q : Type)
  | init0
  | initScan
  | initHome
  | ready (q : Q)
  | seek (q : Q)
  | erase (q : Q)
  | home (q : Q)
  | flushRight
  | flushLeft
  | halted
deriving DecidableEq

def sControlListing {Q : Type} (qs : Listing Q) : Listing (SControl Q) :=
  ⟨[.init0, .initScan, .initHome, .flushRight, .flushLeft, .halted] ++
      qs.values.flatMap (fun q => [.ready q, .seek q, .erase q, .home q]),
    fun c => by cases c <;> simp [qs.complete]⟩

def putTrack {k : Nat} (c : WorkCell k) (i : Fin k) (v : Option Bool) : WorkCell k :=
  (c.1, mset c.2 i v)

def compileDevice {Q : Type} {k : Nat} (P : SProgram Q k) : Device (SControl Q) (WorkCell k) where
  initial := .init0
  halt
    | .halted => true
    | _ => false
  transition q sym :=
    match q with
    | .init0 =>
        match sym with
        | .bit b => (.initScan, .work (true, mset (fun _ => none) P.inStack (some b)), .right)
        | .blank => (.ready P.initial, .work (true, fun _ => none), .stay)
        | .work c => (.ready P.initial, .work c, .stay)
    | .initScan =>
        match sym with
        | .bit b => (.initScan, .work (false, mset (fun _ => none) P.inStack (some b)), .right)
        | .blank => (.initHome, .blank, .left)
        | .work c => (.initHome, .work c, .left)
    | .initHome =>
        match sym with
        | .work c => if c.1 then (.ready P.initial, .work c, .stay) else (.initHome, .work c, .left)
        | d => (.ready P.initial, d, .stay)
    | .ready st =>
        match P.code st with
        | .halt => (.flushRight, sym, .stay)
        | .goto nq => (.ready nq, sym, .stay)
        | _ => (.seek st, sym, .stay)
    | .seek st =>
        match P.code st with
        | .push i b nq =>
            match sym with
            | .work c =>
                if (c.2 i).isSome then (.seek st, .work c, .right)
                else (.home nq, .work (putTrack c i (some b)), .stay)
            | .blank =>
                (.home nq, .work (false, mset (fun _ => none) i (some b)), .stay)
            | .bit d => (.home nq, .bit d, .stay)
        | .pop i branch =>
            match sym with
            | .work c =>
                if (c.2 i).isSome then (.seek st, .work c, .right)
                else if c.1 then (.home (branch none), .work c, .stay)
                else (.erase st, .work c, .left)
            | .blank => (.erase st, .blank, .left)
            | .bit d => (.erase st, .bit d, .left)
        | _ => (.ready st, sym, .stay)
    | .erase st =>
        match P.code st, sym with
        | .pop i branch, .work c =>
            (.home (branch (c.2 i)), .work (putTrack c i none), .stay)
        | _, d => (.ready st, d, .stay)
    | .home st =>
        match sym with
        | .work c => if c.1 then (.ready st, .work c, .stay) else (.home st, .work c, .left)
        | d => (.ready st, d, .stay)
    | .flushRight =>
        match sym with
        | .work c => (.flushRight, .work c, .right)
        | d => (.flushLeft, d, .left)
    | .flushLeft =>
        match sym with
        | .work c =>
            let outSym : Letter (WorkCell k) :=
              match c.2 P.outStack with
              | some b => .bit b
              | none => .blank
            if c.1 then (.halted, outSym, .stay)
            else (.flushLeft, outSym, .left)
        | d => (.halted, d, .stay)
    | .halted => (.halted, sym, .stay)

/-! ## Tape invariants and exact simulation lemmas -/

def tapeView {k : Nat} (m : Mem k) (W : Nat) (j : Nat) : Letter (WorkCell k) :=
  if j < W then
    .work (decide (j = 0), fun i => (m i).reverse[j]?)
  else
    .blank

def ssnap {Q : Type} {k : Nat} (q : SControl Q) (m : Mem k) (W h : Nat) :
    Snapshot (SControl Q) (Letter (WorkCell k)) :=
  ⟨q, h, tapeView m W⟩

def BoundedMem {k : Nat} (m : Mem k) (W : Nat) : Prop :=
  1 ≤ W ∧ ∀ i : Fin k, (m i).length ≤ W

/-- Multi-step deterministic execution between non-halting snapshots of a `Device`. -/
inductive DReach {Q Γ : Type} (D : Device Q Γ) :
    Snapshot Q (Letter Γ) → Nat → Snapshot Q (Letter Γ) → Prop
  | refl {s} : DReach D s 0 s
  | step {s t u n} : D.halt s.state = false → D.tape.step s false = t →
      DReach D t n u → DReach D s (n + 1) u

theorem DReach.trans {Q Γ : Type} {D : Device Q Γ} {s t u : Snapshot Q (Letter Γ)} {m n : Nat}
    (h1 : DReach D s m t) (h2 : DReach D t n u) : DReach D s (m + n) u := by
  induction h1 with
  | refl => simpa using h2
  | step hno hs _ ih =>
      rw [Nat.succ_add]
      exact .step hno hs (ih h2)

theorem DReach.toStops {Q Γ : Type} {D : Device Q Γ} {s final : Snapshot Q (Letter Γ)} {n : Nat}
    (h : DReach D s n final) (hhalt : D.halt final.state = true) : Stops D s n final := by
  induction h with
  | refl => exact .done hhalt
  | step hno hs _ ih =>
      exact .more hno (hs.symm ▸ ih hhalt)

private theorem step_no_write {Q Γ : Type} {D : Device Q Γ} {s : Snapshot Q (Letter Γ)}
    {q' : Q} {m : Motion}
    (h : D.transition s.state (s.tape s.head) = (q', s.tape s.head, m)) :
    D.tape.step s false = ⟨q', m.move s.head, s.tape⟩ := by
  simp only [Machine.step, Device.tape, h, Snapshot.mk.injEq, true_and]
  funext j
  by_cases eq : j = s.head <;> simp [eq]

private theorem step_write {Q Γ : Type} {D : Device Q Γ} {s : Snapshot Q (Letter Γ)}
    {q' : Q} {d' : Letter Γ} {m : Motion}
    (h : D.transition s.state (s.tape s.head) = (q', d', m)) :
    D.tape.step s false = ⟨q', m.move s.head, fun j => if j = s.head then d' else s.tape j⟩ := by
  simp only [Machine.step, Device.tape, h]

private theorem tapeView_push {k : Nat} (m : Mem k) (W : Nat) (hbm : BoundedMem m W)
    (i : Fin k) (b : Bool) :
    let W' := if (m i).length < W then W else W + 1
    let d' : Letter (WorkCell k) :=
      if (m i).length < W then
        .work (decide ((m i).length = 0), mset (fun r => (m r).reverse[(m i).length]?) i (some b))
      else
        .work (false, mset (fun _ => none) i (some b))
    (fun j => if j = (m i).length then d' else tapeView m W j) =
      tapeView (mset m i (b :: m i)) W' := by
  obtain ⟨hW1, hlen⟩ := hbm
  have hle : (m i).length ≤ W := hlen i
  funext j
  by_cases hlt : (m i).length < W
  · simp only [hlt, ↓reduceIte]
    by_cases eq : j = (m i).length
    · subst eq
      simp only [↓reduceIte, tapeView, hlt, Letter.work.injEq, Prod.mk.injEq, true_and]
      funext r
      by_cases hr : r = i
      · subst hr; simp [mset, List.getElem?_append]
      · simp [mset, hr]
    · simp only [eq, ↓reduceIte, tapeView]
      by_cases hj : j < W
      · simp only [hj, ↓reduceIte, Letter.work.injEq, Prod.mk.injEq, true_and]
        funext r
        by_cases hr : r = i
        · subst hr
          by_cases hj2 : j < (m r).length
          · simp [mset, List.getElem?_append, hj2]
          · have hgt : (m r).length < j := by omega
            have hnone : (m r).reverse[j]? = none := List.getElem?_eq_none_iff.mpr (by simp; omega)
            simp [mset, List.getElem?_append, hj2, hnone, show 1 ≤ j - (m r).length by omega]
        · simp [mset, hr]
      · simp [hj]
  · have heqW : (m i).length = W := by omega
    simp only [hlt, ↓reduceIte]
    by_cases eq : j = (m i).length
    · subst eq
      have hne0 : (m i).length ≠ 0 := by omega
      have hltW1 : (m i).length < W + 1 := by omega
      simp only [↓reduceIte, tapeView, hltW1, hne0, decide_false, Letter.work.injEq,
        Prod.mk.injEq, true_and]
      funext r
      by_cases hr : r = i
      · subst hr; simp [mset, List.getElem?_append]
      · have hrlen : (m r).reverse.length ≤ (m i).length := by simp; have := hlen r; omega
        simp [mset, hr, List.getElem?_eq_none_iff.mpr hrlen]
    · simp only [eq, ↓reduceIte, tapeView]
      by_cases hj : j < W
      · have hj1 : j < W + 1 := by omega
        simp only [hj, hj1, ↓reduceIte, Letter.work.injEq, Prod.mk.injEq, true_and]
        funext r
        by_cases hr : r = i
        · subst hr
          have hj2 : j < (m r).length := by omega
          simp [mset, List.getElem?_append, hj2]
        · simp [mset, hr]
      · have hj1 : ¬ (j < W + 1) := by omega
        simp [hj, hj1]

private theorem tapeView_pop {k : Nat} (m : Mem k) (W : Nat) (i : Fin k) (v : Bool) (rest : List Bool)
    (hfull : m i = v :: rest) (hle : (m i).length ≤ W) :
    (fun j => if j = rest.length then
        .work (decide (rest.length = 0), mset (fun r => (m r).reverse[rest.length]?) i none)
      else tapeView m W j) =
      tapeView (mset m i rest) W := by
  have hlt : rest.length < W := by simp [hfull] at hle; omega
  funext j
  by_cases eq : j = rest.length
  · subst eq
    simp only [↓reduceIte, tapeView, hlt, Letter.work.injEq, Prod.mk.injEq, true_and]
    funext r
    by_cases hr : r = i
    · subst hr
      simp [mset, List.getElem?_eq_none_iff.mpr (show rest.reverse.length ≤ rest.length by simp)]
    · simp [mset, hr]
  · simp only [eq, ↓reduceIte, tapeView]
    by_cases hj : j < W
    · simp only [hj, ↓reduceIte, Letter.work.injEq, Prod.mk.injEq, true_and]
      funext r
      by_cases hr : r = i
      · subst hr
        by_cases hj2 : j < rest.length
        · simp [mset, hfull, List.getElem?_append, hj2]
        · have hgt : rest.length < j := by omega
          have h1 : rest.reverse[j]? = none := List.getElem?_eq_none_iff.mpr (by simp; omega)
          have h2 : (m r).reverse[j]? = none :=
            List.getElem?_eq_none_iff.mpr (by simp [hfull]; omega)
          simp [mset, h1, h2]
      · simp [mset, hr]
    · simp [hj]

/-! ### Phase 1: Initialization -/

private def initTape {k : Nat} (inStack : Fin k) (x : Bits) (p : Nat) (j : Nat) :
    Letter (WorkCell k) :=
  if j < p then
    .work (decide (j = 0), fun i => if i = inStack then x[j]? else none)
  else
    contents (WorkCell k) x j

private theorem initHome_reach {Q : Type} {k : Nat} (P : SProgram Q k) (m : Mem k) (W j : Nat)
    (hj : j < W) :
    DReach (compileDevice P) (ssnap .initHome m W j) (j + 1) (ssnap (.ready P.initial) m W 0) := by
  induction j with
  | zero =>
      refine .step rfl ?_ .refl
      apply step_no_write (m := .stay)
      simp [compileDevice, ssnap, tapeView, hj]
  | succ j ih =>
      refine .step rfl ?_ (ih (by omega))
      apply step_no_write (m := .left)
      simp [compileDevice, ssnap, tapeView, hj]

private theorem initScan_reach {Q : Type} {k : Nat} (P : SProgram Q k) (x : Bits)
    (p rest : Nat) (hp : 1 ≤ p) (hsum : p + rest = x.length) :
    DReach (compileDevice P) ⟨.initScan, p, initTape P.inStack x p⟩ (rest + 1)
      ⟨.initHome, x.length - 1, initTape P.inStack x x.length⟩ := by
  induction rest generalizing p with
  | zero =>
      have heq : p = x.length := by omega
      subst heq
      refine .step rfl ?_ .refl
      have hblank : initTape P.inStack x x.length x.length = .blank := by
        simp [initTape, contents, List.getElem?_eq_none_iff.mpr (Nat.le_refl x.length)]
      have htr : (compileDevice P).transition .initScan (initTape P.inStack x x.length x.length) =
          (.initHome, initTape P.inStack x x.length x.length, .left) := by
        rw [hblank]; rfl
      simpa [Motion.move] using
        step_no_write (s := ⟨SControl.initScan, x.length, initTape P.inStack x x.length⟩) htr
  | succ rest ih =>
      have hlt : p < x.length := by omega
      have hsym : initTape P.inStack x p p = .bit x[p] := by
        simp [initTape, contents, List.getElem?_eq_getElem hlt]
      have htr : (compileDevice P).transition .initScan (initTape P.inStack x p p) =
          (.initScan, .work (false, mset (fun _ => none) P.inStack (some x[p])), .right) := by
        rw [hsym]; rfl
      have hstep : (compileDevice P).tape.step ⟨.initScan, p, initTape P.inStack x p⟩ false =
          ⟨.initScan, p + 1, initTape P.inStack x (p + 1)⟩ := by
        rw [step_write htr]
        simp only [Motion.move, Snapshot.mk.injEq, true_and]
        funext j
        by_cases eq : j = p
        · subst j
          have hne0 : p ≠ 0 := by omega
          simp only [↓reduceIte, initTape, Nat.lt_succ_self, hne0, decide_false,
            Letter.work.injEq, Prod.mk.injEq, true_and]
          funext r
          by_cases hr : r = P.inStack <;> simp [mset, hr, List.getElem?_eq_getElem hlt]
        · simp only [eq, ↓reduceIte, initTape]
          by_cases hj : j < p
          · have hj1 : j < p + 1 := by omega
            simp [hj, hj1]
          · have hj1 : ¬ (j < p + 1) := by omega
            simp [hj, hj1]
      rw [Nat.succ_add]
      exact .step rfl hstep (ih (p + 1) (by omega) (by omega))

private theorem initTape_eq_tapeView {k : Nat} (inStack : Fin k) (x : Bits) :
    initTape inStack x x.length = tapeView (initMem inStack x) x.length := by
  funext j
  by_cases hj : j < x.length
  · simp only [initTape, tapeView, hj, ↓reduceIte, Letter.work.injEq, Prod.mk.injEq, true_and]
    funext r
    by_cases hr : r = inStack
    · subst hr; simp [initMem, mset]
    · simp [initMem, mset, hr]
  · simp [initTape, tapeView, hj, contents, List.getElem?_eq_none_iff.mpr (show x.length ≤ j by omega)]

theorem init_phase {Q : Type} {k : Nat} (P : SProgram Q k) (x : Bits) :
    ∃ n ≤ 2 * x.length + 1,
      DReach (compileDevice P) ((compileDevice P).tape.start x) n
        (ssnap (.ready P.initial) (initMem P.inStack x) (max x.length 1) 0) := by
  cases x with
  | nil =>
      refine ⟨1, by simp, .step rfl ?_ .refl⟩
      have htr : (compileDevice P).transition .init0 (contents (WorkCell k) [] 0) =
          (.ready P.initial, .work (true, fun _ => none), .stay) := rfl
      rw [show (compileDevice P).tape.start [] = ⟨.init0, 0, contents (WorkCell k) []⟩ from rfl]
      rw [step_write htr]
      simp only [Motion.move, ssnap, Snapshot.mk.injEq, true_and]
      funext j
      cases j with
      | zero =>
          simp [tapeView, initMem, mset]
      | succ j =>
          simp [tapeView, contents]
  | cons b xs =>
      let x := b :: xs
      have hlen : 1 ≤ x.length := by simp [x]
      have hmax : max x.length 1 = x.length := Nat.max_eq_left hlen
      have htr0 : (compileDevice P).transition .init0 (contents (WorkCell k) x 0) =
          (.initScan, .work (true, mset (fun _ => none) P.inStack (some b)), .right) := rfl
      have hstep0 : (compileDevice P).tape.step ((compileDevice P).tape.start x) false =
          ⟨.initScan, 1, initTape P.inStack x 1⟩ := by
        rw [show (compileDevice P).tape.start x = ⟨.init0, 0, contents (WorkCell k) x⟩ from rfl]
        rw [step_write htr0]
        simp only [Motion.move, Snapshot.mk.injEq, true_and]
        funext j
        cases j with
        | zero =>
            simp only [↓reduceIte, initTape, Nat.zero_lt_one, decide_true, Letter.work.injEq,
              Prod.mk.injEq, true_and]
            funext r
            by_cases hr : r = P.inStack <;> simp [mset, hr, x]
        | succ j =>
            simp [initTape]
      have hscan := initScan_reach P x 1 xs.length (Nat.le_refl 1) (by simp [x]; omega)
      have hhome := initHome_reach P (initMem P.inStack x) x.length (x.length - 1) (by omega)
      rw [initTape_eq_tapeView] at hscan
      have hcomb := DReach.step rfl hstep0 (hscan.trans hhome)
      refine ⟨1 + (xs.length + 1 + (x.length - 1 + 1)), ?_, ?_⟩
      · simp [x]; omega
      · rw [hmax]
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcomb

/-! ### Phase 2: One stack instruction -/

private theorem home_reach {Q : Type} {k : Nat} (P : SProgram Q k) (m : Mem k) (W : Nat)
    (q : Q) (j : Nat) (hj : j < W) :
    DReach (compileDevice P) (ssnap (.home q) m W j) (j + 1) (ssnap (.ready q) m W 0) := by
  induction j with
  | zero =>
      refine .step rfl ?_ .refl
      apply step_no_write (m := .stay)
      simp [compileDevice, ssnap, tapeView, hj]
  | succ j ih =>
      refine .step rfl ?_ (ih (by omega))
      apply step_no_write (m := .left)
      simp [compileDevice, ssnap, tapeView, hj]

private theorem seek_reach {Q : Type} {k : Nat} (P : SProgram Q k) (m : Mem k) (W : Nat)
    (hbm : BoundedMem m W) (q : Q) (i : Fin k)
    (hcode : (∃ b nq, P.code q = .push i b nq) ∨ (∃ branch, P.code q = .pop i branch))
    (j rest : Nat) (hsum : j + rest = (m i).length) :
    DReach (compileDevice P) (ssnap (.seek q) m W j) rest (ssnap (.seek q) m W (m i).length) := by
  induction rest generalizing j with
  | zero =>
      have : j = (m i).length := by omega
      subst this; exact .refl
  | succ rest ih =>
      have hj : j < (m i).length := by omega
      have hjW : j < W := Nat.lt_of_lt_of_le hj (hbm.2 i)
      have hjrev : j < (m i).reverse.length := by simp; exact hj
      have hsome : ((m i).reverse[j]?).isSome = true := by simp [List.getElem?_eq_getElem hjrev]
      refine .step rfl ?_ (ih (j + 1) (by omega))
      apply step_no_write (m := .right)
      rcases hcode with ⟨b, nq, hc⟩ | ⟨branch, hc⟩ <;>
        simp [compileDevice, ssnap, tapeView, hjW, hc, hsome]

theorem step_phase {Q : Type} {k : Nat} (P : SProgram Q k) (q : Q) (m : Mem k) (W : Nat)
    (hbm : BoundedMem m W) (hno : P.code q ≠ .halt) :
    let (nq, m') := sstep P q m
    ∃ W' ≤ W + 1, BoundedMem m' W' ∧ ∃ n ≤ 2 * W + 3,
      DReach (compileDevice P) (ssnap (.ready q) m W 0) n (ssnap (.ready nq) m' W' 0) := by
  cases hc : P.code q with
  | halt => exact (hno hc).elim
  | goto nq =>
      simp only [sstep, hc]
      refine ⟨W, by omega, hbm, 1, by omega, .step rfl ?_ .refl⟩
      apply step_no_write (m := .stay)
      simp [compileDevice, ssnap, hc]
  | push i b nq =>
      simp only [sstep, hc]
      let W' := if (m i).length < W then W else W + 1
      have hbm' : BoundedMem (mset m i (b :: m i)) W' := by
        refine ⟨by dsimp [W']; split <;> omega, fun r => ?_⟩
        by_cases hr : r = i
        · subst hr; have := hbm.2 r; dsimp [W']; split <;> simp <;> omega
        · have := hbm.2 r; dsimp [W']; split <;> simp [mset, hr] <;> omega
      have hdisp : (compileDevice P).tape.step (ssnap (.ready q) m W 0) false =
          ssnap (.seek q) m W 0 :=
        step_no_write (m := .stay) (by simp [compileDevice, ssnap, hc])
      have hseek := seek_reach P m W hbm q i (.inl ⟨b, nq, hc⟩) 0 (m i).length (by omega)
      have hnone : (m i).reverse[(m i).length]? = none :=
        List.getElem?_eq_none_iff.mpr (by simp)
      have hwr : (compileDevice P).tape.step (ssnap (.seek q) m W (m i).length) false =
          ssnap (.home nq) (mset m i (b :: m i)) W' (m i).length := by
        have htv := tapeView_push m W hbm i b
        dsimp only at htv
        by_cases hlt : (m i).length < W
        · have htr : (compileDevice P).transition (.seek q) (tapeView m W (m i).length) =
              (.home nq, .work (decide ((m i).length = 0),
                mset (fun r => (m r).reverse[(m i).length]?) i (some b)), .stay) := by
            simp [compileDevice, tapeView, hlt, hc, hnone, putTrack]
          rw [step_write htr]
          simp only [Motion.move, ssnap, Snapshot.mk.injEq, true_and]
          simpa [W', hlt] using htv
        · have htr : (compileDevice P).transition (.seek q) (tapeView m W (m i).length) =
              (.home nq, .work (false, mset (fun _ => none) i (some b)), .stay) := by
            simp [compileDevice, tapeView, hlt, hc]
          rw [step_write htr]
          simp only [Motion.move, ssnap, Snapshot.mk.injEq, true_and]
          simpa [W', hlt] using htv
      have hltW' : (m i).length < W' := by
        have := hbm.2 i; dsimp [W']; split <;> omega
      have hhome := home_reach P (mset m i (b :: m i)) W' nq (m i).length hltW'
      have hall := (DReach.step rfl hdisp hseek).trans (DReach.step rfl hwr hhome)
      refine ⟨W', by dsimp [W']; split <;> omega, hbm', _, ?_, hall⟩
      have := hbm.2 i; omega
  | pop i branch =>
      simp only [sstep, hc]
      have hdisp : (compileDevice P).tape.step (ssnap (.ready q) m W 0) false =
          ssnap (.seek q) m W 0 :=
        step_no_write (m := .stay) (by simp [compileDevice, ssnap, hc])
      cases hmi : m i with
      | nil =>
          have hself := mset_self_eq m i hmi
          simp only [List.head?_nil, List.tail_nil, hself]
          have hW0 : 0 < W := hbm.1
          have hseek0 : (compileDevice P).tape.step (ssnap (.seek q) m W 0) false =
              ssnap (.home (branch none)) m W 0 := by
            apply step_no_write (m := .stay)
            simp [compileDevice, ssnap, tapeView, hW0, hc, hmi]
          have hhome := home_reach P m W (branch none) 0 hbm.1
          have hall := DReach.step rfl hdisp (DReach.step rfl hseek0 hhome)
          exact ⟨W, by omega, hbm, _, by omega, hall⟩
      | cons v rest =>
          simp only [List.head?_cons, List.tail_cons]
          have hbm' : BoundedMem (mset m i rest) W := by
            refine ⟨hbm.1, fun r => ?_⟩
            by_cases hr : r = i
            · subst hr; have := hbm.2 r; simp [hmi] at this; simp [mset]; omega
            · simp [mset, hr, hbm.2 r]
          have hseek := seek_reach P m W hbm q i (.inr ⟨branch, hc⟩) 0 (m i).length (by omega)
          have hleft : (compileDevice P).tape.step (ssnap (.seek q) m W (m i).length) false =
              ssnap (.erase q) m W rest.length := by
            have htr : (compileDevice P).transition (.seek q) (tapeView m W (m i).length) =
                (.erase q, tapeView m W (m i).length, .left) := by
              by_cases hlt : (m i).length < W
              · have hnone : (m i).reverse[(m i).length]? = none :=
                  List.getElem?_eq_none_iff.mpr (by simp)
                have hne0 : (m i).length ≠ 0 := by simp [hmi]
                simp [compileDevice, tapeView, hlt, hc, hnone, hne0]
              · simp [compileDevice, tapeView, hlt, hc]
            have hstep := step_no_write (s := ssnap (.seek q) m W (m i).length) htr
            simpa [ssnap, Motion.move, hmi] using hstep
          have hltW : rest.length < W := by have := hbm.2 i; simp [hmi] at this; omega
          have hsee : (m i).reverse[rest.length]? = some v := by
            simp [hmi, List.getElem?_append]
          have herase : (compileDevice P).tape.step (ssnap (.erase q) m W rest.length) false =
              ssnap (.home (branch (some v))) (mset m i rest) W rest.length := by
            have htr : (compileDevice P).transition (.erase q) (tapeView m W rest.length) =
                (.home (branch (some v)),
                  .work (decide (rest.length = 0), mset (fun r => (m r).reverse[rest.length]?) i none),
                  .stay) := by
              simp [compileDevice, tapeView, hltW, hc, hsee, putTrack]
            rw [step_write htr]
            simp only [Motion.move, ssnap, Snapshot.mk.injEq, true_and]
            exact tapeView_pop m W i v rest hmi (hbm.2 i)
          have hhome := home_reach P (mset m i rest) W (branch (some v)) rest.length hltW
          have hall := (DReach.step rfl hdisp hseek).trans
            (DReach.step rfl hleft (DReach.step rfl herase hhome))
          refine ⟨W, by omega, hbm', _, ?_, hall⟩
          have h1 := hbm.2 i
          have h2 : (m i).length = rest.length + 1 := by simp [hmi]
          omega

theorem run_phase {Q : Type} {k : Nat} (P : SProgram Q k) {q : Q} {m final : Mem k} {s : Nat}
    (r : SRuns P q m s final) (W : Nat) (hbm : BoundedMem m W) :
    ∃ W' ≤ W + s, BoundedMem final W' ∧ ∃ n ≤ s * (2 * (W + s) + 3) + 1,
      DReach (compileDevice P) (ssnap (.ready q) m W 0) n (ssnap .flushRight final W' 0) := by
  induction r generalizing W with
  | @done q m hc =>
      refine ⟨W, by omega, hbm, 1, by omega, .step rfl ?_ .refl⟩
      apply step_no_write (m := .stay)
      simp [compileDevice, ssnap, hc]
  | @more q m s final hno htail ih =>
      obtain ⟨W1, hW1, hbm1, n1, hn1, hr1⟩ := step_phase P q m W hbm hno
      obtain ⟨W2, hW2, hbm2, n2, hn2, hr2⟩ := ih W1 hbm1
      refine ⟨W2, by omega, hbm2, n1 + n2, ?_, hr1.trans hr2⟩
      have h1 : n1 ≤ 2 * (W + (s + 1)) + 3 := by omega
      have h2 : s * (2 * (W1 + s) + 3) ≤ s * (2 * (W + (s + 1)) + 3) :=
        Nat.mul_le_mul_left s (by omega)
      rw [Nat.succ_mul]
      omega

/-! ### Phase 3: Flush output stack cleanly to tape and return head to 0 -/

private def flushTape {k : Nat} (outStack : Fin k) (m : Mem k) (W p : Nat) (j : Nat) :
    Letter (WorkCell k) :=
  if j < p then tapeView m W j
  else contents (WorkCell k) (m outStack).reverse j

private theorem flushRight_reach {Q : Type} {k : Nat} (P : SProgram Q k) (m : Mem k) (W : Nat)
    (j rest : Nat) (hsum : j + rest = W) :
    DReach (compileDevice P) (ssnap .flushRight m W j) (rest + 1)
      (ssnap .flushLeft m W (W - 1)) := by
  induction rest generalizing j with
  | zero =>
      have hjW : j = W := by omega
      subst j
      refine .step rfl ?_ .refl
      have htr : (compileDevice P).transition .flushRight (tapeView m W W) =
          (.flushLeft, tapeView m W W, .left) := by
        simp [compileDevice, tapeView]
      simpa [ssnap, Motion.move] using step_no_write (s := ssnap .flushRight m W W) htr
  | succ rest ih =>
      have hj : j < W := by omega
      rw [Nat.succ_add]
      refine .step rfl ?_ (ih (j + 1) (by omega))
      apply step_no_write (m := .right)
      simp [compileDevice, ssnap, tapeView, hj]

private theorem flushLeft_reach {Q : Type} {k : Nat} (P : SProgram Q k) (m : Mem k) (W : Nat)
    (j : Nat) (hj : j < W) :
    DReach (compileDevice P) ⟨.flushLeft, j, flushTape P.outStack m W (j + 1)⟩ (j + 1)
      ⟨.halted, 0, contents (WorkCell k) (m P.outStack).reverse⟩ := by
  induction j with
  | zero =>
      refine .step rfl ?_ .refl
      have hsym : flushTape P.outStack m W 1 0 =
          .work (true, fun r => (m r).reverse[0]?) := by
        simp [flushTape, tapeView, hj]
      have htr : (compileDevice P).transition .flushLeft (flushTape P.outStack m W 1 0) =
          (.halted, contents (WorkCell k) (m P.outStack).reverse 0, .stay) := by
        rw [hsym]
        simp [compileDevice, contents]
        cases (m P.outStack).reverse[0]? <;> rfl
      rw [step_write htr]
      simp only [Motion.move, Snapshot.mk.injEq, true_and]
      funext r
      cases r with
      | zero => simp
      | succ r => simp [flushTape]
  | succ j ih =>
      have hsym : flushTape P.outStack m W (j + 2) (j + 1) =
          .work (false, fun r => (m r).reverse[j + 1]?) := by
        simp [flushTape, tapeView, hj]
      have htr : (compileDevice P).transition .flushLeft (flushTape P.outStack m W (j + 2) (j + 1)) =
          (.flushLeft, contents (WorkCell k) (m P.outStack).reverse (j + 1), .left) := by
        rw [hsym]
        simp [compileDevice, contents]
        cases (m P.outStack).reverse[j + 1]? <;> rfl
      have hstep : (compileDevice P).tape.step
            ⟨.flushLeft, j + 1, flushTape P.outStack m W (j + 2)⟩ false =
          ⟨.flushLeft, j, flushTape P.outStack m W (j + 1)⟩ := by
        rw [step_write htr]
        simp only [Motion.move, Nat.add_sub_cancel, Snapshot.mk.injEq, true_and]
        funext r
        by_cases eq : r = j + 1
        · subst eq; simp [flushTape]
        · simp only [eq, ↓reduceIte, flushTape]
          by_cases hr : r < j + 1
          · have hr2 : r < j + 2 := by omega
            simp [hr, hr2]
          · have hr2 : ¬ (r < j + 2) := by omega
            simp [hr, hr2]
      exact .step rfl hstep (ih (by omega))

theorem flush_phase {Q : Type} {k : Nat} (P : SProgram Q k) (m : Mem k) (W : Nat)
    (hbm : BoundedMem m W) :
    DReach (compileDevice P) (ssnap .flushRight m W 0) (2 * W + 1)
      ⟨.halted, 0, contents (WorkCell k) (m P.outStack).reverse⟩ := by
  have hW1 : 1 ≤ W := hbm.1
  have h1 := flushRight_reach P m W 0 W (by omega)
  have h2 := flushLeft_reach P m W (W - 1) (by omega)
  have hW : W - 1 + 1 = W := by omega
  have hft : flushTape P.outStack m W W = tapeView m W := by
    funext j
    by_cases hj : j < W
    · simp [flushTape, hj]
    · have hnone : (m P.outStack).reverse[j]? = none :=
        List.getElem?_eq_none_iff.mpr (by simp; have := hbm.2 P.outStack; omega)
      simp [flushTape, tapeView, hj, contents, hnone]
  rw [hW, hft] at h2
  have hcomb := h1.trans h2
  have hsteps : W + 1 + W = 2 * W + 1 := by omega
  simpa [ssnap, hsteps] using hcomb

/-! ### Complete `SProgram` → `Transduction` compilation -/

def stackClock (p : Polynomial) : Polynomial :=
  let s := p
  let n := Polynomial.input
  -- (2*n + 1) + (s * (2*(n + 1 + s) + 3) + 1) + (2*(n + 1 + s) + 1)
  -- = 2*s*s + 2*s*n + 7*s + 4*n + 5
  .add (.mul (.constant 2) (.mul s s))
    (.add (.mul (.constant 2) (.mul s n))
      (.add (.mul (.constant 7) s)
        (.add (.mul (.constant 4) n) (.constant 5))))

@[simp] theorem stackClock_eval (p : Polynomial) (n : Nat) :
    (stackClock p).eval n =
      2 * (p.eval n * p.eval n) + (2 * (p.eval n * n) + (7 * p.eval n + (4 * n + 5))) := by
  simp [stackClock, Polynomial.eval]

theorem SProgram.compile_halts {Q : Type} {k : Nat} (P : SProgram Q k) (x : Bits)
    {s : Nat} {finalMem : Mem k}
    (hrun : SRuns P P.initial (initMem P.inStack x) s finalMem) :
    ∃ n ≤ 2 * (s * s) + (2 * (s * x.length) + (7 * s + (4 * x.length + 5))),
      ∃ final, Stops (compileDevice P) ((compileDevice P).tape.start x) n final ∧
        Clean final (finalMem P.outStack).reverse := by
  let W0 := max x.length 1
  have hbm0 : BoundedMem (initMem P.inStack x) W0 := by
    refine ⟨by omega, fun i => ?_⟩
    by_cases hi : i = P.inStack
    · subst hi; simp [W0]; omega
    · simp [hi]
  obtain ⟨n1, hn1, hr1⟩ := init_phase P x
  obtain ⟨W1, hW1, hbm1, n2, hn2, hr2⟩ := run_phase P hrun W0 hbm0
  have hr3 := flush_phase P finalMem W1 hbm1
  have hall := (hr1.trans hr2).trans hr3
  refine ⟨n1 + n2 + (2 * W1 + 1), ?_, ⟨.halted, 0, contents (WorkCell k) (finalMem P.outStack).reverse⟩,
    hall.toStops rfl, ⟨rfl, rfl⟩⟩
  have hW0le : W0 ≤ x.length + 1 := by omega
  have hmul : s * (2 * (W0 + s) + 3) ≤ s * (2 * (x.length + 1 + s) + 3) :=
    Nat.mul_le_mul_left s (by omega)
  have hexp : s * (2 * (x.length + 1 + s) + 3) = 2 * (s * s) + 2 * (s * x.length) + 5 * s := by
    have : 2 * (x.length + 1 + s) + 3 = 2 * s + 2 * x.length + 5 := by omega
    rw [this, Nat.mul_add, Nat.mul_add]
    have h1 : s * (2 * s) = 2 * (s * s) := by
      rw [Nat.mul_left_comm]
    have h2 : s * (2 * x.length) = 2 * (s * x.length) := by
      rw [Nat.mul_left_comm]
    rw [h1, h2, Nat.mul_comm s 5]
  omega

def SProgram.toTransduction {Q : Type} {k : Nat} (qs : Listing Q) (P : SProgram Q k)
    (f : Bits → Bits) (clock : Polynomial)
    (hspec : ∀ x, ∃ s ≤ clock.eval x.length, ∃ m,
      SRuns P P.initial (initMem P.inStack x) s m ∧ (m P.outStack).reverse = f x) :
    Transduction f where
  Q := SControl Q
  Γ := WorkCell k
  states := sControlListing qs
  alphabet := workCellListing k
  device := compileDevice P
  clock := stackClock clock
  total x := by
    obtain ⟨s, hs, m, hrun, hout⟩ := hspec x
    obtain ⟨n, hn, final, hstops, hclean⟩ := P.compile_halts x hrun
    refine ⟨n, ?_, final, hstops, hout ▸ hclean⟩
    rw [stackClock_eval]
    have hss : s * s ≤ clock.eval x.length * clock.eval x.length := Nat.mul_le_mul hs hs
    have hsn : s * x.length ≤ clock.eval x.length * x.length := Nat.mul_le_mul_right x.length hs
    omega

/-! ## Structured deterministic routine DSL (`DRoutine`) -/

inductive DAction (k : Nat) (X : Type)
  | send (x : X)
  | push (i : Fin k) (b : Bool) (x : X)
  | pop (i : Fin k) (next : Option Bool → X)

def DAction.map {k : Nat} (f : X → Y) : DAction k X → DAction k Y
  | .send x => .send (f x)
  | .push i b x => .push i b (f x)
  | .pop i g => .pop i (fun ob => f (g ob))

def DAction.exec {k : Nat} : DAction k X → Mem k → X × Mem k
  | .send x, m => (x, m)
  | .push i b x, m => (x, mset m i (b :: m i))
  | .pop i g, m => (g (m i).head?, mset m i (m i).tail)

@[simp] theorem DAction.map_exec {k : Nat} (f : X → Y) (a : DAction k X) (m : Mem k) :
    (a.map f).exec m = (f (a.exec m).1, (a.exec m).2) := by
  cases a <;> rfl

structure DRoutine (k : Nat) (R : Type) where
  S : Type
  states : Listing S
  init : S
  op : S → DAction k (S ⊕ R)

namespace DRoutine

inductive Runs {k : Nat} (P : DRoutine k R) : P.S → Mem k → Nat → R → Mem k → Prop
  | done {q m out m'} : (P.op q).exec m = (.inr out, m') → Runs P q m 1 out m'
  | more {q m p mid t out m'} : (P.op q).exec m = (.inl p, mid) →
      Runs P p mid t out m' → Runs P q m (t + 1) out m'

abbrev Run {k : Nat} (P : DRoutine k R) := Runs P P.init

def Within {k : Nat} (P : DRoutine k R) (m : Mem k) (bound : Nat) (out : R) (m' : Mem k) : Prop :=
  ∃ t ≤ bound, P.Run m t out m'

theorem Within.mono {k : Nat} {P : DRoutine k R} {m m' : Mem k} {a b : Nat} {out : R}
    (h : P.Within m a out m') (le : a ≤ b) : P.Within m b out m' := by
  obtain ⟨t, ht, hr⟩ := h
  exact ⟨t, Nat.le_trans ht le, hr⟩

def atom {k : Nat} (a : DAction k R) : DRoutine k R :=
  ⟨Unit, Listed.listing, (), fun _ => a.map Sum.inr⟩

def pure {k : Nat} (x : R) : DRoutine k R := atom (.send x)
def push {k : Nat} (i : Fin k) (b : Bool) : DRoutine k Unit := atom (.push i b ())
def pop {k : Nat} (i : Fin k) : DRoutine k (Option Bool) := atom (.pop i id)

theorem within_pure {k : Nat} (x : R) (m : Mem k) : (pure (k := k) x).Within m 1 x m :=
  ⟨1, Nat.le_refl 1, .done rfl⟩

theorem within_push {k : Nat} (i : Fin k) (b : Bool) (m : Mem k) :
    (push i b).Within m 1 () (mset m i (b :: m i)) :=
  ⟨1, Nat.le_refl 1, .done rfl⟩

theorem within_pop {k : Nat} (i : Fin k) (m : Mem k) :
    (pop i).Within m 1 (m i).head? (mset m i (m i).tail) :=
  ⟨1, Nat.le_refl 1, .done rfl⟩

private def routeBind {k : Nat} {P : DRoutine k A} (f : A → DRoutine k B) :
    P.S ⊕ A → (P.S ⊕ (Σ a, (f a).S)) ⊕ B
  | .inl s => .inl (.inl s)
  | .inr a => .inl (.inr ⟨a, (f a).init⟩)

private def routeSub {k : Nat} {P : DRoutine k A} {f : A → DRoutine k B} (a : A) :
    (f a).S ⊕ B → (P.S ⊕ (Σ a, (f a).S)) ⊕ B
  | .inl s => .inl (.inr ⟨a, s⟩)
  | .inr b => .inr b

def bind {k : Nat} [Listed A] (P : DRoutine k A) (f : A → DRoutine k B) : DRoutine k B where
  S := P.S ⊕ (Σ a, (f a).S)
  states := listSum P.states (listSigma Listed.listing fun a => (f a).states)
  init := .inl P.init
  op
    | .inl s => (P.op s).map (routeBind f)
    | .inr ⟨a, s⟩ => ((f a).op s).map (routeSub a)

def seq {k : Nat} (P : DRoutine k Unit) (Q : DRoutine k B) : DRoutine k B :=
  bind P (fun _ => Q)

private theorem sub_runs {k : Nat} [Listed A] (P : DRoutine k A) (f : A → DRoutine k B)
    (a : A) {s : (f a).S} {m last : Mem k} {t : Nat} {b : B}
    (h : (f a).Runs s m t b last) : (bind P f).Runs (.inr ⟨a, s⟩) m t b last := by
  induction h with
  | done h1 => exact .done (by simp [bind, h1, routeSub])
  | more h1 _ ih => exact .more (by simp [bind, h1, routeSub]) ih

private theorem bind_runs {k : Nat} [Listed A] (P : DRoutine k A) (f : A → DRoutine k B)
    {s : P.S} {m mid last : Mem k} {t u : Nat} {a : A} {b : B}
    (h1 : P.Runs s m t a mid) (h2 : (f a).Run mid u b last) :
    (bind P f).Runs (.inl s) m (t + u) b last := by
  induction h1 with
  | done hd =>
      rw [Nat.add_comm 1 u]
      exact .more (by simp [bind, hd, routeBind]) (sub_runs P f _ h2)
  | more hm _ ih =>
      rw [Nat.add_right_comm]
      exact .more (by simp [bind, hm, routeBind]) (ih h2)

theorem Within.bind {k : Nat} [Listed A] {P : DRoutine k A} {f : A → DRoutine k B}
    {m mid last : Mem k} {t u : Nat} {a : A} {b : B}
    (h1 : P.Within m t a mid) (h2 : (f a).Within mid u b last) :
    (DRoutine.bind P f).Within m (t + u) b last := by
  obtain ⟨t1, ht1, hr1⟩ := h1
  obtain ⟨t2, ht2, hr2⟩ := h2
  exact ⟨t1 + t2, Nat.add_le_add ht1 ht2, bind_runs P f hr1 hr2⟩

theorem Within.seq {k : Nat} {P : DRoutine k Unit} {Q : DRoutine k B}
    {m mid last : Mem k} {t u : Nat} {b : B}
    (h1 : P.Within m t () mid) (h2 : Q.Within mid u b last) :
    (DRoutine.seq P Q).Within m (t + u) b last :=
  h1.bind h2

/-- Finite-state loop without extra states or overhead steps:
runs `body`; `none` repeats from `body.init`, `some r` exits returning `r`. -/
def loop {k : Nat} (body : DRoutine k (Option R)) : DRoutine k R where
  S := body.S
  states := body.states
  init := body.init
  op s := (body.op s).map fun
    | .inl s' => .inl s'
    | .inr none => .inl body.init
    | .inr (some r) => .inr r

private theorem loop_runs_done {k : Nat} (body : DRoutine k (Option R))
    {s : body.S} {m last : Mem k} {t : Nat} {r : R}
    (h : body.Runs s m t (some r) last) : (loop body).Runs s m t r last := by
  generalize ho : some r = o at h
  induction h with
  | done hd => subst ho; exact .done (by simp [loop, hd])
  | more hm _ ih => exact .more (by simp [loop, hm]) (ih ho)

private theorem loop_runs_more {k : Nat} (body : DRoutine k (Option R))
    {s : body.S} {m mid last : Mem k} {t u : Nat} {r : R}
    (h1 : body.Runs s m t none mid) (h2 : (loop body).Run mid u r last) :
    (loop body).Runs s m (t + u) r last := by
  generalize ho : (none : Option R) = o at h1
  induction h1 with
  | done hd =>
      subst ho
      rw [Nat.add_comm 1 u]
      exact .more (by simp [loop, hd]) h2
  | more hm _ ih =>
      rw [Nat.add_right_comm]
      exact .more (by simp [loop, hm]) (ih h2 ho)

theorem Within.loop_done {k : Nat} {body : DRoutine k (Option R)}
    {m last : Mem k} {t : Nat} {r : R}
    (h : body.Within m t (some r) last) : (loop body).Within m t r last := by
  obtain ⟨t1, ht1, hr1⟩ := h
  exact ⟨t1, ht1, loop_runs_done body hr1⟩

theorem Within.loop_more {k : Nat} {body : DRoutine k (Option R)}
    {m mid last : Mem k} {t u : Nat} {r : R}
    (h1 : body.Within m t none mid) (h2 : (loop body).Within mid u r last) :
    (loop body).Within m (t + u) r last := by
  obtain ⟨t1, ht1, hr1⟩ := h1
  obtain ⟨t2, ht2, hr2⟩ := h2
  exact ⟨t1 + t2, Nat.add_le_add ht1 ht2, loop_runs_more body hr1 hr2⟩

/-- Compile a `DRoutine k Unit` directly to an `SProgram (Option P.S) k`. -/
def toSProgram {k : Nat} (P : DRoutine k Unit) (inStack outStack : Fin k) :
    SProgram (Option P.S) k where
  initial := some P.init
  inStack := inStack
  outStack := outStack
  code
    | none => .halt
    | some q =>
        match P.op q with
        | .send (.inl q') => .goto (some q')
        | .send (.inr _) => .goto none
        | .push i b (.inl q') => .push i b (some q')
        | .push i b (.inr _) => .push i b none
        | .pop i g => .pop i fun ob =>
            match g ob with
            | .inl q' => some q'
            | .inr _ => none

theorem runs_toSProgram {k : Nat} (P : DRoutine k Unit) (inStack outStack : Fin k)
    {q : P.S} {m final : Mem k} {t : Nat}
    (h : P.Runs q m t () final) :
    SRuns (P.toSProgram inStack outStack) (some q) m t final := by
  generalize ho : () = o at h
  induction h with
  | @done q m out m' hd =>
      refine .more (by cases P.op q <;> simp [toSProgram] <;> split <;> simp) ?_
      have hst : sstep (P.toSProgram inStack outStack) (some q) m = (none, m') := by
        cases hop : P.op q with
        | send x =>
            rw [hop] at hd; cases x <;> simp [DAction.exec] at hd
            rcases hd with ⟨_, rfl⟩
            simp [sstep, toSProgram, hop]
        | push i b x =>
            rw [hop] at hd; cases x <;> simp [DAction.exec] at hd
            rcases hd with ⟨_, rfl⟩
            simp [sstep, toSProgram, hop]
        | pop i g =>
            rw [hop] at hd; simp [DAction.exec] at hd
            rcases hd with ⟨hg, rfl⟩
            simp [sstep, toSProgram, hop, hg]
      rw [hst]
      exact .done rfl
  | @more q m p mid t out m' hm _ ih =>
      refine .more (by cases P.op q <;> simp [toSProgram] <;> split <;> simp) ?_
      have hst : sstep (P.toSProgram inStack outStack) (some q) m = (some p, mid) := by
        cases hop : P.op q with
        | send x =>
            rw [hop] at hm; cases x <;> simp [DAction.exec] at hm
            rcases hm with ⟨rfl, rfl⟩
            simp [sstep, toSProgram, hop]
        | push i b x =>
            rw [hop] at hm; cases x <;> simp [DAction.exec] at hm
            rcases hm with ⟨rfl, rfl⟩
            simp [sstep, toSProgram, hop]
        | pop i g =>
            rw [hop] at hm; simp [DAction.exec] at hm
            rcases hm with ⟨hg, rfl⟩
            simp [sstep, toSProgram, hop, hg]
      rw [hst]
      exact ih ho

def toTransduction {k : Nat} (P : DRoutine k Unit) (inStack outStack : Fin k)
    (f : Bits → Bits) (clock : Polynomial)
    (hspec : ∀ x, ∃ m, P.Within (initMem inStack x) (clock.eval x.length) () m ∧
      (m outStack).reverse = f x) :
    Transduction f :=
  (P.toSProgram inStack outStack).toTransduction (Listing.option P.states) f clock (fun x => by
    obtain ⟨m, ⟨s, hs, hr⟩, hout⟩ := hspec x
    exact ⟨s, hs, m, runs_toSProgram P inStack outStack hr, hout⟩)

/-! ## Reusable structured combinators and stack primitives -/

def forList {k : Nat} : List A → (A → DRoutine k Unit) → DRoutine k Unit
  | [], _ => pure ()
  | x :: xs, f => seq (f x) (forList xs f)

def repeatN {k : Nat} : Nat → DRoutine k Unit → DRoutine k Unit
  | 0, _ => pure ()
  | n + 1, p => seq p (repeatN n p)

def pushN {k : Nat} (s : Fin k) (n : Nat) (b : Bool) : DRoutine k Unit :=
  repeatN n (push s b)

private theorem rep_append_cons (n : Nat) (b : Bool) (xs : List Bool) :
    List.replicate n b ++ b :: xs = List.replicate (n + 1) b ++ xs := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ, List.cons_append] at ih ⊢
      rw [ih]

theorem within_pushN {k : Nat} (s : Fin k) (n : Nat) (b : Bool) (m : Mem k) :
    (pushN s n b).Within m (n + 1) () (mset m s (List.replicate n b ++ m s)) := by
  induction n generalizing m with
  | zero =>
      have hset := mset_self_eq m s rfl
      simpa [pushN, repeatN, hset] using within_pure () m
  | succ n ih =>
      have h1 := within_push s b m
      have h2 := ih (mset m s (b :: m s))
      have hcomb := h1.seq h2
      have hcomb' : (pushN s (n + 1) b).Within m (1 + (n + 1)) ()
          (mset m s (List.replicate (n + 1) b ++ m s)) := by
        simpa [pushN, repeatN, mset_mset_same, rep_append_cons] using hcomb
      exact hcomb'.mono (by omega)

theorem within_pop_nil {k : Nat} (i : Fin k) {m : Mem k} (h : m i = []) :
    (pop i).Within m 1 none m := by
  have hp := within_pop i m
  have hs := mset_self_eq m i h
  rw [h] at hp
  simpa [hs] using hp

theorem within_pop_cons {k : Nat} (i : Fin k) {m : Mem k} {b : Bool} {bs : List Bool}
    (h : m i = b :: bs) :
    (pop i).Within m 1 (some b) (mset m i bs) := by
  have hp := within_pop i m
  rw [h] at hp
  exact hp

/-- Pop all elements of `s` until empty, running `body b` on each popped bit. -/
def whileSome {k : Nat} (s : Fin k) (body : Bool → DRoutine k Unit) : DRoutine k Unit :=
  loop (bind (pop s) fun
    | none => pure (some ())
    | some b => seq (body b) (pure none))

/-- Pop `s` while `some true`, running `body` on each `true`; stops on `some false` or `none`. -/
def whileTrue {k : Nat} (s : Fin k) (body : DRoutine k Unit) : DRoutine k Unit :=
  loop (bind (pop s) fun
    | some true => seq body (pure none)
    | _ => pure (some ()))

/-- Empty stack `s`. -/
def clearStack {k : Nat} (s : Fin k) : DRoutine k Unit :=
  whileSome s (fun _ => pure ())

theorem within_clearStack {k : Nat} (s : Fin k) (m : Mem k) :
    (clearStack s).Within m (3 * (m s).length + 2) () (mset m s []) := by
  generalize hxs : m s = xs
  induction xs generalizing m with
  | nil =>
      let f : Option Bool → DRoutine k (Option Unit) := fun
        | none => pure (some ())
        | some _ => seq (pure ()) (pure none)
      have h1 : (bind (pop s) f).Within m 2 (some ()) m :=
        Within.bind (f := f) (within_pop_nil s hxs) (within_pure (some ()) m)
      have hself := mset_self_eq m s hxs
      simpa [clearStack, whileSome, f, hself] using Within.loop_done h1
  | cons b bs ih =>
      let f : Option Bool → DRoutine k (Option Unit) := fun
        | none => pure (some ())
        | some _ => seq (pure ()) (pure none)
      have h1 : (bind (pop s) f).Within m 3 none (mset m s bs) :=
        Within.bind (f := f) (within_pop_cons s hxs) ((within_pure () _).seq (within_pure none _))
      have h2 := ih (mset m s bs) (by simp)
      have hcomb := Within.loop_more h1 h2
      simpa [clearStack, whileSome, f, mset_mset_same, Nat.mul_succ, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using hcomb.mono (by omega)

/-- Pop every element from `src` and push it onto `dst` (reversing `src` onto `dst`). -/
def moveAll {k : Nat} (src dst : Fin k) : DRoutine k Unit :=
  whileSome src (fun b => push dst b)

theorem within_moveAll {k : Nat} {src dst : Fin k} (hne : src ≠ dst) (m : Mem k) :
    (moveAll src dst).Within m (3 * (m src).length + 2) ()
      (mset (mset m src []) dst ((m src).reverse ++ m dst)) := by
  generalize hxs : m src = xs
  induction xs generalizing m with
  | nil =>
      let f : Option Bool → DRoutine k (Option Unit) := fun
        | none => pure (some ())
        | some b => seq (push dst b) (pure none)
      have h1 : (bind (pop src) f).Within m 2 (some ()) m :=
        Within.bind (f := f) (within_pop_nil src hxs) (within_pure (some ()) m)
      have hself1 := mset_self_eq m src hxs
      have hself2 := mset_self_eq m dst rfl
      simpa [moveAll, whileSome, f, hself1, hself2] using Within.loop_done h1
  | cons b bs ih =>
      let f : Option Bool → DRoutine k (Option Unit) := fun
        | none => pure (some ())
        | some b => seq (push dst b) (pure none)
      let m1 := mset m src bs
      let m2 := mset m1 dst (b :: m1 dst)
      have h1 : (bind (pop src) f).Within m 3 none m2 :=
        Within.bind (f := f) (within_pop_cons src hxs) ((within_push dst b m1).seq (within_pure none m2))
      have hsrc2 : m2 src = bs := by simp [m2, m1, hne]
      have h2 := ih m2 hsrc2
      have hcomb := Within.loop_more h1 h2
      have hmem : mset (mset m2 src []) dst (bs.reverse ++ m2 dst) =
          mset (mset m src []) dst ((b :: bs).reverse ++ m dst) := by
        funext r
        by_cases h1r : r = dst
        · subst h1r
          simp [m2, m1, hne, hne.symm, List.append_assoc]
        · by_cases h2r : r = src
          · subst h2r; simp [m2, m1, hne, h1r]
          · simp [m2, m1, h1r, h2r]
      rw [hmem] at hcomb
      exact hcomb.mono (by simp; omega)

/-- Copy `src` onto `dst` in the same top-to-bottom order (prepending `m src` to `m dst`),
preserving `src` and using empty `tmp`. -/
def copyAll {k : Nat} (src dst tmp : Fin k) : DRoutine k Unit :=
  seq (moveAll src tmp)
    (whileSome tmp (fun b => seq (push src b) (push dst b)))

theorem within_copyAll {k : Nat} {src dst tmp : Fin k}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (m : Mem k) (htmp : m tmp = []) :
    (copyAll src dst tmp).Within m (7 * (m src).length + 4) ()
      (mset m dst (m src ++ m dst)) := by
  have h1 := within_moveAll hst m
  rw [htmp, List.append_nil] at h1
  let m1 := mset (mset m src []) tmp (m src).reverse
  let f : Option Bool → DRoutine k (Option Unit) := fun
    | none => pure (some ())
    | some b => seq (seq (push src b) (push dst b)) (pure none)
  have hloop : ∀ (xs : List Bool) (cur : Mem k), cur tmp = xs →
      (loop (bind (pop tmp) f)).Within cur (4 * xs.length + 2) ()
        (mset (mset (mset cur tmp []) src (xs.reverse ++ cur src)) dst (xs.reverse ++ cur dst)) := by
    intro xs
    induction xs with
    | nil =>
        intro cur hcur
        have hstep : (bind (pop tmp) f).Within cur 2 (some ()) cur :=
          Within.bind (f := f) (within_pop_nil tmp hcur) (within_pure (some ()) cur)
        have hmem : mset (mset (mset cur tmp []) src (([] : List Bool).reverse ++ cur src))
            dst (([] : List Bool).reverse ++ cur dst) = cur := by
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
        let c3 := mset c2 dst (b :: c2 dst)
        have hstep : (bind (pop tmp) f).Within cur 4 none c3 :=
          Within.bind (f := f) (within_pop_cons tmp hcur)
            (((within_push src b c1).seq (within_push dst b c2)).seq (within_pure none c3))
        have hc3 : c3 tmp = bs := by simp [c3, c2, c1, hdt.symm, hst.symm]
        have hrec := ih c3 hc3
        have hcomb := Within.loop_more hstep hrec
        have hmem : mset (mset (mset c3 tmp []) src (bs.reverse ++ c3 src)) dst (bs.reverse ++ c3 dst) =
            mset (mset (mset cur tmp []) src ((b :: bs).reverse ++ cur src)) dst ((b :: bs).reverse ++ cur dst) := by
          funext r
          by_cases hr1 : r = dst
          · subst hr1; simp [c3, c2, c1, hdt, hsd.symm, List.append_assoc]
          · by_cases hr2 : r = src
            · subst hr2; simp [c3, c2, c1, hr1, hst, hsd, List.append_assoc]
            · by_cases hr3 : r = tmp
              · subst hr3; simp [c3, c2, c1, hr1, hr2]
              · simp [c3, c2, c1, hr1, hr2, hr3]
        rw [hmem] at hcomb
        exact hcomb.mono (by simp; omega)
  have h2 := hloop (m src).reverse m1 (by simp [m1])
  have hfin : mset (mset (mset m1 tmp []) src ((m src).reverse.reverse ++ m1 src))
      dst ((m src).reverse.reverse ++ m1 dst) = mset m dst (m src ++ m dst) := by
    funext r
    by_cases hr1 : r = dst
    · subst hr1; simp [m1, hdt, hsd.symm]
    · by_cases hr2 : r = src
      · subst hr2; simp [m1, hr1, hsd, hst]
      · by_cases hr3 : r = tmp
        · subst hr3; simp [m1, hr1, hr2, hdt, hst, htmp]
        · simp [m1, hr1, hr2, hr3]
  rw [hfin] at h2
  have hcomb := h1.seq h2
  refine hcomb.mono ?_
  simp; omega

/-- Compare the lengths of two stacks `s1` and `s2`, preserving both stacks and
using empty `tmp1`, `tmp2`. -/
def eqLen {k : Nat} (s1 s2 tmp1 tmp2 : Fin k) : DRoutine k Bool :=
  bind
    (loop (bind (pop s1) fun
      | none => bind (pop s2) fun
          | none => pure (some true)
          | some b2 => seq (push s2 b2) (pure (some false))
      | some b1 => bind (pop s2) fun
          | none => seq (push s1 b1) (pure (some false))
          | some b2 => seq (push tmp1 b1) (seq (push tmp2 b2) (pure none))))
    fun res => seq (moveAll tmp1 s1) (seq (moveAll tmp2 s2) (pure res))

theorem within_eqLen {k : Nat} {s1 s2 tmp1 tmp2 : Fin k}
    (h12 : s1 ≠ s2) (h1t1 : s1 ≠ tmp1) (h1t2 : s1 ≠ tmp2)
    (h2t1 : s2 ≠ tmp1) (h2t2 : s2 ≠ tmp2) (ht12 : tmp1 ≠ tmp2)
    (m : Mem k) (ht1 : m tmp1 = []) (ht2 : m tmp2 = []) :
    (eqLen s1 s2 tmp1 tmp2).Within m (11 * (m s1).length + 11) (decide ((m s1).length = (m s2).length)) m := by
  let f1 : Option Bool → DRoutine k (Option Bool) := fun
    | none => bind (pop s2) fun
        | none => pure (some true)
        | some b2 => seq (push s2 b2) (pure (some false))
    | some b1 => bind (pop s2) fun
        | none => seq (push s1 b1) (pure (some false))
        | some b2 => seq (push tmp1 b1) (seq (push tmp2 b2) (pure none))
  let body : DRoutine k (Option Bool) := bind (pop s1) f1
  have hloop : ∀ (xs ys : List Bool) (cur : Mem k), cur s1 = xs → cur s2 = ys →
      ∃ p1 p2 : List Bool, p1.length ≤ xs.length ∧ p2.length ≤ xs.length ∧
        p1.reverse ++ (xs.drop p1.length) = xs ∧
        p2.reverse ++ (ys.drop p2.length) = ys ∧
        (loop body).Within cur (5 * xs.length + 4) (decide (xs.length = ys.length))
          (mset (mset (mset (mset cur s1 (xs.drop p1.length)) s2 (ys.drop p2.length))
            tmp1 (p1 ++ cur tmp1)) tmp2 (p2 ++ cur tmp2)) := by
    intro xs
    induction xs with
    | nil =>
        intro ys cur hxs hys
        cases ys with
        | nil =>
            refine ⟨[], [], Nat.le_refl 0, Nat.le_refl 0, rfl, rfl, ?_⟩
            have hb : body.Within cur 3 (some true) cur :=
              Within.bind (f := f1) (within_pop_nil s1 hxs)
                (Within.bind (f := fun | none => pure (some true) | some b2 => seq (push s2 b2) (pure (some false)))
                  (within_pop_nil s2 hys) (within_pure (some true) cur))
            have hmem : mset (mset (mset (mset cur s1 []) s2 []) tmp1 (cur tmp1)) tmp2 (cur tmp2) = cur := by
              funext r
              by_cases r1 : r = tmp2
              · subst r1; simp
              · by_cases r2 : r = tmp1
                · subst r2; simp [r1]
                · by_cases r3 : r = s2
                  · subst r3; simp [r1, r2, hys]
                  · by_cases r4 : r = s1
                    · subst r4; simp [r1, r2, r3, hxs]
                    · simp [r1, r2, r3, r4]
            simpa [hmem] using (Within.loop_done hb).mono (by omega)
        | cons b2 ys =>
            refine ⟨[], [], Nat.le_refl 0, Nat.le_refl 0, rfl, rfl, ?_⟩
            have hrest : mset (mset cur s2 ys) s2 (b2 :: mset cur s2 ys s2) = cur := by
              funext r; by_cases hr : r = s2 <;> simp [mset, hr, hys]
            have hpush := within_push s2 b2 (mset cur s2 ys)
            rw [hrest] at hpush
            have hb : body.Within cur 4 (some false) cur :=
              Within.bind (f := f1) (within_pop_nil s1 hxs)
                (Within.bind (f := fun | none => pure (some true) | some b2 => seq (push s2 b2) (pure (some false)))
                  (within_pop_cons s2 hys) (hpush.seq (within_pure (some false) cur)))
            have hmem : mset (mset (mset (mset cur s1 []) s2 (b2 :: ys)) tmp1 (cur tmp1)) tmp2 (cur tmp2) = cur := by
              funext r
              by_cases r1 : r = tmp2
              · subst r1; simp
              · by_cases r2 : r = tmp1
                · subst r2; simp [r1]
                · by_cases r3 : r = s2
                  · subst r3; simp [r1, r2, hys]
                  · by_cases r4 : r = s1
                    · subst r4; simp [r1, r2, r3, hxs]
                    · simp [r1, r2, r3, r4]
            simpa [hmem] using (Within.loop_done hb).mono (by omega)
    | cons b1 xs ih =>
        intro ys cur hxs hys
        cases ys with
        | nil =>
            refine ⟨[], [], Nat.zero_le _, Nat.zero_le _, rfl, rfl, ?_⟩
            have hs2 : mset cur s1 xs s2 = [] := by simp [h12.symm, hys]
            have hpush := within_push s1 b1 (mset cur s1 xs)
            have hrest : mset (mset cur s1 xs) s1 (b1 :: mset cur s1 xs s1) = cur := by
              funext r; by_cases hr : r = s1 <;> simp [mset, hr, hxs]
            rw [hrest] at hpush
            have hb : body.Within cur 4 (some false) cur :=
              Within.bind (f := f1) (within_pop_cons s1 hxs)
                (Within.bind (f := fun | none => seq (push s1 b1) (pure (some false)) | some b2 => seq (push tmp1 b1) (seq (push tmp2 b2) (pure none)))
                  (within_pop_nil s2 hs2) (hpush.seq (within_pure (some false) cur)))
            have hmem : mset (mset (mset (mset cur s1 (b1 :: xs)) s2 []) tmp1 (cur tmp1)) tmp2 (cur tmp2) = cur := by
              funext r
              by_cases r1 : r = tmp2
              · subst r1; simp
              · by_cases r2 : r = tmp1
                · subst r2; simp [r1]
                · by_cases r3 : r = s2
                  · subst r3; simp [r1, r2, hys]
                  · by_cases r4 : r = s1
                    · subst r4; simp [r1, r2, r3, hxs]
                    · simp [r1, r2, r3, r4]
            simpa [hmem] using (Within.loop_done hb).mono (by omega)
        | cons b2 ys =>
            let c1 := mset cur s1 xs
            let c2 := mset c1 s2 ys
            let c3 := mset c2 tmp1 (b1 :: c2 tmp1)
            let c4 := mset c3 tmp2 (b2 :: c3 tmp2)
            have hc1s2 : c1 s2 = b2 :: ys := by simp [c1, h12.symm, hys]
            have hb : body.Within cur 5 none c4 :=
              Within.bind (f := f1) (within_pop_cons s1 hxs)
                (Within.bind (f := fun | none => seq (push s1 b1) (pure (some false)) | some b2 => seq (push tmp1 b1) (seq (push tmp2 b2) (pure none)))
                  (within_pop_cons s2 hc1s2)
                  ((within_push tmp1 b1 c2).seq ((within_push tmp2 b2 c3).seq (within_pure none c4))))
            have hc4s1 : c4 s1 = xs := by simp [c4, c3, c2, c1, h1t2, h1t1, h12]
            have hc4s2 : c4 s2 = ys := by simp [c4, c3, c2, h2t2, h2t1]
            obtain ⟨p1, p2, hp1l, hp2l, hrec1, hrec2, hrecW⟩ := ih ys c4 hc4s1 hc4s2
            refine ⟨p1 ++ [b1], p2 ++ [b2], by simp; omega, by simp; omega, ?_, ?_, ?_⟩
            · simpa [List.reverse_append, List.drop_succ_cons] using congrArg (b1 :: ·) hrec1
            · simpa [List.reverse_append, List.drop_succ_cons] using congrArg (b2 :: ·) hrec2
            · have hcomb := Within.loop_more hb hrecW
              have hmem : mset (mset (mset (mset c4 s1 (xs.drop p1.length)) s2 (ys.drop p2.length))
                  tmp1 (p1 ++ c4 tmp1)) tmp2 (p2 ++ c4 tmp2) =
                  mset (mset (mset (mset cur s1 ((b1 :: xs).drop (p1 ++ [b1]).length))
                    s2 ((b2 :: ys).drop (p2 ++ [b2]).length))
                    tmp1 ((p1 ++ [b1]) ++ cur tmp1)) tmp2 ((p2 ++ [b2]) ++ cur tmp2) := by
                funext r
                by_cases r1 : r = tmp2
                · subst r1; simp [c4, c3, c2, c1, h2t2.symm, h1t2.symm, ht12.symm, List.append_assoc]
                · by_cases r2 : r = tmp1
                  · subst r2; simp [c4, c3, c2, c1, r1, h2t1.symm, h1t1.symm, List.append_assoc]
                  · by_cases r3 : r = s2
                    · subst r3; simp [c4, c3, c2, c1, r1, r2, List.drop_succ_cons]
                    · by_cases r4 : r = s1
                      · subst r4; simp [c4, c3, c2, c1, r1, r2, r3, List.drop_succ_cons]
                      · simp [c4, c3, c2, c1, r1, r2, r3, r4]
              rw [hmem] at hcomb
              have hdec : decide ((b1 :: xs).length = (b2 :: ys).length) = decide (xs.length = ys.length) := by
                simp
              rw [hdec]
              exact hcomb.mono (by simp; omega)
  obtain ⟨p1, p2, hp1l, hp2l, hrec1, hrec2, h1⟩ := hloop (m s1) (m s2) m rfl rfl
  let mid := mset (mset (mset (mset m s1 ((m s1).drop p1.length)) s2 ((m s2).drop p2.length))
    tmp1 (p1 ++ m tmp1)) tmp2 (p2 ++ m tmp2)
  have hm1 := within_moveAll h1t1.symm mid
  have hmidt1 : mid tmp1 = p1 := by simp [mid, ht12, ht1]
  rw [hmidt1] at hm1
  let mid2 := mset (mset mid tmp1 []) s1 (p1.reverse ++ mid s1)
  have hm2 := within_moveAll h2t2.symm mid2
  have hmid2t2 : mid2 tmp2 = p2 := by simp [mid2, mid, h1t2.symm, ht12.symm, ht2]
  rw [hmid2t2] at hm2
  have hmids1 : mid s1 = (m s1).drop p1.length := by simp [mid, h1t2, h1t1, h12]
  have hmid2s2 : mid2 s2 = (m s2).drop p2.length := by simp [mid2, mid, h12.symm, h2t1, h2t2]
  have hfin : mset (mset mid2 tmp2 []) s2 (p2.reverse ++ mid2 s2) = m := by
    funext r
    by_cases r1 : r = s2
    · subst r1; simp [hmid2s2, hrec2]
    · by_cases r2 : r = tmp2
      · subst r2; simp [r1, ht2]
      · by_cases r3 : r = s1
        · subst r3; simp [mid2, r1, r2, hmids1, hrec1]
        · by_cases r4 : r = tmp1
          · subst r4; simp [mid2, r1, r2, r3, ht1]
          · simp [mid2, mid, r1, r2, r3, r4]
  rw [hfin] at hm2
  let kcont : Bool → DRoutine k Bool := fun res =>
    seq (moveAll tmp1 s1) (seq (moveAll tmp2 s2) (pure res))
  have hall : (bind (loop body) kcont).Within m
      ((5 * (m s1).length + 4) + ((3 * p1.length + 2) + ((3 * p2.length + 2) + 1)))
      (decide ((m s1).length = (m s2).length)) m :=
    h1.bind (hm1.seq (hm2.seq (within_pure _ m)))
  exact hall.mono (by omega)

end DRoutine

end DiceReduction.Cook.Bit
