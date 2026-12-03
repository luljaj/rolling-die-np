import DiceReduction.BoardBitPrinterCell

namespace DiceReduction.BoardBit.RowMachine
open Cook Cook.Bit Cook.Bit.DRoutine Encoding Printer Strip

private structure Input where
  mem : Mem 12
  width : Nat
  anchor : Nat

private def frame : PrintFrame Input 12 where
  base e := e.mem
  size e := e.width + e.anchor + 1
  valid e := e.mem 1 = List.replicate e.width true ∧ e.mem 2 = List.replicate e.anchor true ∧
    ∀ j : Fin 12, 4 ≤ j.val → e.mem j = []

private def regs : RangeRegs 12 3 where
  src := 1
  idx := 4
  left := 5
  tmp := 6
  si := by decide
  sl := by decide
  st := by decide
  il := by decide
  it := by decide
  lt' := by decide
  so := by decide
  io := by decide
  lo := by decide
  to' := by decide

private def inner (k : Kind) (y : Nat) :
    Cook.Bit.Printer (regs.frame frame Input.width) 3
      (fun ⟨e,x,_⟩ => unary (k.digit e.width e.anchor y x).val) where
  code := cell k y
  clock := .mul (.constant cellCost) .input
  run e h acc := by
    rcases e with ⟨e,x,left⟩
    rcases h with ⟨⟨hw,ha,clean⟩,hl⟩
    change x+left+1=e.width at hl
    let m := mset (mset (mset e.mem 4 (List.replicate x true)) 5 (List.replicate left true)) 3 acc
    have rr := within_cell k y e.width e.anchor x m
      (by simpa [m] using hw) (by simpa [m] using ha) (by simp [m])
      (by simpa [m] using clean 7 (by decide)) (by simpa [m] using clean 8 (by decide))
      (by simpa [m] using clean 9 (by decide)) (by simpa [m] using clean 10 (by decide)) (by omega)
    simpa [m,regs,RangeRegs.frame,frame,Polynomial.eval] using rr

private def row (k : Kind) (y : Nat) :
    Cook.Bit.Printer frame 3 (fun e => numbers (rowDigits e.width (k.digit e.width e.anchor y))) :=
  (regs.each frame Input.width (fun _ h => h.1)
    (fun _ h => h.2.2 4 (by decide)) (fun _ h => h.2.2 5 (by decide)) (fun _ h => h.2.2 6 (by decide))
    .input (fun e _ => by change e.width ≤ e.width + e.anchor + 1; omega)
    (f := fun e x => unary (k.digit e.width e.anchor y x).val) (inner k y)).congr
    (by intro e _; simp [numbers,rowDigits,List.flatMap_map,List.range_eq_range'])

private def lineClock : Polynomial :=
  .add (.mul .input (.add (.mul (.constant cellCost) .input) (.constant 13))) (.constant 8)

private def many (k : Kind) (ys : List Nat) : DRoutine 12 Unit :=
  forList ys fun y => (row k y).code

private theorem within_many (k : Kind) (ys : List Nat) (m : Mem 12) (w a : Nat)
    (hw : m 1 = List.replicate w true) (ha : m 2 = List.replicate a true)
    (clean : ∀ j : Fin 12, 4 ≤ j.val → m j = []) :
    (many k ys).Within m (ys.length * lineClock.eval (w+a+1) + 1) ()
      (mset m 3 ((numbers (ys.flatMap fun y => rowDigits w (k.digit w a y))).reverse ++ m 3)) := by
  let e : Input := ⟨m,w,a⟩
  have valid : frame.valid e := ⟨hw,ha,clean⟩
  have go : ∀ (ls : List Nat) (acc : Bits),
      (many k ls).Within (mset m 3 acc) (ls.length * lineClock.eval (w+a+1)+1) ()
        (mset m 3 ((numbers (ls.flatMap fun y => rowDigits w (k.digit w a y))).reverse ++ acc)) := by
    intro ls
    induction ls with
    | nil => intro acc; simpa using within_pure () (mset m 3 acc)
    | cons y ys ih =>
      intro acc
      have head := (row k y).run e valid acc
      have tail := ih ((numbers (rowDigits w (k.digit w a y))).reverse ++ acc)
      have run := head.seq tail
      change (many k (y::ys)).Within _ (lineClock.eval (w+a+1) + _) () _ at run
      simpa [numbers_append,List.reverse_append,List.append_assoc,Nat.succ_mul,Nat.add_comm,
        Nat.add_assoc,Nat.add_left_comm] using run
  simpa only [mset_self_eq m 3 rfl] using go ys (m 3)

/-- A uniform polynomial bound covers each of the fixed, at-most-twenty-row bands. -/
def rowClock : Polynomial := .add (.mul (.constant 20) lineClock) (.constant 1)

def header : DRoutine 12 Unit := many .header (List.range 12)
def bottom : DRoutine 12 Unit := many .bottom [0]
def band (switchGate : Bool) : DRoutine 12 Unit :=
  many (.gate switchGate) (List.range (if switchGate then 20 else 16))

theorem within_header (m : Mem 12) (w a : Nat)
    (hw : m 1 = List.replicate w true) (ha : m 2 = List.replicate a true)
    (clean : ∀ j : Fin 12, 4 ≤ j.val → m j = []) :
    header.Within m (rowClock.eval (w+a+1)) ()
      (mset m 3 ((numbers (headerDigits w)).reverse ++ m 3)) := by
  apply (within_many .header (List.range 12) m w a hw ha clean).mono
  simp only [List.length_range,rowClock,Polynomial.eval]; omega

theorem within_bottom (m : Mem 12) (w a : Nat)
    (hw : m 1 = List.replicate w true) (ha : m 2 = List.replicate a true)
    (clean : ∀ j : Fin 12, 4 ≤ j.val → m j = []) :
    bottom.Within m (rowClock.eval (w+a+1)) ()
      (mset m 3 ((numbers (bottomDigits w)).reverse ++ m 3)) := by
  have h := within_many .bottom [0] m w a hw ha clean
  simp only [List.flatMap_cons, List.flatMap_nil,List.append_nil,Kind.digit] at h
  apply h.mono
  simp only [List.length_cons,List.length_nil,rowClock,Polynomial.eval]; omega

theorem within_band (b : Bool) (m : Mem 12) (w a : Nat)
    (hw : m 1 = List.replicate w true) (ha : m 2 = List.replicate a true)
    (clean : ∀ j : Fin 12, 4 ≤ j.val → m j = []) :
    (band b).Within m (rowClock.eval (w+a+1)) ()
      (mset m 3 ((numbers (bandDigits w (if b then .switch a else .rigid a))).reverse ++ m 3)) := by
  cases b
  · apply (within_many (.gate false) (List.range 16) m w a hw ha clean).mono
    simp only [List.length_range,rowClock,Polynomial.eval]; omega
  · exact (within_many (.gate true) (List.range 20) m w a hw ha clean).mono (by simp [rowClock,Polynomial.eval])

end DiceReduction.BoardBit.RowMachine