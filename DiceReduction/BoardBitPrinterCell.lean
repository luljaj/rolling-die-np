import DiceReduction.BoardBitPrinterObserve

namespace DiceReduction.BoardBit.RowMachine
open Cook Cook.Bit Cook.Bit.DRoutine Cook.Tape.Stacks Encoding Printer Strip

private def cap (n : Nat) : Fin 7 := ⟨min n 6, by omega⟩

private def capCounter : Counter (Fin 7) where
  view := cap
  tick z := cap (z.val+1)
  step n := by apply Fin.ext; simp only [cap]; omega

private def phaseCounter : Counter Phase where
  view := phase
  tick z := phase (z.val+1)
  step n := by apply Fin.ext; simp [phase, Nat.mod_add_mod]

inductive Kind where
  | header
  | bottom
  | gate (switchGate : Bool)

def Kind.digit (k : Kind) (w a y x : Nat) : Digit :=
  match k with
  | .header => headerCell y x
  | .bottom => bg 0 x
  | .gate true => bandDigit w (.switch a) y x
  | .gate false => bandDigit w (.rigid a) y x

/-- Column phase, anchor phase, and clipped counts for the frame margin,
the two directed distances to the anchor, and the remaining band width. -/
private abbrev Sample := Phase × Phase × Fin 7 × Fin 7 × Fin 7 × Fin 7

private def sample (w a x : Nat) : Sample :=
  (phase x, phase a, cap x, cap (x-a), cap (a-x), cap (w-a))

private def digitFrom (k : Kind) (y : Nat) : Sample → Digit
  | (xp,ap,xs,dx,da,wa) =>
    let background := bg y xp.val
    match k with
    | .bottom => bg 0 xp.val
    | .header =>
      if h : y < 10 ∧ xs.val < 6 then frameDigit ⟨y,h.1⟩ ⟨xs.val,h.2⟩
      else background
    | .gate true =>
      if h : y < 20 ∧ da.val = 0 ∧ dx.val < 5 then
        switchDigit ap ⟨y,h.1⟩ ⟨dx.val,h.2.2⟩
      else background
    | .gate false =>
      if h : y < 13 then
        if 2 < wa.val then
          if hj : da.val = 0 ∧ dx.val < 3 then rigidDigit ap false ⟨y,h⟩ ⟨dx.val,hj.2⟩
          else background
        else
          if hj : dx.val ≤ 1 ∧ da.val ≤ 1 then
            rigidDigit (phase (ap.val+1)) true ⟨y,h⟩ ⟨da.val+1-dx.val,by omega⟩
          else background
      else background

private theorem bg_phase (y x : Nat) : bg y (phase x).val = bg y x := by
  unfold bg
  have hh : phase (phase x).val = phase x := by apply Fin.ext; simp [phase]
  exact Subtype.ext (congrArg (fun z => (bgPose (phase y) z).top) hh)

private theorem phase_next (a : Nat) : phase ((phase a).val+1) = phase (a+1) :=
  phaseCounter.step a

private theorem digitFrom_sample (k : Kind) (w a y x : Nat) :
    digitFrom k y (sample w a x) = k.digit w a y x := by
  cases k with
  | bottom => exact bg_phase 0 x
  | header =>
    simp only [digitFrom,sample,Kind.digit,headerCell,cap,bg_phase]
    split <;> split
    · congr 1; apply Fin.ext; dsimp; omega
    · omega
    · omega
    · rfl
  | gate b =>
    cases b with
    | true =>
      simp only [digitFrom,sample,Kind.digit,bandDigit,cap,bg_phase]
      split <;> split
      · congr 1; apply Fin.ext; dsimp; omega
      · omega
      · omega
      · rfl
    | false =>
      simp only [digitFrom,sample,Kind.digit,bandDigit,cap,bg_phase,phase_next]
      split <;> rename_i hy
      · split <;> rename_i hw
        · rw [if_pos (show a+2<w by omega)]
          split <;> split
          · congr 1; apply Fin.ext; dsimp; omega
          · omega
          · omega
          · rfl
        · rw [if_neg (show ¬a+2<w by omega)]
          split <;> split
          · congr 1; apply Fin.ext; dsimp; omega
          · omega
          · omega
          · rfl
      · rfl

/-- Register 4 is the column index of the width loop. Register 10 is the zero
operand. Registers 7–9 are scratch space for length observations. -/
private structure Context (m : Mem 12) (w a x : Nat) : Prop where
  width : m 1 = List.replicate w true
  anchor : m 2 = List.replicate a true
  column : m 4 = List.replicate x true
  work7 : m 7 = []
  work8 : m 8 = []
  work9 : m 9 = []
  zero : m 10 = []
  inside : x < w

private structure Sensor (A : Type) (f : Nat → Nat → Nat → A) where
  code : DRoutine 12 A
  cost : Nat
  run : ∀ (m : Mem 12) w a x, Context m w a x →
    code.Within m (cost*(w+a+1)) (f w a x) m

private def Sensor.pair [Listed A] [Listed B] {f : Nat → Nat → Nat → A} {g : Nat → Nat → Nat → B}
    (p : Sensor A f) (q : Sensor B g) : Sensor (A × B) (fun w a x => (f w a x,g w a x)) where
  code := bind p.code fun v => bind q.code fun z => pure (v,z)
  cost := p.cost+q.cost+1
  run m w a x h := by
    have step := Within.bind (f := fun z => pure (f w a x,z)) (q.run m w a x h)
      (within_pure (f w a x,g w a x) m)
    exact (Within.bind (f := fun v => bind q.code (fun z => pure (v,z))) (p.run m w a x h) step).mono
      (by simp only [Nat.add_mul,Nat.one_mul]; omega)

private inductive Operand | width | anchor | column | zero

private def Operand.reg : Operand → Fin 12
  | .width => 1 | .anchor => 2 | .column => 4 | .zero => 10

private def Operand.val (w a x : Nat) : Operand → Nat
  | .width => w | .anchor => a | .column => x | .zero => 0

private theorem Operand.read (s : Operand) (h : Context m w a x) :
    m s.reg = List.replicate (s.val w a x) true := by
  cases s
  exact h.width
  exact h.anchor
  exact h.column
  exact h.zero

private theorem Operand.limit (s : Operand) (h : x < w) : s.val w a x ≤ w+a := by
  cases s <;> simp only [Operand.val] <;> omega

private def sensor [Listed Q] (c : Counter Q) (l r : Operand) :
    Sensor Q (fun w a x => c.view (l.val w a x - r.val w a x)) where
  code := difference c l.reg r.reg
  cost := 24
  run m w a x h := by
    have run := within_difference c l.reg r.reg m _ _
      (by cases l <;> decide) (by cases r <;> decide) (l.read h) (r.read h) h.work7 h.work8 h.work9
    have h₁ := l.limit (a:=a) h.inside
    have h₂ := r.limit (a:=a) h.inside
    exact run.mono (by omega)

private def sampleSensor : Sensor Sample sample :=
  (sensor phaseCounter .column .zero).pair ((sensor phaseCounter .anchor .zero).pair
    ((sensor capCounter .column .zero).pair ((sensor capCounter .column .anchor).pair
      ((sensor capCounter .anchor .column).pair (sensor capCounter .width .anchor)))))

def cell (k : Kind) (y : Nat) : DRoutine 12 Unit :=
  bind sampleSensor.code fun z => pushWord 3 (unary (digitFrom k y z).val)

def cellCost := sampleSensor.cost+8

theorem within_cell (k : Kind) (y w a x : Nat) (m : Mem 12)
    (hw : m 1 = List.replicate w true) (ha : m 2 = List.replicate a true)
    (hx : m 4 = List.replicate x true)
    (h7 : m 7 = []) (h8 : m 8 = []) (h9 : m 9 = []) (h10 : m 10 = []) (hlt : x < w) :
    (cell k y).Within m (cellCost * (w+a+1)) ()
      (mset m 3 ((unary (k.digit w a y x).val).reverse ++ m 3)) := by
  have read := sampleSensor.run m w a x ⟨hw,ha,hx,h7,h8,h9,h10,hlt⟩
  have write := within_pushWord (3 : Fin 12) (unary (digitFrom k y (sample w a x)).val) m
  have h := Within.bind (f := fun z => pushWord 3 (unary (digitFrom k y z).val)) read write
  rw [digitFrom_sample,unary_length] at h
  have hd := (k.digit w a y x).property.2
  exact h.mono (by unfold cellCost; rw [Nat.add_mul]; omega)

end DiceReduction.BoardBit.RowMachine