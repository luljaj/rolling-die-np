import DiceReduction.Rectangle
import DiceReduction.Strip
import DiceReduction.TemplateDigits

namespace DiceReduction.Printer
open DiceSwitch Strip

set_option maxRecDepth 15000

abbrev Phase := Fin 4
def phase (x : Nat) : Phase := ⟨x%4, Nat.mod_lt _ (by decide)⟩

def bgPose (y x : Phase) : Pose := turns south y.val (turns east x.val reference)

private theorem bgOK : ∀ y x : Phase, 1 ≤ (bgPose y x).top ∧ (bgPose y x).top ≤ 6 := by decide

def bg (y x : Nat) : Digit := ⟨(bgPose (phase y) (phase x)).top, bgOK _ _⟩

def switchPose (a : Phase) (localRow : Fin 20) (j : Fin 5) : Pose :=
  let c := turns south (localRow.val / 5) (bgPose 0 a)
  let k := localRow.val % 5
  if k = 0 then turns east j.val c
  else turns south (k-1) (turns east j.val (south c))

private theorem switchOK : ∀ (a : Phase) (y : Fin 20) (x : Fin 5),
    1 ≤ (switchPose a y x).top ∧ (switchPose a y x).top ≤ 6 := by decide

def switchDigit (a : Phase) (y : Fin 20) (x : Fin 5) : Digit :=
  ⟨(switchPose a y x).top, switchOK _ _ _⟩

def rename (a : Phase) (mirror : Bool) (d : Nat) : Nat :=
  let p := bgPose 0 a
  let e := if mirror then 7-p.eastFace else p.eastFace
  match d with
    | 1 => p.top | 2 => e | 3 => p.southFace | 4 => 7-p.southFace
    | 5 => 7-e | _ => 7-p.top

def rigidValue (a : Phase) (mirror : Bool) (y : Fin 13) (x : Fin 3) : Nat :=
  rename a mirror rigidDigits[3*y.val+x.val]!

private theorem rigidOK : ∀ (a : Phase) (m : Bool) (y : Fin 13) (x : Fin 3),
    1 ≤ rigidValue a m y x ∧ rigidValue a m y x ≤ 6 := by decide

def rigidDigit (a : Phase) (m : Bool) (y : Fin 13) (x : Fin 3) : Digit :=
  ⟨rigidValue a m y x, rigidOK _ _ _ _⟩

private theorem frameOK : ∀ (y : Fin 10) (x : Fin 6),
    1 ≤ frameDigits[6*y.val+x.val]! ∧ frameDigits[6*y.val+x.val]! ≤ 6 := by decide

def frameDigit (y : Fin 10) (x : Fin 6) : Digit :=
  ⟨frameDigits[6*y.val+x.val]!, frameOK y x⟩

def span : Gate → Nat
  | .rigid _ => 16
  | .switch _ => 20

/-- A complete operation band begins at an absolute row divisible by four.
    Background phases may therefore use the relative row. -/
def bandDigit (width : Nat) (gate : Gate) (y x : Nat) : Digit :=
  match gate with
  | .switch a =>
    if h : y < 20 ∧ a ≤ x ∧ x < a+5 then
      switchDigit (phase a) ⟨y,h.1⟩ ⟨x-a,by omega⟩
    else bg y x
  | .rigid a =>
    if h : y < 13 then
      if a+2 < width then
        if j : a ≤ x ∧ x < a+3 then rigidDigit (phase a) false ⟨y,h⟩ ⟨x-a,by omega⟩
        else bg y x
      else
        if j : x ≤ a+1 ∧ a+1 < x+3 then rigidDigit (phase (a+1)) true ⟨y,h⟩ ⟨a+1-x,by omega⟩
        else bg y x
    else bg y x

def bodyDigit (w : Nat) : List Gate → Nat → Nat → Digit
  | [], y, x => bg y x
  | g :: gs, y, x =>
    if y < span g then bandDigit w g y x else bodyDigit w gs (y - span g) x

def printed (w : Nat) (gs : List Gate) (y x : Nat) : Digit :=
  if h : y < 10 ∧ x < 6 then frameDigit ⟨y,h.1⟩ ⟨x,h.2⟩
  else if y < 12 then bg y x else bodyDigit w gs (y-12) x

def spanSum (gs : List Gate) : Nat := (gs.map span).sum

def render (w : Nat) (wp : 0 < w) (gs : List Gate) : Board :=
  rectangle (13 + spanSum gs) w (by omega) wp (printed w gs)

theorem render_label {w y x} (wp : 0 < w) (gs : List Gate)
    (hy : y < 13 + spanSum gs) (hx : x < w) :
    (render w wp gs).label (y,x) = (printed w gs y x).val :=
  rectangle_label _ _ _ hy hx

theorem span_sum_bound (gs : List Gate) : spanSum gs ≤ 20*gs.length := by
  induction gs with
  | nil => simp [spanSum]
  | cons g gs ih =>
    change span g + spanSum gs ≤ 20*(gs.length+1)
    cases g <;> simp [span] <;> omega

/-- Exact output encoding of the strip compiler as a fully labeled board. -/
def compileBoard (es : List Event) : Option Board := do
  let (w,gs) ← compile es
  if h : 0 < w then pure (render w h gs) else none

/-- Cubic number of printed cells in the length of the strip program. -/
theorem compileBoard_size {es : List Event} {b : Board} (ok : compileBoard es = some b) :
    let n := es.length
    b.digits.length ≤ (13+20*(n*(7+2*n))) * (6+2*n) := by
  cases hc : compile es with
  | none => simp [compileBoard,hc] at ok
  | some pair =>
    obtain ⟨w,gs⟩ := pair
    obtain ⟨six,wide,ng⟩ := compile_size hc
    have wp : 0 < w := by omega
    simp [compileBoard,hc,wp] at ok
    subst b
    rw [Board.size_eq]
    change (13+spanSum gs)*w ≤ _
    apply Nat.mul_le_mul _ wide
    apply Nat.add_le_add_left
    apply Nat.le_trans (span_sum_bound gs)
    apply Nat.mul_le_mul_left
    exact Nat.le_trans ng (Nat.mul_le_mul_left _ (by omega))

end DiceReduction.Printer
