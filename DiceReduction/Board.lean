import DiceSwitch.Physical

namespace DiceReduction

open DiceSwitch

/-- Zero-based (row, column), increasing south and east. -/
abbrev Square := Nat × Nat

structure Board where
  width : Nat
  height : Nat
  digits : List Nat
  width_pos : 0 < width
  height_pos : 0 < height
  size_eq : digits.length = height * width
  valid : ∀ d ∈ digits, 1 ≤ d ∧ d ≤ 6

def Board.inside (b : Board) (p : Square) : Prop := p.1 < b.height ∧ p.2 < b.width

def Board.squares (b : Board) : List Square :=
  (List.range b.height).flatMap fun y => (List.range b.width).map fun x => (y,x)

theorem Board.mem_squares (b : Board) (p : Square) : p ∈ b.squares ↔ b.inside p := by
  rcases p with ⟨y,x⟩
  simp [Board.squares, Board.inside]

theorem Board.squares_length (b : Board) : b.squares.length = b.height * b.width := by
  simp [Board.squares, List.length_flatMap, List.map_const']

/-- Outside the rectangular board the sentinel digit is zero. A route's
    permutation requirement guarantees that every visit is inside. -/
def Board.label (b : Board) (p : Square) : Nat :=
  if p.1 < b.height ∧ p.2 < b.width then b.digits[p.1 * b.width + p.2]?.getD 0 else 0

structure Visit where
  square : Square
  orientation : Fin 24
  deriving DecidableEq, Repr

inductive RollDir where
  | north | east | south | west
  deriving DecidableEq, Repr

def RollDir.adjacent : RollDir → Square → Square → Prop
  | .north, (y,x), (v,u) => y = v+1 ∧ x = u
  | .east,  (y,x), (v,u) => y = v ∧ x+1 = u
  | .south, (y,x), (v,u) => y+1 = v ∧ x = u
  | .west,  (y,x), (v,u) => y = v ∧ x = u+1

instance (d : RollDir) (a b : Square) : Decidable (d.adjacent a b) := by
  cases d <;> unfold RollDir.adjacent <;> infer_instance

def RollDir.roll : RollDir → Pose → Pose
  | .north => DiceSwitch.north
  | .east => DiceSwitch.east
  | .south => DiceSwitch.south
  | .west => DiceSwitch.west

def StepIn (d : RollDir) (a b : Visit) : Prop :=
  d.adjacent a.square b.square ∧ d.roll (pose a.orientation) = pose b.orientation

def LegalMove (a b : Visit) : Prop :=
  StepIn .north a b ∨ StepIn .east a b ∨ StepIn .south a b ∨ StepIn .west a b

instance (d : RollDir) (a b : Visit) : Decidable (StepIn d a b) := by
  unfold StepIn; infer_instance

instance (a b : Visit) : Decidable (LegalMove a b) := by
  unfold LegalMove; infer_instance

def Consecutive {α : Type} (r : α → α → Prop) : List α → Prop
  | a :: b :: tail => r a b ∧ Consecutive r (b :: tail)
  | _ => True

structure Route (b : Board) (vs : List Visit) : Prop where
  squares : (vs.map Visit.square).Perm b.squares
  labels : ∀ v ∈ vs, (pose v.orientation).top = b.label v.square
  moves : Consecutive LegalMove vs

def Solvable (b : Board) : Prop := ∃ vs, Route b vs

def SolvableFrom (b : Board) (start : Visit) : Prop := ∃ tail, Route b (start :: tail)

theorem Route.length_eq {b : Board} {vs : List Visit} (r : Route b vs) :
    vs.length = b.digits.length := by
  simpa [b.squares_length, b.size_eq] using r.squares.length_eq

theorem Route.inside {b : Board} {vs : List Visit} (r : Route b vs)
    {v : Visit} (hv : v ∈ vs) : b.inside v.square :=
  (b.mem_squares _).mp (r.squares.mem_iff.mp (List.mem_map.mpr ⟨v, hv, rfl⟩))

def movesOK : List Visit → Bool
  | a :: b :: tail => decide (LegalMove a b) && movesOK (b :: tail)
  | _ => true

theorem movesOK_spec (vs : List Visit) : movesOK vs = true ↔ Consecutive LegalMove vs := by
  match vs with
  | [] | [_] => simp [movesOK, Consecutive]
  | a :: b :: tail => simp [movesOK, Consecutive, movesOK_spec (b :: tail)]

/-- A decidable verifier reading a proposed list of visited squares and poses.
    Reject witnesses of the wrong length before constructing auxiliary lists. -/
def verify (b : Board) (vs : List Visit) : Bool :=
  vs.length == b.digits.length &&
  decide ((vs.map Visit.square).Perm b.squares) &&
  vs.all (fun v => (pose v.orientation).top == b.label v.square) && movesOK vs

theorem verify_spec (b : Board) (vs : List Visit) : verify b vs = true ↔ Route b vs := by
  simp only [verify, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    movesOK_spec]
  exact ⟨fun ⟨⟨⟨_, cells⟩, labels⟩, moves⟩ => ⟨cells, labels, moves⟩,
    fun r => ⟨⟨⟨r.length_eq, r.squares⟩, r.labels⟩, r.moves⟩⟩

end DiceReduction
