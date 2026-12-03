import DiceSwitch.Physical

/-! Finite local certificates for the rigid wiring tiles and the endpoint frame.
Directions are north, east, south, west in that order. A boundary port
represents one required external half-edge. The two north ports in the frame
are formal half-edges used to represent the endpoints. -/

namespace DiceReduction.Tiles
open DiceSwitch

abbrev Dir := Fin 4
abbrev Pair := Fin 6
abbrev Rotation := Fin 24

def opposite (d : Dir) : Dir := ⟨(d.val + 2) % 4, Nat.mod_lt _ (by decide)⟩

def roll (d : Dir) (p : Pose) : Pose :=
  match d.val with
  | 0 => north p
  | 1 => east p
  | 2 => south p
  | _ => west p

/-- The six unordered pairs NE, NS, NW, ES, EW and SW. -/
def uses (m : Pair) (d : Dir) : Bool :=
  ([3, 5, 9, 6, 10, 12] : List Nat)[m.val]!.testBit d.val

structure Tile where
  width : Nat
  height : Nat
  digits : Array Nat
  endpointFrame : Bool

abbrev Cell (t : Tile) := Fin (t.width * t.height)

def neighbor (t : Tile) (c : Cell t) (d : Dir) : Option (Cell t) :=
  let i := c.val
  let w := t.width
  let proposed : Option Nat := match d.val with
    | 0 => if w ≤ i then some (i-w) else none
    | 1 => if i % w + 1 < w then some (i+1) else none
    | 2 => some (i+w)
    | _ => if 0 < i % w then some (i-1) else none
  proposed.bind fun j => if hj : j < t.width * t.height then some ⟨j,hj⟩ else none

def digit (t : Tile) (c : Cell t) : Nat := t.digits[c.val]?.getD 0

def port (t : Tile) (c : Cell t) (d : Dir) : Bool :=
  (d.val == 0 && c.val < t.width && (!t.endpointFrame || c.val < 2)) ||
  (d.val == 2 && c.val + t.width ≥ t.width * t.height)

/-- A local option needs the right top face and the correct rolled top
    digit along each selected edge. At the boundary exactly the ports are used. -/
def localOK (t : Tile) (c : Cell t) (q : Rotation) (m : Pair) : Bool :=
  (pose q).top == digit t c && (List.finRange 4).all (fun d =>
    match neighbor t c d with
    | none => uses m d == port t c d
    | some v => !(uses m d) || (roll d (pose q)).top == digit t v)

structure Cover (t : Tile) where
  rotation : Cell t → Rotation
  pair : Cell t → Pair
  localValid : ∀ c, localOK t c (rotation c) (pair c) = true
  agree : ∀ c d v, neighbor t c d = some v →
    uses (pair c) d = uses (pair v) (opposite d)
  rollValid : ∀ c d v, neighbor t c d = some v → uses (pair c) d = true →
    roll d (pose (rotation c)) = pose (rotation v)

/-- Restricting an actual degree-two edge assignment to a tile needs no
    agreement with the candidate layout. Only the digits, the boundary edge
    conditions, and the physical rolls on used interior edges are supplied. -/
def coverOfEdges (t : Tile) (rotation : Cell t → Rotation) (pair : Cell t → Pair)
    (digits : ∀ c, (pose (rotation c)).top = digit t c)
    (boundary : ∀ c d, neighbor t c d = none → uses (pair c) d = port t c d)
    (agree : ∀ c d v, neighbor t c d = some v →
      uses (pair c) d = uses (pair v) (opposite d))
    (rolls : ∀ c d v, neighbor t c d = some v → uses (pair c) d = true →
      roll d (pose (rotation c)) = pose (rotation v)) : Cover t := by
  refine ⟨rotation, pair, ?_, agree, rolls⟩
  intro c
  apply Bool.and_eq_true_iff.mpr
  refine ⟨beq_iff_eq.mpr (digits c), List.all_eq_true.mpr ?_⟩
  intro d _
  cases h : neighbor t c d with
  | none => simpa [h] using boundary c d h
  | some v =>
    cases used : uses (pair c) d with
    | false => simp [h, used]
    | true => simp [h, used, rolls c d v h used, digits v]

/-- A chain of necessary local constraints, maintained independently for each cell. -/
def supported (t : Tile) (dom : Cell t → List Pair) (c : Cell t) (m : Pair) : Bool :=
  (List.finRange 4).all fun d =>
    match neighbor t c d with
    | none => true
    | some v => (dom v).any fun k => uses k (opposite d) == uses m d

def initial (t : Tile) (c : Cell t) : List Pair :=
  (List.finRange 6).filter fun m => (List.finRange 24).any fun q => localOK t c q m

def refine (t : Tile) (dom : Cell t → List Pair) (c : Cell t) : List Pair :=
  (dom c).filter (supported t dom c)

theorem in_initial (t : Tile) (x : Cover t) (c : Cell t) : x.pair c ∈ initial t c := by
  apply List.mem_filter.mpr
  have six : ∀ i : Pair, i ∈ List.finRange 6 := by decide
  have allPoses : ∀ i : Rotation, i ∈ List.finRange 24 := by decide
  exact ⟨six _, List.any_eq_true.mpr ⟨x.rotation c, allPoses _, x.localValid c⟩⟩

theorem in_refine (t : Tile) (x : Cover t) (dom : Cell t → List Pair)
    (h : ∀ c, x.pair c ∈ dom c) (c : Cell t) : x.pair c ∈ refine t dom c := by
  apply List.mem_filter.mpr
  refine ⟨h c, List.all_eq_true.mpr ?_⟩
  intro d _
  cases he : neighbor t c d with
  | none => simp [he]
  | some v =>
    simp only [he]
    exact List.any_eq_true.mpr ⟨x.pair v, h v, beq_iff_eq.mpr (x.agree c d v he).symm⟩

/-- An explicit list of domain tables saves repeated expansion of recursive
    reductions. -/
abbrev Domain (t : Tile) := Cell t → List Pair

/-- A concrete assignment can be shared by the completeness and existence checks. -/
structure Layout (t : Tile) where
  rotation : Cell t → Rotation
  pair : Cell t → Pair

def legalAt (t : Tile) (a : Layout t) (c : Cell t) : Bool :=
  localOK t c (a.rotation c) (a.pair c) && (List.finRange 4).all fun d =>
    match neighbor t c d with
    | none => true
    | some v => (uses (a.pair c) d == uses (a.pair v) (opposite d)) &&
      (!uses (a.pair c) d || roll d (pose (a.rotation c)) == pose (a.rotation v))

def toCover (a : Layout t) (h : ∀ c, legalAt t a c = true) : Cover t := by
  have allDir : ∀ d : Dir, d ∈ List.finRange 4 := by decide
  have hpair := fun c => Bool.and_eq_true_iff.mp (h c)
  refine ⟨a.rotation, a.pair, fun c => (hpair c).1, ?_, ?_⟩
  · intro c d v hv
    have hd := List.all_eq_true.mp (hpair c).2 d (allDir d)
    simp only [hv, Bool.and_eq_true, beq_iff_eq] at hd
    exact hd.1
  · intro c d v hv used
    have hd := List.all_eq_true.mp (hpair c).2 d (allDir d)
    simp only [hv, used, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hd
    exact hd.2

def decodeDomain (t : Tile) (table : Array Nat) (c : Cell t) : List Pair :=
  (List.finRange 6).filter fun m => (table[c.val]?.getD 0).testBit m.val

def decodeLayout (t : Tile) (table : Array Nat) : Layout t :=
  ⟨fun c => Fin.ofNat' 24 ((table[c.val]?.getD 0) / 6),
   fun c => Fin.ofNat' 6 (table[c.val]?.getD 0)⟩

theorem forcedRotation (t : Tile) (x : Cover t) (a : Layout t)
    (pairEq : ∀ c, x.pair c = a.pair c)
    (unique : ∀ c, (List.finRange 24).filter (fun q => localOK t c q (a.pair c)) =
       [a.rotation c]) : ∀ c, x.rotation c = a.rotation c := by
  intro c
  have memAll : ∀ i : Rotation, i ∈ List.finRange 24 := by decide
  have valid := x.localValid c
  rw [pairEq c] at valid
  have h : x.rotation c ∈ (List.finRange 24).filter (fun q => localOK t c q (a.pair c)) :=
    List.mem_filter.mpr ⟨memAll (x.rotation c), valid⟩
  simpa only [unique c, List.mem_singleton] using h

structure Strand (t : Tile) where
  entry : Dir
  cells : List (Cell t)
  exit : Dir

def Strand.ends (s : Strand t) : Nat × Nat :=
  ((s.cells.head?.map Fin.val).getD 0, (s.cells.getLast?.map Fin.val).getD 0)

def follows (t : Tile) (a : Layout t) (u v : Cell t) : Bool :=
  (List.finRange 4).any fun d => neighbor t u d == some v && uses (a.pair u) d

def followsAll (t : Tile) (a : Layout t) : List (Cell t) → Bool
  | [] | [_] => true
  | p :: q :: tail => follows t a p q && followsAll t a (q :: tail)

def validStrand (t : Tile) (a : Layout t) (s : Strand t) : Bool :=
  match s.cells.head?, s.cells.getLast? with
  | some u, some v => port t u s.entry && uses (a.pair u) s.entry &&
    port t v s.exit && uses (a.pair v) s.exit && followsAll t a s.cells
  | _, _ => false

/-- Every listed path uses selected edges, begins and ends at its ports, and
    each tile cell occurs exactly once across all paths. -/
abbrev Decomposition (t : Tile) (a : Layout t) (ss : List (Strand t)) : Prop :=
  ss.all (validStrand t a) = true ∧
  ∀ c : Cell t, (ss.flatMap Strand.cells).count c = 1

/-- The guard shifts the tile's reference origin one column right. -/
def background (t : Tile) (leftGuard : Nat) (c : Cell t) : Pose :=
  turns south ((c.val / t.width) % 4)
    (turns east (((c.val % t.width) + 4 - leftGuard) % 4) reference)

def realPort (t : Tile) (c : Cell t) : Bool :=
  (!t.endpointFrame && port t c 0) || port t c 2

end DiceReduction.Tiles
