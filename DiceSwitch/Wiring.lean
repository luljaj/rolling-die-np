import DiceSwitch.Matching
import DiceSwitch.Route

namespace DiceSwitch

abbrev Layer := Fin 4
abbrev Node := Layer × Cell
abbrev Mates := Layer → Cell → Cell
abbrev Modes := Bool × Bool × Bool × Bool

def bits (m : Modes) (l : Layer) : Bool :=
  match l.val with
  | 0 => m.1
  | 1 => m.2.1
  | 2 => m.2.2.1
  | _ => m.2.2.2

def matesFor (m : Modes) (l : Layer) : Cell → Cell := modeMate (bits m l)
def leftFirst : Modes := (false, true, false, true)
def rightFirst : Modes := (true, false, true, false)
def matched (m : Mates) (v : Node) : Node := (v.1, m v.1 v.2)

/-- A seam is the forced straight connector between adjacent cores, with its
    three internal spacer cells contracted. No seam leaves a port. -/
def hasSeam (v : Node) : Bool :=
  if v.2.val < 5 then v.1.val != 0 else v.1.val != 3

/-- Only used as an actual edge when hasSeam holds. Reflection 9-i preserves
    the grid column when moving between top and bottom perimeter indexing. -/
def across (v : Node) : Node :=
  let delta := if v.2.val < 5 then 3 else 1
  (⟨(v.1.val + delta) % 4, Nat.mod_lt _ (by decide)⟩, ⟨9-v.2.val, by omega⟩)

def port (i : Cell) : Node := (if i.val < 5 then 0 else 3, i)

/-- Enter at a port, take its matched core edge, and then the obligatory
    spacer if one exists. Twenty matched edges can visit all forty cells. -/
def trace (m : Mates) : Nat → Node → List Node × Option Cell
  | 0, _ => ([], none)
  | fuel + 1, v =>
    let w := matched m v
    if hasSeam w then
      let rest := trace m fuel (across w)
      (v :: w :: rest.1, rest.2)
    else ([v, w], some w.2)

def exitMap (m : Mates) : List (Option Cell) :=
  List.ofFn (fun i : Cell => (trace m 20 (port i)).2)

def visited (m : Mates) : List Node :=
  (List.ofFn (fun i : Cell => (trace m 20 (port i)).1)).flatten

def Covers (m : Mates) : Prop := ∀ l : Layer, ∀ i : Cell, (l,i) ∈ visited m

def leftExits : List (Option Cell) :=
  [some 5, some 2, some 1, some 4, some 3, some 0, some 7, some 6, some 9, some 8]
def rightExits : List (Option Cell) :=
  [some 1, some 0, some 3, some 2, some 9, some 6, some 5, some 8, some 7, some 4]

set_option maxRecDepth 12000
set_option maxHeartbeats 0

/-- Both constructions realize the stated port pairings and include every
    core cell. Ports are numbered clockwise from the upper left. -/
theorem alternating_realizations :
    (Covers (matesFor leftFirst) ∧ exitMap (matesFor leftFirst) = leftExits) ∧
    (Covers (matesFor rightFirst) ∧ exitMap (matesFor rightFirst) = rightExits) := by
  unfold Covers
  decide

/-- Explicit four-cell obstruction when neighboring layers repeat a choice:
    the two bottom cells of one core and the two top cells just below them.
    In either setting these are a pair of caps joined by two forced seams. -/
def trappedCells (m : Modes) : List Node :=
  let upper : Layer := if m.1 == m.2.1 then 0 else if m.2.1 == m.2.2.1 then 1 else 2
  let lower : Layer := ⟨(upper.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
  let x : Cell := if bits m upper then 0 else 1
  let y := next x
  [(upper, ⟨9-x.val, by omega⟩), (upper, ⟨9-y.val, by omega⟩), (lower,x), (lower,y)]

def Sealed (m : Mates) (q : List Node) : Prop :=
  q ≠ [] ∧ ∀ l : Layer, ∀ i : Cell, (l,i) ∈ q →
    hasSeam (l,i) = true ∧ matched m (l,i) ∈ q ∧ across (l,i) ∈ q ∧
    matched m (l,i) ≠ across (l,i)

theorem repeated_choice_seals : ∀ a b c d : Bool, (a,b,c,d) ≠ leftFirst →
    (a,b,c,d) ≠ rightFirst → Sealed (matesFor (a,b,c,d)) (trappedCells (a,b,c,d)) := by
  unfold Sealed
  decide

def NextOn (index : Node → Nat) (v w : Node) : Prop :=
  index v + 1 = index w ∨ index w + 1 = index v

/-- Necessary condition for an actual spanning path. Retain its order on
    the forty core cells, deleting other cells from the route sequence. Each
    chosen matching edge and each used straight spacer joins consecutive
    core cells in that sequence. Outside excursions between ports are free. -/
structure RouteOrder (m : Mates) where
  index : Node → Nat
  unique : ∀ {v w}, index v = index w → v = w
  matchingStep : ∀ v, NextOn index (matched m v) v
  seamStep : ∀ v, hasSeam v = true → NextOn index (across v) v

/-- List each port-to-port strand only from its smaller endpoint. Concatenating
    these individual traversals supplies an explicit ranking for the local
    route-order conditions; connections outside the gadget are unspecified. -/
def strandOrder (m : Mates) : List Node :=
  (List.ofFn (fun i : Cell =>
    let result := trace m 20 (port i)
    match result.2 with
    | some j => if i.val < j.val then result.1 else []
    | none => [])).flatten

def strandIndex (m : Mates) (v : Node) : Nat := (strandOrder m).idxOf v

private def certifiesOrder (m : Mates) : Prop :=
  (∀ l : Layer, ∀ i : Cell, ∀ k : Layer, ∀ j : Cell,
    strandIndex m (l,i) = strandIndex m (k,j) → (l,i) = (k,j)) ∧
  (∀ l : Layer, ∀ i : Cell, NextOn (strandIndex m) (matched m (l,i)) (l,i)) ∧
  (∀ l : Layer, ∀ i : Cell, hasSeam (l,i) = true →
    NextOn (strandIndex m) (across (l,i)) (l,i))

private def fromOrderCertificate {m : Mates} (hc : certifiesOrder m) : RouteOrder m where
  index := strandIndex m
  unique := fun {v w} h => hc.1 v.1 v.2 w.1 w.2 h
  matchingStep := fun v => hc.2.1 v.1 v.2
  seamStep := fun v => hc.2.2 v.1 v.2

def leftOrder : RouteOrder (matesFor leftFirst) :=
  fromOrderCertificate (by unfold certifiesOrder NextOn; decide)

def rightOrder : RouteOrder (matesFor rightFirst) :=
  fromOrderCertificate (by unfold certifiesOrder NextOn; decide)

theorem route_excludes_sealed {m : Mates} (order : RouteOrder m) {q : List Node}
    (hseal : Sealed m q) : False := by
  have absent := simple_path_excludes_closed_component order.index order.unique
    (fun v => v ∈ q) (by
      intro v hv
      obtain ⟨hs, hm, ha, hd⟩ := hseal.2 v.1 v.2 hv
      exact ⟨matched m v, across v, hm, ha, hd, order.matchingStep v, order.seamStep v hs⟩)
  cases q with
  | nil => exact hseal.1 rfl
  | cons v tail => exact absent v (by simp)

theorem ordered_modes {m : Modes} (order : RouteOrder (matesFor m)) :
    m = leftFirst ∨ m = rightFirst := by
  by_cases hl : m = leftFirst
  · exact Or.inl hl
  by_cases hr : m = rightFirst
  · exact Or.inr hr
  exact (route_excludes_sealed order (repeated_choice_seals _ _ _ _ hl hr)).elim

/-- Universally quantified over actual core covers. No layer is assumed to
    be in either declared mode. The only global route condition is the order
    along its matching and straight seam edges. -/
theorem five_lane_switch {starts : Layer → Fin 24}
    (core : (l : Layer) → CoreCover (starts l))
    (order : RouteOrder (fun l => (core l).mate)) :
    let m : Mates := fun l => (core l).mate
    Covers m ∧ (exitMap m = leftExits ∨ exitMap m = rightExits) := by
  obtain ⟨a, ha⟩ := core_classification (core 0)
  obtain ⟨b, hb⟩ := core_classification (core 1)
  obtain ⟨c, hc⟩ := core_classification (core 2)
  obtain ⟨d, hd⟩ := core_classification (core 3)
  have eq : (fun l => (core l).mate) = matesFor (a,b,c,d) := by
    funext l
    have split : ∀ l : Layer, l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by decide
    rcases split l with h | h | h | h <;> subst l
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  change Covers (fun l => (core l).mate) ∧ _
  rw [eq] at order ⊢
  rcases ordered_modes order with h | h
  · rw [h]
    exact ⟨alternating_realizations.1.1, Or.inl alternating_realizations.1.2⟩
  · rw [h]
    exact ⟨alternating_realizations.2.1, Or.inr alternating_realizations.2.2⟩

end DiceSwitch
