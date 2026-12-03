import DiceReduction.Strip

namespace DiceReduction.StrandCounts

/-! Color each strand independently black or white. At a horizontal cut a
    state counts extensions of a specified list of boundary colors to the
    diagram already constructed. Summing over a removed pair retains the
    multiplicity of closed circles. In particular a detached circle has two
    colorings. The index of the first lane is zero. -/

abbrev State := List Bool → Nat
abbrev Op := State → State

def cup : Op := fun f xs => match xs with
  | a::b::rest => if a = b then f rest else 0
  | _ => 0

def cap : Op := fun f rest => f (false::false::rest) + f (true::true::rest)
def rigid : Op := fun f => cup (cap f)

def onRight (act : Op) : Op := fun f xs => match xs with
  | [] => 0
  | h::t => act (fun z => f (h::z)) t

def atLane : Nat → Op → Op
  | 0, op => op
  | i+1, op => onRight (atLane i op)

theorem at_prefix (pre : List Bool) (op : Op) (f : State) (xs : List Bool) :
    atLane pre.length op f (pre++xs) = op (fun t => f (pre++t)) xs := by
  induction pre generalizing f with
  | nil => rfl
  | cons head pre ih =>
    change atLane pre.length op (fun t => f (head::t)) (pre++xs) = _
    simpa using ih (fun t => f (head::t))

theorem prefix_succ (pre : List Bool) (op : Op) (f : State) (xs : List Bool) :
    atLane (pre.length + 1) op f (pre++xs) =
      onRight op (fun t => f (pre++t)) xs := by
  induction pre generalizing f with
  | nil => rfl
  | cons head pre ih =>
    change atLane (pre.length+1) op (fun t => f (head::t)) (pre++xs) = _
    simpa using ih (fun t => f (head::t))

/-- One physical rigid operation moves a neighboring cup to its left across
    a single surviving strand. The equality counts all inside colorings;
    an accidentally created closed loop would double the answer. -/
theorem slide_left (pre rest : List Bool) (a b c : Bool) (f : State) :
    atLane pre.length rigid (atLane (pre.length+1) cup f) (pre++a::b::c::rest) =
    atLane pre.length cup f (pre++a::b::c::rest) := by
  rw [at_prefix,at_prefix]
  unfold rigid cup cap
  simp only
  split <;> simp_all [prefix_succ,onRight,cup] <;> cases c <;> simp

/-- Moving the new lower cup back to the bank crosses a strand in the
    opposite direction. The third color is necessary in both slide laws. -/
theorem slide_right (pre rest : List Bool) (a b c : Bool) (f : State) :
    atLane (pre.length+1) rigid (atLane pre.length cup f) (pre++a::b::c::rest) =
    atLane (pre.length+1) cup f (pre++a::b::c::rest) := by
  rw [prefix_succ,prefix_succ]
  cases a <;> cases b <;> cases c <;> simp [onRight,rigid,cup,cap,at_prefix]

/-- Closing a cup at the very same position produces one separate circle. -/
theorem closed_cup (pre rest : List Bool) (f : State) :
    atLane pre.length cap (atLane pre.length cup f) (pre++rest) = 2*f (pre++rest) := by
  rw [at_prefix]
  simp [cap,at_prefix,cup,Nat.two_mul]

/-- A physical rigid operation is exactly a cap followed by a cup. -/
theorem rigid_factors (i : Nat) (f : State) :
    atLane i rigid f = atLane i cup (atLane i cap f) := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih =>
    funext xs
    cases xs with
    | nil => rfl
    | cons h t => exact congrFun (ih (fun z => f (h::z))) t

def AtLeast (n : Nat) (f : State) : Prop := ∀ xs, xs.length < n → f xs = 0

theorem slide_left_global (i : Nat) {f : State} (live : AtLeast (i+1) f) :
    atLane i rigid (atLane (i+1) cup f) = atLane i cup f := by
  induction i generalizing f with
  | zero =>
    funext xs
    match xs with
    | [] | [_] => rfl
    | [a,b] =>
      have emp := live [] (by decide)
      cases a <;> cases b <;> simp [atLane,rigid,cup,cap,onRight,emp]
    | a::b::c::t => exact slide_left [] t a b c f
  | succ i ih =>
    funext xs
    match xs with
    | [] => rfl
    | h::t =>
      apply congrFun (ih (f := fun z => f (h::z)) ?_) t
      intro z hz
      exact live (h::z) (by simp; omega)

theorem slide_right_global (i : Nat) (f : State) :
    atLane (i+1) rigid (atLane i cup f) = atLane (i+1) cup f := by
  induction i generalizing f with
  | zero =>
    funext xs
    match xs with
    | [] | [_] | [_,_] => rfl
    | a::b::c::t => exact slide_right [] t a b c f
  | succ i ih =>
    funext xs
    match xs with
    | [] => rfl
    | h::t => exact congrFun (ih (fun z => f (h::z))) t

def applyGate (mode : Bool) (switchOp : Bool → Op) : Strip.Gate → Op
  | .rigid i => atLane i rigid
  | .switch i => atLane i (switchOp mode)

def runRigid (indices : List Nat) (f : State) : State :=
  indices.foldl (fun state i => atLane i rigid state) f

/-- All the consecutive rightward slides in one cap instruction. -/
theorem shift_right (i k : Nat) (f : State) :
    runRigid ((List.range k).map (fun j => i+j+1)) (atLane i cup f) =
    atLane (i+k) cup f := by
  induction k with
  | zero => simp [runRigid]
  | succ k ih =>
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,runRigid,
      List.foldl_append,List.foldl_cons,List.foldl_nil] at ih ⊢
    rw [ih,slide_right_global]
    rfl

/-- All the consecutive leftward slides in one birth instruction. -/
theorem shift_left (i k : Nat) {f : State} (live : AtLeast (i+k) f) :
    runRigid (((List.range k).map (fun j => i+j)).reverse) (atLane (i+k) cup f) =
    atLane i cup f := by
  induction k with
  | zero => simp [runRigid]
  | succ k ih =>
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,runRigid,List.foldl_cons]
    have hslide := slide_left_global (i+k) (f := f) live
    rw [Nat.add_succ,hslide]
    exact ih (fun xs h => live xs (by omega))

end DiceReduction.StrandCounts
