import DiceReduction.StripCorrect

namespace DiceReduction.StrandCounts
open Strip

/-- Enumerate predecessor rows of one fixed smoothing from its output row.
    There are at most four options, regardless of strip width. -/
def rigidRows : List Bool → List (List Bool)
  | a::b::t => if a=b then [false::false::t,true::true::t] else []
  | _ => []

def switchRows (right : Bool) : List Bool → List (List Bool)
  | a::b::c::d::e::t =>
    if right then
      if b=c ∧ d=e then [false::false::false::false::a::t,false::false::true::true::a::t,
        true::true::false::false::a::t,true::true::true::true::a::t] else []
    else
      if a=b ∧ c=d then [e::false::false::false::false::t,e::false::false::true::true::t,
        e::true::true::false::false::t,e::true::true::true::true::t] else []
  | _ => []

def carry : Nat → (List Bool → List (List Bool)) → List Bool → List (List Bool)
  | 0, fs, xs => fs xs
  | _+1, _, [] => []
  | i+1, fs, h::t => (carry i fs t).map (h::·)

def previous (g : Gate) (m : Bool) : List Bool → List (List Bool) :=
  match g with
  | .rigid i => carry i rigidRows
  | .switch i => carry i (switchRows m)

private theorem rigid_sum (f : State) (xs : List Bool) :
    rigid f xs = ((rigidRows xs).map f).sum := by
  match xs with
  | [] | [_] => rfl
  | a::b::t => by_cases eq : a=b <;> simp [rigid,cup,cap,rigidRows,eq]

private theorem switch_sum (m : Bool) (f : State) (xs : List Bool) :
    switchAction m f xs = ((switchRows m xs).map f).sum := by
  match xs with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => rfl
  | a::b::c::d::e::t =>
    cases m
    · by_cases h : a=b ∧ c=d <;> simp [switchAction,switchRows,h,Nat.add_assoc]
    · by_cases h : b=c ∧ d=e <;> simp [switchAction,switchRows,h,Nat.add_assoc]

private theorem same_sum (op : Op) (fs : List Bool → List (List Bool))
    (law : ∀ f xs, op f xs = ((fs xs).map f).sum) (i : Nat) (f : State) (xs : List Bool) :
    atLane i op f xs = ((carry i fs xs).map f).sum := by
  induction i generalizing f xs with
  | zero => exact law f xs
  | succ i ih =>
    cases xs with
    | nil => rfl
    | cons h t => simpa [atLane,onRight,carry,List.map_map,Function.comp_def] using ih (fun z => f (h::z)) t

theorem previous_sum (g : Gate) (m : Bool) (f : State) (xs : List Bool) :
    applyGate m switchAction g f xs = ((previous g m xs).map f).sum := by
  cases g with
  | rigid i => exact same_sum _ _ rigid_sum _ _ _
  | switch i => exact same_sum _ _ (switch_sum m) _ _ _

theorem previous_nodup (g : Gate) (m : Bool) (xs : List Bool) :
    (previous g m xs).Nodup := by
  have go (i : Nat) (fs : List Bool → List (List Bool)) (base : ∀ s, (fs s).Nodup)
      (s : List Bool) : (carry i fs s).Nodup := by
    induction i generalizing s with
    | zero => exact base s
    | succ i ih =>
      cases s with
      | nil => simp [carry]
      | cons h t =>
        apply List.pairwise_map.mpr
        exact (ih t).imp (fun ne eq => ne (List.cons.inj eq).2)
  cases g with
  | rigid i =>
    apply go
    intro s
    match s with
    | [] | [_] => simp [rigidRows]
    | a::b::t => by_cases h : a=b <;> simp [rigidRows,h]
  | switch i =>
    apply go
    intro s
    match s with
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp [switchRows]
    | a::b::c::d::e::t =>
      cases m
      · by_cases h : a=b ∧ c=d <;> simp [switchRows,h]
      · by_cases h : b=c ∧ d=e <;> simp [switchRows,h]

theorem previous_length {g : Gate} {m : Bool} {x y : List Bool} (h : x ∈ previous g m y) :
    x.length = y.length := by
  have go (i : Nat) (fs : List Bool → List (List Bool))
      (base : ∀ t z, z ∈ fs t → z.length=t.length)
      (s z : List Bool) (hz : z∈carry i fs s) : z.length=s.length := by
    induction i generalizing s z with
    | zero => exact base _ _ hz
    | succ i ih =>
      cases s with
      | nil => contradiction
      | cons h t =>
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
        simp [ih _ _ hv]
  cases g with
  | rigid i =>
    refine go i rigidRows ?_ _ _ h
    intro s z hz
    match s with
    | [] | [_] => contradiction
    | a::b::t =>
      by_cases eq : a=b
      · simp [rigidRows,eq] at hz; rcases hz with rfl | rfl <;> rfl
      · simp [rigidRows,eq] at hz
  | switch i =>
    refine go i (switchRows m) ?_ _ _ h
    intro s z hz
    match s with
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => contradiction
    | a::b::c::d::e::t =>
      cases m <;> unfold switchRows at hz <;> simp only [Bool.false_eq_true,if_false,if_true] at hz
      all_goals split at hz
      all_goals first | contradiction | (simp at hz; rcases hz with rfl|rfl|rfl|rfl <;> rfl)

end DiceReduction.StrandCounts
