import DiceReduction.StrandCounts

namespace DiceReduction.StrandCounts

private theorem cup_zero (i : Nat) : atLane i cup (fun _ => 0) = fun _ => 0 := by
  induction i with
  | zero =>
    funext xs; match xs with
    | [] | [_] => rfl
    | _::_::_ => simp [atLane,cup]
  | succ i ih =>
    funext xs
    match xs with
    | [] => rfl
    | _::t => exact congrFun ih t

private theorem cup_add (i : Nat) (f g : State) :
    atLane i cup (fun xs => f xs + g xs) = fun xs => atLane i cup f xs + atLane i cup g xs := by
  induction i generalizing f g with
  | zero =>
    funext xs
    match xs with
    | [] | [_] => rfl
    | a::b::_ => by_cases h : a=b <;> simp [atLane,cup,h]
  | succ i ih =>
    funext xs
    match xs with
    | [] => rfl
    | h::t => exact congrFun (ih (fun z => f (h::z)) (fun z => g (h::z))) t

/-- Move a banked cup past a birth strictly to its left, adjusting the lane
    number by the two new strands. -/
theorem commute_cups (i d : Nat) (f : State) :
    atLane i cup (atLane (i+d) cup f) = atLane (i+d+2) cup (atLane i cup f) := by
  induction i generalizing f with
  | zero =>
    simp only [Nat.zero_add]
    funext xs
    match xs with
    | [] | [_] => rfl
    | a::b::t =>
      change (if a=b then atLane d cup f t else 0) =
        atLane d cup (fun z => if a=b then f z else 0) t
      by_cases eq : a=b <;> simp [eq,cup_zero]
  | succ i ih =>
    funext xs
    match xs with
    | [] => rfl
    | h::t =>
      simp only [Nat.succ_add,atLane,onRight]
      exact congrFun (ih (fun z => f (h::z))) t

/-- Move a banked cup past a death of two active lanes. -/
theorem commute_cap_cup (i d : Nat) (f : State) :
    atLane i cap (atLane (i+d+2) cup f) = atLane (i+d) cup (atLane i cap f) := by
  induction i generalizing f with
  | zero =>
    simp only [Nat.zero_add]
    funext xs
    exact (congrFun (cup_add d (fun z => f (false::false::z))
      (fun z => f (true::true::z))) xs).symm
  | succ i ih =>
    funext xs
    match xs with
    | [] => simp [Nat.succ_add,atLane,onRight]
    | h::t =>
      simp only [Nat.succ_add,atLane,onRight]
      exact congrFun (ih (fun z => f (h::z))) t

/-- k independent inactive cups beginning just after active lane a-1. -/
def bank (a : Nat) : Nat → Op
  | 0, f => f
  | k+1, f => atLane a cup (bank a k f)

theorem birth_bank {i a : Nat} (hi : i ≤ a) (k : Nat) (f : State) :
    atLane i cup (bank a k f) = bank (a+2) k (atLane i cup f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change atLane i cup (atLane a cup (bank a k f)) = atLane (a+2) cup _
    have move := commute_cups i (a-i) (bank a k f)
    rw [show i+(a-i)=a by omega] at move
    rw [move,ih]

theorem death_bank {i a : Nat} (hi : i+2 ≤ a) (k : Nat) (f : State) :
    atLane i cap (bank a k f) = bank (a-2) k (atLane i cap f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change atLane i cap (atLane a cup (bank a k f)) = atLane (a-2) cup _
    have move := commute_cap_cup i (a-i-2) (bank a k f)
    rw [show i+(a-i-2)+2=a by omega,show i+(a-i-2)=a-2 by omega] at move
    rw [move,ih]

/-- The incoming cap colors are free independently. The bottom colors must
    obey the two bottom caps; the through strand supplies the remaining
    upper color. Ports are listed left to right on both horizontal cuts. -/
def switchAction (right : Bool) (f : State) : State := fun xs => match xs with
  | a::b::c::d::e::tail =>
    if right then
      if b=c ∧ d=e then
        f (false::false::false::false::a::tail) + f (false::false::true::true::a::tail) +
        f (true::true::false::false::a::tail) + f (true::true::true::true::a::tail)
      else 0
    else
      if a=b ∧ c=d then
        f (e::false::false::false::false::tail) + f (e::false::false::true::true::tail) +
        f (e::true::true::false::false::tail) + f (e::true::true::true::true::tail)
      else 0
  | _ => 0

private theorem cup_past_switch (m : Bool) (d : Nat) (f : State) :
    switchAction m (atLane (d+5) cup f) = atLane (d+5) cup (switchAction m f) := by
  funext xs
  match xs with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => rfl
  | a::b::c::e::g::t =>
    cases m
    · by_cases h : a=b ∧ c=e <;>
        simp [switchAction,atLane,onRight,h,cup_add,cup_zero]
    · by_cases h : b=c ∧ e=g <;>
        simp [switchAction,atLane,onRight,h,cup_add,cup_zero]

theorem commute_switch_cup (m : Bool) (i d : Nat) (f : State) :
    atLane i (switchAction m) (atLane (i+d+5) cup f) =
    atLane (i+d+5) cup (atLane i (switchAction m) f) := by
  induction i generalizing f with
  | zero => simpa only [Nat.zero_add] using cup_past_switch m d f
  | succ i ih =>
    funext xs
    match xs with
    | [] => rfl
    | h::t =>
      simp only [Nat.succ_add,atLane,onRight]
      exact congrFun (ih (fun z => f (h::z))) t

theorem switch_bank (m : Bool) {i a : Nat} (hi : i+5 ≤ a) (k : Nat) (f : State) :
    atLane i (switchAction m) (bank a k f) = bank a k (atLane i (switchAction m) f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change atLane i _ (atLane a cup (bank a k f)) = atLane a cup _
    have move := commute_switch_cup m i (a-i-5) (bank a k f)
    rw [show i+(a-i-5)+5=a by omega] at move
    rw [move,ih]

end DiceReduction.StrandCounts
