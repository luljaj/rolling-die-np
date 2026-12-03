import DiceReduction.StripSemantics

namespace DiceReduction.StrandCounts
open Strip

theorem cup_support (i n : Nat) {f : State} (live : AtLeast n f) :
    AtLeast (n+2) (atLane i cup f) := by
  induction i generalizing n f with
  | zero =>
    intro xs short
    match xs with
    | [] | [_] => rfl
    | a::b::t =>
      have z : f t = 0 := live t (by simp at short; omega)
      simp [atLane,cup,z]
  | succ i ih =>
    intro xs short
    match xs with
    | [] => rfl
    | h::t =>
      change atLane i cup (fun z => f (h::z)) t = 0
      apply ih (n := n-1)
      · intro z small; apply live; simp; omega
      · simp at short; omega

theorem cap_support (i n : Nat) {f : State} (live : AtLeast (n+2) f) :
    AtLeast n (atLane i cap f) := by
  induction i generalizing n f with
  | zero =>
    intro xs short
    simp [atLane,cap,live _ (show (false::false::xs).length<n+2 by simp; omega),
      live _ (show (true::true::xs).length<n+2 by simp; omega)]
  | succ i ih =>
    intro xs short
    match xs with
    | [] => rfl
    | h::t =>
      change atLane i cap (fun z => f (h::z)) t = 0
      apply ih (n := n-1)
      · intro z small; apply live
        simp at short ⊢; omega
      · simp at short; omega

theorem rigid_support {n : Nat} (i : Nat) {f : State} (live : AtLeast (n+2) f) :
    AtLeast (n+2) (atLane i rigid f) := by
  rw [rigid_factors]
  exact cup_support _ _ (cap_support _ _ live)

theorem switch_support (m : Bool) (i n : Nat) {f : State} (live : AtLeast n f) :
    AtLeast n (atLane i (switchAction m) f) := by
  induction i generalizing n f with
  | zero =>
    intro xs hx
    match xs with
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => rfl
    | a::b::c::d::e::t =>
      have lt (x₁ x₂ x₃ x₄ x₅ : Bool) : f (x₁::x₂::x₃::x₄::x₅::t) = 0 :=
        live _ hx
      cases m <;> simp [atLane,switchAction,lt]
  | succ i ih =>
    intro xs short
    match xs with
    | [] => rfl
    | h::t =>
      change atLane i (switchAction m) (fun z => f (h::z)) t = 0
      apply ih (n := n-1)
      · intro z small; apply live; simp; omega
      · simp at short; omega

theorem bank_support (a k : Nat) {f : State} (live : AtLeast a f) :
    AtLeast (a+2*k) (bank a k f) := by
  induction k with
  | zero => simpa [bank] using live
  | succ k ih =>
    have h := cup_support a _ ih
    simpa only [bank, Nat.mul_succ, Nat.add_assoc] using h

theorem bank_rightmost (a k : Nat) (f : State) :
    bank a (k+1) f = atLane (a+2*k) cup (bank a k f) := by
  induction k with
  | zero => simp [bank]
  | succ k ih =>
    change atLane a cup (bank a (k+1) f) = _
    conv => lhs; rw [ih]
    rw [commute_cups]
    simp [bank,Nat.mul_succ,Nat.add_assoc]

theorem rigid_before_cup {a i : Nat} (hi : i+2 ≤ a) (f : State) :
    atLane i rigid (atLane a cup f) = atLane a cup (atLane i rigid f) := by
  have move := commute_cap_cup i (a-i-2) f
  rw [show i+(a-i-2)+2=a by omega,show i+(a-i-2)=a-2 by omega] at move
  have slide := commute_cups i (a-i-2) (atLane i cap f)
  rw [show i+(a-i-2)=a-2 by omega, show a-2+2=a by omega] at slide
  rw [rigid_factors,move,slide,rigid_factors]

end DiceReduction.StrandCounts
