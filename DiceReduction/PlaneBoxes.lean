import DiceReduction.StripSemantics
import DiceReduction.PlaneCapColors

namespace DiceReduction.Plane
open Strip StrandCounts

def act (mode : Bool) : Event → Op
  | .birth i => atLane i cup
  | .death i => atLane i cap
  | .switch i => atLane i (switchAction mode)

def run (mode : Bool) (word : List Event) (f : State) : State :=
  word.foldl (fun g e => act mode e g) f

def liftEvent (offset : Nat) : Event → Event
  | .birth i => .birth (offset+i)
  | .death i => .death (offset+i)
  | .switch i => .switch (offset+i)

private theorem atShift (pre : List Bool) (i : Nat) (op : Op) (f : State) :
    (fun xs => atLane (pre.length+i) op f (pre++xs)) =
       atLane i op (fun t => f (pre++t)) := by
  induction pre generalizing f with
  | nil => simp
  | cons x xs ih =>
    simpa [Nat.succ_add,atLane,onRight] using ih (fun t => f (x::t))

theorem run_offset (mode : Bool) (word : List Event) (pre : List Bool) (f : State) :
    (fun xs => run mode (word.map (liftEvent pre.length)) f (pre++xs)) =
    run mode word (fun t => f (pre++t)) := by
  induction word generalizing f with
  | nil => rfl
  | cons e es ih =>
    change (fun xs => run mode (es.map _) (act mode (liftEvent pre.length e) f) (pre++xs)) = _
    rw [ih]
    cases e <;> simp only [run,List.foldl_cons,liftEvent,act,atShift]

/-- A block acts on the first k colors independently of the remaining
suffix and of any common scalar on the input state. -/
def TailFactor (k : Nat) (f g : State) (tail : List Bool) (z : Nat) : Prop :=
  ∀ xs, xs.length = k → f (xs++tail) = g xs*z

private theorem liftRight {tail z k l op}
    (law : ∀ f g, TailFactor k f g tail z → TailFactor l (op f) (op g) tail z) :
    ∀ f g, TailFactor (k+1) f g tail z → TailFactor (l+1) (onRight op f) (onRight op g) tail z := by
  intro f g h xs len
  cases xs with
  | nil => simp at len
  | cons a xs =>
    have small := fun ys (hy : ys.length=k) => h (a::ys) (by simp [hy])
    exact law (fun ys => f (a::ys)) (fun ys => g (a::ys)) small _ (by simpa using len)

private theorem liftLanes {tail z k l op}
    (law : ∀ f g, TailFactor k f g tail z → TailFactor l (op f) (op g) tail z) (i) :
    ∀ f g, TailFactor (i+k) f g tail z → TailFactor (i+l) (atLane i op f) (atLane i op g) tail z := by
  induction i with
  | zero => simpa [atLane] using law
  | succ i ih => simpa [Nat.succ_add,atLane] using liftRight ih

private theorem cup_factor {k tail z} (f g : State) (h : TailFactor k f g tail z) :
    TailFactor (k+2) (cup f) (cup g) tail z := by
  intro xs len
  match xs with
  | [] | [_] => simp at len
  | a::b::rest =>
    have eqv := h rest (by simp at len; omega)
    by_cases he : a=b <;> simp [cup,he,eqv]

private theorem cap_factor {k tail z} (f g : State) (h : TailFactor (k+2) f g tail z) :
    TailFactor k (cap f) (cap g) tail z := by
  intro xs len
  have hf := h (false::false::xs) (by simp [len])
  have ht := h (true::true::xs) (by simp [len])
  simp only [List.cons_append] at hf ht
  simp [cap,hf,ht,Nat.add_mul]

private theorem switch_factor {k tail z} (mode : Bool) (f g : State)
    (h : TailFactor (k+5) f g tail z) :
    TailFactor (k+5) (switchAction mode f) (switchAction mode g) tail z := by
  intro xs len
  match xs with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp at len
  | a::b::c::d::e::rest =>
    have small : rest.length = k := by simp at len; omega
    have term (p q r s t : Bool) := h (p::q::r::s::t::rest) (by simp [small])
    simp only [List.cons_append] at term
    cases mode <;> simp only [List.cons_append,switchAction,Bool.false_eq_true,↓reduceIte]
    all_goals split <;> simp [term,Nat.add_mul]

theorem event_factor {a tail z} (mode : Bool) (e : Event) (ok : usable a e = true)
    {f g} (h : TailFactor a f g tail z) :
    TailFactor (after a e) (act mode e f) (act mode e g) tail z := by
  cases e with
  | birth i =>
    have le : i ≤ a := by simpa [usable] using ok
    have law := liftLanes (k := a-i) (tail:=tail) (z:=z) cup_factor i f g
    simpa [act,after,show i + (a-i) = a by omega,
      show i + (a-i+2) = a+2 by omega] using law (by simpa [show i+(a-i)=a by omega] using h)
  | death i =>
    have le : i+2 ≤ a := by simpa [usable] using ok
    have law := liftLanes (k := a-i-2+2) (l := a-i-2) (tail:=tail) (z:=z) cap_factor i f g
    simpa [act,after,show i+(a-i-2)=a-2 by omega] using
      law (by simpa [show i+(a-i-2+2)=a by omega] using h)
  | switch i =>
    have le : i+5 ≤ a := by simpa [usable] using ok
    have law := liftLanes (k := a-i-5+5) (tail:=tail) (z:=z) (switch_factor mode) i f g
    simpa [act,after,show i+(a-i-5+5)=a by omega] using
      law (by simpa [show i+(a-i-5+5)=a by omega] using h)

def widths : Nat → List Event → Option Nat
  | a,[] => some a
  | a,e::es => if usable a e then widths (after a e) es else none

theorem word_factor {a b tail z} (mode : Bool) (es : List Event) (ok : widths a es = some b)
    {f g} (h : TailFactor a f g tail z) :
    TailFactor b (run mode es f) (run mode es g) tail z := by
  induction es generalizing a f g with
  | nil => simp [widths] at ok; subst b; exact h
  | cons e es ih =>
    have valid : usable a e = true := by
      cases he : usable a e <;> simp_all [widths]
    exact ih (by simpa [widths,valid] using ok) (event_factor mode e valid h)

/-- Fixed joins and isolated disk marks are emitted as small boxes, so
fixed circuits are retained without a separate suppression pass. -/
inductive BoxKind where | mark | fixed | binary deriving DecidableEq, Repr

def arity : BoxKind → Nat
  | .mark => 2 | .fixed => 6 | .binary => 10

def boxEvents : BoxKind → List Event
  | .mark => [.birth 0]
  | .fixed => [.birth 0,.birth 1,.birth 3]
  | .binary => [.birth 0,.birth 1,.birth 2,.birth 3,.birth 4,.switch 5]

def allWords : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (allWords k).map (false::·) ++ (allWords k).map (true::·)

theorem word_listed (xs : List Bool) : xs ∈ allWords xs.length := by
  induction xs with
  | nil => simp [allWords]
  | cons x xs ih =>
    simp only [List.length_cons,allWords,List.mem_append]
    cases x with
    | false => exact Or.inl (List.mem_map.mpr ⟨_,ih,rfl⟩)
    | true => exact Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩)

/-- For the isolated binary box, the exposed physical pin numbers from
left to right are 4,3,2,1,0,9,8,7,6,5. The lookup (14-p) mod 10
therefore converts physical pin number p to its exposed lane. -/
def acceptsBox (kind : BoxKind) (mode : Bool) (xs : List Bool) : Bool :=
  match kind with
  | .mark => xs[0]! == xs[1]!
  | .fixed => xs[0]! == xs[5]! && xs[1]! == xs[2]! && xs[3]! == xs[4]!
  | .binary =>
    let exits := if mode then DiceSwitch.rightExits else DiceSwitch.leftExits
    (List.finRange 10).all fun p =>
      match exits[p.val]! with
      | none => false
      | some q => xs[(14-p.val)%10]! == xs[(14-q.val)%10]!

private theorem canonical_coeff : ∀ (kind : BoxKind) (mode : Bool),
    (allWords (arity kind)).all (fun xs =>
      run mode (boxEvents kind) (delta []) xs == (if acceptsBox kind mode xs then 1 else 0)) = true := by
  intro kind
  cases kind <;> (set_option maxRecDepth 20000 in
    set_option maxHeartbeats 0 in
    decide)

theorem box_insert (kind : BoxKind) (mode : Bool) (pre xs rest : List Bool)
    (sz : xs.length = arity kind) (f : State) :
    run mode ((boxEvents kind).map (liftEvent pre.length)) f (pre ++ (xs++rest)) =
      if acceptsBox kind mode xs then f (pre++rest) else 0 := by
  have hpre := congrFun (run_offset mode (boxEvents kind) pre f) (xs++rest)
  rw [hpre]
  let g : State := fun t => f (pre++t)
  have initial : TailFactor 0 g (delta []) rest (g rest) := by
    intro t ht
    have et : t = [] := List.length_eq_zero_iff.mp ht
    subst t; simp [delta]
  have ok : widths 0 (boxEvents kind) = some (arity kind) := by cases kind <;> rfl
  have scaled := word_factor mode _ ok initial xs sz
  have listed := word_listed xs
  rw [sz] at listed
  have coeff := beq_iff_eq.mp ((List.all_eq_true.mp (canonical_coeff kind mode)) _ listed)
  rw [scaled,coeff]
  cases acceptsBox kind mode xs <;> simp [g]

end DiceReduction.Plane