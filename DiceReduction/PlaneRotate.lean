import DiceReduction.PlaneBoxes

namespace DiceReduction.Plane
open Strip StrandCounts

def wrap (word : List Event) : List Event :=
  .birth 0 :: word.map (liftEvent 1) ++ [.death 0]

def rotateWord {A} (xs : List A) : List A :=
  match xs.reverse with | [] => [] | b::t => b::t.reverse

@[simp] theorem rotate_concat {A} (xs : List A) (b : A) :
    rotateWord (xs++[b]) = b::xs := by simp [rotateWord]

def Inserts (mode : Bool) (word : List Event) (k : Nat) (test : List Bool → Bool) : Prop :=
  ∀ (pre xs tail : List Bool) (f : State), xs.length = k →
    run mode (word.map (liftEvent pre.length)) f (pre ++ (xs++tail)) =
      if test xs then f (pre++tail) else 0

theorem wrap_inserts {mode w k pred} (h : Inserts mode w k pred) (pos : 0<k) :
    Inserts mode (wrap w) k (fun xs => pred (rotateWord xs)) := by
  intro pre xs rest f sz
  obtain emp | ⟨mid,last,he⟩ := xs.eq_nil_or_concat
  · subst xs; simp at sz; omega
  · simp only [List.concat_eq_append] at he; subst xs
    simp only [rotate_concat]
    have transport := congrFun (run_offset mode (wrap w) pre f) ((mid++[last])++rest)
    rw [transport]
    let g : State := fun t => f (pre++t)
    have ring (b : Bool) :
        run mode (w.map (liftEvent 1)) (cup g) (b::b::(mid ++ last::rest)) =
        if pred (b::mid) then (if b=last then g rest else 0) else 0 := by
      have inner := h [b] (b::mid) (last::rest) (cup g) (by simpa using sz)
      simpa [cup] using inner
    change run mode (wrap w) g ((mid ++ [last])++rest) = _
    simp only [wrap,run,List.foldl_cons,List.foldl_append,List.foldl_nil,act,atLane]
    change cap (run mode (w.map (liftEvent 1)) (cup g)) ((mid++[last])++rest) = _
    simp only [List.append_assoc,List.singleton_append,cap,ring]
    cases last <;> cases pred (false::mid) <;> cases pred (true::mid) <;> simp_all [g]

def rotateBox : Nat → BoxKind → List Event
  | 0,kind => boxEvents kind
  | n+1,kind => wrap (rotateBox n kind)

def rotateColors : Nat → List Bool → List Bool
  | 0,xs => xs
  | n+1,xs => rotateColors n (rotateWord xs)

theorem rotated_inserts (kind : BoxKind) (mode : Bool) (turns : Nat) :
    Inserts mode (rotateBox turns kind) (arity kind) (fun xs => acceptsBox kind mode (rotateColors turns xs)) := by
  induction turns with
  | zero => exact fun pre xs rest f len => box_insert kind mode pre xs rest len f
  | succ k ih =>
    exact wrap_inserts ih (by cases kind <;> decide)

theorem rotated_size (kind : BoxKind) (q : Nat) :
    (rotateBox q kind).length = (boxEvents kind).length + 2*q := by
  induction q with
  | zero => rfl
  | succ q ih => simp [rotateBox,wrap,ih]; omega

end DiceReduction.Plane