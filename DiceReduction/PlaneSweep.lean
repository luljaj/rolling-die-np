import DiceReduction.PlaneRotate

namespace DiceReduction.Plane
open Strip

/-- Canonical output order of the isolated kind, with actual pin identifiers. -/
structure Disk (A : Type) where
  id : Nat
  kind : BoxKind
  pins : List A
  size : pins.length = arity kind

inductive Macro where
  | box (id : Nat) (kind : BoxKind) (turns offset : Nat)
  | join (offset : Nat)
deriving Repr

def Macro.events : Macro → List Event
  | .box _ k q i => (rotateBox q k).map (liftEvent i)
  | .join i => [.death i]

structure Hit (A B : Type) where
  pre : List A
  val : A
  post : List A
  info : B

/-- Recover both sides of the first item whose search succeeds. -/
def search {A B} (test : A → Option B) : List A → Option (Hit A B)
  | [] => none
  | a::more => match test a with
    | some b => some ⟨[],a,more,b⟩
    | none => (search test more).map fun h => {h with pre := a::h.pre}

theorem search_sound {A B f xs h} (ok : @search A B f xs = some h) :
    xs = h.pre ++ h.val::h.post ∧ f h.val = some h.info := by
  induction xs generalizing h with
  | nil => simp [search] at ok
  | cons a more ih =>
    cases eqv : f a with
    | some b => simp [search,eqv] at ok; subst h; exact ⟨rfl,eqv⟩
    | none =>
      cases hm : search f more with
      | none => simp [search,eqv,hm] at ok
      | some z =>
        simp [search,eqv,hm] at ok
        subst h
        obtain ⟨split,g⟩ := ih hm
        exact ⟨congrArg (a::·) split,g⟩

theorem search_absent {A B f xs} : @search A B f xs = none ↔ ∀ x ∈ xs, f x = none := by
  induction xs with
  | nil => simp [search]
  | cons a more ih =>
    cases eqv : f a with
    | some b => simp [search,eqv]
    | none => simp [search,eqv,ih]

def lookupPin {A} [DecidableEq A] (target : A) : List A → Option (Hit A Unit) :=
  search (fun a => if a=target then some () else none)

private theorem pin_found {A} [DecidableEq A] {a : A} {xs h} (ok : lookupPin a xs = some h) :
    xs = h.pre ++ a :: h.post ∧ h.val = a := by
  obtain ⟨split,check⟩ := search_sound ok
  have hit : h.val = a := by
    by_cases he : h.val = a
    · exact he
    · simp [he] at check
  exact ⟨by simpa [hit] using split,hit⟩

private theorem pin_absent {A} [DecidableEq A] (a : A) (xs) :
    lookupPin a xs = none ↔ a ∉ xs := by
  simp [lookupPin,search_absent]
  exact ⟨fun h ha => h a ha rfl, fun h x hx e => h (e ▸ hx)⟩

abbrev Attachment (A : Type) := Hit A (Hit (Disk A) (Hit A Unit))

def attachment {A} [DecidableEq A] (mate : A → A) (ends : List A) (todo : List (Disk A)) :
    Option (Attachment A) :=
  search (fun a => search (fun box => lookupPin (mate a) box.pins) todo) ends

theorem no_attachment {A} [DecidableEq A] {m : A → A} {ends todo} :
    attachment m ends todo = none ↔ ∀ a ∈ ends, ∀ b ∈ todo, m a ∉ b.pins := by
  simp [attachment,search_absent,pin_absent]

def openEnds {A} (h : Attachment A) : List A :=
  h.pre ++ (h.info.info.post ++ h.info.info.pre) ++ h.post

def remaining {A} (h : Attachment A) : List (Disk A) :=
  h.info.pre ++ h.info.post

def additions {A} (h : Attachment A) : List Macro :=
  [.box h.info.val.id h.info.val.kind h.info.info.pre.length (h.pre.length+1),
   .join h.pre.length]

inductive Growth (A : Type) where
  | success (commands : List Macro) (ends : List A)
  | disconnected
  | fuelExhausted

def grow {A} [DecidableEq A] (mate : A → A) :
    Nat → List A → List (Disk A) → Growth A
  | _,ends,[] => .success [] ends
  | 0,_,_::_ => .fuelExhausted
  | fuel+1,ends,b::bs =>
    match attachment mate ends (b::bs) with
    | none => .disconnected
    | some h => match grow mate fuel (openEnds h) (remaining h) with
      | .success cmds final => .success (additions h ++ cmds) final
      | .disconnected => .disconnected
      | .fuelExhausted => .fuelExhausted

/-- A checked derivation of every tree attachment and its surviving cyclic
order. Starting at the joined pins leaves precisely the pins after the
new disk's attachment, then those before it. -/
inductive Splices {A} (m : A → A) :
    List A → List (Disk A) → List Macro → List A → Prop where
  | finish (xs) : Splices m xs [] [] xs
  | attach {p u s dp b ds left right more final} :
    b.pins = left ++ m u :: right →
    Splices m (p ++ (right ++ left) ++ s) (dp++ds) more final →
    Splices m (p ++ u::s) (dp ++ b::ds)
      (.box b.id b.kind left.length (p.length+1) :: .join p.length :: more) final

/-- A genuine separation: residual components in the old disk and unused
boxes cannot attach by any exterior edge. The recursion records the
tree used to expose that cut. -/
inductive Stuck {A} (m : A → A) : List A → List (Disk A) → Prop where
  | cut {xs todo} : todo ≠ [] → (∀ a ∈ xs, ∀ b ∈ todo, m a ∉ b.pins) → Stuck m xs todo
  | attach {p u s dp b ds left right} :
    b.pins = left ++ m u :: right →
    Stuck m (p ++ (right ++ left) ++ s) (dp++ds) →
    Stuck m (p ++ u::s) (dp ++ b::ds)

theorem attach_spec {A} [DecidableEq A] {m : A → A} {xs todo h}
    (ok : attachment m xs todo = some h) :
    xs = h.pre ++ h.val :: h.post ∧
    todo = h.info.pre ++ h.info.val :: h.info.post ∧
    h.info.val.pins = h.info.info.pre ++ m h.val :: h.info.info.post := by
  obtain ⟨hx,hb⟩ := search_sound ok
  obtain ⟨ht,hp⟩ := search_sound hb
  exact ⟨hx,ht,(pin_found hp).1⟩

theorem growth_correct {A} [DecidableEq A] (m : A → A) (xs : List A)
    (todo : List (Disk A)) (fuel : Nat) (enough : todo.length ≤ fuel) :
    match grow m fuel xs todo with
    | .success cmds final => Splices m xs todo cmds final
    | .disconnected => Stuck m xs todo
    | .fuelExhausted => False := by
  induction fuel generalizing xs todo with
  | zero =>
    have emp : todo = [] := List.length_eq_zero_iff.mp (by omega)
    subst todo; exact .finish xs
  | succ fuel ih =>
    cases todo with
    | nil => exact .finish xs
    | cons b bs =>
      simp only [grow]
      cases opt : attachment m xs (b::bs) with
      | none => exact .cut (by simp) (no_attachment.mp opt)
      | some h =>
        obtain ⟨hx,ht,hp⟩ := attach_spec opt
        have len := congrArg List.length ht
        have shrinks : (remaining h).length ≤ fuel := by
          simp [remaining] at len ⊢; simp at enough; omega
        have rec := ih (openEnds h) (remaining h) shrinks
        cases result : grow m fuel (openEnds h) (remaining h) with
        | disconnected =>
          rw [result] at rec
          simp only [result]
          rw [hx,ht]
          exact Stuck.attach hp rec
        | fuelExhausted => simp [result] at rec
        | success cmds final =>
          rw [result] at rec
          simp only [result]
          rw [hx,ht]
          exact Splices.attach hp rec

theorem splice_bounds {A m xs todo cmds final} (h : @Splices A m xs todo cmds final) :
    cmds.length = 2*todo.length ∧ final.length ≤ xs.length + 8*todo.length ∧
    (cmds.flatMap Macro.events).length ≤ 27*todo.length := by
  induction h with
  | finish => simp
  | @attach p u s dp b ds l r more final row _ ih =>
    have len := congrArg List.length row
    have ar := b.size
    have cap : arity b.kind ≤ 10 := by cases b.kind <;> decide
    have base : (boxEvents b.kind).length ≤ 6 := by cases b.kind <;> decide
    simp at len
    simp [List.flatMap_cons,Macro.events,rotated_size] at ih ⊢
    omega

end DiceReduction.Plane
