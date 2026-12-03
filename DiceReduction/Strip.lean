import Std

namespace DiceReduction.Strip

inductive Event where
  | birth (i : Nat) | death (i : Nat) | switch (i : Nat)
  deriving DecidableEq, Repr

inductive Gate where
  | rigid (i : Nat) | switch (i : Nat)
  deriving DecidableEq, Repr

def after : Nat → Event → Nat
  | a, .birth _ => a+2
  | a, .death _ => a-2
  | a, .switch _ => a

def usable : Nat → Event → Bool
  | a, .birth i => i ≤ a
  | a, .death i => i+2 ≤ a
  | a, .switch i => i+5 ≤ a

def peak : Nat → List Event → Nat
  | a, [] => a
  | a, e :: more => max a (peak (after a e) more)

theorem peak_bound (a : Nat) (es : List Event) : peak a es ≤ a + 2*es.length := by
  induction es generalizing a with
  | nil => simp [peak]
  | cons e es ih =>
    have rec := ih (after a e)
    cases e <;> simp [peak, after] at * <;> omega

/-- Slide the leftmost banked cup to i on birth, or slide a new cup back to
    the bank after capping i and i+1. Indices are zero-based. -/
def expand : Nat → Event → List Gate
  | a, .birth i => (List.range (a-i)).map fun j => .rigid (a-1-j)
  | a, .death i => .rigid i :: (List.range (a-(i+2))).map fun j => .rigid (i+1+j)
  | _, .switch i => [.switch i]

theorem expand_bound (a : Nat) (e : Event) : (expand a e).length ≤ a+1 := by
  cases e <;> simp [expand] <;> omega

/-- The last death is implemented by the bottom frame. Return none for an
    illegal event index or a word failing to finish on its last two lanes. -/
def lower (width : Nat) : Nat → List Event → Option (List Gate)
  | _, [] => none
  | a, [e] =>
    if a == 2 && e == .death 0 then
      some ((List.range (width/2-1)).map fun j => .rigid (2*j+1))
    else none
  | a, e :: f :: rest => do
    if !usable a e then none else
      let suffix ← lower width (after a e) (f :: rest)
      pure (expand a e ++ suffix)

def compile (es : List Event) : Option (Nat × List Gate) :=
  let width := max 6 (peak 0 es)
  (lower width 0 es).map (width, ·)

/-- A closed sweep word starts from an empty cut and finishes by capping
    its last two adjacent lanes. Intermediate cuts may return to zero. -/
def WellFormed : Nat → List Event → Prop
  | _, [] => False
  | a, [e] => a=2 ∧ e=.death 0
  | a, e::f::es => usable a e = true ∧ WellFormed (after a e) (f::es)

theorem lower_total {a : Nat} {es : List Event} (valid : WellFormed a es) (w : Nat) :
    ∃ gs, lower w a es = some gs := by
  match es with
  | [] => exact valid.elim
  | [e] =>
    obtain ⟨rfl,rfl⟩ := valid
    exact ⟨_,rfl⟩
  | e::f::rest =>
    obtain ⟨step,next⟩ := valid
    obtain ⟨tail,ok⟩ := lower_total next w
    exact ⟨expand a e ++ tail,by simp [lower,step,ok]⟩

theorem compile_total {es : List Event} (valid : WellFormed 0 es) :
    ∃ w gs, compile es = some (w,gs) := by
  obtain ⟨gs,ok⟩ := lower_total valid (max 6 (peak 0 es))
  exact ⟨max 6 (peak 0 es),gs,by simp [compile,ok]⟩

theorem lower_bound (w a : Nat) (es : List Event) (g : List Gate)
    (enough : peak a es ≤ w) (ok : lower w a es = some g) :
    g.length ≤ es.length*(w+1) := by
  match es with
  | [] => simp [lower] at ok
  | [e] =>
    unfold lower at ok
    split at ok
    · cases ok; simp; omega
    · contradiction
  | e :: f :: rest =>
    have ha : a ≤ w := Nat.le_trans (Nat.le_max_left _ _) enough
    have tailBound : peak (after a e) (f::rest) ≤ w :=
      Nat.le_trans (Nat.le_max_right _ _) enough
    cases q : lower w (after a e) (f::rest) with
    | none => simp [lower,q] at ok
    | some gs =>
      simp [lower,q] at ok
      obtain ⟨_, rfl⟩ := ok
      have rec := lower_bound w (after a e) (f::rest) gs tailBound q
      have len := expand_bound a e
      simp only [List.length_append, List.length_cons, Nat.succ_mul] at rec ⊢
      omega

theorem compile_size {es : List Event} {width : Nat} {g : List Gate}
    (ok : compile es = some (width,g)) :
    6 ≤ width ∧ width ≤ 6 + 2*es.length ∧ g.length ≤ es.length*(width+1) := by
  cases q : lower (max 6 (peak 0 es)) 0 es with
  | none => simp [compile,q] at ok
  | some gs =>
    simp [compile,q] at ok
    obtain ⟨rfl,rfl⟩ := ok
    have hp := peak_bound 0 es
    exact ⟨Nat.le_max_left _ _, by omega, lower_bound _ _ _ _ (Nat.le_max_right _ _) q⟩

/-- Required number of active columns, including both exterior columns of a
    switch. Rigid gates on the right border use a reflected third column. -/
def Fits (w : Nat) : Gate → Prop
  | .rigid i => i+2 ≤ w
  | .switch i => i+5 ≤ w

private theorem expand_fits {w a : Nat} {e : Event} (before : a ≤ w)
    (next : after a e ≤ w) (legal : usable a e = true) :
    ∀ g ∈ expand a e, Fits w g := by
  cases e with
  | birth i =>
    rintro g hg
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
    have _ := List.mem_range.mp hj
    simp [after] at next
    simp [Fits]; omega
  | death i =>
    intro g hg
    simp [usable] at legal
    rcases List.mem_cons.mp hg with rfl | rest
    · simp [Fits]; omega
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp rest
      have _ := List.mem_range.mp hj
      simp [Fits]; omega
  | switch i =>
    simp [expand,usable,Fits] at *
    omega

theorem peak_ge (a : Nat) (es : List Event) : a ≤ peak a es := by
  cases es with
  | nil => exact Nat.le_refl _
  | cons => exact Nat.le_max_left _ _

theorem lower_fits {w a : Nat} (es : List Event) {gs : List Gate}
    (enough : peak a es ≤ w) (ok : lower w a es = some gs) :
    ∀ g ∈ gs, Fits w g := by
  match es with
  | [] => simp [lower] at ok
  | [e] =>
    unfold lower at ok
    split at ok
    · cases ok
      intro g hg
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
      have _ := List.mem_range.mp hj
      simp [Fits]; omega
    · contradiction
  | e :: f :: rest =>
    have tailBound : peak (after a e) (f::rest) ≤ w :=
      Nat.le_trans (Nat.le_max_right _ _) enough
    cases q : lower w (after a e) (f::rest) with
    | none => simp [lower,q] at ok
    | some tail =>
      simp [lower,q] at ok
      obtain ⟨legal,rfl⟩ := ok
      intro g hg
      rcases List.mem_append.mp hg with head | more
      · exact expand_fits (Nat.le_trans (Nat.le_max_left _ _) enough)
          (Nat.le_trans (peak_ge _ _) tailBound) legal g head
      · exact lower_fits _ tailBound q g more

theorem compile_fits {es : List Event} {w : Nat} {gs : List Gate}
    (ok : compile es = some (w,gs)) : ∀ g ∈ gs, Fits w g := by
  cases q : lower (max 6 (peak 0 es)) 0 es with
  | none => simp [compile,q] at ok
  | some tail =>
    simp [compile,q] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact lower_fits _ (Nat.le_max_right _ _) q

end DiceReduction.Strip
