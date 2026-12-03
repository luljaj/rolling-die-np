import DiceReduction.CookBitStack

namespace DiceReduction.Plane.BitCompiler
open Cook.Bit

/-- Embed a routine in a larger register file while preserving the surrounding frame. -/
structure Frame (k n : Nat) where
  reg : Fin k → Fin n
  bank : Mem k → Mem n
  get : ∀ m i, bank m (reg i) = m i
  set : ∀ m i v, mset (bank m) (reg i) v = bank (mset m i v)

def mapAction (f : Fin k → Fin n) : DAction k X → DAction n X
  | .send x => .send x
  | .push j b x => .push (f j) b x
  | .pop j cont => .pop (f j) cont

def liftRoutine (f : Fin k → Fin n) (r : DRoutine k X) : DRoutine n X where
  S := r.S
  states := r.states
  init := r.init
  op q := mapAction f (r.op q)

private theorem action_frame (f : Frame k n) (a : DAction k X) (m : Mem k) :
    (mapAction f.reg a).exec (f.bank m) = ((a.exec m).1,f.bank (a.exec m).2) := by
  cases a <;> simp [mapAction,DAction.exec,f.get,f.set]

theorem lift_within (f : Frame k n) (r : DRoutine k X) (h : r.Within m cost x final) :
    (liftRoutine f.reg r).Within (f.bank m) cost x (f.bank final) := by
  have lift {q u t y v} (run : r.Runs q u t y v) :
      (liftRoutine f.reg r).Runs q (f.bank u) t y (f.bank v) := by
    induction run with
    | done hd => exact .done (by simp only [liftRoutine,action_frame f,hd])
    | more hd _ ih => exact .more (by simp only [liftRoutine,action_frame f,hd]) ih
  obtain ⟨t,ht,hr⟩ := h
  exact ⟨t,ht,lift hr⟩

/-- A register selection can be constructed simply by providing its finite inverse. -/
def select (reg : Fin k → Fin n) (back : Fin n → Option (Fin k))
    (left : ∀ i, back (reg i) = some i)
    (right : ∀ j i, back j = some i → reg i = j) (ctx : Mem n) : Frame k n where
  reg := reg
  bank m j := match back j with
    | some i => m i
    | none => ctx j
  get m i := by simp [left]
  set m i v := by
    funext j
    by_cases same : j = reg i
    · subst j; simp [left]
    · cases h : back j with
      | none => simp [mset,same,h]
      | some a =>
        have ne : a ≠ i := by intro ha; subst a; exact same (right j i h).symm
        simp [mset,same,h,ne]

end DiceReduction.Plane.BitCompiler
