import DiceReduction.PlaneBitCompilerScan
import DiceReduction.ClockedBitRoutine

namespace DiceReduction.GraphBit.Symbolic
open Cook Cook.Bit Cook.Bit.DRoutine Encoding Plane.BitCompiler

abbrev Entry := Nat × Nat

inductive Piece | bit (b : Bool) | neighbor (key : Nat) deriving Repr

def encodeEntry (kv : Entry) := unary kv.1 ++ unary kv.2
def encodePiece : Piece → Bits
  | .bit b => [false,b]
  | .neighbor i => true :: unary i

def pack (dict : List Entry) (ps : List Piece) :=
  encodeList encodeEntry dict ++ encodeList encodePiece ps

def valuesAt (i : Nat) (dict : List Entry) :=
  dict.flatMap fun kv => if kv.1 = i then unary kv.2 else []

def renderPiece (dict : List Entry) : Piece → Bits
  | .bit b => [b]
  | .neighbor i => valuesAt i dict

theorem foldOutput (f : A → Bits) (xs : List A) (acc : Bits) :
    xs.foldl (fun out a => (f a).reverse ++ out) acc = (xs.flatMap f).reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih => simp [ih,List.reverse_append,List.append_assoc]

def listAction (p : DRoutine k Unit) : Option Bool → DRoutine k (Option Unit)
  | some true => seq p (pure none)
  | _ => pure (some ())

def eachRecord (src : Fin k) (p : DRoutine k Unit) := loop (bind (pop src) (listAction p))

/-- Scan a self-delimiting list, threading an arbitrary semantic accumulator.
The transition bound is independent of the size of the surrounding stack file. -/
theorem eachRecord_run {A B : Type} (src : Fin k) (p : DRoutine k Unit) (enc : A → Bits)
    (mem : Bits → B → Mem k) (atSrc : ∀ x s, mem x s src = x)
    (drop : ∀ x s y, mset (mem x s) src y = mem y s)
    (put : B → A → B) (xs : List A) (rate : Nat)
    (body : ∀ a ∈ xs, ∀ rest st, p.Within (mem (enc a ++ rest) st) rate () (mem rest (put st a)))
    (tail : Bits) (st : B) :
    (eachRecord src p).Within (mem (encodeList enc xs ++ tail) st)
      (xs.length*(rate+2)+2) () (mem tail (xs.foldl put st)) := by
  induction xs generalizing st with
  | nil =>
    have read := within_pop_cons src (m:=mem (false::tail) st) (atSrc _ _)
    rw [drop] at read
    have stop := Within.bind (f:=listAction p) read (within_pure (some ()) _)
    simpa [eachRecord,encodeList] using Within.loop_done stop
  | cons a xs ih =>
    let rem := encodeList enc xs ++ tail
    have read := within_pop_cons src (m:=mem (true :: (enc a ++ rem)) st) (atSrc _ _)
    rw [drop] at read
    have run := body a (by simp) rem st
    have step := Within.bind (f:=listAction p) read (run.seq (within_pure (none : Option Unit) _))
    have rec := ih (fun b hb => body b (by simp [hb])) (put st a)
    have whole := Within.loop_more step rec
    simpa [eachRecord,encodeList,List.append_assoc,rem,Nat.succ_mul,Nat.add_comm,Nat.add_assoc,
      Nat.add_left_comm] using whole

theorem encodeList_length_le (enc : A → Bits) (xs : List A) : xs.length ≤ (encodeList enc xs).length := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [encodeList]; omega

theorem entry_length_le (enc : A → Bits) {a : A} {xs : List A} (h : a ∈ xs) :
    (enc a).length ≤ (encodeList enc xs).length := by
  induction xs with
  | nil => contradiction
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [encodeList]; omega
    · have := ih h; simp [encodeList]; omega

end DiceReduction.GraphBit.Symbolic
