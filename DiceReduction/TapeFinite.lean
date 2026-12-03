import DiceReduction.TableauSize
import Std

namespace DiceReduction.Cook.Tape

/-- Explicit finite enumeration. Enumeration need not be duplicate-free:
encode chooses the first occurrence, and decode recovers its value. -/
structure Listing (α : Type) where
  values : List α
  complete : ∀ a, a ∈ values

namespace Listing

def encode {α} [DecidableEq α] (l : Listing α) (a : α) : Fin l.values.length :=
  ⟨l.values.idxOf a,List.idxOf_lt_length (l.complete a)⟩

def decode {α} (l : Listing α) (i : Fin l.values.length) : α := l.values[i.val]

@[simp] theorem decode_encode {α} [DecidableEq α] (l : Listing α) (a : α) :
    l.decode (l.encode a) = a := by
  have first {xs : List α} (h : a ∈ xs) : xs[xs.idxOf a]'(List.idxOf_lt_length h) = a := by
    induction xs with
    | nil => simp at h
    | cons b xs ih =>
      by_cases eq : a=b
      · subst b; simp
      · have mem := (List.mem_cons.mp h).resolve_left eq
        simp [List.idxOf_cons,cond_eq_if,eq,Ne.symm eq,ih mem]
  exact first (l.complete a)

def fin (n : Nat) : Listing (Fin n) := ⟨List.finRange n,fun i => List.mem_ofFn.mpr ⟨i,rfl⟩⟩
def bool : Listing Bool := ⟨[false,true],fun a => by cases a <;> simp⟩

def option {α} (l : Listing α) : Listing (Option α) :=
  ⟨none::l.values.map some, fun o => by cases o <;> simp [l.complete]⟩

def prod {α β} (l : Listing α) (r : Listing β) : Listing (α × β) :=
  ⟨l.values.flatMap (fun a => r.values.map (fun b => (a,b))),fun ⟨a,b⟩ =>
    List.mem_flatMap.mpr ⟨a,l.complete a,List.mem_map.mpr ⟨b,r.complete b,rfl⟩⟩⟩

def fn {α} (l : Listing α) : (k : Nat) → Listing (Fin k → α)
  | 0 => ⟨[fun i => Fin.elim0 i],fun f => by simp; funext i; exact i.elim0⟩
  | k+1 =>
    let tails := fn l k
    ⟨l.values.flatMap (fun a => tails.values.map (fun t => Fin.cases a t)),fun f =>
      List.mem_flatMap.mpr ⟨f 0,l.complete _,List.mem_map.mpr
        ⟨fun i => f i.succ,tails.complete _,by funext i; cases i using Fin.cases <;> rfl⟩⟩⟩

end Listing

/-- Typed notation for exactly one read, one write, and one move. It is
compiled to Cook.Turing using explicit fixed finite tables. -/
structure Machine (Q Γ : Type) where
  initial : Q
  accept : Q → Bool
  blank : Γ
  inputSymbol : Bool → Γ
  transition : Q → Γ → Bool → Q × Γ × Motion

structure Snapshot (Q Γ : Type) where
  state : Q
  head : Nat
  tape : Nat → Γ

def Machine.start (P : Machine Q Γ) (x : List Bool) : Snapshot Q Γ :=
  ⟨P.initial,0,fun i => (x[i]?.map P.inputSymbol).getD P.blank⟩

def Machine.step (P : Machine Q Γ) (s : Snapshot Q Γ) (b : Bool) : Snapshot Q Γ :=
  let (q,d,m) := P.transition s.state (s.tape s.head) b
  ⟨q,m.move s.head,fun i => if i=s.head then d else s.tape i⟩

def Machine.compile [DecidableEq Q] [DecidableEq Γ] (P : Machine Q Γ)
    (qs : Listing Q) (ds : Listing Γ) : Turing qs.values.length ds.values.length where
  initial := qs.encode P.initial
  accept i := P.accept (qs.decode i)
  blank := ds.encode P.blank
  inputSymbol b := ds.encode (P.inputSymbol b)
  transition i j b :=
    let (q,d,m) := P.transition (qs.decode i) (ds.decode j) b
    (qs.encode q,ds.encode d,m)

def Snapshot.encode [DecidableEq Q] [DecidableEq Γ] (s : Snapshot Q Γ) (qs : Listing Q) (ds : Listing Γ) :
    Config qs.values.length ds.values.length := ⟨qs.encode s.state,s.head,fun i => ds.encode (s.tape i)⟩

theorem compile_start [DecidableEq Q] [DecidableEq Γ] (P : Machine Q Γ) (qs : Listing Q) (ds : Listing Γ) (x) :
    (P.compile qs ds).start x = (P.start x).encode qs ds := by
  unfold Turing.start Machine.compile Machine.start Snapshot.encode
  congr 1
  funext i
  change ((x[i]?).map (fun b => ds.encode (P.inputSymbol b))).getD (ds.encode P.blank) =
    ds.encode (((x[i]?).map P.inputSymbol).getD P.blank)
  cases x[i]? <;> rfl

theorem compile_step [DecidableEq Q] [DecidableEq Γ] (P : Machine Q Γ) (qs : Listing Q) (ds : Listing Γ)
    (s : Snapshot Q Γ) (b : Bool) :
    (P.compile qs ds).step (s.encode qs ds) b = (P.step s b).encode qs ds := by
  unfold Turing.step Machine.compile Snapshot.encode Machine.step
  simp only [Listing.decode_encode]
  congr 1
  funext i
  split <;> rfl

def Machine.execute (P : Machine Q Γ) (x : List Bool) (choices : Nat → Bool) : Nat → Snapshot Q Γ
  | 0 => P.start x
  | n+1 => P.step (P.execute x choices n) (choices n)

theorem compile_execute [DecidableEq Q] [DecidableEq Γ] (P : Machine Q Γ)
    (qs : Listing Q) (ds : Listing Γ) (x) (c : Nat → Bool) (n : Nat) :
    (P.compile qs ds).execute x c n = (P.execute x c n).encode qs ds := by
  induction n with
  | zero => exact compile_start .. 
  | succ n ih => simp only [Turing.execute,Machine.execute,ih,compile_step]

end DiceReduction.Cook.Tape
