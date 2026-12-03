import DiceReduction.GraphBitTableRead
import DiceReduction.CookBitWriter
import DiceReduction.PlaneBitCompilerEncoding

namespace DiceReduction.GraphBit.Template
open Cook Cook.Bit Cook.Bit.DRoutine Encoding Graph Plane TableRead

inductive Var | radix | index | left | first | extra
deriving DecidableEq

def Var.reg : Var → Fin K
  | .radix => 3 | .index => 5 | .left => 6 | .first => 8 | .extra => 9

/-- The numeral is a sum of register lengths and a fixed offset. -/
structure Lin where
  vars : List Var
  offset : Nat

def Lin.val (a : Var → Nat) (l : Lin) := (l.vars.map a).sum + l.offset

def register (s : Var) : Lin := ⟨[s],0⟩
def plusOne (s : Var) : Lin := ⟨[s],1⟩
def zero : Lin := ⟨[],0⟩

/-- A contact number in two radix positions with a three-bit constructor tag. -/
structure Key where
  high : Lin
  low : Lin
  tag : Nat

def Key.val (a : Var → Nat) (key : Key) :=
  8*(a .radix * key.high.val a + key.low.val a) + key.tag

inductive Piece | word (bs : Bits) | key (id : Key)

def Piece.bits (a : Var → Nat) : Piece → Bits
  | .word bs => bs
  | .key id => unary (id.val a)

structure Context (W : PrintFrame E K) (value : E → Var → Nat) : Prop where
  get : ∀ e, W.valid e → ∀ v, W.base e v.reg = ticks (value e v)
  bound : ∀ e, W.valid e → ∀ v, value e v ≤ W.size e
  scratch : ∀ e, W.valid e → W.base e 18 = []

private def constant (W : PrintFrame E K) (bs : Bits) : Cook.Bit.Printer W 4 (fun _ => bs) where
  code := pushWord 4 bs
  clock := .constant (bs.length+1)
  run e _ acc := by simpa using within_pushWord (4:Fin K) bs (mset (W.base e) 4 acc)

private def variableTicks {W : PrintFrame E K} {value : E → Var → Nat} (ctx : Context W value) (v : Var) :
    Cook.Bit.Printer W 4 (fun e => ticks (value e v)) where
  code := copyAll v.reg 4 18
  clock := .add (.mul (.constant 7) .input) (.constant 4)
  run e ok acc := by
    have ne : v.reg ≠ 4 := by cases v <;> decide
    have run := within_copyAll (src:=v.reg) (dst:=(4:Fin K)) (tmp:=18) ne
      (by cases v <;> decide) (by decide) (mset (W.base e) 4 acc) (by simpa using ctx.scratch e ok)
    simp only [mset_other _ ne,ctx.get e ok,mset_same,mset_mset_same,List.length_replicate] at run
    have le := ctx.bound e ok v
    simpa [ticks] using run.mono (show _ ≤ 7*W.size e+4 by omega)

private theorem flatten_ticks (ns : List Nat) : (ns.flatMap ticks) = ticks ns.sum := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [ih,ticks,List.replicate_append_replicate]

private def linear {W : PrintFrame E K} {value : E → Var → Nat} (ctx : Context W value) (l : Lin) :
    Cook.Bit.Printer W 4 (fun e => ticks (l.val (value e))) :=
  ((Cook.Bit.Printer.eachFixed (variableTicks ctx) l.vars).cat (constant W (ticks l.offset))).congr
    (by intro e _; rw [← List.flatMap_map, flatten_ticks]; simp [ticks,Lin.val])

private def multRegs : RangeRegs K 4 where
  src := 3
  idx := 15
  left := 16
  tmp := 17
  si := by decide
  sl := by decide
  st := by decide
  il := by decide
  it := by decide
  lt' := by decide
  so := by decide
  io := by decide
  lo := by decide
  to' := by decide

private theorem constant_ticks {A : Type} (xs : List A) (n : Nat) :
    (xs.flatMap fun _ => ticks n) = ticks (xs.length*n) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Nat.succ_mul,ticks,List.replicate_append_replicate,Nat.add_comm]

private def high {W : PrintFrame E K} {value : E → Var → Nat} (ctx : Context W value)
    (scratch : ∀ e, W.valid e → ∀ j : Fin K, 15 ≤ j.val → W.base e j = []) (l : Lin) :
    Cook.Bit.Printer W 4 (fun e => ticks (value e .radix * l.val (value e))) := by
  let count := fun e => value e .radix
  let ext : Context (multRegs.frame W count) (fun e => value e.1) := {
    get := fun e h v => by
      have n15 : v.reg ≠ 15 := by cases v <;> decide
      have n16 : v.reg ≠ 16 := by cases v <;> decide
      simpa [multRegs,RangeRegs.frame,n15,n16] using ctx.get e.1 h.1 v
    bound := fun e h v => ctx.bound e.1 h.1 v
    scratch := fun e h => by simpa [multRegs,RangeRegs.frame] using ctx.scratch e.1 h.1 }
  let p := multRegs.each W count (fun e h => ctx.get e h .radix)
    (fun e h => scratch e h 15 (by decide)) (fun e h => scratch e h 16 (by decide))
    (fun e h => scratch e h 17 (by decide)) .input (fun e h => ctx.bound e h .radix)
    (f:=fun e _ => ticks (l.val (value e))) (linear ext l)
  exact p.congr (by intro e _; simp [constant_ticks,count])

def writer {W : PrintFrame E K} {value : E → Var → Nat} (ctx : Context W value)
    (scratch : ∀ e, W.valid e → ∀ j : Fin K, 15 ≤ j.val → W.base e j = [])
    (pieces : List Piece) : Cook.Bit.Printer W 4 (fun e => pieces.flatMap (Piece.bits (value e))) :=
  Cook.Bit.Printer.eachFixed (fun
    | .word bs => constant W bs
    | .key key =>
      let main := (high ctx scratch key.high).cat (linear ctx key.low)
      let core := Cook.Bit.Printer.eachFixed (fun (_ : Unit) => main) (List.replicate 8 ())
      (core.cat (constant W (unary key.tag))).congr (by
        intro e _
        simp only [ticks,List.replicate_append_replicate]
        rw [constant_ticks]
        simp [ticks,Piece.bits,Key.val,unary,← List.append_assoc])) pieces

end DiceReduction.GraphBit.Template