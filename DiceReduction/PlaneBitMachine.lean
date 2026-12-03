import DiceReduction.PlaneEventMachine
import DiceReduction.StripMachine

namespace DiceReduction.Plane.Machine
open Verifier Strip Printer Encoding

inductive DiskBitState : Type 1 where
  | assembling (pc : Config (Option (List Event)))
  | printing (es : List Event) (pc : BoardState)

def bitsStep : Transition DiskBitState (Option Bits)
  | .assembling pc => match step pc with
    | .inr next => .inr (.assembling next)
    | .inl none => .inl none
    | .inl (some es) => .inr (.printing es (.lower (.peak es 0 0)))
  | .printing es pc => match boardStep es pc with
    | .inr next => .inr (.printing es next)
    | .inl answer => .inl answer

theorem print_lift {es pc n ans} (r : Executes (boardStep es) pc n ans) :
    Executes bitsStep (.printing es pc) n ans := by
  induction r with
  | done h => exact .done (by simp [bitsStep,h])
  | more h _ ih => exact .more (by simp [bitsStep,h]) ih

theorem assemble_lift {pc n es k out} (r : Executes step pc n (some es))
    (printer : Executes bitsStep (.printing es (.lower (.peak es 0 0))) k out) :
    Executes bitsStep (.assembling pc) (k+n) out := by
  generalize h : some es = result at r
  induction r with
  | done s => cases h; exact .more (by simp [bitsStep,s]) printer
  | more s _ ih => exact .more (by simp [bitsStep,s]) (ih h)

theorem fail_lift {pc n} (r : Executes step pc n (none : Option (List Event))) :
    Executes bitsStep (.assembling pc) n none := by
  generalize h : (none : Option (List Event)) = result at r
  induction r with
  | done s => cases h; exact .done (by simp [bitsStep,s])
  | more s _ ih => exact .more (by simp [bitsStep,s]) (ih h)

theorem strip_mono {a b : Nat} (h : a ≤ b) : stripClock a ≤ stripClock b := by
  let w := fun n => 6+2*n
  let g := fun n => n*(w n+1)
  let ht := fun n => 13+20*g n
  let cells := fun n => ht n*w n
  have width : w a ≤ w b := by dsimp [w]; omega
  have gates : g a ≤ g b := Nat.mul_le_mul h (Nat.add_le_add_right width 1)
  have height : ht a ≤ ht b := by dsimp [ht]; omega
  have cell : cells a ≤ cells b := Nat.mul_le_mul height width
  have draw := Nat.mul_le_mul cell (Nat.add_le_add_right gates 2)
  have low := Nat.mul_le_mul h (show 10+2*a ≤ 10+2*b by omega)
  change a*(10+2*a)+a+3+(cells a*(g a+2)+g a+2)+(9*cells a+w a+ht a+4) ≤
         b*(10+2*b)+b+3+(cells b*(g b+2)+g b+2)+(9*cells b+w b+ht b+4)
  omega

def diskBitClock (mateCost disks : Nat) :=
  eventClock mateCost disks+1+stripClock (40*(disks+1))

def diskBits {A} [DecidableEq A] (m : A → A) (ds : List (Disk A)) : Option Bits :=
  (compileDisks m ds).bind (fun cs => (compileBoard (cs.flatMap Macro.events)).map input)

/-- The single combined machine covers disk splicing, nested caps, macro
expansion, strip lowering, all board cells, and their binary encoding. -/
theorem disk_bits_exec {A} [DecidableEq A] {m : A → A} {mp : A → Proc A}
    (mate : ∀ a, ∃ t ≤ M, Eval (mp a) t (m a)) (ds : List (Disk A)) :
    ∃ t ≤ diskBitClock M ds.length, Executes bitsStep
      (.assembling (.run (diskEventsP mp ds) .nil)) t (diskBits m ds) := by
  obtain ⟨t,ht,ev⟩ := eval_disk_events mate ds
  have execute := ev.exec
  cases h : compileDisks m ds with
  | none =>
    rw [h] at execute
    refine ⟨t+1,by unfold diskBitClock; omega,?_⟩
    simpa [diskBits,h] using fail_lift execute
  | some cs =>
    rw [h] at execute
    obtain ⟨k,hk,pr⟩ := board_machine (cs.flatMap Macro.events)
    have bound := Nat.le_trans hk (strip_mono (compiled_size h))
    refine ⟨k+(t+1),by unfold diskBitClock; omega,?_⟩
    simpa [diskBits,h] using assemble_lift execute (print_lift pr)

theorem disk_bits_machine (table : List Nat) (ds : List (Disk Nat)) :
    Verifier.run bitsStep (diskBitClock table.length ds.length)
      (.assembling (.run (diskEventsP (fun i => mateTableAux i table i) ds) .nil)) =
    some (diskBits (fun i => table[i]?.getD i) ds) := by
  obtain ⟨_,bound,r⟩ := disk_bits_exec (fun i => eval_mateAux i table i) ds
  exact r.within bound

end DiceReduction.Plane.Machine
