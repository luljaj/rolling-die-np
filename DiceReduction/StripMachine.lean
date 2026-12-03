import DiceReduction.PrintEncoding

namespace DiceReduction.Printer
open Verifier Strip Encoding

inductive BoardState
  | lower (pc : LowerState)
  | draw (w : Nat) (gs : List Gate) (pc : DrawState)
  | pack (w : Nat) (pc : PackState)

def boardStep (input : List Event) : Transition BoardState (Option Bits)
  | .lower pc => match lowerStep input pc with
    | .inr p => .inr (.lower p)
    | .inl none => .inl none
    | .inl (some (w,gs)) => .inr (.draw w gs (.height gs 13))
  | .draw w gs pc => match drawStep w gs pc with
    | .inr p => .inr (.draw w gs p)
    | .inl digits => .inr (.pack w (.count digits [] 0))
  | .pack w pc => match packStep w pc with
    | .inr p => .inr (.pack w p)
    | .inl bits => .inl (some bits)

private theorem pack_into {es w pc t bits} (exec : Executes (packStep w) pc t bits) :
    Executes (boardStep es) (.pack w pc) t (some bits) := by
  induction exec with
  | done h => exact .done (by simp [boardStep,h])
  | more h _ ih => exact .more (by simp [boardStep,h]) ih

private theorem draw_into {es w gs pc t ds n answer} (exec : Executes (drawStep w gs) pc t ds)
    (next : Executes (boardStep es) (.pack w (.count ds [] 0)) n answer) :
    Executes (boardStep es) (.draw w gs pc) (n+t) answer := by
  induction exec with
  | done h => exact .more (by simp [boardStep,h]) next
  | more h _ ih => exact .more (by simp [boardStep,h]) (ih next)

private theorem lower_into {es pc t w gs n answer} (exec : Executes (lowerStep es) pc t (some (w,gs)))
    (next : Executes (boardStep es) (.draw w gs (.height gs 13)) n answer) :
    Executes (boardStep es) (.lower pc) (n+t) answer := by
  generalize h : some (w,gs)=result at exec
  induction exec with
  | done eq => cases h; exact .more (by simp [boardStep,eq]) next
  | more eq _ ih => exact .more (by simp [boardStep,eq]) (ih h)

private theorem lower_rejects {es pc t} (exec : Executes (lowerStep es) pc t none) :
    Executes (boardStep es) (.lower pc) t none := by
  generalize h : (none : Option (Nat×List Gate))=result at exec
  induction exec with
  | done eq => cases h; exact .done (by simp [boardStep,eq])
  | more eq _ ih => exact .more (by simp [boardStep,eq]) (ih h)

def stripClock (n : Nat) : Nat :=
  let w := 6+2*n
  let g := n*(w+1)
  let h := 13+20*g
  let cells := h*w
  n*(10+2*n)+n+3 + (cells*(g+2)+g+2) + (9*cells+w+h+4)

/-- The explicit event list to binary-encoded board algorithm finishes
    within this single polynomial on both successful and rejected inputs.
    One transition inspects a fixed number of word registers or cons cells. -/
theorem board_machine (es : List Event) :
    ∃ t ≤ stripClock es.length, Executes (boardStep es) (.lower (.peak es 0 0)) t
      ((compileBoard es).map Encoding.input) := by
  obtain ⟨lc,lowBound,lower⟩ := compile_exec es
  cases result : compile es with
  | none =>
    rw [result] at lower
    refine ⟨lc,by dsimp only [stripClock]; omega,?_⟩
    simpa [compileBoard,result] using lower_rejects lower
  | some pair =>
    rcases pair with ⟨w,gs⟩
    obtain ⟨six,wide,ng⟩ := compile_size result
    let b := render w (by omega) gs
    rw [result] at lower
    obtain ⟨dc,drawBound,draw⟩ := render_exec w (by omega) gs
    obtain ⟨pc,packBound,pack⟩ := pack_board b
    have exec := lower_into lower (draw_into draw (pack_into (es:=es) pack))
    let W := 6+2*es.length
    let G := es.length*(W+1)
    let H := 13+20*G
    have wl : w≤W := wide
    have gl : gs.length≤G := Nat.le_trans ng (Nat.mul_le_mul_left _ (by omega))
    have hl : 13+spanSum gs≤H := by
      have spans := span_sum_bound gs
      dsimp [H]; omega
    have cl := Nat.mul_le_mul hl wl
    have cg := Nat.mul_le_mul cl (Nat.add_le_add_right gl 2)
    have dims : b.digits.length=(13+spanSum gs)*w := b.size_eq
    change pc≤9*b.digits.length+w+(13+spanSum gs)+4 at packBound
    rw [dims] at packBound
    refine ⟨pc+dc+lc,?_,?_⟩
    · change _ ≤ es.length*(10+2*es.length)+es.length+3 + ((H*W)*(G+2)+G+2) + (9*(H*W)+W+H+4)
      omega
    · simpa [compileBoard,result,show 0<w by omega,b] using exec

theorem print_with_clock (es : List Event) :
    Verifier.run (boardStep es) (stripClock es.length) (.lower (.peak es 0 0)) =
      some ((compileBoard es).map Encoding.input) := by
  obtain ⟨_,bound,exec⟩ := board_machine es
  exact exec.within bound

end DiceReduction.Printer
