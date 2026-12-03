import DiceReduction.PrintMachine

namespace DiceReduction.Strip
open Verifier

inductive Block
  | ordinary (active : Nat) (event : Event)
  | bottom (width : Nat)

def Block.count : Block → Nat
  | .ordinary a (.birth i) => a-i
  | .ordinary a (.death i) => 1+(a-(i+2))
  | .ordinary _ (.switch _) => 1
  | .bottom w => w/2-1

def Block.gate : Block → Nat → Gate
  | .ordinary a (.birth _), j => .rigid (a-1-j)
  | .ordinary _ (.death i), 0 => .rigid i
  | .ordinary _ (.death i), j+1 => .rigid (i+1+j)
  | .ordinary _ (.switch i), _ => .switch i
  | .bottom _, j => .rigid (2*j+1)

def Block.first (b : Block) (n : Nat) : List Gate := (List.range n).map b.gate

theorem ordinary_block (a : Nat) (e : Event) :
    (Block.ordinary a e).first (Block.ordinary a e).count=expand a e := by
  cases e with
  | birth => rfl
  | switch => rfl
  | death i =>
    simp only [Block.first,Block.count,expand,Nat.one_add,List.range_succ_eq_map]
    simp [List.map_map,Function.comp_def,Block.gate]

def Block.cost (b : Block) := b.count+2

inductive LowerState
  | peak (left : List Event) (active maximum : Nat)
  | read (w a : Nat) (left : List Event) (pending : List Block)
  | emit (w : Nat) (pending : List Block) (block : Block) (count : Nat) (out : List Gate)
  | pop (w : Nat) (pending : List Block) (out : List Gate)

def lowerStep (input : List Event) : Transition LowerState (Option (Nat × List Gate))
  | .peak [] _ hi => .inr (.read (max 6 hi) 0 input [])
  | .peak (e::es) a hi =>
    let next := after a e
    .inr (.peak es next (max hi next))
  | .read _ _ [] _ => .inl none
  | .read w a [e] pending =>
    if a==2 && e==.death 0 then .inr (.emit w pending (.bottom w) (w/2-1) [])
    else .inl none
  | .read w a (e::f::es) pending =>
    if usable a e then .inr (.read w (after a e) (f::es) (.ordinary a e::pending))
    else .inl none
  | .emit w pending _ 0 out => .inr (.pop w pending out)
  | .emit w pending b (j+1) out => .inr (.emit w pending b j (b.gate j::out))
  | .pop w [] out => .inl (some (w,out))
  | .pop w (b::more) out => .inr (.emit w more b b.count out)

private def applyBlocks : List Block → List Gate → List Gate
  | [], out => out
  | b::bs, out => applyBlocks bs (b.first b.count ++ out)

private def blockTime (bs : List Block) := (bs.map Block.cost).sum

private theorem emit_before {es w bs target} (b : Block) (j : Nat) (out : List Gate) {t : Nat}
    (ok : Executes (lowerStep es) (.pop w bs (b.first j++out)) t target) :
    Executes (lowerStep es) (.emit w bs b j out) (t+j+1) target := by
  induction j generalizing out with
  | zero => exact .more rfl ok
  | succ j ih =>
    apply Executes.more (step:=lowerStep es) (s:=.emit w bs b (j+1) out) rfl
    apply ih
    simpa [Block.first,List.range_succ,List.append_assoc] using ok

private theorem pop_exec (es : List Event) (w : Nat) (bs : List Block) (out : List Gate) :
    Executes (lowerStep es) (.pop w bs out) (blockTime bs+1) (some (w,applyBlocks bs out)) := by
  induction bs generalizing out with
  | nil => exact .done rfl
  | cons b bs ih =>
    have em := emit_before b b.count out (ih (b.first b.count++out))
    have step := Executes.more (s:=LowerState.pop w (b::bs) out) (step:=lowerStep es) rfl em
    have eq : blockTime (b::bs)+1=(blockTime bs+1+b.count+1)+1 := by
      simp [blockTime,Block.cost]; omega
    rw [eq]; exact step

private theorem read_exec (input : List Event) (w a : Nat) (es : List Event) (bs : List Block)
    (bound : peak a es≤w) :
    ∃ t ≤ es.length*(w+4)+blockTime bs+2,
      Executes (lowerStep input) (.read w a es bs) t
        ((lower w a es).map (fun x => (w,applyBlocks bs x))) := by
  match es with
  | [] => exact ⟨1,by simp,.done rfl⟩
  | [e] =>
    by_cases final : (a==2 && e==.death 0)=true
    · have tail := pop_exec input w bs ((Block.bottom w).first (w/2-1)++[])
      have emit := emit_before (.bottom w) (w/2-1) [] tail
      have done := Executes.more (s:=LowerState.read w a [e] bs) (step:=lowerStep input)
        (by simp [lowerStep,final]) emit
      refine ⟨(blockTime bs+1+(w/2-1)+1)+1,by simp; omega,?_⟩
      simpa [lower,final,Block.first,Block.gate] using done
    · exact ⟨1,by simp,.done (by simp [lowerStep,lower,final])⟩
  | e::f::es =>
    by_cases use : usable a e=true
    · have rec := read_exec input w (after a e) (f::es) (.ordinary a e::bs)
        (Nat.le_trans (Nat.le_max_right _ _) bound)
      obtain ⟨t,ht,run⟩ := rec
      have ha : a≤w := Nat.le_trans (Nat.le_max_left _ _) bound
      have cnt : (Block.ordinary a e).count≤w+1 := by cases e <;> simp [Block.count] <;> omega
      have step := Executes.more (s:=LowerState.read w a (e::f::es) bs) (step:=lowerStep input)
        (by simp [lowerStep,use]) run
      refine ⟨t+1,?_,?_⟩
      · simp only [List.length_cons,Nat.succ_mul,blockTime,List.map_cons,List.sum_cons,Block.cost] at ht ⊢
        omega
      · cases h : lower w (after a e) (f::es) <;>
          simpa [lower,use,applyBlocks,ordinary_block,h] using step
    · exact ⟨1,by omega,.done (by simp [lowerStep,use,lower])⟩

private theorem peak_before (input es : List Event) (a hi : Nat) (ha : a≤hi) {t target}
    (afterScan : Executes (lowerStep input) (.read (max 6 (max hi (peak a es))) 0 input []) t target) :
    Executes (lowerStep input) (.peak es a hi) (t+es.length+1) target := by
  induction es generalizing a hi with
  | nil =>
    apply Executes.more (step:=lowerStep input) (s:=.peak [] a hi) rfl
    simpa [peak,Nat.max_eq_left ha] using afterScan
  | cons e es ih =>
    apply Executes.more (step:=lowerStep input) (s:=.peak (e::es) a hi) rfl
    apply ih _ _ (Nat.le_max_right ..)
    have h := peak_ge (after a e) es
    have eq : max (max hi (after a e)) (peak (after a e) es)=max hi (peak a (e::es)) := by
      simp [peak]; omega
    simpa [eq] using afterScan

/-- All event words, including malformed ones, finish within a quadratic
    number of finite pointer-machine transitions. -/
theorem compile_exec (es : List Event) :
    ∃ t ≤ es.length*(10+2*es.length)+es.length+3,
      Executes (lowerStep es) (.peak es 0 0) t (compile es) := by
  obtain ⟨t,ht,ok⟩ := read_exec es (max 6 (peak 0 es)) 0 es [] (Nat.le_max_right ..)
  have run := peak_before es es 0 0 (Nat.le_refl _) (by simpa [compile,applyBlocks] using ok)
  have hp := peak_bound 0 es
  have le : max 6 (peak 0 es)+4≤10+2*es.length := by omega
  have mult := Nat.mul_le_mul_left es.length le
  exact ⟨_,by simp [blockTime] at ht; omega,run⟩

end DiceReduction.Strip
