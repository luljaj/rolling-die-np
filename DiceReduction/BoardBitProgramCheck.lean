import DiceReduction.BoardBitHeight

namespace DiceReduction.BoardBit.ProgramMachine
open Cook Cook.Bit Cook.Bit.DRoutine Cook.Tape.Stacks Encoding Strip

inductive Field | height | firstWidth | width | marker | kind | anchor | finished | invalid
  deriving DecidableEq

instance : Listed Field :=
  ⟨⟨[.height, .firstWidth, .width, .marker, .kind, .anchor, .finished, .invalid],
    fun q => by cases q <;> simp⟩⟩

def next : Field → Bool → Field
  | .height, b => if b then .height else .firstWidth
  | .firstWidth, b => if b then .width else .invalid
  | .width, b => if b then .width else .marker
  | .marker, b => if b then .kind else .finished
  | .kind, _ => .anchor
  | .anchor, b => if b then .anchor else .marker
  | _, _ => .invalid

private def suffix : Field → Bits → Prop
  | .height, x => ∃ h w gs, 0 < w ∧ x = unary h ++ encodeProgram w gs
  | .firstWidth, x => ∃ w gs, x = encodeProgram (w+1) gs
  | .width, x | .anchor, x => ∃ a gs, x = unary a ++ (encodeGates gs ++ [false])
  | .marker, x => ∃ gs, x = encodeGates gs ++ [false]
  | .kind, x => ∃ g gs, x = encodeGate g ++ (encodeGates gs ++ [false])
  | .finished, x => x = []
  | .invalid, _ => False

private theorem suffix_step (q : Field) (b : Bool) (x : Bits) :
    suffix (next q b) x → suffix q (b :: x) := by
  cases q with
  | height =>
    cases b with
    | false => rintro ⟨w,gs,rfl⟩; exact ⟨0,w+1,gs,Nat.zero_lt_succ _,rfl⟩
    | true => rintro ⟨h,w,gs,hw,rfl⟩; exact ⟨h+1,w,gs,hw,rfl⟩
  | firstWidth =>
    cases b with
    | false => exact False.elim
    | true =>
      rintro ⟨w,gs,rfl⟩
      exact ⟨w, gs, by simp [encodeProgram, unary, List.replicate_succ, List.append_assoc]⟩
  | width | anchor =>
    cases b with
    | false => rintro ⟨gs,rfl⟩; exact ⟨0, gs, rfl⟩
    | true => rintro ⟨a,gs,rfl⟩; exact ⟨a+1, gs, rfl⟩
  | marker =>
    cases b with
    | false => rintro rfl; exact ⟨[], rfl⟩
    | true =>
      rintro ⟨g,gs,rfl⟩
      exact ⟨g :: gs, by simp [List.append_assoc]⟩
  | kind =>
    cases b with
    | false => rintro ⟨a,gs,rfl⟩; exact ⟨.rigid a,gs,rfl⟩
    | true => rintro ⟨a,gs,rfl⟩; exact ⟨.switch a,gs,rfl⟩
  | finished | invalid => exact False.elim

theorem check_sound (x : Bits) (ok : x.foldl next .height = .finished) :
    ∃ h w gs, 0 < w ∧ x = unary h ++ encodeProgram w gs := by
  have aux (q : Field) (bs : Bits) (h : bs.foldl next q = .finished) : suffix q bs := by
    induction bs generalizing q with
    | nil => cases h; rfl
    | cons b bs ih => exact suffix_step q b bs (ih _ h)
  exact aux .height x ok

private theorem skip (q t : Field) (a : Nat) (tail : Bits)
    (ones : next q true = q) (zero : next q false = t) :
    (unary a ++ tail).foldl next q = tail.foldl next t := by
  induction a with
  | zero => change tail.foldl next (next q false) = _; rw [zero]
  | succ a ih => simpa only [unary, List.replicate_succ, List.cons_append,
      List.foldl_cons, ones] using ih

private theorem gates_ok (gs : List Gate) :
    (encodeGates gs ++ [false]).foldl next .marker = .finished := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | rigid a | switch a =>
      simp only [encodeGates_cons, encodeGate, List.cons_append, List.append_assoc, List.foldl_cons]
      exact (skip .anchor .marker a _ rfl rfl).trans ih

theorem check_complete (h w : Nat) (gs : List Gate) (hw : 0 < w) :
    (unary h ++ encodeProgram w gs).foldl next .height = .finished := by
  rw [skip .height .firstWidth h _ rfl rfl]
  cases w with
  | zero => contradiction
  | succ w =>
    change (encodeProgram (w+1) gs).foldl next .firstWidth = _
    rw [encodeProgram,List.append_assoc]
    exact (skip .width .marker w _ rfl rfl).trans (gates_ok gs)

private def testStep (q : Field) : Option Bool → DRoutine 12 (Field ⊕ Bool)
    | none => pure (.inr (decide (q = .finished)))
    | some b => pure (.inl (next q b))

private def testBody (q : Field) := bind (pop (4 : Fin 12)) (testStep q)

def check : DRoutine 12 Bool := iterateState testBody .height

theorem within_check (x : Bits) (m : Mem 12) (hx : m 4 = x) :
    check.Within m (2*x.length+2) (decide (x.foldl next .height = .finished)) (mset m 4 []) := by
  have aux (q : Field) (bs : Bits) (u : Mem 12) (hu : u 4 = bs) :
      (iterateState testBody q).Within u (2*bs.length+2) (decide (bs.foldl next q = .finished))
        (mset u 4 []) := by
    induction bs generalizing q u with
    | nil =>
      have step : (testBody q).Within u 2 (.inr (decide (q = .finished))) u :=
        Within.bind (f := testStep q) (within_pop_nil 4 hu) (within_pure _ _)
      obtain ⟨t,ht,run⟩ := step
      rw [mset_self_eq u 4 hu]
      exact ⟨t, ht, iterate_done testBody q run⟩
    | cons b bs ih =>
      let v := mset u 4 bs
      have step : (testBody q).Within u 2 (.inl (next q b)) v :=
        Within.bind (f := testStep q) (within_pop_cons 4 hu) (within_pure _ _)
      obtain ⟨t,ht,run⟩ := step
      obtain ⟨t',ht',tail⟩ := ih (next q b) v (by simp [v])
      have total := iterate_more (start := q) testBody q run (iterate_transfer testBody (next q b) q tail)
      exact ⟨t+t', by simp; omega, by simpa [v] using total⟩
  exact aux .height x m hx

end DiceReduction.BoardBit.ProgramMachine
