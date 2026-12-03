import DiceReduction.StackLoop

namespace DiceReduction.Cook.Tape.Stacks.Routine
open DiceReduction.Cook.Tape.Stacks

def asInstruction (f : X → Q) (reject : Q) : Action Γ I X → Instr Q Γ I
  | .fail => .choose reject reject
  | .send x => .choose (f x) (f x)
  | .choose x y => .choose (f x) (f y)
  | .push i d x => .push i d (f x)
  | .pop i g => .pop i (fun s => f (g s))

def compiled (p : Routine Γ I Unit) (input : I) (digit : Bool → Γ) : Program (p.S ⊕ Bool) Γ I where
  initial := .inl p.init
  accept | .inl _ => false | .inr b => b
  inputStack := input
  inputDigit := digit
  code
    | .inr _ => .halt
    | .inl q => asInstruction (fun s => match s with | .inl next => .inl next | .inr _ => .inr true)
        (.inr false) (p.op q)

private theorem compiled_next [DecidableEq I] (p : Routine Γ I Unit) (input : I) (digit : Bool → Γ)
    (q : p.S) (m : Memory Γ I) (b : Bool) :
    next (compiled p input digit) (.inl q) m b =
      match (p.op q).exec m b with
      | none => (.inr false,m)
      | some (.inl nq,m') => (.inl nq,m')
      | some (.inr _,m') => (.inr true,m') := by
  cases h : p.op q with
  | fail => cases b <;> simp [next,compiled,h,Action.exec,asInstruction]
  | send x => cases x <;> cases b <;> simp [next,compiled,h,Action.exec,asInstruction]
  | choose x y => cases x <;> cases y <;> cases b <;> simp [next,compiled,h,Action.exec,asInstruction]
  | push i d x => cases x <;> simp [next,compiled,h,Action.exec,asInstruction]
  | pop i f => cases e : f (m i).head? <;> simp [next,compiled,h,Action.exec,asInstruction,e]

private theorem append_source [DecidableEq I] {P : Program Q Γ I}
    (run : SourceRun P a t b) (more : SourceRun P b n c) : SourceRun P a (t+n) c := by
  induction more with
  | root => exact run
  | more _ bit ih => exact .more ih bit

theorem compiled_complete [DecidableEq I] (p : Routine Γ I Unit) (input : I) (digit : Bool → Γ)
    {q : p.S} (h : p.Runs q m t out last) :
    SourceRun (compiled p input digit) (.inl q,m) t (.inr true,last) := by
  induction h with
  | @done q m b out m' yes =>
    simpa [compiled_next,yes] using (SourceRun.more (P:=compiled p input digit) (start:=(.inl q,m)) .root b)
  | @more q m b nq mid t out last yes _ ih =>
    have first := SourceRun.more (P:=compiled p input digit) (start:=(.inl q,m)) .root b
    simp [compiled_next,yes] at first
    simpa [Nat.add_comm] using append_source first ih

private def Underlying [DecidableEq I] (p : Routine Γ I Unit) (m0 : Memory Γ I)
    (st : (p.S ⊕ Bool) × Memory Γ I) : Prop :=
  match st.1 with
  | .inl q => ∀ t out last, p.Runs q st.2 t out last → ∃ n final, p.Run m0 n () final
  | .inr false => True
  | .inr true => ∃ n final, p.Run m0 n () final

private theorem under_next [DecidableEq I] (p : Routine Γ I Unit) (input : I) (digit : Bool → Γ)
    (s : (p.S ⊕ Bool) × Memory Γ I) (prior : Underlying p m0 s) (b : Bool) :
    Underlying p m0 (next (compiled p input digit) s.1 s.2 b) := by
  rcases s with ⟨q | yes,m⟩
  · simp only [compiled_next]
    cases h : (p.op q).exec m b with
    | none => trivial
    | some z =>
      rcases z with ⟨nq | out,mid⟩
      · exact fun t o last tail => prior _ _ _ (.more h tail)
      · exact prior _ _ _ (.done h)
  · exact prior

theorem compiled_sound [DecidableEq I] (p : Routine Γ I Unit) (input : I) (digit : Bool → Γ)
    {s : (p.S ⊕ Bool) × Memory Γ I} (r : SourceRun (compiled p input digit) (.inl p.init,m0) t s)
    (acc : (compiled p input digit).accept s.1=true) : ∃ n final, p.Run m0 n () final := by
  have inv : Underlying p m0 s := by
    clear acc
    induction r with
    | root => exact fun t out last r => ⟨t,last,r⟩
    | more _ b ih => exact under_next p input digit _ ih b
  rcases s with ⟨q | yes,m⟩ <;> cases acc <;> exact inv

noncomputable def recognizer {Γ} {k : Nat} (gs : Listing Γ) (p : Routine Γ (Fin k) Unit)
    (input : Fin k) (digit : Bool → Γ) (polynomial : Polynomial) {L : List Bool → Prop}
    (complete : ∀ x, L x → ∃ t ≤ polynomial.eval x.length, ∃ m,
      p.Run (initialMemory (compiled p input digit) x) t () m)
    (sound : ∀ x t m, p.Run (initialMemory (compiled p input digit) x) t () m → L x) : NPRecognizer L :=
  programToOneTape (listSum p.states Listing.bool) gs (compiled p input digit) polynomial
    (fun x hx => by
      obtain ⟨t,ht,m,run⟩ := complete x hx
      exact ⟨t,ht,_,compiled_complete p input digit run,rfl⟩)
    (fun x _ _ r ok => by
      obtain ⟨t,m,run⟩ := compiled_sound p input digit r ok
      exact sound x t m run)

end DiceReduction.Cook.Tape.Stacks.Routine
