import DiceReduction.VerifierNP

namespace DiceReduction.Verifier
open Encoding

/-- Reachability permits early stopping at any configuration, including those
on a rejecting computation. -/
inductive Reach (step : Transition σ α) (initial : σ) : σ → Prop
  | start : Reach step initial initial
  | next {s t} : Reach step initial s → step s = .inr t → Reach step initial t

theorem Reach.invariant {step : Transition σ α} {P : σ → Prop}
    (initial : P s) (pres : ∀ a b, P a → step a = .inr b → P b)
    (r : Reach step s t) : P t := by
  induction r with
  | start => exact initial
  | next _ h ih => exact pres _ _ ih h

private theorem output_invariant {step : Transition σ α} {P : σ → Prop} {Q : α → Prop}
    (start : P s) (pres : ∀ a, P a → match step a with | .inl out => Q out | .inr t => P t)
    (h : run step n s = some out) : Q out := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    have next := pres s start
    cases ht : step s with
    | inl a =>
      simp [run,ht] at h
      simpa [ht,h] using next
    | inr t =>
      exact ih (by simpa [ht] using next) (by simpa [run,ht] using h)

def Words (N : Nat) (ns : List Nat) := ∀ a ∈ ns, a ≤ N
def Point (N : Nat) (p : Square) := p.1 ≤ N ∧ p.2 ≤ N
def Visits (N : Nat) (vs : List Visit) := ∀ v ∈ vs, Point N v.square
def Points (N : Nat) (ps : List Square) := ∀ p ∈ ps, Point N p

/-- The unread suffix pays for each possible increment of a unary word. -/
def FieldLimit (N : Nat) : FieldState → Prop
  | .reverse bs rev => bs.length+rev.length ≤ N
  | .scan bs ns => bs.length ≤ N ∧ ∀ a ∈ ns, a+bs.length ≤ N

private theorem field_pres (N : Nat) (s : FieldState) (h : FieldLimit N s) :
    match fieldStep s with
    | .inl out => ∀ ns, out = some ns → Words N ns
    | .inr t => FieldLimit N t := by
  cases s with
  | reverse bs rev =>
    cases bs with
    | nil => simpa [fieldStep,FieldLimit] using h
    | cons b bs => simp [FieldLimit,fieldStep] at *; omega
  | scan bs ns =>
    rcases h with ⟨len,all⟩
    cases bs with
    | nil => simpa [fieldStep,Words] using all
    | cons b bs =>
      simp only [List.length_cons] at *
      cases b with
      | false =>
        refine ⟨by omega,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · omega
        · have := all a ha; omega
      | true => cases ns with
        | nil => simp [fieldStep]
        | cons a ns =>
          refine ⟨by omega,?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · have := all a List.mem_cons_self; omega
          · have := all x (List.mem_cons_of_mem _ hx); omega

theorem field_words {bits : Bits} (r : Reach fieldStep (.reverse bits []) s) :
    FieldLimit bits.length s :=
  r.invariant (by simp [FieldLimit]) fun a b h step => by simpa [step] using field_pres _ a h

theorem parsed_words {bits : Bits} {ns : List Nat} (parsed : fields bits = some ns) :
    Words bits.length ns := by
  have h : run fieldStep (parseFuel bits.length) (.reverse bits []) = some (some ns) := by
    change parse bits = _
    rw [parse_eq,parsed]
  exact output_invariant (step:=fieldStep) (s:=.reverse bits []) (P:=FieldLimit bits.length)
    (Q:=fun o => ∀ ns, o = some ns → Words bits.length ns) (by simp [FieldLimit])
    (fun s hs => by
      have pr := field_pres bits.length s hs
      cases h : fieldStep s <;> simpa [h] using pr) h ns rfl

def TripleLimit (N : Nat) : TripleState → Prop
  | .scan ns rev => Words N ns ∧ Visits N rev
  | .reverse rev vs => Visits N rev ∧ Visits N vs

private theorem triple_pres (N : Nat) (s : TripleState) (h : TripleLimit N s) :
    match tripleStep s with
    | .inl out => ∀ vs, out = some vs → Visits N vs
    | .inr t => TripleLimit N t := by
  cases s with
  | scan ns rev =>
    rcases h with ⟨words,visits⟩
    cases ns with
    | nil => exact ⟨visits,by simp [Visits]⟩
    | cons y ns => cases ns with
      | nil => simp [tripleStep]
      | cons x ns => cases ns with
        | nil => simp [tripleStep]
        | cons p tail =>
          by_cases hp : p<24
          · simp [tripleStep,hp,TripleLimit]
            refine ⟨fun a ha => words a (by simp [ha]),?_⟩
            intro v hv
            rcases List.mem_cons.mp hv with rfl | hv
            · exact ⟨words y (by simp),words x (by simp)⟩
            · exact visits v hv
          · simp [tripleStep,hp]
  | reverse rev vs =>
    rcases h with ⟨old,acc⟩
    cases rev with
    | nil => simpa [tripleStep] using acc
    | cons v rev =>
      refine ⟨fun a h => old a (List.mem_cons_of_mem _ h),?_⟩
      intro a h
      rcases List.mem_cons.mp h with rfl | h
      · exact old _ List.mem_cons_self
      · exact acc a h

theorem triple_words (input : Words N ns) (r : Reach tripleStep (.scan ns []) s) :
    TripleLimit N s :=
  r.invariant (P:=TripleLimit N) (show TripleLimit N (.scan ns []) from ⟨input,by simp [Visits]⟩)
    fun a b h step => by simpa [step] using triple_pres N a h

theorem decoded_words (input : Words N ns)
    (h : run tripleStep fuel (.scan ns []) = some (some vs)) : Visits N vs :=
  output_invariant (step:=tripleStep) (s:=.scan ns []) (P:=TripleLimit N)
    (Q:=fun o => ∀ vs, o = some vs → Visits N vs)
    (show TripleLimit N (.scan ns []) from ⟨input,by simp [Visits]⟩)
    (fun s hs => by
      have pr := triple_pres N s hs
      cases e : tripleStep s <;> simpa [e] using pr) h vs rfl

/-- All literal coordinates, labels and dimensions fit in input-length words;
the only larger computed data words are cell counts and row-major offsets. -/
def dataWordMax (N : Nat) := N*N+N+24
def GridLimit (N : Nat) (g : Grid) := g.height ≤ N ∧ g.width ≤ N ∧ Words N g.ds
def PrevLimit (N : Nat) : Option Visit → Prop
  | none => True
  | some v => Point N v.square

def CheckLimit (N : Nat) : CheckState → Prop
  | .init ns vs => Words N ns ∧ Visits N vs
  | .board g ds remaining vs =>
    GridLimit N g ∧ Words N ds ∧ remaining ≤ dataWordMax N ∧ Visits N vs
  | .visits g p seen left vs =>
    GridLimit N g ∧ PrevLimit N p ∧ Points N seen ∧ left ≤ dataWordMax N ∧ Visits N vs
  | .seek g v seen left vs ds skip =>
    GridLimit N g ∧ Point N v.square ∧ Points N seen ∧ left ≤ dataWordMax N ∧ Visits N vs ∧
      Words N ds ∧ skip ≤ dataWordMax N
  | .dup g v seen left vs todo =>
    GridLimit N g ∧ Point N v.square ∧ Points N seen ∧ left ≤ dataWordMax N ∧ Visits N vs ∧
      Points N todo

private theorem product_bound (h : a ≤ N) (w : b ≤ N) : a*b ≤ dataWordMax N := by
  have := Nat.mul_le_mul h w
  unfold dataWordMax
  omega

private theorem offset_bound {g : Grid} {v : Visit} (grid : GridLimit N g) (pt : Point N v.square) :
    offset g v ≤ dataWordMax N := by
  have := Nat.mul_le_mul pt.1 grid.2.1
  have := pt.2
  unfold offset dataWordMax
  omega

private theorem check_pres (N : Nat) (s t : CheckState) (h : CheckLimit N s)
    (step : checkStep s = .inr t) : CheckLimit N t := by
  cases s with
  | init ns vs =>
    rcases h with ⟨words,visits⟩
    cases ns with
    | nil => contradiction
    | cons h ns => cases ns with
      | nil => contradiction
      | cons w ds =>
        simp only [checkStep] at step
        split at step <;> cases step
        have hi := words h (by simp)
        have wi := words w (by simp)
        have dsb : Words N ds := fun a ha => words a (by simp [ha])
        exact ⟨⟨hi,wi,dsb⟩,dsb,product_bound hi wi,visits⟩
  | board g ds left vs =>
    obtain ⟨grid,words,rem,visits⟩ := h
    cases ds with
    | nil =>
      simp only [checkStep] at step
      split at step <;> cases step
      exact ⟨grid,trivial,by simp [Points],product_bound grid.1 grid.2.1,visits⟩
    | cons a ds => cases left with
      | zero => contradiction
      | succ k =>
        simp only [checkStep] at step
        split at step <;> cases step
        exact ⟨grid,fun x hx => words x (List.mem_cons_of_mem _ hx),by omega,visits⟩
  | visits g p seen left vs =>
    obtain ⟨grid,prev,seenOK,rem,visits⟩ := h
    cases vs with
    | nil => cases left <;> contradiction
    | cons v vs => cases left with
      | zero => contradiction
      | succ k =>
        simp only [checkStep] at step
        split at step <;> cases step
        have pt := visits v List.mem_cons_self
        exact ⟨grid,pt,seenOK,by omega,fun x hx => visits x (List.mem_cons_of_mem _ hx),
          grid.2.2,offset_bound grid pt⟩
  | seek g v seen left vs ds j =>
    obtain ⟨grid,pt,seenOK,rem,visits,words,skip⟩ := h
    cases ds with
    | nil => contradiction
    | cons d ds => cases j with
      | zero =>
        simp only [checkStep] at step
        split at step <;> cases step
        exact ⟨grid,pt,seenOK,rem,visits,seenOK⟩
      | succ j =>
        cases step
        exact ⟨grid,pt,seenOK,rem,visits,fun x hx => words x (List.mem_cons_of_mem _ hx),by omega⟩
  | dup g v seen left vs ps =>
    obtain ⟨grid,pt,seenOK,rem,visits,todo⟩ := h
    cases ps with
    | nil =>
      cases step
      refine ⟨grid,pt,?_,rem,visits⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact pt
      · exact seenOK q hq
    | cons p ps =>
      simp only [checkStep] at step
      split at step <;> cases step
      exact ⟨grid,pt,seenOK,rem,visits,fun x hx => todo x (List.mem_cons_of_mem _ hx)⟩

/-- Covers every checker configuration reached by the actual decoders on
arbitrary bit inputs. The control fuel itself is bounded by profile_time. -/
theorem check_words {x w : Bits} (board : fields x = some ns) (certificate : fields w = some cs)
    (decoded : run tripleStep fuel (.scan cs []) = some (some vs))
    (r : Reach checkStep (.init ns vs) s) : CheckLimit (x.length+w.length) s := by
  have bs := parsed_words board
  have visits := decoded_words (parsed_words certificate) decoded
  apply r.invariant (P:=CheckLimit (x.length+w.length)) _ (check_pres _)
  refine ⟨fun a ha => ?_,fun v hv => ?_⟩
  · have := bs a ha; omega
  · have := (visits v hv).1
    have := (visits v hv).2
    constructor <;> omega

end DiceReduction.Verifier
