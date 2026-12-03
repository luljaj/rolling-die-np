import DiceReduction.Board

namespace DiceReduction
namespace Encoding

abbrev Bits := List Bool

/-- Self-delimiting natural. Coordinates use this simple representation so
    that decoding consists of scans of the supplied bits. -/
def unary (n : Nat) : Bits := List.replicate n true ++ [false]

def readUnary : Bits → Option (Nat × Bits)
  | [] => none
  | false :: tail => some (0,tail)
  | true :: tail => (readUnary tail).map fun (n,rest) => (n+1,rest)

@[simp] theorem readUnary_append (n : Nat) (tail : Bits) :
    readUnary (unary n ++ tail) = some (n,tail) := by
  induction n with
  | zero => simp [unary, readUnary]
  | succ n ih =>
    change (readUnary (unary n ++ tail)).map _ = _
    simp [ih]

def numbers (values : List Nat) : Bits := values.flatMap unary

def readN : Nat → Bits → Option (List Nat × Bits)
  | 0, input => some ([], input)
  | k+1, input => do
    let (a,tail) ← readUnary input
    let (more,rest) ← readN k tail
    pure (a :: more, rest)

@[simp] theorem readN_append (vs : List Nat) (rest : Bits) :
    readN vs.length (numbers vs ++ rest) = some (vs,rest) := by
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    simp only [numbers] at ih
    simp [numbers, readN, List.append_assoc, ih]

def input (b : Board) : Bits := unary b.height ++ unary b.width ++ numbers b.digits

def readBoard (bits : Bits) : Option Board := do
  let (h,tail) ← readUnary bits
  let (w,body) ← readUnary tail
  let (ds,rest) ← readN (h*w) body
  if rest = [] then
    if ok : 0 < w ∧ 0 < h ∧ ds.length = h*w ∧ (∀ d ∈ ds, 1 ≤ d ∧ d ≤ 6)
    then pure ⟨w,h,ds,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩ else none
  else none

@[simp] theorem readBoard_input (b : Board) : readBoard (input b) = some b := by
  have parsed := readN_append b.digits []
  simp only [List.append_nil, b.size_eq] at parsed
  simp [input, readBoard, List.append_assoc, parsed, b.width_pos, b.height_pos, b.size_eq, b.valid]
  exact b.valid

def visitCode (v : Visit) : Bits :=
  unary v.square.1 ++ unary v.square.2 ++ unary v.orientation.val

def certificate (vs : List Visit) : Bits := vs.flatMap visitCode

def readVisit (bits : Bits) : Option (Visit × Bits) := do
  let (r,tail) ← readUnary bits
  let (c,tail) ← readUnary tail
  let (p,rest) ← readUnary tail
  if h : p < 24 then pure (⟨(r,c),⟨p,h⟩⟩,rest) else none

@[simp] theorem readVisit_append (v : Visit) (rest : Bits) :
    readVisit (visitCode v ++ rest) = some (v,rest) := by
  rcases v with ⟨⟨r,c⟩,⟨p,h⟩⟩
  simp [readVisit, visitCode, List.append_assoc, h]

def readRoute : Nat → Bits → Option (List Visit × Bits)
  | 0, input => some ([], input)
  | k+1, input => do
    let (a,tail) ← readVisit input
    let (more,rest) ← readRoute k tail
    pure (a :: more, rest)

@[simp] theorem readRoute_append (vs : List Visit) (rest : Bits) :
    readRoute vs.length (certificate vs ++ rest) = some (vs,rest) := by
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    simp only [certificate] at ih
    simp [certificate, readRoute, List.append_assoc, ih]

def accepts (board cert : Bits) : Bool :=
  match readBoard board with
  | none => false
  | some b =>
    match readRoute b.digits.length cert with
    | some (vs,[]) => verify b vs
    | _ => false

def language (x : Bits) : Prop := ∃ b, readBoard x = some b ∧ Solvable b

theorem accepts_sound {x w : Bits} (h : accepts x w = true) : language x := by
  unfold accepts at h
  split at h
  · contradiction
  next b hb =>
    split at h
    next vs _ => exact ⟨b, hb, vs, (verify_spec b vs).mp h⟩
    · contradiction

theorem accepts_complete {x : Bits} {b : Board} (hb : readBoard x = some b)
    {vs : List Visit} (r : Route b vs) : accepts x (certificate vs) = true := by
  have parsed := readRoute_append vs []
  simp only [List.append_nil, r.length_eq] at parsed
  simp [accepts, hb, parsed, (verify_spec b vs).mpr r]

theorem certificate_bound {b : Board} {vs : List Visit} (r : Route b vs) :
    (certificate vs).length ≤ b.digits.length * (b.height + b.width + 26) := by
  have control (l : List Visit) (within : ∀ v ∈ l, b.inside v.square) :
      (certificate l).length ≤ l.length * (b.height + b.width + 26) := by
    induction l with
    | nil => simp [certificate]
    | cons v tail ih =>
      have cell := within v (by simp)
      obtain ⟨row, col⟩ := cell
      have rec := ih (fun a ha => within a (by simp [ha]))
      have angle := v.orientation.isLt
      change (visitCode v ++ certificate tail).length ≤ _
      simp only [List.length_append, visitCode, unary, List.length_replicate, List.length_cons,
        List.length_nil, Nat.zero_add, Nat.succ_mul]
      omega
  simpa only [r.length_eq] using control vs (fun _ h => r.inside h)

theorem readUnary_sound {bits : Bits} {n : Nat} {rest : Bits}
    (h : readUnary bits = some (n,rest)) : bits = unary n ++ rest := by
  induction bits generalizing n rest with
  | nil => simp [readUnary] at h
  | cons d ds ih =>
    cases d with
    | false =>
      simp [readUnary] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    | true =>
      cases parsed : readUnary ds with
      | none => simp [readUnary, parsed] at h
      | some result =>
        obtain ⟨k,t⟩ := result
        simp [readUnary, parsed] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [ih parsed]
        rfl

theorem readN_sound {k : Nat} {bits : Bits} {ds : List Nat} {rest : Bits}
    (h : readN k bits = some (ds,rest)) : bits = numbers ds ++ rest := by
  induction k generalizing bits ds rest with
  | zero =>
    simp [readN] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | succ k ih =>
    cases p : readUnary bits with
    | none => simp [readN, p] at h
    | some a =>
      obtain ⟨x,xs⟩ := a
      cases q : readN k xs with
      | none => simp [readN,p,q] at h
      | some tail =>
        obtain ⟨ys,t⟩ := tail
        simp [readN,p,q] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [readUnary_sound p, ih q]
        simp [numbers, List.append_assoc]

theorem readBoard_sound {bits : Bits} {b : Board} (h : readBoard bits = some b) :
    bits = input b := by
  cases p : readUnary bits with
  | none => simp [readBoard,p] at h
  | some first =>
    obtain ⟨height,t⟩ := first
    cases q : readUnary t with
    | none => simp [readBoard,p,q] at h
    | some second =>
      obtain ⟨width,body⟩ := second
      cases d : readN (height*width) body with
      | none => simp [readBoard,p,q,d] at h
      | some pair =>
        obtain ⟨ds,rest⟩ := pair
        cases rest with
        | cons => simp [readBoard,p,q,d] at h
        | nil =>
          simp [readBoard,p,q,d] at h
          obtain ⟨_,rfl⟩ := h
          rw [readUnary_sound p, readUnary_sound q, readN_sound d]
          simp [input, List.append_assoc]

theorem input_bounds (b : Board) : b.digits.length ≤ (input b).length ∧
    b.height + b.width ≤ (input b).length := by
  have bulk (ds : List Nat) : ds.length ≤ (numbers ds).length := by
    induction ds with
    | nil => simp
    | cons a ds ih =>
      change ds.length + 1 ≤ (unary a ++ numbers ds).length
      simp [unary]; omega
  have := bulk b.digits
  simp [input, unary]
  omega

/-- Polynomially bounded binary witnesses, with soundness on arbitrary input
    bit strings. This theorem alone does not bound the time of the verifier. -/
theorem bounded_verifier_iff (x : Bits) : language x ↔
    ∃ w : Bits, w.length ≤ x.length * (x.length + 26) ∧ accepts x w = true := by
  constructor
  · rintro ⟨b,hb,vs,hr⟩
    refine ⟨certificate vs, ?_, accepts_complete hb hr⟩
    rw [readBoard_sound hb]
    exact Nat.le_trans (certificate_bound hr)
      (Nat.mul_le_mul (input_bounds b).1 (Nat.add_le_add_right (input_bounds b).2 26))
  · rintro ⟨_,_,yes⟩
    exact accepts_sound yes

end Encoding
end DiceReduction
