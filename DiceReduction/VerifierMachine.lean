import DiceReduction.Encoding

/-! Deterministic register/pointer machines with one finite transition per
clock tick. Lists represent pointers to immutable cons cells. A transition
can inspect a fixed number of fields, allocate a fixed number of cells,
and do fixed-size word operations. None of the transition functions uses
a library list traversal, a permutation test, or variable-width search.
The interpreter below charges each transition, including the final return. -/

namespace DiceReduction.Verifier
open Encoding

abbrev Transition (σ : Type u) (α : Type v) := σ → Sum α σ

def run (step : Transition σ α) : Nat → σ → Option α
  | 0, _ => none
  | n+1, s => match step s with
    | .inl answer => some answer
    | .inr next => run step n next

/-- An actual run, with its number of transitions. -/
inductive Executes (step : Transition σ α) : σ → Nat → α → Prop
  | done {s a} : step s = .inl a → Executes step s 1 a
  | more {s t n a} : step s = .inr t → Executes step t n a → Executes step s (n+1) a

theorem Executes.within {step : Transition σ α} (h : Executes step s n a)
    (room : n ≤ k) : run step k s = some a := by
  induction h generalizing k with
  | done final => cases k <;> simp_all [run]
  | more next _ ih =>
    cases k with
    | zero => omega
    | succ k => simp [run,next,ih (k:=k) (by omega)]

/-- A finite input scan returning all unary fields in their original order.
The first pass builds a reversed bit stack. The second reads it from the top;
false starts a new field and true increments the pending field. -/
inductive FieldState
  | reverse (unread rev : Bits)
  | scan (rev : Bits) (fields : List Nat)

def fieldStep : Transition FieldState (Option (List Nat))
  | .reverse [] rev => .inr (.scan rev [])
  | .reverse (b::more) rev => .inr (.reverse more (b::rev))
  | .scan [] ns => .inl (some ns)
  | .scan (false::bs) ns => .inr (.scan bs (0::ns))
  | .scan (true::_) [] => .inl none
  | .scan (true::bs) (n::ns) => .inr (.scan bs ((n+1)::ns))

def fields : Bits → Option (List Nat)
  | [] => some []
  | false::bs => (fields bs).map (0::·)
  | true::bs => match fields bs with
    | some (n::ns) => some ((n+1)::ns)
    | _ => none

theorem fields_numbers (ns : List Nat) : fields (numbers ns) = some ns := by
  have push (n : Nat) (bs : Bits) (xs : List Nat) (h : fields bs = some xs) :
      fields (unary n ++ bs) = some (n::xs) := by
    induction n with
    | zero => simp [unary,fields,h]
    | succ n ih =>
      change (match fields (unary n ++ bs) with
        | some (k::ks) => some ((k+1)::ks) | _ => none) = _
      rw [ih]
  induction ns with
  | nil => rfl
  | cons a t ih => exact push a _ _ ih

theorem fields_canonical {bs : Bits} {ns : List Nat} (h : fields bs = some ns) :
    bs = numbers ns := by
  induction bs generalizing ns with
  | nil => simp [fields] at h; subst ns; rfl
  | cons bit bs ih =>
    cases bit with
    | false =>
      cases e : fields bs with
      | none => simp [fields,e] at h
      | some xs => simp [fields,e] at h; subst ns; rw [ih e]; rfl
    | true =>
      cases e : fields bs with
      | none => simp [fields,e] at h
      | some xs => cases xs with
        | nil => simp [fields,e] at h
        | cons n xs => simp [fields,e] at h; subst ns; rw [ih e]; rfl

private def fieldsAux : Bits → List Nat → Option (List Nat)
  | [], ns => some ns
  | false::bs, ns => fieldsAux bs (0::ns)
  | true::_, [] => none
  | true::bs, n::ns => fieldsAux bs ((n+1)::ns)

private theorem scan_runs (bs : Bits) (ns : List Nat) :
    ∃ n ≤ bs.length+1, Executes fieldStep (.scan bs ns) n (fieldsAux bs ns) := by
  induction bs generalizing ns with
  | nil => exact ⟨1,by simp,.done rfl⟩
  | cons bit bs ih =>
    cases bit with
    | false =>
      obtain ⟨n,hn,h⟩ := ih (0::ns)
      exact ⟨n+1,by simp; omega,.more rfl h⟩
    | true => cases ns with
      | nil => exact ⟨1,by simp,.done rfl⟩
      | cons x xs =>
        obtain ⟨n,hn,h⟩ := ih ((x+1)::xs)
        exact ⟨n+1,by simp; omega,.more rfl h⟩

private theorem aux_append (l r : Bits) (ns : List Nat) :
    fieldsAux (l++r) ns = (fieldsAux l ns).bind (fieldsAux r) := by
  induction l generalizing ns with
  | nil => rfl
  | cons b l ih => cases b <;> cases ns <;> first | rfl | exact ih _

private theorem aux_eq (bs : Bits) : fieldsAux bs.reverse [] = fields bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons,aux_append,ih]
    cases e : fields bs with
    | none => cases b <;> simp [fields,e]
    | some ns => cases ns <;> cases b <;> simp [fields,e,fieldsAux]

private theorem reverse_runs (bs rev : Bits) :
    ∃ n ≤ bs.length+(bs.reverse++rev).length+2,
    Executes fieldStep (.reverse bs rev) n (fieldsAux (bs.reverse++rev) []) := by
  induction bs generalizing rev with
  | nil =>
    obtain ⟨n,hn,h⟩ := scan_runs rev []
    exact ⟨n+1,by simp; omega,.more rfl h⟩
  | cons b bs ih =>
    obtain ⟨n,hn,h⟩ := ih (b::rev)
    refine ⟨n+1,by simp_all; omega,.more rfl ?_⟩
    simpa using h

def parseFuel (n : Nat) := 2*n+2
def parse (bs : Bits) := run fieldStep (parseFuel bs.length) (.reverse bs [])

theorem parse_eq (bs : Bits) : parse bs = some (fields bs) := by
  obtain ⟨n,hn,h⟩ := reverse_runs bs []
  simp [aux_eq] at h
  apply h.within
  simp [parseFuel] at *
  omega

theorem fields_length {bs : Bits} {ns : List Nat} (h : fields bs = some ns) :
    ns.length ≤ bs.length := by
  rw [fields_canonical h]
  clear h
  induction ns with
  | nil => simp [numbers]
  | cons a t ih =>
    change t.length+1 ≤ (unary a++numbers t).length
    simp [unary]; omega

/-- Decode visit triples. The stack machine reads each triple exactly once
and builds a list in reverse order, then restores the chronological order. -/
inductive TripleState
  | scan (ns : List Nat) (rev : List Visit)
  | reverse (rev result : List Visit)

def tripleStep : Transition TripleState (Option (List Visit))
  | .scan [] rev => .inr (.reverse rev [])
  | .scan (y::x::p::tail) rev =>
    if ok : p < 24 then .inr (.scan tail (⟨(y,x),⟨p,ok⟩⟩::rev)) else .inl none
  | .scan _ _ => .inl none
  | .reverse [] vs => .inl (some vs)
  | .reverse (v::t) vs => .inr (.reverse t (v::vs))

def visitFields (vs : List Visit) := vs.flatMap fun v => [v.square.1,v.square.2,v.orientation.val]

theorem visit_encoding (vs : List Visit) : numbers (visitFields vs) = certificate vs := by
  induction vs with
  | nil => rfl
  | cons v t ih =>
    change unary _ ++ (unary _ ++ (unary _ ++ numbers (visitFields t))) = _
    rw [ih]
    simp [certificate,visitCode,List.append_assoc]

private theorem triple_reverse (l acc : List Visit) :
    Executes tripleStep (.reverse l acc) (l.length+1) (some (l.reverse++acc)) := by
  induction l generalizing acc with
  | nil => exact .done rfl
  | cons a t ih => exact .more rfl (by simpa using ih (a::acc))

private theorem triple_scan (vs acc : List Visit) :
    Executes tripleStep (.scan (visitFields vs) acc) (2*vs.length+acc.length+2)
      (some (acc.reverse++vs)) := by
  induction vs generalizing acc with
  | nil =>
    simpa using (Executes.more (step:=tripleStep) (s:=.scan [] acc) rfl (triple_reverse acc []))
  | cons v t ih =>
    have step : tripleStep (.scan (visitFields (v::t)) acc) =
        .inr (.scan (visitFields t) (v::acc)) := by
      simp [visitFields,tripleStep,v.orientation.isLt]
    have h := Executes.more step (ih (v::acc))
    rw [show 2*t.length+(v::acc).length+2+1 = 2*(v::t).length+acc.length+2 by simp; omega] at h
    simpa using h

def decodeVisits (ns : List Nat) :=
  run tripleStep (parseFuel ns.length) (.scan ns [])

theorem decode_visits_complete (vs : List Visit) :
    decodeVisits (visitFields vs) = some (some vs) := by
  have h := triple_scan vs []
  simp at h
  apply h.within
  have len : (visitFields vs).length = 3*vs.length := by
    clear h
    induction vs with
    | nil => rfl
    | cons v t ih =>
      change (v.square.1::v.square.2::v.orientation.val::visitFields t).length = _
      simp [ih,Nat.mul_add]
  simp [parseFuel,len]; omega

end DiceReduction.Verifier
