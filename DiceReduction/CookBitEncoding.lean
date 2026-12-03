import DiceReduction.Encoding
import DiceReduction.ThreeMachine
import DiceReduction.OneTapeComposition

namespace DiceReduction.Cook.Bit

open DiceReduction.Encoding (unary readUnary readUnary_append)
open DiceReduction.Cook
open DiceReduction.Cook.Complexity (Bits)

/-!
# Self-delimiting unary encodings and closed-form Cook-to-3SAT semantics

This file defines:
1. Self-delimiting unary binary encodings and decoders with exact roundtrip proofs
   for `NumberedCNF` (`(n : Nat) × CNF (Fin n)`) and `NumberedFormula`
   (`(n : Nat) × Plesnik.Formula n`).
2. A closed-form injective numbering `numTableau M x T : NumberedCNF` of
   `Cook.tableau M x T`, avoiding `idxOf` list searches while reusing
   `tableau_complete` and `tableau_sound`.
3. A streaming forward-chain 3CNF reduction `cnfTo3CNF : NumberedCNF → NumberedFormula`
   that adds `volume F` auxiliary variables and preserves satisfiability.
-/

/-- Split a bitstring at its first `false` bit (or end of list).
On `unary T ++ x`, this recovers `(T, x)` exactly. -/
def splitUnaryPrefix : Bits → Nat × Bits
  | [] => (0, [])
  | false :: rest => (0, rest)
  | true :: rest =>
      let (t, x) := splitUnaryPrefix rest
      (t + 1, x)

@[simp] theorem splitUnaryPrefix_unary_append (T : Nat) (x : Bits) :
    splitUnaryPrefix (unary T ++ x) = (T, x) := by
  induction T with
  | zero => rfl
  | succ T ih =>
      simp only [unary, List.replicate_succ, List.cons_append, splitUnaryPrefix] at ih ⊢
      rw [ih]

theorem splitUnaryPrefix_fst_le (bs : Bits) : (splitUnaryPrefix bs).1 ≤ bs.length := by
  induction bs with
  | nil => simp [splitUnaryPrefix]
  | cons b rest ih =>
      cases b with
      | false => simp [splitUnaryPrefix]
      | true => simp [splitUnaryPrefix]; omega

theorem splitUnaryPrefix_snd_le (bs : Bits) : (splitUnaryPrefix bs).2.length ≤ bs.length := by
  induction bs with
  | nil => simp [splitUnaryPrefix]
  | cons b rest ih =>
      cases b with
      | false => simp [splitUnaryPrefix]
      | true => simp [splitUnaryPrefix]; omega

/-! ## Unary helper lemma for termination -/

theorem readUnary_length_lt {bs : Bits} {n : Nat} {rest : Bits}
    (h : readUnary bs = some (n, rest)) : rest.length < bs.length := by
  induction bs generalizing n rest with
  | nil => simp [readUnary] at h
  | cons b tail ih =>
      cases b with
      | false =>
          simp [readUnary] at h
          rcases h with ⟨_, rfl⟩
          simp
      | true =>
          simp [readUnary] at h
          cases hr : readUnary tail with
          | none => simp [hr] at h
          | some pair =>
              rcases pair with ⟨m, r⟩
              simp [hr] at h
              obtain ⟨_, ⟨rfl, rfl⟩, _⟩ := h
              have := ih hr
              simp; omega

theorem readUnary_canonical {bs : Bits} {n : Nat} {rest : Bits}
    (h : readUnary bs = some (n, rest)) : bs = unary n ++ rest := by
  induction bs generalizing n rest with
  | nil => simp [readUnary] at h
  | cons b tail ih =>
      cases b with
      | false =>
          simp [readUnary] at h
          rcases h with ⟨rfl, rfl⟩
          rfl
      | true =>
          simp [readUnary] at h
          cases hr : readUnary tail with
          | none => simp [hr] at h
          | some pair =>
              rcases pair with ⟨m, r⟩
              simp [hr] at h
              obtain ⟨_, ⟨rfl, rfl⟩, rfl⟩ := h
              simp [unary, List.replicate_succ, ih hr]

/-! ## Literal encoding and decoding -/

abbrev NumberedCNF := (n : Nat) × CNF (Fin n)

def encodeLit {n : Nat} (l : Lit (Fin n)) : Bits :=
  unary l.1.val ++ [l.2]

def decodeLit (n : Nat) (bs : Bits) : Option (Lit (Fin n) × Bits) :=
  match readUnary bs with
  | none => none
  | some (_, []) => none
  | some (v, sign :: rest) =>
      if h : v < n then some ((⟨v, h⟩, sign), rest) else none

@[simp] theorem decodeLit_append {n : Nat} (l : Lit (Fin n)) (tail : Bits) :
    decodeLit n (encodeLit l ++ tail) = some (l, tail) := by
  rcases l with ⟨⟨v, hv⟩, sign⟩
  simp [encodeLit, decodeLit, List.append_assoc, hv]

theorem decodeLit_length_lt {n : Nat} {bs : Bits} {l : Lit (Fin n)} {rest : Bits}
    (h : decodeLit n bs = some (l, rest)) : rest.length < bs.length := by
  unfold decodeLit at h
  cases hr : readUnary bs with
  | none => simp [hr] at h
  | some pair =>
      rcases pair with ⟨v, rem⟩
      cases rem with
      | nil => simp [hr] at h
      | cons sign tail =>
          simp [hr] at h
          rcases h with ⟨⟨_, _⟩, rfl⟩
          have hlt := readUnary_length_lt hr
          simp at hlt
          omega

theorem decodeLit_canonical {n : Nat} {bs : Bits} {l : Lit (Fin n)} {rest : Bits}
    (h : decodeLit n bs = some (l, rest)) : bs = encodeLit l ++ rest := by
  unfold decodeLit at h
  cases hr : readUnary bs with
  | none => simp [hr] at h
  | some pair =>
      rcases pair with ⟨v, rem⟩
      cases rem with
      | nil => simp [hr] at h
      | cons sign tail =>
          simp [hr] at h
          rcases h with ⟨⟨hv, rfl⟩, rfl⟩
          have hcan := readUnary_canonical hr
          simpa [encodeLit, List.append_assoc] using hcan

/-! ## General CNF encoding and decoding -/

def encodeLits {n : Nat} (c : List (Lit (Fin n))) : Bits :=
  c.flatMap fun l => true :: encodeLit l

def encodeClause {n : Nat} (c : List (Lit (Fin n))) : Bits :=
  encodeLits c ++ [false]

def encodeClauses {n : Nat} (F : CNF (Fin n)) : Bits :=
  F.flatMap fun c => true :: encodeClause c

def encodeCNF (F : NumberedCNF) : Bits :=
  unary F.1 ++ encodeClauses F.2 ++ [false]

@[simp] theorem encodeLits_nil {n : Nat} : encodeLits ([] : List (Lit (Fin n))) = [] := rfl

@[simp] theorem encodeLits_cons {n : Nat} (l : Lit (Fin n)) (ls : List (Lit (Fin n))) :
    encodeLits (l :: ls) = true :: encodeLit l ++ encodeLits ls := rfl

@[simp] theorem encodeLits_append {n : Nat} (a b : List (Lit (Fin n))) :
    encodeLits (a ++ b) = encodeLits a ++ encodeLits b := by
  simp [encodeLits, List.flatMap_append]

@[simp] theorem encodeClauses_nil {n : Nat} : encodeClauses ([] : CNF (Fin n)) = [] := rfl

@[simp] theorem encodeClauses_cons {n : Nat} (c : List (Lit (Fin n))) (cs : CNF (Fin n)) :
    encodeClauses (c :: cs) = true :: encodeClause c ++ encodeClauses cs := rfl

@[simp] theorem encodeClauses_append {n : Nat} (a b : CNF (Fin n)) :
    encodeClauses (a ++ b) = encodeClauses a ++ encodeClauses b := by
  simp [encodeClauses, List.flatMap_append]

def decodeClauseAux (n : Nat) : Nat → Bits → Option (List (Lit (Fin n)) × Bits)
  | 0, _ => none
  | fuel + 1, bs =>
      match bs with
      | [] => none
      | false :: rest => some ([], rest)
      | true :: rest =>
          match decodeLit n rest with
          | none => none
          | some (l, rem) =>
              match decodeClauseAux n fuel rem with
              | none => none
              | some (ls, tail) => some (l :: ls, tail)

def decodeClause (n : Nat) (bs : Bits) : Option (List (Lit (Fin n)) × Bits) :=
  decodeClauseAux n (bs.length + 1) bs

theorem decodeClauseAux_length_lt {n fuel : Nat} {bs : Bits} {c : List (Lit (Fin n))} {rest : Bits}
    (h : decodeClauseAux n fuel bs = some (c, rest)) : rest.length < bs.length := by
  induction fuel generalizing bs c rest with
  | zero => simp [decodeClauseAux] at h
  | succ fuel ih =>
      cases bs with
      | nil => simp [decodeClauseAux] at h
      | cons b tail =>
          cases b with
          | false =>
              simp [decodeClauseAux] at h
              rcases h with ⟨_, rfl⟩
              simp
          | true =>
              simp [decodeClauseAux] at h
              cases hlit : decodeLit n tail with
              | none => simp [hlit] at h
              | some p =>
                  rcases p with ⟨l, rem⟩
                  simp [hlit] at h
                  cases hrec : decodeClauseAux n fuel rem with
                  | none => simp [hrec] at h
                  | some p2 =>
                      rcases p2 with ⟨ls, tail2⟩
                      simp [hrec] at h
                      rcases h with ⟨_, rfl⟩
                      have h1 := decodeLit_length_lt hlit
                      have h2 := ih hrec
                      simp; omega

theorem decodeClause_length_lt {n : Nat} {bs : Bits} {c : List (Lit (Fin n))} {rest : Bits}
    (h : decodeClause n bs = some (c, rest)) : rest.length < bs.length :=
  decodeClauseAux_length_lt h

theorem decodeClauseAux_append {n : Nat} (c : List (Lit (Fin n))) (tail : Bits) {fuel : Nat}
    (hfuel : c.length + 1 ≤ fuel) :
    decodeClauseAux n fuel (encodeClause c ++ tail) = some (c, tail) := by
  induction c generalizing fuel with
  | nil =>
      cases fuel with
      | zero => omega
      | succ fuel => simp [encodeClause, encodeLits, decodeClauseAux]
  | cons l ls ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp only [encodeClause, encodeLits_cons, List.cons_append, List.append_assoc,
            decodeClauseAux, decodeLit_append]
          have hrec : decodeClauseAux n fuel (encodeLits ls ++ false :: tail) = some (ls, tail) := by
            simpa [encodeClause, List.append_assoc] using ih (fuel := fuel) (by simp at hfuel; omega)
          simp [hrec]

private theorem encodeClause_ge_len {n : Nat} (c : List (Lit (Fin n))) :
    c.length ≤ (encodeClause c).length := by
  induction c with
  | nil => simp [encodeClause, encodeLits]
  | cons l ls ih =>
      simp only [encodeClause, encodeLits_cons, List.cons_append, List.length_cons,
        List.length_append] at ih ⊢
      omega

@[simp] theorem decodeClause_append {n : Nat} (c : List (Lit (Fin n))) (tail : Bits) :
    decodeClause n (encodeClause c ++ tail) = some (c, tail) := by
  apply decodeClauseAux_append
  have := encodeClause_ge_len c
  simp; omega

def decodeClausesAux (n : Nat) : Nat → Bits → Option (CNF (Fin n) × Bits)
  | 0, _ => none
  | fuel + 1, bs =>
      match bs with
      | [] => none
      | false :: rest => some ([], rest)
      | true :: rest =>
          match decodeClause n rest with
          | none => none
          | some (c, rem) =>
              match decodeClausesAux n fuel rem with
              | none => none
              | some (cs, tail) => some (c :: cs, tail)

def decodeClauses (n : Nat) (bs : Bits) : Option (CNF (Fin n) × Bits) :=
  decodeClausesAux n (bs.length + 1) bs

theorem decodeClausesAux_append {n : Nat} (F : CNF (Fin n)) (tail : Bits) {fuel : Nat}
    (hfuel : F.length + 1 ≤ fuel) :
    decodeClausesAux n fuel (encodeClauses F ++ false :: tail) = some (F, tail) := by
  induction F generalizing fuel with
  | nil =>
      cases fuel with
      | zero => omega
      | succ fuel => simp [encodeClauses, decodeClausesAux]
  | cons c cs ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp only [encodeClauses_cons, List.cons_append, List.append_assoc,
            decodeClausesAux, decodeClause_append]
          have hrec := ih (fuel := fuel) (by simp at hfuel; omega)
          simp [hrec]

private theorem encodeClauses_ge_len {n : Nat} (F : CNF (Fin n)) :
    F.length ≤ (encodeClauses F).length := by
  induction F with
  | nil => simp [encodeClauses]
  | cons c cs ih =>
      simp only [encodeClauses_cons, List.cons_append, List.length_cons, List.length_append]
      omega

@[simp] theorem decodeClauses_append {n : Nat} (F : CNF (Fin n)) (tail : Bits) :
    decodeClauses n (encodeClauses F ++ false :: tail) = some (F, tail) := by
  apply decodeClausesAux_append
  have := encodeClauses_ge_len F
  simp; omega

def decodeCNF (bs : Bits) : Option NumberedCNF := do
  let (n, rest) ← readUnary bs
  let (F, rem) ← decodeClauses n rest
  if rem = [] then pure ⟨n, F⟩ else none

@[simp] theorem decodeCNF_encodeCNF (F : NumberedCNF) :
    decodeCNF (encodeCNF F) = some F := by
  rcases F with ⟨n, cs⟩
  have h := decodeClauses_append cs []
  simp [encodeCNF, decodeCNF, List.append_assoc, h]

/-! ## NumberedFormula (3CNF) encoding and decoding -/

def encodeTriple {n : Nat} (c : Plesnik.Clause n) : Bits :=
  encodeLit (c 0) ++ encodeLit (c 1) ++ encodeLit (c 2)

def encodeTriples {n : Nat} (F : Plesnik.Formula n) : Bits :=
  F.flatMap fun c => true :: encodeTriple c

def encodeFormula (F : NumberedFormula) : Bits :=
  unary F.1 ++ encodeTriples F.2 ++ [false]

@[simp] theorem encodeTriples_nil {n : Nat} : encodeTriples ([] : Plesnik.Formula n) = [] := rfl

@[simp] theorem encodeTriples_cons {n : Nat} (c : Plesnik.Clause n) (cs : Plesnik.Formula n) :
    encodeTriples (c :: cs) = true :: encodeTriple c ++ encodeTriples cs := rfl

@[simp] theorem encodeTriples_append {n : Nat} (a b : Plesnik.Formula n) :
    encodeTriples (a ++ b) = encodeTriples a ++ encodeTriples b := by
  simp [encodeTriples, List.flatMap_append]

def decodeTriple (n : Nat) (bs : Bits) : Option (Plesnik.Clause n × Bits) := do
  let (a, t1) ← decodeLit n bs
  let (b, t2) ← decodeLit n t1
  let (c, t3) ← decodeLit n t2
  pure (triple a b c, t3)

@[simp] theorem decodeTriple_append {n : Nat} (c : Plesnik.Clause n) (tail : Bits) :
    decodeTriple n (encodeTriple c ++ tail) = some (c, tail) := by
  simp [encodeTriple, decodeTriple, List.append_assoc, triple_eta]

theorem decodeTriple_length_lt {n : Nat} {bs : Bits} {c : Plesnik.Clause n} {rest : Bits}
    (h : decodeTriple n bs = some (c, rest)) : rest.length < bs.length := by
  unfold decodeTriple at h
  cases h1 : decodeLit n bs with
  | none => simp [h1] at h
  | some p1 =>
      rcases p1 with ⟨a, t1⟩
      simp [h1] at h
      cases h2 : decodeLit n t1 with
      | none => simp [h2] at h
      | some p2 =>
          rcases p2 with ⟨b, t2⟩
          simp [h2] at h
          cases h3 : decodeLit n t2 with
          | none => simp [h3] at h
          | some p3 =>
              rcases p3 with ⟨e, t3⟩
              simp [h3] at h
              rcases h with ⟨_, rfl⟩
              have l1 := decodeLit_length_lt h1
              have l2 := decodeLit_length_lt h2
              have l3 := decodeLit_length_lt h3
              omega

theorem decodeTriple_canonical {n : Nat} {bs : Bits} {c : Plesnik.Clause n} {rest : Bits}
    (h : decodeTriple n bs = some (c, rest)) : bs = encodeTriple c ++ rest := by
  unfold decodeTriple at h
  cases h1 : decodeLit n bs with
  | none => simp [h1] at h
  | some p1 =>
      rcases p1 with ⟨a, t1⟩
      simp [h1] at h
      cases h2 : decodeLit n t1 with
      | none => simp [h2] at h
      | some p2 =>
          rcases p2 with ⟨b, t2⟩
          simp [h2] at h
          cases h3 : decodeLit n t2 with
          | none => simp [h3] at h
          | some p3 =>
              rcases p3 with ⟨e, t3⟩
              simp [h3] at h
              rcases h with ⟨rfl, rfl⟩
              rw [decodeLit_canonical h1, decodeLit_canonical h2, decodeLit_canonical h3]
              simp [encodeTriple, triple, List.append_assoc]

def decodeTriplesAux (n : Nat) : Nat → Bits → Option (Plesnik.Formula n × Bits)
  | 0, _ => none
  | fuel + 1, bs =>
      match bs with
      | [] => none
      | false :: rest => some ([], rest)
      | true :: rest =>
          match decodeTriple n rest with
          | none => none
          | some (c, rem) =>
              match decodeTriplesAux n fuel rem with
              | none => none
              | some (cs, tail) => some (c :: cs, tail)

def decodeTriples (n : Nat) (bs : Bits) : Option (Plesnik.Formula n × Bits) :=
  decodeTriplesAux n (bs.length + 1) bs

theorem decodeTriplesAux_append {n : Nat} (F : Plesnik.Formula n) (tail : Bits) {fuel : Nat}
    (hfuel : F.length + 1 ≤ fuel) :
    decodeTriplesAux n fuel (encodeTriples F ++ false :: tail) = some (F, tail) := by
  induction F generalizing fuel with
  | nil =>
      cases fuel with
      | zero => omega
      | succ fuel => simp [encodeTriples, decodeTriplesAux]
  | cons c cs ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp only [encodeTriples_cons, List.cons_append, List.append_assoc,
            decodeTriplesAux, decodeTriple_append]
          have hrec := ih (fuel := fuel) (by simp at hfuel; omega)
          simp [hrec]

theorem encodeTriples_ge_len {n : Nat} (F : Plesnik.Formula n) :
    F.length ≤ (encodeTriples F).length := by
  induction F with
  | nil => simp [encodeTriples]
  | cons c cs ih =>
      simp only [encodeTriples_cons, List.cons_append, List.length_cons, List.length_append]
      omega

@[simp] theorem decodeTriples_append {n : Nat} (F : Plesnik.Formula n) (tail : Bits) :
    decodeTriples n (encodeTriples F ++ false :: tail) = some (F, tail) := by
  apply decodeTriplesAux_append
  have := encodeTriples_ge_len F
  simp; omega

theorem decodeTriplesAux_canonical {n fuel : Nat} {bs : Bits} {F : Plesnik.Formula n} {rest : Bits}
    (h : decodeTriplesAux n fuel bs = some (F, rest)) : bs = encodeTriples F ++ false :: rest := by
  induction fuel generalizing bs F rest with
  | zero => simp [decodeTriplesAux] at h
  | succ fuel ih =>
      cases bs with
      | nil => simp [decodeTriplesAux] at h
      | cons b tail =>
          cases b with
          | false =>
              simp [decodeTriplesAux] at h
              rcases h with ⟨rfl, rfl⟩
              rfl
          | true =>
              simp [decodeTriplesAux] at h
              cases htr : decodeTriple n tail with
              | none => simp [htr] at h
              | some p =>
                  rcases p with ⟨c, rem⟩
                  simp [htr] at h
                  cases hrec : decodeTriplesAux n fuel rem with
                  | none => simp [hrec] at h
                  | some p2 =>
                      rcases p2 with ⟨cs, tail2⟩
                      simp [hrec] at h
                      rcases h with ⟨rfl, rfl⟩
                      rw [decodeTriple_canonical htr, ih hrec]
                      simp [encodeTriples, List.append_assoc]

theorem decodeTriples_canonical {n : Nat} {bs : Bits} {F : Plesnik.Formula n} {rest : Bits}
    (h : decodeTriples n bs = some (F, rest)) : bs = encodeTriples F ++ false :: rest :=
  decodeTriplesAux_canonical h

def decodeFormula (bs : Bits) : Option NumberedFormula := do
  let (n, rest) ← readUnary bs
  let (F, rem) ← decodeTriples n rest
  if rem = [] then pure ⟨n, F⟩ else none

@[simp] theorem decodeFormula_encodeFormula (F : NumberedFormula) :
    decodeFormula (encodeFormula F) = some F := by
  rcases F with ⟨n, cs⟩
  have h := decodeTriples_append cs []
  simp [encodeFormula, decodeFormula, List.append_assoc, h]

theorem decodeFormula_canonical {bs : Bits} {F : NumberedFormula}
    (h : decodeFormula bs = some F) : bs = encodeFormula F := by
  unfold decodeFormula at h
  cases hr : readUnary bs with
  | none => simp [hr] at h
  | some p1 =>
      rcases p1 with ⟨n, rest⟩
      simp [hr] at h
      cases ht : decodeTriples n rest with
      | none => simp [ht] at h
      | some p2 =>
          rcases p2 with ⟨cs, rem⟩
          simp [ht] at h
          rcases h with ⟨rfl, rfl⟩
          rw [readUnary_canonical hr, decodeTriples_canonical ht]
          simp [encodeFormula, List.append_assoc]

/-! ## Closed-form numbering of `Cook.tableau M x T` -/

def sliceWidth (q a w : Nat) : Nat := q + 3 + (a + 1) * w

def numAtoms (q a w : Nat) : Nat := w * sliceWidth q a w

theorem sliceWidth_pos (q a w : Nat) : 0 < sliceWidth q a w := by
  unfold sliceWidth; omega

theorem numAtoms_pos {q a w : Nat} (hw : 0 < w) : 0 < numAtoms q a w :=
  Nat.mul_pos hw (sliceWidth_pos q a w)

def atomId (q a w : Nat) : Atom q a → Nat
  | .state t s => t * sliceWidth q a w + s.val
  | .choice t b => t * sliceWidth q a w + q + b.val
  | .head t h => t * sliceWidth q a w + q + 2 + h
  | .tape t j d => t * sliceWidth q a w + q + 3 + w + j * a + d.val

def ValidAtom (w : Nat) : Atom q a → Prop
  | .state t _ => t < w
  | .choice t _ => t < w
  | .head t h => t < w ∧ h ≤ w
  | .tape t j _ => t < w ∧ j < w

theorem atomOffset_lt {q a w : Nat} {x : Atom q a} (hx : ValidAtom w x) :
    ∃ t < w, ∃ off < sliceWidth q a w, atomId q a w x = t * sliceWidth q a w + off := by
  cases x with
  | state t s =>
      refine ⟨t, hx, s.val, ?_, rfl⟩
      have := s.isLt; unfold sliceWidth; omega
  | choice t b =>
      refine ⟨t, hx, q + b.val, ?_, by simp [atomId, Nat.add_assoc]⟩
      have := b.isLt; unfold sliceWidth; omega
  | head t h =>
      refine ⟨t, hx.1, q + 2 + h, ?_, by simp [atomId, Nat.add_assoc]⟩
      have := hx.2; unfold sliceWidth
      have hw : w ≤ (a + 1) * w := by
        simpa [Nat.one_mul] using Nat.mul_le_mul_right w (show 1 ≤ a + 1 by omega)
      omega
  | tape t j d =>
      refine ⟨t, hx.1, q + 3 + w + j * a + d.val, ?_, by simp [atomId, Nat.add_assoc]⟩
      have hj : j + 1 ≤ w := hx.2
      have hd : d.val < a := d.isLt
      have hmul : (j + 1) * a ≤ w * a := Nat.mul_le_mul_right a hj
      have hja : j * a + d.val < w * a := by
        rw [Nat.succ_mul] at hmul; omega
      have hsw : sliceWidth q a w = q + 3 + w + w * a := by
        unfold sliceWidth
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a w]
        omega
      omega

theorem atomId_lt {q a w : Nat} {x : Atom q a} (hx : ValidAtom w x) :
    atomId q a w x < numAtoms q a w := by
  obtain ⟨t, ht, off, hoff, eq⟩ := atomOffset_lt hx
  rw [eq]
  unfold numAtoms
  have h1 : (t + 1) * sliceWidth q a w ≤ w * sliceWidth q a w :=
    Nat.mul_le_mul_right _ ht
  rw [Nat.succ_mul] at h1
  omega

/-- Explicit computable left-inverse of `atomId` on `ValidAtom w`. -/
def invAtom (q a w : Nat) (idx : Nat) : Option (Atom q a) :=
  let S := sliceWidth q a w
  let t := idx / S
  let off := idx % S
  if h1 : off < q then
    some (.state t ⟨off, h1⟩)
  else if h2 : off < q + 2 then
    some (.choice t ⟨off - q, by omega⟩)
  else if h3 : off < q + 3 + w then
    some (.head t (off - (q + 2)))
  else
    let rem := off - (q + 3 + w)
    if ha : 0 < a then
      some (.tape t (rem / a) ⟨rem % a, Nat.mod_lt rem ha⟩)
    else
      none

private theorem div_mod_unique {t S off : Nat} (h : off < S) :
    (t * S + off) / S = t ∧ (t * S + off) % S = off := by
  have hS : 0 < S := by omega
  constructor
  · rw [Nat.mul_comm t S, Nat.mul_add_div hS, Nat.div_eq_of_lt h, Nat.add_zero]
  · rw [Nat.mul_comm t S, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

theorem invAtom_atomId {q a w : Nat} {x : Atom q a} (hx : ValidAtom w x) :
    invAtom q a w (atomId q a w x) = some x := by
  obtain ⟨t, ht, off, hoff, eq⟩ := atomOffset_lt hx
  cases x with
  | state t' s =>
      have hS := sliceWidth_pos q a w
      have hs : s.val < sliceWidth q a w := by have := s.isLt; unfold sliceWidth; omega
      have ⟨hd, hm⟩ := div_mod_unique (t := t') hs
      simp [invAtom, atomId, hd, hm, s.isLt]
  | choice t' b =>
      have hb : q + b.val < sliceWidth q a w := by have := b.isLt; unfold sliceWidth; omega
      have ⟨hd, hm⟩ := div_mod_unique (t := t') hb
      have h1 : ¬ (q + b.val < q) := by omega
      have h2 : q + b.val < q + 2 := by have := b.isLt; omega
      have heq : atomId q a w (.choice t' b) = t' * sliceWidth q a w + (q + b.val) := by
        simp [atomId, Nat.add_assoc]
      rw [heq]
      simp only [invAtom, hd, hm, h1, h2, ↓reduceDIte, Option.some.injEq, Atom.choice.injEq, true_and]
      apply Fin.ext
      dsimp
      omega
  | head t' h =>
      have hh : q + 2 + h < sliceWidth q a w := by
        have := hx.2; unfold sliceWidth
        have hw : w ≤ (a + 1) * w := by
          simpa [Nat.one_mul] using Nat.mul_le_mul_right w (show 1 ≤ a + 1 by omega)
        omega
      have ⟨hd, hm⟩ := div_mod_unique (t := t') hh
      have h1 : ¬ (q + 2 + h < q) := by omega
      have h2 : ¬ (q + 2 + h < q + 2) := by omega
      have h3 : q + 2 + h < q + 3 + w := by have := hx.2; omega
      have heq : atomId q a w (.head t' h) = t' * sliceWidth q a w + (q + 2 + h) := by
        simp [atomId, Nat.add_assoc]
      rw [heq]
      simp only [invAtom, hd, hm, h1, h2, h3, ↓reduceDIte, Option.some.injEq, Atom.head.injEq, true_and]
      omega
  | tape t' j d =>
      have ha : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le _) d.isLt
      have hmul : (j + 1) * a ≤ w * a := Nat.mul_le_mul_right a hx.2
      have hja : j * a + d.val < w * a := by
        rw [Nat.succ_mul] at hmul; have := d.isLt; omega
      have hsw : sliceWidth q a w = q + 3 + w + w * a := by
        unfold sliceWidth
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a w]
        omega
      have hoff' : q + 3 + w + (j * a + d.val) < sliceWidth q a w := by omega
      have ⟨hd, hm⟩ := div_mod_unique (t := t') hoff'
      have h1 : ¬ (q + 3 + w + (j * a + d.val) < q) := by omega
      have h2 : ¬ (q + 3 + w + (j * a + d.val) < q + 2) := by omega
      have h3 : ¬ (q + 3 + w + (j * a + d.val) < q + 3 + w) := by omega
      have ⟨hjd, hjm⟩ := div_mod_unique (t := j) d.isLt
      have heq : atomId q a w (.tape t' j d) = t' * sliceWidth q a w + (q + 3 + w + (j * a + d.val)) := by
        simp [atomId, Nat.add_assoc]
      rw [heq]
      simp only [invAtom, hd, hm, h1, h2, h3, ha, ↓reduceDIte]
      have hsub : q + 3 + w + (j * a + d.val) - (q + 3 + w) = j * a + d.val := by omega
      simp [hsub, hjd, hjm]

def atomFin (q a w : Nat) (hw : 0 < w) (x : Atom q a) : Fin (numAtoms q a w) :=
  if h : atomId q a w x < numAtoms q a w then ⟨atomId q a w x, h⟩
  else ⟨0, numAtoms_pos hw⟩

theorem atomFin_val {q a w : Nat} (hw : 0 < w) {x : Atom q a} (hx : ValidAtom w x) :
    (atomFin q a w hw x).val = atomId q a w x := by
  simp [atomFin, atomId_lt hx]

def mapCNF (f : A → B) (F : CNF A) : CNF B :=
  F.map fun c => c.map (withSign f)

@[simp] theorem mapCNF_append (f : A → B) (F G : CNF A) :
    mapCNF f (F ++ G) = mapCNF f F ++ mapCNF f G := by
  simp [mapCNF, List.map_append]

@[simp] theorem mapCNF_every (f : A → B) (n : Nat) (g : Fin n → CNF A) :
    mapCNF f (every n g) = every n (fun i => mapCNF f (g i)) := by
  simp [mapCNF, every, List.map_flatMap]

theorem models_mapCNF_pullback (f : A → B) (v : B → Bool) (F : CNF A) :
    models v (mapCNF f F) ↔ models (v ∘ f) F := by
  constructor
  · intro h c hc
    obtain ⟨l, hl, hsat⟩ := h (c.map (withSign f)) (List.mem_map_of_mem hc)
    obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hl
    exact ⟨orig, horig, hsat⟩
  · intro h c hc
    obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hc
    obtain ⟨l, hl, hsat⟩ := h orig horig
    exact ⟨withSign f l, List.mem_map_of_mem hl, hsat⟩

def AllValid (w : Nat) (F : CNF (Atom q a)) : Prop :=
  ∀ c ∈ F, ∀ l ∈ c, ValidAtom w l.1

theorem allValid_append {w : Nat} {F G : CNF (Atom q a)}
    (hF : AllValid w F) (hG : AllValid w G) : AllValid w (F ++ G) := by
  intro c hc l hl
  rcases List.mem_append.mp hc with h | h
  · exact hF c h l hl
  · exact hG c h l hl

theorem allValid_every {w n : Nat} {g : Fin n → CNF (Atom q a)}
    (hg : ∀ i, AllValid w (g i)) : AllValid w (every n g) := by
  intro c hc l hl
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
  exact hg i c hi l hl

theorem allValid_assert {w : Nat} {x : Atom q a} (hx : ValidAtom w x) :
    AllValid w (assertVar x) := by
  intro c hc l hl
  simp [assertVar] at hc
  subst hc
  simp [trueLit] at hl
  subst hl
  exact hx

theorem allValid_implies {w : Nat} {prem : List (Atom q a)} {out : Atom q a}
    (hp : ∀ x ∈ prem, ValidAtom w x) (ho : ValidAtom w out) :
    AllValid w (impliesVar prem out) := by
  intro c hc l hl
  simp [impliesVar] at hc
  subst hc
  rcases List.mem_cons.mp hl with rfl | hm
  · exact ho
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact hp x hx

theorem allValid_choice {w n : Nat} {name : Fin n → Atom q a}
    (h : ∀ i, ValidAtom w (name i)) : AllValid w (choiceRow n name) := by
  intro c hc l hl
  simp only [choiceRow, List.mem_cons] at hc
  rcases hc with rfl | hrest
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    exact h i
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hrest
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
    by_cases eq : i = j
    · simp [eq] at hj
    · simp [eq] at hj
      subst hj
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact h i
      · exact h j

theorem allValid_tableau (M : Turing q a) (x : Bits) (T : Nat) :
    AllValid (T + 1) (tableau M x T) := by
  unfold tableau
  refine allValid_append (allValid_append (allValid_append ?_ ?_) ?_) ?_
  · -- initialC
    unfold initialC
    refine allValid_append (allValid_append ?_ ?_) ?_
    · exact allValid_assert (Nat.succ_pos T)
    · exact allValid_assert ⟨Nat.succ_pos T, Nat.zero_le _⟩
    · exact allValid_every fun j => allValid_assert ⟨Nat.succ_pos T, j.isLt⟩
  · -- rowC
    refine allValid_every fun t => ?_
    unfold rowC
    refine allValid_append (allValid_append ?_ ?_) ?_
    · exact allValid_choice fun _ => t.isLt
    · exact allValid_choice fun h => ⟨t.isLt, Nat.le_of_lt h.isLt⟩
    · exact allValid_every fun j => allValid_choice fun _ => ⟨t.isLt, j.isLt⟩
  · -- stepC
    refine allValid_every fun t => ?_
    unfold stepC
    refine allValid_append (allValid_append ?_ ?_) ?_
    · exact allValid_choice fun _ => Nat.lt_succ_of_lt t.isLt
    · refine allValid_every fun h => allValid_every fun s => allValid_every fun d => allValid_every fun b => ?_
      unfold effectC
      have hpre : ∀ z ∈ [Atom.head t.val h.val, .state t.val s, .tape t.val h.val d, .choice t.val b],
          ValidAtom (T + 1) z := by
        intro z hz
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact ⟨Nat.lt_succ_of_lt t.isLt, Nat.le_of_lt h.isLt⟩
        · exact Nat.lt_succ_of_lt t.isLt
        · exact ⟨Nat.lt_succ_of_lt t.isLt, h.isLt⟩
        · exact Nat.lt_succ_of_lt t.isLt
      have ht1 : t.val + 1 < T + 1 := Nat.succ_lt_succ t.isLt
      have hmv : (M.transition s d (decodeBit b)).2.2.move h.val ≤ T + 1 := by
        cases (M.transition s d (decodeBit b)).2.2 <;> simp [Motion.move] <;> omega
      refine allValid_append (allValid_append ?_ ?_) ?_
      · exact allValid_implies hpre ht1
      · exact allValid_implies hpre ⟨ht1, hmv⟩
      · exact allValid_implies hpre ⟨ht1, h.isLt⟩
    · refine allValid_every fun h => allValid_every fun j => allValid_every fun d => ?_
      unfold copyC
      split
      · intro c hc; simp at hc
      · refine allValid_implies ?_ ⟨Nat.succ_lt_succ t.isLt, j.isLt⟩
        intro z hz
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact ⟨Nat.lt_succ_of_lt t.isLt, Nat.le_of_lt h.isLt⟩
        · exact ⟨Nat.lt_succ_of_lt t.isLt, j.isLt⟩
  · -- acceptC
    intro c hc l hl
    simp only [acceptC, List.mem_singleton] at hc
    subst hc
    obtain ⟨t, _, rest⟩ := List.mem_flatMap.mp hl
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp rest
    exact t.isLt

def numTableau (M : Turing q a) (x : Bits) (T : Nat) : NumberedCNF :=
  ⟨numAtoms q a (T + 1), mapCNF (atomFin q a (T + 1) (Nat.succ_pos T)) (tableau M x T)⟩

theorem numTableau_sat_iff (M : Turing q a) (x : Bits) (T : Nat) :
    (∃ v, models v (tableau M x T)) ↔ ∃ v, models v (numTableau M x T).2 := by
  constructor
  · rintro ⟨v, hv⟩
    let w := T + 1
    let v' : Fin (numAtoms q a w) → Bool := fun idx =>
      match invAtom q a w idx.val with
      | some atom => v atom
      | none => false
    refine ⟨v', ?_⟩
    dsimp only [numTableau]
    rw [models_mapCNF_pullback]
    intro c hc
    obtain ⟨l, hl, hsat⟩ := hv c hc
    have hval : ValidAtom w l.1 := allValid_tableau M x T c hc l hl
    refine ⟨l, hl, ?_⟩
    change v' (atomFin q a w (Nat.succ_pos T) l.1) = l.2
    dsimp only [v']
    rw [atomFin_val (Nat.succ_pos T) hval, invAtom_atomId hval]
    exact hsat
  · rintro ⟨v, hv⟩
    dsimp only [numTableau] at hv
    rw [models_mapCNF_pullback] at hv
    exact ⟨v ∘ atomFin q a (T + 1) (Nat.succ_pos T), hv⟩

/-! ## Streaming forward-chain CNF-to-3CNF reduction -/

def embedFin {n N : Nat} (hn : n ≤ N) (i : Fin n) : Fin N :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩

def flagFin {N : Nat} (k : Nat) (hk : k < N) : Fin N := ⟨k, hk⟩

@[simp] theorem embedFin_val {n N : Nat} (hn : n ≤ N) (i : Fin n) :
    (embedFin hn i).val = i.val := rfl

@[simp] theorem flagFin_val {N : Nat} (k : Nat) (hk : k < N) :
    (flagFin k hk).val = k := rfl

def chainLit {n N : Nat} (hn : n ≤ N) (cur : Nat) :
    (ls : List (Lit (Fin n))) → cur + ls.length < N → Plesnik.Formula N
  | [], h =>
      let z : Plesnik.Literal N := (flagFin cur (by omega), false)
      [triple z z z]
  | l :: ls, h =>
      let here : Plesnik.Literal N := (flagFin cur (by simp at h; omega), false)
      let lit : Plesnik.Literal N := (embedFin hn l.1, l.2)
      let next : Plesnik.Literal N := (flagFin (cur + 1) (by simp at h; omega), true)
      triple here lit next :: chainLit hn (cur + 1) ls (by simp at h; omega)

def clauseTo3 {n N : Nat} (hn : n ≤ N) (cur : Nat) (c : List (Lit (Fin n)))
    (h : cur + c.length < N) : Plesnik.Formula N :=
  let start : Plesnik.Literal N := (flagFin cur (by omega), true)
  triple start start start :: chainLit hn cur c h

def cnfTo3Aux {n N : Nat} (hn : n ≤ N) (cur : Nat) :
    (F : CNF (Fin n)) → cur + volume F ≤ N → Plesnik.Formula N
  | [], _ => []
  | c :: cs, h =>
      have hc : cur + c.length < N := by simp only [volume_cons] at h; omega
      have hcs : cur + c.length + 1 + volume cs ≤ N := by simp only [volume_cons] at h; omega
      clauseTo3 hn cur c hc ++ cnfTo3Aux hn (cur + c.length + 1) cs hcs

def cnfTo3CNF (F : NumberedCNF) : NumberedFormula :=
  ⟨F.1 + volume F.2, cnfTo3Aux (Nat.le_add_right F.1 _) F.1 F.2 (Nat.le_refl _)⟩

private theorem satisfies_cons {N : Nat} (v : Fin N → Bool) (c : Plesnik.Clause N)
    (cs : Plesnik.Formula N) :
    Plesnik.satisfies v (c :: cs) ↔ (∃ i, v (c i).1 = (c i).2) ∧ Plesnik.satisfies v cs := by
  simp [Plesnik.satisfies]

private theorem satisfies_append {N : Nat} (v : Fin N → Bool) (a b : Plesnik.Formula N) :
    Plesnik.satisfies v (a ++ b) ↔ Plesnik.satisfies v a ∧ Plesnik.satisfies v b := by
  simp [Plesnik.satisfies, List.mem_append, or_imp, forall_and]

private theorem chainLit_sound {n N : Nat} {hn : n ≤ N} {cur : Nat}
    {ls : List (Lit (Fin n))} {h : cur + ls.length < N} {v : Fin N → Bool}
    (hstart : v (flagFin cur (by omega)) = true)
    (hsat : Plesnik.satisfies v (chainLit hn cur ls h)) :
    satClause (fun i => v (embedFin hn i)) ls := by
  induction ls generalizing cur with
  | nil =>
      simp only [chainLit, satisfies_cons] at hsat
      have ht := (triple_sat v _ _ _).mp hsat.1
      simp only [satLit] at ht
      rcases ht with h0 | h0 | h0 <;> simp [hstart] at h0
  | cons l ls ih =>
      simp only [chainLit, satisfies_cons] at hsat
      have ht := (triple_sat v _ _ _).mp hsat.1
      simp only [satLit] at ht
      rcases ht with h0 | h1 | h2
      · simp [hstart] at h0
      · exact ⟨l, List.mem_cons_self .., h1⟩
      · obtain ⟨x, hx, hxok⟩ := ih h2 hsat.2
        exact ⟨x, List.mem_cons_of_mem _ hx, hxok⟩

private theorem cnfTo3Aux_sound {n N : Nat} {hn : n ≤ N} {cur : Nat}
    {F : CNF (Fin n)} {h : cur + volume F ≤ N} {v : Fin N → Bool}
    (hsat : Plesnik.satisfies v (cnfTo3Aux hn cur F h)) :
    models (fun i => v (embedFin hn i)) F := by
  induction F generalizing cur with
  | nil => intro c hc; simp at hc
  | cons c cs ih =>
      simp only [cnfTo3Aux, satisfies_append, clauseTo3, satisfies_cons] at hsat
      have h0 := (triple_sat v _ _ _).mp hsat.1.1
      simp only [satLit] at h0
      have hstart : v (flagFin cur (by simp only [volume_cons] at h; omega)) = true := by
        rcases h0 with a | a | a <;> exact a
      have hc := chainLit_sound hstart hsat.1.2
      have hcs := ih hsat.2
      intro cl hcl
      rcases List.mem_cons.mp hcl with rfl | hm
      · exact hc
      · exact hcs cl hm

private def lookupFlag {n : Nat} (v : Fin n → Bool) : CNF (Fin n) → Nat → Bool
  | [], _ => false
  | c :: cs, k =>
      if k ≤ c.length then
        (c.drop k).any fun l => v l.1 == l.2
      else
        lookupFlag v cs (k - (c.length + 1))

private theorem chainLit_complete {n N : Nat} {hn : n ≤ N} {cur : Nat}
    {ls : List (Lit (Fin n))} {h : cur + ls.length < N}
    {v₀ : Fin n → Bool} {v : Fin N → Bool}
    (horig : ∀ i : Fin n, v (embedFin hn i) = v₀ i)
    (hflag : ∀ j (hj : j ≤ ls.length),
      v (flagFin (cur + j) (by omega)) = (ls.drop j).any fun l => v₀ l.1 == l.2) :
    Plesnik.satisfies v (chainLit hn cur ls h) := by
  induction ls generalizing cur with
  | nil =>
      simp only [chainLit, satisfies_cons]
      refine ⟨?_, by simp [Plesnik.satisfies]⟩
      apply (triple_sat v _ _ _).mpr
      left
      have hf := hflag 0 (Nat.le_refl 0)
      simpa [satLit, flagFin] using hf
  | cons l ls ih =>
      simp only [chainLit, satisfies_cons]
      refine ⟨?_, ?_⟩
      · apply (triple_sat v _ _ _).mpr
        have hcur := hflag 0 (Nat.zero_le _)
        have hnxt := hflag 1 (by simp)
        simp only [Nat.add_zero, List.drop_zero, List.any_cons, Bool.or_eq_true] at hcur
        simp only [List.drop_succ_cons, List.drop_zero] at hnxt
        cases hc0 : v (flagFin cur (by omega))
        · left; exact hc0
        · rw [hc0] at hcur
          cases hl : (v₀ l.1 == l.2)
          · right; right
            simp only [hl, Bool.false_or] at hcur
            rw [satLit]
            exact hnxt.trans hcur.symm
          · right; left
            simp [satLit, horig, beq_iff_eq.mp hl]
      · refine ih (cur := cur + 1) ?_
        intro j hj
        have hf := hflag (j + 1) (by simp; omega)
        have hidx : cur + 1 + j = cur + (j + 1) := by omega
        simpa [flagFin, hidx, List.drop_succ_cons] using hf

private theorem cnfTo3Aux_complete {n N : Nat} {hn : n ≤ N} {cur : Nat}
    {F : CNF (Fin n)} {h : cur + volume F ≤ N}
    {v₀ : Fin n → Bool} {v : Fin N → Bool}
    (hmod : models v₀ F)
    (horig : ∀ i : Fin n, v (embedFin hn i) = v₀ i)
    (hflags : ∀ k (hk : cur + k < N), k < volume F →
      v (flagFin (cur + k) hk) = lookupFlag v₀ F k) :
    Plesnik.satisfies v (cnfTo3Aux hn cur F h) := by
  induction F generalizing cur with
  | nil => simp [cnfTo3Aux, Plesnik.satisfies]
  | cons c cs ih =>
      simp only [cnfTo3Aux, satisfies_append, clauseTo3, satisfies_cons]
      have hc0 : satClause v₀ c := hmod c (List.mem_cons_self ..)
      have hcs : models v₀ cs := fun cl hcl => hmod cl (List.mem_cons_of_mem _ hcl)
      have hany : c.any (fun l => v₀ l.1 == l.2) = true := by
        rw [List.any_eq_true]
        obtain ⟨l, hl, hsat⟩ := hc0
        exact ⟨l, hl, beq_iff_eq.mpr hsat⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · apply (triple_sat v _ _ _).mpr
        left
        have hf := hflags 0 (by simp only [volume_cons] at h; omega) (by simp [volume_cons]; omega)
        simpa [satLit, flagFin, lookupFlag, hany] using hf
      · refine chainLit_complete horig ?_
        intro j hj
        have hf := hflags j (by simp only [volume_cons] at h; omega) (by simp [volume_cons]; omega)
        simpa [lookupFlag, hj] using hf
      · refine ih (cur := cur + c.length + 1) hcs ?_
        intro k hk hkv
        have hidx : cur + c.length + 1 + k = cur + (c.length + 1 + k) := by omega
        have hf := hflags (c.length + 1 + k) (by omega) (by simp [volume_cons]; omega)
        have hnot : ¬ (c.length + 1 + k ≤ c.length) := by omega
        have hsub : c.length + 1 + k - (c.length + 1) = k := by omega
        simpa [flagFin, hidx, lookupFlag, hnot, hsub] using hf

theorem cnfTo3CNF_sat_iff (F : NumberedCNF) :
    (∃ v, models v F.2) ↔ ∃ v, Plesnik.satisfies v (cnfTo3CNF F).2 := by
  rcases F with ⟨n, cs⟩
  constructor
  · rintro ⟨v₀, hv₀⟩
    let v : Fin (n + volume cs) → Bool := fun idx =>
      if h : idx.val < n then v₀ ⟨idx.val, h⟩
      else lookupFlag v₀ cs (idx.val - n)
    refine ⟨v, ?_⟩
    refine cnfTo3Aux_complete hv₀ ?_ ?_
    · intro i
      simp [v, embedFin, i.isLt]
    · intro k hk _
      have hnot : ¬ (n + k < n) := by omega
      simp [v, flagFin, hnot]
      have hsub : n + k - n = k := by omega
      rw [hsub]
  · rintro ⟨v, hv⟩
    exact ⟨fun i => v (embedFin (Nat.le_add_right n _) i), cnfTo3Aux_sound hv⟩

/-! ## End-to-end semantic specification of the Cook-to-3SAT formula -/

def cookFormula (M : Turing q a) (x : Bits) (T : Nat) : NumberedFormula :=
  cnfTo3CNF (numTableau M x T)

theorem cookFormula_iff (M : Turing q a) (x : Bits) (T : Nat) :
    M.acceptsBy x T ↔ ∃ v, Plesnik.satisfies v (cookFormula M x T).2 := by
  exact (Iff.intro tableau_complete (fun ⟨_, h⟩ => tableau_sound h)).trans
    ((numTableau_sat_iff M x T).trans (cnfTo3CNF_sat_iff _))

theorem cookFormula_skeleton_iff (M : Turing q a) (x : Bits) (T : Nat) :
    M.acceptsBy x T ↔ Nonempty (Plesnik.Skeleton (cookFormula M x T).2) :=
  (cookFormula_iff M x T).trans (Plesnik.skeleton_iff_satisfiable _).symm

end DiceReduction.Cook.Bit
